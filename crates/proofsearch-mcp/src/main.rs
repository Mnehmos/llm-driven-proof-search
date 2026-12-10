use clap::{CommandFactory, FromArgMatches, Parser};
use rusqlite::Connection;
use std::ffi::OsStr;
use std::path::PathBuf;
use std::sync::Arc;
use tokio::io::{stdin, stdout};
use tokio::sync::Mutex;

use rmcp::service::serve_server;
use rmcp::transport::async_rw::AsyncRwTransport;

use proofsearch_core::models::VerifierResourcePolicy;
use proofsearch_mcp::{ChatDbMcp, init_db};

/// LLM-Driven Proof Search Environment MCP Server — Verifier-backed RL environment for LLM-driven proof search
#[derive(Parser, Debug)]
#[command(version, about)]
struct Cli {
    /// Transport mode: stdio (default) or http
    #[arg(long, default_value = "stdio")]
    transport: String,

    /// Port for HTTP transport (only used when --transport http)
    #[arg(long, default_value = "8080")]
    port: u16,

    /// Bind address for HTTP transport
    #[arg(long, default_value = "127.0.0.1")]
    host: String,

    /// Database path (an explicit argument takes precedence over PROOFSEARCH_DB_PATH)
    #[arg(default_value = "proofsearch.db")]
    db_path: String,
}

/// An explicit `db_path` argument wins over `PROOFSEARCH_DB_PATH`, which wins
/// over the default. Otherwise a variable left set in a shell or MCP client
/// silently redirects a server that was pointed at another database.
fn resolve_db_path(
    cli_db_path: &str,
    db_path_source: Option<clap::parser::ValueSource>,
    env_db_path: Option<&str>,
) -> String {
    if db_path_source == Some(clap::parser::ValueSource::CommandLine) {
        return cli_db_path.to_string();
    }
    env_db_path
        .map(str::to_string)
        .unwrap_or_else(|| cli_db_path.to_string())
}

/// elan's default proxy directory, `<home>/.elan/bin`. When no home directory
/// can be determined the path stays relative: startup then reports the Lean
/// gateway unavailable and names this path, and `PROOFSEARCH_ELAN_BIN_PATH` is
/// the explicit override.
fn default_elan_bin_dir(userprofile: Option<&OsStr>, home: Option<&OsStr>) -> PathBuf {
    userprofile
        .or(home)
        .map(PathBuf::from)
        .map(|home| home.join(".elan").join("bin"))
        .unwrap_or_else(|| PathBuf::from(".elan").join("bin"))
}

#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    let matches = Cli::command().get_matches();
    let cli = Cli::from_arg_matches(&matches).map_err(|e| e.exit())?;

    let env_db_path = std::env::var("PROOFSEARCH_DB_PATH").ok();
    let db_path = resolve_db_path(
        &cli.db_path,
        matches.value_source("db_path"),
        env_db_path.as_deref(),
    );

    let conn = Connection::open(&db_path)?;
    conn.execute_batch(
        "
        PRAGMA journal_mode = WAL;
        PRAGMA busy_timeout = 5000;
        PRAGMA foreign_keys = ON;
    ",
    )?;

    init_db(&conn)?;

    let lean_project_path = std::env::var("PROOFSEARCH_LEAN_PROJECT_PATH")
        .map(PathBuf::from)
        .unwrap_or_else(|_| std::env::current_dir().unwrap().join("lean-checker"));
    let elan_bin_path = std::env::var_os("PROOFSEARCH_ELAN_BIN_PATH")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            default_elan_bin_dir(
                std::env::var_os("USERPROFILE").as_deref(),
                std::env::var_os("HOME").as_deref(),
            )
        });

    let shared_conn = Arc::new(Mutex::new(conn));
    let verifier_resource_policy = VerifierResourcePolicy::from_env()
        .map_err(|e| format!("invalid verifier resource policy: {e}"))?;
    let shared_lean_project = lean_project_path.clone();
    let shared_elan_bin = elan_bin_path.clone();

    match cli.transport.as_str() {
        "stdio" => {
            let handler = ChatDbMcp::with_verifier_resource_policy(
                shared_conn,
                lean_project_path,
                elan_bin_path,
                verifier_resource_policy,
            )
            .with_transport_mode("stdio");
            if !handler.lean_available {
                eprintln!(
                    "WARNING: Lean gateway unavailable (looked for lakefile under {:?} and lake.exe under {:?}). \
                     'solve' actions will fail with an infrastructure error until lean-checker/ is set up — see README.",
                    shared_lean_project, shared_elan_bin
                );
            }

            let transport = AsyncRwTransport::new(stdin(), stdout());
            let service = serve_server(handler, transport).await?;
            let waiting = service.waiting();
            tokio::pin!(waiting);
            tokio::select! {
                result = &mut waiting => { result?; },
                result = tokio::signal::ctrl_c() => {
                    result?;
                    proofsearch_core::lean::terminate_active_verifier_processes()
                        .map_err(std::io::Error::other)?;
                }
            }
            proofsearch_core::lean::terminate_active_verifier_processes()
                .map_err(std::io::Error::other)?;
        }
        "http" => {
            use rmcp::transport::streamable_http_server::{
                StreamableHttpService, session::local::LocalSessionManager,
            };

            let conn_for_factory = shared_conn.clone();
            let lean_for_factory = shared_lean_project.clone();
            let elan_for_factory = shared_elan_bin.clone();
            let policy_for_factory = verifier_resource_policy.clone();

            let service = StreamableHttpService::new(
                move || {
                    Ok(ChatDbMcp::with_verifier_resource_policy(
                        conn_for_factory.clone(),
                        lean_for_factory.clone(),
                        elan_for_factory.clone(),
                        policy_for_factory.clone(),
                    )
                    .with_transport_mode("http"))
                },
                LocalSessionManager::default().into(),
                Default::default(),
            );

            let app = axum::Router::new().nest_service("/mcp", service);

            let bind_addr = format!("{}:{}", cli.host, cli.port);
            eprintln!(
                "LLM-Driven Proof Search Environment MCP HTTP server listening on http://{}/mcp",
                bind_addr
            );
            let listener = tokio::net::TcpListener::bind(&bind_addr).await?;
            axum::serve(listener, app)
                .with_graceful_shutdown(async {
                    if tokio::signal::ctrl_c().await.is_ok() {
                        let _ = proofsearch_core::lean::terminate_active_verifier_processes();
                    }
                })
                .await?;
            proofsearch_core::lean::terminate_active_verifier_processes()
                .map_err(std::io::Error::other)?;
        }
        other => {
            eprintln!("Unknown transport: {}. Use 'stdio' or 'http'.", other);
            std::process::exit(1);
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_db_path_argument_wins_over_the_environment() {
        let from_cli = clap::parser::ValueSource::CommandLine;
        assert_eq!(
            resolve_db_path("cli.db", Some(from_cli), Some("env.db")),
            "cli.db"
        );
        assert_eq!(resolve_db_path("cli.db", Some(from_cli), None), "cli.db");
    }

    #[test]
    fn environment_wins_over_the_default_when_no_argument_is_given() {
        let from_default = clap::parser::ValueSource::DefaultValue;
        assert_eq!(
            resolve_db_path("proofsearch.db", Some(from_default), Some("env.db")),
            "env.db"
        );
        assert_eq!(
            resolve_db_path("proofsearch.db", Some(from_default), None),
            "proofsearch.db"
        );
    }

    #[test]
    fn db_path_source_is_read_from_the_real_command_line() {
        let explicit = Cli::command()
            .try_get_matches_from(["proofsearch-mcp", "one.db"])
            .unwrap();
        assert_eq!(
            explicit.value_source("db_path"),
            Some(clap::parser::ValueSource::CommandLine)
        );
        let implicit = Cli::command()
            .try_get_matches_from(["proofsearch-mcp"])
            .unwrap();
        assert_eq!(
            implicit.value_source("db_path"),
            Some(clap::parser::ValueSource::DefaultValue)
        );
    }

    #[test]
    fn elan_bin_dir_follows_the_home_directory_without_a_hardcoded_user() {
        assert_eq!(
            default_elan_bin_dir(Some(r"C:\Users\somewhere".as_ref()), None),
            PathBuf::from(r"C:\Users\somewhere")
                .join(".elan")
                .join("bin")
        );
        assert_eq!(
            default_elan_bin_dir(None, Some("/home/somewhere".as_ref())),
            PathBuf::from("/home/somewhere").join(".elan").join("bin")
        );
        assert_eq!(
            default_elan_bin_dir(None, None),
            PathBuf::from(".elan").join("bin")
        );
    }
}
