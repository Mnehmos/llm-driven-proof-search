//! Regression test — a live claim must count as the episode's active request.
//!
//! Field signature: `episode_observe` runs `lifecycle::advance` on every call.
//! While a claim was live (`action_requests.status = 'claimed'`), `advance` only
//! looked for a `pending` request, found none, and tried to mint a second request
//! for the same episode revision. That violates `idx_active_request_per_revision`
//! (which covers `pending` AND `claimed`), so observing an episode between
//! `attempt_claim` and `episode_step` failed with
//! "UNIQUE constraint failed: action_requests.episode_id, action_requests.episode_revision".

use chrono::Utc;
use proofsearch_core::orchestrator::{attempts, lifecycle};
use rusqlite::Connection;
use uuid::Uuid;

fn insert_test_problem(conn: &Connection) -> Uuid {
    let pv_id = Uuid::new_v4();
    conn.execute(
        "INSERT INTO problem_versions (
            id, source_problem_text, source_problem_hash, source_metadata_json,
            root_formal_statement, root_statement_hash, normalized_root_rendering,
            environment_hash, fidelity_status, fidelity_method, state, created_at
        ) VALUES (
            ?1, 'test', 'hash', '{}',
            'test_stmt', 'stmt_hash', 'rendering',
            'env_hash', 'verified', 'manual', 'COMPLETE', ?2
        )",
        (pv_id.to_string(), Utc::now().to_rfc3339()),
    )
    .unwrap();
    pv_id
}

fn request_count(tx: &rusqlite::Transaction, episode_id: Uuid) -> i64 {
    tx.query_row(
        "SELECT count(*) FROM action_requests WHERE episode_id = ?1",
        [episode_id.to_string()],
        |row| row.get(0),
    )
    .unwrap()
}

/// Observing during a live claim must return that same request, not an error.
#[test]
fn advance_returns_the_claimed_request_instead_of_minting_a_duplicate() {
    let mut conn = Connection::open_in_memory().unwrap();
    proofsearch_core::db::schema_v1::initialize_v1_db(&conn).unwrap();
    let pv_id = insert_test_problem(&conn);

    let tx = conn.transaction().unwrap();
    let ep_id = lifecycle::episode_create(&tx, pv_id).unwrap();
    let req_id = lifecycle::advance(&tx, ep_id)
        .unwrap()
        .expect("request minted");

    let claim = attempts::attempt_claim(&tx, ep_id, req_id, "live-claim", 0)
        .unwrap()
        .expect("claimable");
    let status: String = tx
        .query_row(
            "SELECT status FROM action_requests WHERE id = ?1",
            [req_id.to_string()],
            |row| row.get(0),
        )
        .unwrap();
    assert_eq!(status, "claimed");

    let active = lifecycle::advance(&tx, ep_id).expect(
        "a live claim must not make advance() collide with idx_active_request_per_revision",
    );
    assert_eq!(
        active,
        Some(req_id),
        "the claimed request is still the active one"
    );
    assert_eq!(
        request_count(&tx, ep_id),
        1,
        "no second request for the same revision"
    );
}

/// Once the claim is fulfilled the request is no longer active and a fresh one is
/// minted for the new revision — the fix must not pin a dead request.
#[test]
fn advance_mints_a_new_request_once_the_claim_is_fulfilled() {
    let mut conn = Connection::open_in_memory().unwrap();
    proofsearch_core::db::schema_v1::initialize_v1_db(&conn).unwrap();
    let pv_id = insert_test_problem(&conn);

    let tx = conn.transaction().unwrap();
    let ep_id = lifecycle::episode_create(&tx, pv_id).unwrap();
    let req_id = lifecycle::advance(&tx, ep_id)
        .unwrap()
        .expect("request minted");
    let _claim = attempts::attempt_claim(&tx, ep_id, req_id, "fulfilled-claim", 0)
        .unwrap()
        .expect("claimable");
    tx.execute(
        "UPDATE episodes SET current_revision = current_revision + 1 WHERE id = ?1",
        [ep_id.to_string()],
    )
    .unwrap();
    tx.execute(
        "UPDATE action_requests SET status = 'fulfilled' WHERE id = ?1",
        [req_id.to_string()],
    )
    .unwrap();

    let next = lifecycle::advance(&tx, ep_id)
        .unwrap()
        .expect("a new request is minted");
    assert_ne!(
        next, req_id,
        "the fulfilled request must not be handed out again"
    );
    assert_eq!(request_count(&tx, ep_id), 2);
}
