//! Single-batch-insert binary for profiling.
//! Replicates the benchmark's `do_batch_insert` on the prefilled DB.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use rand::RngExt;
use rusqlite::{Connection, OptionalExtension, Row, params};
use sha2::{Digest, Sha256};
use waict_merkle_patricia_tree::{
    InteriorNode, Prefix, set_leaf_stage1, set_leaf_stage2, set_leaf_stage3,
};

const PREFILL_COUNT: usize = 250_000;
const BATCH_SIZE: usize = 1000;
const PREFILL_BATCH: usize = 5000;
const PCT_OLD_KEYS: f64 = 0.8;

// ---------------------------------------------------------------------------
// Serialization (same as bench)
// ---------------------------------------------------------------------------

fn serialize_key(prefix: &Prefix) -> [u8; 34] {
    let mut buf = [0u8; 34];
    buf[..32].copy_from_slice(prefix.bits());
    buf[32..].copy_from_slice(&(prefix.bits_len() as u16).to_be_bytes());
    buf
}

fn deserialize_key(blob: &[u8; 34]) -> Prefix {
    let mut bits = [0u8; 32];
    bits.copy_from_slice(&blob[..32]);
    let bits_len = u16::from_be_bytes([blob[32], blob[33]]) as usize;
    Prefix::new(bits, bits_len)
}

fn deserialize_row(row: &Row) -> (Prefix, InteriorNode) {
    let prefix_blob = row.get::<_, [u8; 34]>(0).expect("missing prefix");
    let hash = row.get::<_, [u8; 32]>(1).expect("missing hash");
    let left = row.get::<_, Option<[u8; 34]>>(2).expect("missing left");
    let right = row.get::<_, Option<[u8; 34]>>(3).expect("missing right");

    let prefix = {
        let mut bits = [0u8; 32];
        bits.copy_from_slice(&prefix_blob[..32]);
        let bits_len = u16::from_be_bytes([prefix_blob[32], prefix_blob[33]]) as usize;
        Prefix::new(bits, bits_len)
    };

    let children = match (left, right) {
        (Some(l), Some(r)) => Some((deserialize_key(&l), deserialize_key(&r))),
        (None, None) => None,
        _ => panic!("either both children are present or neither"),
    };

    (prefix, InteriorNode::new(hash, children))
}

// ---------------------------------------------------------------------------
// SQLite helpers (same as bench)
// ---------------------------------------------------------------------------

fn open_db(path: &Path) -> Connection {
    let conn = Connection::open(path).expect("failed to open db");
    conn.execute_batch("PRAGMA journal_mode = WAL;").unwrap();
    conn.execute_batch("PRAGMA fullfsync = 1;").unwrap();
    conn.execute_batch("PRAGMA synchronous = FULL;").unwrap();
    conn
}

fn cache_dir() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("bench_cache");
    std::fs::create_dir_all(&dir).expect("failed to create bench_cache dir");
    dir
}

fn create_table(conn: &Connection) {
    conn.execute_batch(
        "CREATE TABLE IF NOT EXISTS interior_nodes (
            prefix_key  BLOB NOT NULL PRIMARY KEY,
            hash        BLOB NOT NULL,
            left_child  BLOB,
            right_child BLOB
        ) WITHOUT ROWID;",
    )
    .expect("failed to create table");
}

fn upsert_nodes(conn: &Connection, nodes: &BTreeMap<Prefix, InteriorNode>) {
    let tx = conn.unchecked_transaction().unwrap();
    {
        let mut stmt = tx
            .prepare_cached(
                "INSERT OR REPLACE INTO interior_nodes (prefix_key, hash, left_child, right_child)
                 VALUES (?1, ?2, ?3, ?4)",
            )
            .unwrap();

        for (prefix, node) in nodes {
            let prefix = serialize_key(prefix);
            let hash: &[u8] = node.hash();
            let left = node.children().map(|(l, _)| serialize_key(&l));
            let right = node.children().map(|(_, r)| serialize_key(&r));
            stmt.execute(params![prefix, hash, left, right]).unwrap();
        }
    }
    tx.commit().unwrap();
}

const QUERY_CHUNK_SIZE: usize = 32_000;

fn batch_get(conn: &Connection, prefixes: &BTreeSet<Prefix>) -> BTreeMap<Prefix, InteriorNode> {
    if prefixes.is_empty() {
        return BTreeMap::new();
    }

    let encoded: Vec<_> = prefixes.iter().map(|p| serialize_key(p)).collect();
    let mut map = BTreeMap::new();

    for chunk in encoded.chunks(QUERY_CHUNK_SIZE) {
        let placeholders = make_placeholders(chunk.len());
        let sql = format!(
            "SELECT prefix_key, hash, left_child, right_child
             FROM interior_nodes WHERE prefix_key IN ({})",
            placeholders
        );

        let mut stmt = conn.prepare(&sql).unwrap();
        let param_refs: Vec<&dyn rusqlite::types::ToSql> = chunk
            .iter()
            .map(|v| v as &dyn rusqlite::types::ToSql)
            .collect();

        // Make the query and insert all the rows
        stmt.query_map(param_refs.as_slice(), |row| {
            let (prefix, node) = deserialize_row(row);
            map.insert(prefix, node);
            Ok(())
        })
        .unwrap()
        .for_each(|r| {
            r.unwrap();
        });
    }

    map
}

fn make_placeholders(n: usize) -> String {
    let mut s = String::with_capacity(n * 2);
    for i in 0..n {
        if i > 0 {
            s.push(',');
        }
        s.push('?');
    }
    s
}

fn get_root(conn: &Connection) -> Option<(Prefix, InteriorNode)> {
    let mut stmt = conn
        .prepare_cached(
            "SELECT prefix_key, hash, left_child, right_child
             FROM interior_nodes
             ORDER BY substr(prefix_key, 33, 2), prefix_key
             LIMIT 1",
        )
        .unwrap();

    stmt.query_row([], |row| {
        let (prefix, node) = deserialize_row(row);
        Ok((prefix, node))
    })
    .optional()
    .unwrap()
}

fn do_batch_insert(conn: &Connection, keys_and_values: &[([u8; 32], [u8; 32])]) {
    let keys: Vec<&[u8; 32]> = keys_and_values.iter().map(|(k, _)| k).collect();

    let to_fetch = set_leaf_stage1(&keys);
    let stage1_nodes = batch_get(conn, &to_fetch);

    let to_fetch = set_leaf_stage2(&keys, &stage1_nodes);
    let stage2_nodes = batch_get(conn, &to_fetch);
    let mut combined: BTreeMap<Prefix, InteriorNode> =
        stage1_nodes.into_iter().chain(stage2_nodes).collect();

    let root = get_root(conn);
    let new_nodes = set_leaf_stage3(keys_and_values, root, &mut combined);

    upsert_nodes(conn, &new_nodes);
}

fn gen_key_and_value(rng: &mut impl rand::Rng, key_num: usize) -> ([u8; 32], [u8; 32]) {
    let key = Sha256::digest((key_num as u64).to_le_bytes());
    let mut value = [0u8; 32];
    rng.fill(&mut value);
    (key.into(), value)
}

fn setup_prefilled_db(work_db: &Path) {
    let cache = cache_dir();
    let cached_db = cache.join("prefill.db");

    if cached_db.exists() {
        eprintln!("Loading prefilled DB from cache...");
        std::fs::copy(&cached_db, work_db).expect("failed to copy cached db");
        return;
    }

    eprintln!(
        "Prefilling tree with {} leaves (no cache found)...",
        PREFILL_COUNT
    );
    let conn = open_db(work_db);
    create_table(&conn);

    let mut rng = rand::rng();

    for chunk_start in (0..PREFILL_COUNT).step_by(PREFILL_BATCH) {
        let chunk_end = (chunk_start + PREFILL_BATCH).min(PREFILL_COUNT);
        let batch: Vec<([u8; 32], [u8; 32])> = (chunk_start..chunk_end)
            .map(|i| gen_key_and_value(&mut rng, i))
            .collect();
        do_batch_insert(&conn, &batch);
        if chunk_start % 50_000 == 0 {
            eprintln!(
                "  prefilled {}/{}",
                chunk_end.min(PREFILL_COUNT),
                PREFILL_COUNT
            );
        }
    }
    eprintln!("Prefill complete. Saving cache...");

    conn.execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")
        .unwrap();
    drop(conn);
    std::fs::copy(work_db, &cached_db).expect("failed to save db cache");
    eprintln!("Cache saved to {:?}", cache);
}

fn main() {
    let mut rng = rand::rng();

    // Setup: copy prefilled DB to a temp dir
    let tmp_dir = tempfile::tempdir().expect("failed to create temp dir");
    let work_db = tmp_dir.path().join("profile.db");
    setup_prefilled_db(&work_db);
    let conn = open_db(&work_db);

    let mut key_ctr = PREFILL_COUNT;

    // Generate one batch
    let batch: Vec<([u8; 32], [u8; 32])> = (0..BATCH_SIZE)
        .map(|_| {
            if rng.random::<f64>() < PCT_OLD_KEYS {
                let old_key_num = rng.random_range(0..key_ctr);
                gen_key_and_value(&mut rng, old_key_num)
            } else {
                let new_key_num = key_ctr;
                key_ctr += 1;
                gen_key_and_value(&mut rng, new_key_num)
            }
        })
        .collect();

    eprintln!("Starting profiled batch insert ({} keys)...", BATCH_SIZE);
    let start = std::time::Instant::now();
    do_batch_insert(&conn, &batch);
    let elapsed = start.elapsed();
    eprintln!("Batch insert completed in {:.3?}", elapsed);
}
