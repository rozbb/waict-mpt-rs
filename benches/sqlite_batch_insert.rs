use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use criterion::{Criterion, Throughput, criterion_group, criterion_main};
use rand::RngExt;
use rusqlite::{Connection, OptionalExtension, Row, params};

use sha2::{Digest, Sha256};
use waict_merkle_patricia_tree::{
    InteriorNode, Prefix, batch_get_path_and_copath_iterative, set_leaf_stage1, set_leaf_stage2,
    set_leaf_stage3,
};

/// The number of entries to put into the SQLite database before we start benchmarks
const PREFILL_COUNT: usize = 250_000;
/// The size of the batch we measure for batch-insertion benchmarks
const BATCH_SIZE: usize = 1000;

// ---------------------------------------------------------------------------
// Serialization routines
// ---------------------------------------------------------------------------

/// Serializes a prefix into a SQLite key
fn serialize_key(prefix: &Prefix) -> [u8; 34] {
    let mut buf = [0u8; 34];
    buf[..32].copy_from_slice(prefix.bits());
    buf[32..].copy_from_slice(&(prefix.bits_len() as u16).to_be_bytes());
    buf
}

/// Deserializes a SQLite key into a prefix
fn deserialize_key(blob: &[u8; 34]) -> Prefix {
    let mut bits = [0u8; 32];
    bits.copy_from_slice(&blob[..32]);
    let bits_len = u16::from_be_bytes([blob[32], blob[33]]) as usize;
    Prefix::new(bits, bits_len)
}

/// Deserializes a SQLite row into a prefix and interior node
fn deserialize_row(row: &Row) -> (Prefix, InteriorNode) {
    // Extract the data from the row
    let prefix_blob = row
        .get::<_, [u8; 34]>(0)
        .expect("invalid row; missing prefix");
    let hash = row
        .get::<_, [u8; 32]>(1)
        .expect("invalid row; missing hash");
    let left = row
        .get::<_, Option<[u8; 34]>>(2)
        .expect("invalid row; missing left");
    let right = row
        .get::<_, Option<[u8; 34]>>(3)
        .expect("invalid row; missing right");

    // Deserialize the prefix
    let prefix = {
        let mut bits = [0u8; 32];
        bits.copy_from_slice(&prefix_blob[..32]);
        let bits_len = u16::from_be_bytes([prefix_blob[32], prefix_blob[33]]) as usize;
        Prefix::new(bits, bits_len)
    };

    // Deserialize the children
    let children = match (left, right) {
        (Some(l), Some(r)) => Some((deserialize_key(&l), deserialize_key(&r))),
        (None, None) => None,
        _ => panic!("either both children are present or neither"),
    };

    (prefix, InteriorNode::new(hash, children))
}

// ---------------------------------------------------------------------------
// SQLite helpers
// ---------------------------------------------------------------------------

fn open_db(path: &Path) -> Connection {
    let conn = Connection::open(path).expect("failed to open db");
    // Same pragmas used in jellyfish-rs: https://github.com/dennisjackson/jellyfish-rs/blob/f40fc240b3c0acbdaca43d8ded67a49297394317/src/mpt/durable_batch.rs#L104
    // TODO: Decide which of these are necessary
    conn.execute_batch("PRAGMA journal_mode = WAL;").unwrap();
    conn.execute_batch("PRAGMA fullfsync = 1;").unwrap();
    conn.execute_batch("PRAGMA synchronous = FULL;").unwrap();
    conn
}

/// Returns the path to the benchmark cache directory. This directory holds our prefilled database
fn cache_dir() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("bench_cache");
    std::fs::create_dir_all(&dir).expect("failed to create bench_cache dir");
    dir
}

/// Creates the interior_nodes table if it doesn't exist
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

/// Upsert a batch of nodes inside a transaction, then commit (which flushes with synchronous=FULL).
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

/// Max parameters per SQL statement. The limit is 32766 https://sqlite.org/limits.html
const QUERY_CHUNK_SIZE: usize = 32_000;

/// Batch-fetch rows whose prefix_key is in the given set, using `IN (...)` queries.
/// Large sets are automatically chunked to stay within SQLite's variable limit.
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

/// Get the root node (smallest prefix_key by bits_len, which means smallest encoded value
/// because bits_len occupies the last 2 bytes in big-endian).
fn get_root(conn: &Connection) -> Option<(Prefix, InteriorNode)> {
    // The root is the entry with the shortest prefix_len. Because the last 2 bytes of prefix_key
    // encode bits_len in big-endian, and the table is sorted by prefix_key, we can't simply do
    // MIN(prefix_key). Instead we sort by the suffix.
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

/// Insert a batch of key-value pairs into the SQLite-backed tree and flush to disk.
fn do_batch_insert(conn: &Connection, keys_and_values: &[([u8; 32], [u8; 32])]) {
    let keys: Vec<&[u8; 32]> = keys_and_values.iter().map(|(k, _)| k).collect();

    // Stage 1: compute prefixes to fetch
    let to_fetch = set_leaf_stage1(&keys);
    let stage1_nodes = batch_get(conn, &to_fetch);

    // Stage 2: compute copath prefixes and fetch
    let to_fetch = set_leaf_stage2(&keys, &stage1_nodes);
    let stage2_nodes = batch_get(conn, &to_fetch);
    let mut combined: BTreeMap<Prefix, InteriorNode> =
        stage1_nodes.into_iter().chain(stage2_nodes).collect();

    // Stage 3: compute new/updated nodes
    let root = get_root(conn);
    let new_nodes = set_leaf_stage3(keys_and_values, root, &mut combined);

    // Write back to SQLite and flush
    upsert_nodes(conn, &new_nodes);
}

// Do a batch insert using the iterative fetch method. This more than 10x fewer fetches, but requires more round trips with the db
fn do_batch_insert_using_iterative(conn: &Connection, keys_and_values: &[([u8; 32], [u8; 32])]) {
    let keys: Vec<&[u8; 32]> = keys_and_values.iter().map(|(k, _)| k).collect();
    let root = get_root(conn);

    // Initial tree view, which we will grow downwards
    let mut tree_view = if let Some(root) = root {
        BTreeMap::from([root])
    } else {
        BTreeMap::new()
    };
    let mut nodes_to_fetch = batch_get_path_and_copath_iterative(&keys, &tree_view);
    while !nodes_to_fetch.is_empty() {
        batch_get(conn, &nodes_to_fetch)
            .iter()
            .for_each(|(prefix, node)| {
                tree_view.insert(prefix.clone(), node.clone());
            });
        nodes_to_fetch = batch_get_path_and_copath_iterative(&keys, &tree_view);
    }

    let new_nodes = set_leaf_stage3(keys_and_values, root, &mut tree_view);

    // Write back to SQLite and flush
    upsert_nodes(conn, &new_nodes);
}

// ---------------------------------------------------------------------------
// Benchmark
// ---------------------------------------------------------------------------

/// Generates a key and value. The key is pseudorandom, a deterministic function of key_num. The
/// value is properly random
fn gen_key_and_value(rng: &mut impl rand::Rng, key_num: usize) -> ([u8; 32], [u8; 32]) {
    let key = Sha256::digest((key_num as u64).to_le_bytes());
    let mut value = [0u8; 32];
    rng.fill(&mut value);
    (key.into(), value)
}

/// The batch size we use for prefilling
const PREFILL_BATCH: usize = 5000;

/// Build (or load from cache) the prefilled DB. Returns the working DB path.
fn setup_prefilled_db(work_db: &Path) -> PathBuf {
    let cache = cache_dir();
    let cached_db = cache.join("prefill.db");

    if cached_db.exists() {
        eprintln!("Loading prefilled DB from cache...");
        std::fs::copy(&cached_db, work_db).expect("failed to copy cached db");
        return work_db.to_path_buf();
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

    // Checkpoint WAL to consolidate into a single file, then save
    conn.execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")
        .unwrap();
    drop(conn);
    std::fs::copy(work_db, &cached_db).expect("failed to save db cache");
    eprintln!("Cache saved to {:?}", cache);

    work_db.to_path_buf()
}

/// Percentage of every batch that is updating an old key
const PCT_OLD_KEYS: f64 = 0.8;

// Bench insertion using insertion function F
fn bench_batch_insert<F>(c: &mut Criterion, name: &str, insertion_func: F)
where
    F: Fn(&Connection, &[([u8; 32], [u8; 32])]),
{
    let mut group = c.benchmark_group("Insertion");

    let mut rng = rand::rng();

    // Setup: create or load prefilled DB
    let tmp_dir = tempfile::tempdir().expect("failed to create temp dir");
    let work_db = tmp_dir.path().join("bench.db");
    setup_prefilled_db(&work_db);
    let conn = open_db(&work_db);

    // The number of keys right now is PREFILL_COUNT
    let mut key_ctr = PREFILL_COUNT;

    // Benchmark
    let mut batch_input = vec![([0u8; 32], [0u8; 32]); BATCH_SIZE];
    group.throughput(Throughput::Elements(BATCH_SIZE as u64));
    group.bench_function(
        &format!("{}_{}_into_{}k", name, BATCH_SIZE, PREFILL_COUNT / 1000),
        |b| {
            b.iter(|| {
                // Update the input with a fresh batch
                for i in 0..BATCH_SIZE {
                    // Some pct of the time we will use a key that's already been used
                    let (key, value) = if rng.random::<f64>() < PCT_OLD_KEYS {
                        let old_key_num = rng.random_range(0..key_ctr);
                        gen_key_and_value(&mut rng, old_key_num)
                    } else {
                        // Otherwise make a new key and update the counter
                        let new_key_num = key_ctr;
                        key_ctr += 1;
                        gen_key_and_value(&mut rng, new_key_num)
                    };
                    batch_input[i] = (key, value);
                }

                insertion_func(&conn, &batch_input);
            });
        },
    );
}

fn bench_batch_insert_tworound(c: &mut Criterion) {
    bench_batch_insert(c, "two-round batch insert", do_batch_insert);
}

fn bench_batch_insert_iterative(c: &mut Criterion) {
    bench_batch_insert(c, "iterative batch insert", do_batch_insert_using_iterative);
}

criterion_group!(
    benches,
    bench_batch_insert_tworound,
    bench_batch_insert_iterative
);
criterion_main!(benches);
