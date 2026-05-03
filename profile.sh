#!/usr/bin/env bash
set -euo pipefail

# Build the profiling binary in release mode with debug info
echo "==> Building release binary with debug info..."
CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release --example profile_batch_insert

BINARY="target/release/examples/profile_batch_insert"

# Check for samply (preferred), fall back to cargo-flamegraph
if command -v samply &>/dev/null; then
    echo "==> Profiling with samply (will open Firefox Profiler)..."
    samply record "$BINARY"
elif command -v flamegraph &>/dev/null || cargo flamegraph --help &>/dev/null 2>&1; then
    echo "==> samply not found, using cargo-flamegraph..."
    echo "    Install samply for a better experience: cargo install samply"
    cargo flamegraph --release --example profile_batch_insert -o flamegraph.svg
    echo "==> Flamegraph written to flamegraph.svg"
    open flamegraph.svg
else
    echo "ERROR: No profiler found. Install one:"
    echo "  cargo install samply      (recommended — interactive Firefox Profiler)"
    echo "  cargo install flamegraph  (fallback — static SVG flamegraph)"
    exit 1
fi
