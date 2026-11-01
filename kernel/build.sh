#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# The ordinary generic release won the final compiler comparison.
# Cargo does not reliably track preserved source mtimes.
# Rebuild this crate while retaining its general-purpose dependencies.
cargo clean --release --package independent-kernel --target-dir target
cargo build --release --locked --target-dir target
