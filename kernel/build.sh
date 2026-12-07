#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Profile-guided build for this machine's processor: an instrumented checker
# checks the Lean prelude, and the profile it records steers the optimized
# build. Needs rustup's llvm-tools.
host=$(rustc -vV | sed -n 's/^host: //p')
profdata="$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata"
if [ ! -x "$profdata" ]; then
  echo "llvm-profdata not found; install it with: rustup component add llvm-tools" >&2
  exit 1
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
profile=$work/profile
# Cargo does not reliably track preserved source mtimes.
# Rebuild this crate while retaining its general-purpose dependencies.
cargo clean --release --package leap-kernel --target-dir target
RUSTFLAGS="-Ctarget-cpu=native -Cprofile-generate=$profile" cargo build --release --locked --target-dir target/pgo-generate
rm -f "$profile"/*.profraw
gzip -dc pgo/init-prelude.ndjson.gz > "$work/init-prelude.ndjson"
KERNEL_THREADS=4 target/pgo-generate/release/leap-kernel < "$work/init-prelude.ndjson" >/dev/null
"$profdata" merge --text -o "$work/merged.txt" "$profile"
awk 'BEGIN{RS=""; FS="\n"; ORS="\n\n"} /^#/ {print; next} {vals=0; bad=0; for (i=1; i<=NF; i++) {if ($i == "# Counter Values:") {vals=1; continue} if (vals && $i ~ /^[0-9]+$/ && $i+0 > 1000000000) {bad=1; break}} if (!bad) print}' \
  "$work/merged.txt" > "$work/clean.txt"
"$profdata" merge -o "$work/merged.profdata" "$work/clean.txt"
RUSTFLAGS="-Ctarget-cpu=native -Cprofile-use=$work/merged.profdata" cargo build --release --locked --target-dir target
