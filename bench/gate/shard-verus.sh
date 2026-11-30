#!/usr/bin/env bash
# remote-run bench/gate/shard-verus.sh OUT: the kernel's Verus gate (kernel/verification/check_formal.py: its proofs and
# semantic negative controls with the pinned Verus) on a gate VM in the candidate's checkout, into OUT/verus (verus.json,
# check_formal.log); exits nonzero when a check fails. The pinned release (its zip's SHA-256 checked) and the Rust
# toolchain it needs are installed on the VM's cache when missing.
set -euo pipefail
out=$1/verus
version=0.2026.10.18.7d82994
sha=e9af03732d4bdd32b93a8fcf471706739c24c1473fa5086618d96c47237845dd
tools=$HOME/.cache/verus/$version
mkdir -p "$out"
if [ ! -x "$tools/verus-x86-linux/verus" ]; then
  rm -rf "$tools.tmp"
  mkdir -p "$tools.tmp"
  curl -sSfL -o "$tools.tmp/verus.zip" \
    "https://github.com/verus-lang/verus/releases/download/release/$version/verus-$version-x86-linux.zip"
  echo "$sha  $tools.tmp/verus.zip" | sha256sum -c --quiet
  (cd "$tools.tmp" && unzip -q verus.zip && rm verus.zip)
  rm -rf "$tools"
  mv "$tools.tmp" "$tools"
fi
rustup toolchain list | grep -q '^1.99.1-x86_64-unknown-linux-gnu' ||
  rustup toolchain install --profile minimal 1.99.1-x86_64-unknown-linux-gnu > "$out/rustup.log" 2>&1
status=0
# Its results directory, which the checkout leaves out (kernel/.gitignore).
mkdir -p kernel/verification/results
(cd kernel && VERUS="$tools/verus-x86-linux/verus" python3 verification/check_formal.py) > "$out/check_formal.log" 2>&1 || status=$?
[ ! -e kernel/verification/results/verus.json ] || cp kernel/verification/results/verus.json "$out/"
exit "$status"
