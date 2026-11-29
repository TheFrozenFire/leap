#!/usr/bin/env bash
# Reproduce the Lean 4.36.0-rc2 refinement workspace (`kernel/verification/refinement/`)
# from a stated `kernel/src` commit in one command:
#   1. Populate & patch `kernel/verification/refinement/.lake/aeneas` from
#      `zksecurity/aeneas-pp@6ada8662` + `patches/03-aeneas-pp-lean436.patch`.
#   2. Extract the stated `kernel/src` commit with Charon + Aeneas + `normalize-image.py`
#      into `kernel/verification/refinement/generated/Kernel/` and write `Generated.stamp`.
#
# Run on a Boat VM (never on the host). Requires ~6 GB RAM (run one aeneas at a time).
#
# Usage:
#   extract-refinement.sh [--commit=<sha>] [--mode=slice|run3] [--apply-probe-patches] [--setup-only]
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
refinement="$here/../refinement"
gen_dir="$refinement/generated/Kernel"

commit=501df1c82d0160f4f00dc4f35c64f7374b91fe28
mode=slice
apply_probe_patches=0
setup_only=0
aeneas_pp_rev=6ada8662aa87925b2ef5306aac1a862c5369f736

while [[ $# -gt 0 ]]; do
  case "$1" in
    --commit=*) commit="${1#--commit=}"; shift ;;
    --commit) commit="$2"; shift 2 ;;
    --mode=*) mode="${1#--mode=}"; shift ;;
    --mode) mode="$2"; shift 2 ;;
    --apply-probe-patches) apply_probe_patches=1; shift ;;
    --setup-only) setup_only=1; shift ;;
    *) echo "extract-refinement.sh: unknown option '$1'" >&2; exit 1 ;;
  esac
done

# 1. Setup patched Aeneas Lean backend (4.36.0-rc2) inside refinement/.lake/aeneas.
aeneas_dst="$refinement/.lake/aeneas"
setup_aeneas_backend() {
  if [[ -f "$aeneas_dst/.patched-436" ]]; then
    echo "Aeneas 4.36 backend already present at $aeneas_dst"
    return
  fi
  mkdir -p "$refinement/.lake"
  rm -rf "$aeneas_dst"
  if [[ -d "${AENEAS_BACKEND_SRC:-/home/agent/aeneas-probe/aeneas-backend/backends/lean}" ]]; then
    cp -a "${AENEAS_BACKEND_SRC:-/home/agent/aeneas-probe/aeneas-backend/backends/lean}" "$aeneas_dst"
  else
    tmp_clone=$(mktemp -d)
    trap 'rm -rf "$tmp_clone"' RETURN
    git clone --no-checkout https://github.com/zksecurity/aeneas-pp "$tmp_clone"
    git -C "$tmp_clone" checkout "$aeneas_pp_rev"
    cp -a "$tmp_clone/backends/lean" "$aeneas_dst"
  fi
  rm -rf "$aeneas_dst/.lake"
  # Apply 5-line Lean 4.36.0-rc2 compatibility patch if not already applied.
  if grep -q 'enumToBitVecSuffix' "$aeneas_dst/AeneasMeta/BvEnumToBitVec.lean"; then
    (cd "$aeneas_dst" && git apply -p3 "$here/patches/03-aeneas-pp-lean436.patch")
  fi
  # Align Aeneas's Mathlib/toolchain requirement with Metalean (v4.36.0-rc2).
  sed -i 's|"https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"|"https://github.com/leanprover-community/mathlib4" @ "v4.36.0-rc2"|' "$aeneas_dst/lakefile.lean"
  printf 'leanprover/lean4:v4.36.0-rc2\n' > "$aeneas_dst/lean-toolchain"
  rm -f "$aeneas_dst/lake-manifest.json"
  # Reuse prebuilt Aeneas 4.36 build cache if present from the probe directory.
  if [[ -d "/home/agent/aeneas-probe/lean436-q3/.lake/packages/aeneas/.lake/build" ]]; then
    mkdir -p "$aeneas_dst/.lake"
    cp -a "/home/agent/aeneas-probe/lean436-q3/.lake/packages/aeneas/.lake/build" "$aeneas_dst/.lake/build"
  fi
  echo "$aeneas_pp_rev + 03-aeneas-pp-lean436.patch" > "$aeneas_dst/.patched-436"
  echo "Prepared Aeneas 4.36 backend at $aeneas_dst"
}

setup_aeneas_backend
if [[ "$setup_only" -eq 1 ]]; then
  exit 0
fi

# 2. Locate Charon, Aeneas, and nightly-2026-09-17 toolchain.
export CHARON="${CHARON:-/home/agent/aeneas-probe/bin/charon/bin/charon}"
export AENEAS="${AENEAS:-/home/agent/aeneas-probe/bin/bin/aeneas}"
if [[ -z "${RUST_NIGHTLY_BIN:-}" && -d "/home/agent/aeneas-probe/.rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu/bin" ]]; then
  RUST_NIGHTLY_ROOT="/home/agent/aeneas-probe/.rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu"
  export PATH="$RUST_NIGHTLY_ROOT/bin:$PATH"
  export LD_LIBRARY_PATH="$RUST_NIGHTLY_ROOT/lib:${LD_LIBRARY_PATH:-}"
  export RUSTUP_HOME="/home/agent/aeneas-probe/.rustup"
  export CARGO_HOME="/home/agent/aeneas-probe/.cargo"
fi

resolved_commit=$(git -C "$repo" rev-parse "$commit")
work=$(mktemp -d /tmp/leap-extract-XXXXXX)
trap 'rm -rf "$work"' EXIT

git -C "$repo" archive "$resolved_commit" kernel | tar -x -C "$work"
patches_desc="none"
if [[ "$apply_probe_patches" -eq 1 ]]; then
  (cd "$work" && git apply "$here/patches/01-rust-unblocking-rewrites.patch")
  (cd "$work" && git apply "$here/patches/02-parse-worker-factoring.patch")
  p1=$(sha256sum "$here/patches/01-rust-unblocking-rewrites.patch" | awk '{print $1}')
  p2=$(sha256sum "$here/patches/02-parse-worker-factoring.patch" | awk '{print $1}')
  patches_desc="01-rust-unblocking-rewrites.patch:${p1} 02-parse-worker-factoring.patch:${p2}"
fi

# Compute source digest of the extracted kernel tree + translation scripts.
src_digest=$(
  cd "$work/kernel"
  {
    find src -name '*.rs' | LC_ALL=C sort | xargs sha256sum
    sha256sum Cargo.toml Cargo.lock
    sha256sum "$here/translate.sh" "$here/normalize-image.py"
  } | sha256sum | cut -d' ' -f1
)

export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-/tmp/leap-extract-target}"
out="$work/out"
llbc="$CARGO_TARGET_DIR/kernel-${mode}.llbc"

KERNEL_DIR="$work/kernel" DEST="$out" LLBC="$llbc" \
  "$here/translate.sh" --mode="$mode" --fix-codegen --keep-templates

mkdir -p "$gen_dir"
cp "$out/Kernel/Types.lean" "$gen_dir/Types.lean"
cp "$out/Kernel/Funs.lean" "$gen_dir/Funs.lean"
cp "$out/Kernel/TypesExternal_Template.lean" "$gen_dir/TypesExternal.lean"
cp "$out/Kernel/FunsExternal_Template.lean" "$gen_dir/FunsExternal.lean"
cp "$here/lean/Kernel/Monotonicity.lean" "$gen_dir/Monotonicity.lean"

# Model num_bigint::biguint::BigUint by its exact nonnegative integer value (`Nat`)
# rather than leaving it an opaque type axiom, matching `Kernel/Model/BigUintTypes.lean`.
python3 - "$gen_dir/TypesExternal.lean" <<'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
old = 'axiom num_bigint.biguint.BigUint : Type'
new = 'structure num_bigint.biguint.BigUint where\n  val : Nat\n  deriving DecidableEq, Inhabited'
assert old in s, f"Expected {old!r} in {p}"
p.write_text(s.replace(old, new, 1))
PY

gen_digest=$("$here/generated-digest.sh" "$gen_dir")
charon_ver=$("$CHARON" version)
aeneas_rev=$("$AENEAS" -version | awk '{print $2}')
lean_tc=$(cat "$refinement/lean-toolchain")

{
  echo "commit $resolved_commit"
  echo "patches $patches_desc"
  echo "mode $mode"
  echo "sources $src_digest"
  echo "generated $gen_digest"
  echo "charon $charon_ver"
  echo "aeneas $aeneas_rev"
  echo "lean $lean_tc"
} > "$gen_dir/Generated.stamp"

echo "Extraction complete:"
cat "$gen_dir/Generated.stamp"
python3 - "$gen_dir" <<'PY'
import pathlib, re, sys
g = pathlib.Path(sys.argv[1])
for name in ("TypesExternal.lean", "FunsExternal.lean"):
    n = len(re.findall(r"(?m)^axiom\b", (g / name).read_text()))
    print(f"external_axioms {name} {n}")
PY
