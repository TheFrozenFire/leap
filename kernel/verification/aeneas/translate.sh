#!/usr/bin/env bash
# Translate the kernel to Lean with Charon and Aeneas (github.com/zksecurity/aeneas-pp, branch leap-kernel, at the
# revision lean/lakefile.lean requires). The generated Types.lean and Funs.lean land in the Lean project lean/, which
# provides the external types and functions (lean/Kernel/*External.lean); `lake build` in lean/ checks them.
# lean/Kernel/Generated.stamp records the inputs of the translation (see check.sh).
# Usage: CHARON=<charon binary> AENEAS=<aeneas binary> translate.sh [aeneas options]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kernel=$(cd "$here/../.." && pwd)
llbc=$kernel/target/aeneas/kernel.llbc
mkdir -p "$(dirname "$llbc")"

# The translation covers the sequential semantics of reading and checking an export. These items
# are the concurrent and process-level shell around it, which Aeneas does not model; they stay
# opaque and are trusted, under the contract lean/Kernel/Shell.lean states:
# - main: process entry, thread and exit-status plumbing;
# - ingest::lines: the reader thread handing blocks of lines to the line consumer in order;
# - Input::submit and Input::finish: scheduling runs of jobs on worker threads (each run is
#   checked by check_run) and joining the workers' results. The checking
#   threads (parse::checkers) run the workers of batch after batch.
# - snapshot and flat: trusted base production, file I/O, envelope validation,
#   record codecs and allocation. Their entry points do not check declarations.
# - parse::trusted: stock NDJSON ingestion for bootstrap sections and export bases.
# - storage::producer: whole-map enumeration used only to write trusted bases.
# - storage::packed: decoder function pointers and OnceLock page initialization.
#   Pages<T> denotes a fixed sequence; get(i) returns its ith value unchanged by
#   cache initialization (lean/Kernel/TypesExternal.lean and FunsExternal.lean).
# The artifact I/O binding supplies BLAKE3 to the codec's hash interface.
# The codec takes the digest function as an argument in the extracted model.
# - Input checkpoint coordination: worker joins and transaction-token identity.
#   A checkpoint records an accepted prefix; rollback restores that prefix. Checkpoints also journal the
#   module views (Input.views), which no checking function reads.
opaque=(
  leap_kernel::main
  leap_kernel::ingest::lines
  leap_kernel::parse::_::submit
  leap_kernel::parse::_::finish
  leap_kernel::snapshot
  leap_kernel::snapshot::create
  leap_kernel::snapshot::write
  leap_kernel::snapshot::load
  leap_kernel::flat
  leap_kernel::storage::producer
  leap_kernel::storage::packed
  leap_kernel::parse::_::ensure_quiescent
  leap_kernel::parse::transaction::_::checkpoint
  leap_kernel::parse::transaction::_::commit_checkpoint
  leap_kernel::parse::transaction::_::rollback
  leap_kernel::parse::transaction::_::owns_checkpoint
)

# The Aeneas binary must be the revision whose Lean library the project builds against.
aeneas_rev=$("${AENEAS:?}" -version | awk '{print $2}')
pinned_rev=$(sed -n 's/^require aeneas from git .* @ "\([0-9a-f]*\)".*/\1/p' "$here/lean/lakefile.lean")
if [[ "$pinned_rev" != "$aeneas_rev"* ]]; then
  echo "translate.sh: Aeneas is at $aeneas_rev, lean/lakefile.lean requires $pinned_rev" >&2
  exit 1
fi

# Borrow-specialized Result::and_then calls carry mutable closure state; their
# Rust bodies provide the bind and backward-borrow definitions.
cd "$kernel"
"${CHARON:?}" cargo --preset=aeneas --no-code-duplication --monomorphize-mut=except-types \
  --exclude=leap_kernel::parse::artifact::io \
  --exclude=leap_kernel::parse::views::bootstrap \
  --exclude=leap_kernel::parse::trusted \
  --exclude=leap_kernel::parse::checkers \
  "${opaque[@]/#/--opaque=}" --include=core::result::_::and_then --dest-file "$llbc"
# Aeneas translates the function bodies sequentially: in parallel the translation takes several
# times longer.
"${AENEAS:?}" -backend lean -split-files -strict-joins -loops-to-rec -filter-trait-methods -sequential \
  -subdir Kernel -namespace Kernel \
  "$@" -dest "$here/lean" "$llbc"
{
  echo "sources $("$here/sources-digest.sh")"
  echo "generated $("$here/generated-digest.sh")"
  echo "charon $("$CHARON" version)"
  echo "aeneas $aeneas_rev"
} > "$here/lean/Kernel/Generated.stamp"
