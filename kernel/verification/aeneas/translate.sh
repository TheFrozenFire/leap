#!/usr/bin/env bash
# Translate the kernel to Lean with Charon and Aeneas (github.com/zksecurity/aeneas-pp, branch leap-kernel, at the
# revision lean/lakefile.lean requires). The generated Types.lean and Funs.lean land in the Lean project lean/, which
# provides the external types and functions (lean/Kernel/*External.lean); `lake build` in lean/ checks them.
# Usage: CHARON=<charon binary> AENEAS=<aeneas binary> translate.sh [aeneas options]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kernel=$(cd "$here/../.." && pwd)
llbc=$kernel/target/aeneas/kernel.llbc
mkdir -p "$(dirname "$llbc")"

# The translation covers the sequential semantics of reading and checking an export. These items
# are the concurrent and process-level shell around it, which Aeneas does not model; they stay
# opaque and are trusted:
# - main: process entry, thread and exit-status plumbing;
# - ingest::lines: the reader thread handing blocks of lines to the line consumer in order;
# - Input::submit and Input::finish: scheduling runs of jobs on worker threads (each run is
#   checked by check_run) and joining the workers' results.
opaque=(
  leap_kernel::main
  leap_kernel::ingest::lines
  leap_kernel::parse::_::submit
  leap_kernel::parse::_::finish
)

cd "$kernel"
"${CHARON:?}" cargo --preset=aeneas --no-code-duplication --monomorphize-mut=except-types \
  "${opaque[@]/#/--opaque=}" --dest-file "$llbc"
# Aeneas translates the function bodies sequentially: in parallel the translation takes several
# times longer.
"${AENEAS:?}" -backend lean -split-files -strict-joins -loops-to-rec -filter-trait-methods -sequential \
  -subdir Kernel -namespace Kernel \
  "$@" -dest "$here/lean" "$llbc"
