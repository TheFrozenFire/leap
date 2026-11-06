#!/usr/bin/env bash
# Translate the kernel to Lean with Charon and Aeneas (github.com/zksecurity/aeneas-pp, branch leap-kernel).
# Usage: CHARON=<charon binary> AENEAS=<aeneas binary> translate.sh <output dir> [aeneas options]
set -euo pipefail
out=$(realpath -m "${1:?usage: translate.sh <output dir> [aeneas options]}")
shift
kernel=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$out"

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
  "${opaque[@]/#/--opaque=}" --dest-file "$out/kernel.llbc"
"${AENEAS:?}" -backend lean -split-files -strict-joins -loops-to-rec -filter-trait-methods \
  -subdir Kernel -namespace Kernel \
  "$@" -dest "$out" "$out/kernel.llbc"
