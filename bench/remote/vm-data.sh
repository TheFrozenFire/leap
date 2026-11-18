#!/usr/bin/env bash
# vm-data.sh: on a VM with the shared data synced (lib.sh's sync_shared), fetch the builds of Mathlib and its
# dependencies that shared.filter leaves out, with Mathlib's `lake exe cache get`, into the term-elab Mathlib
# checkout and the three pinned projects (all at the same Mathlib revision; the downloads are fetched once).
set -euo pipefail
. /home/agent/.remote-env
s=/home/agent/code/leap-scratch
for d in ml-check projects/CompPoly projects/CompStark aeneas-lib/backends/lean; do
  (cd "$s/$d" && lake exe cache get)
done
rm -rf /home/agent/.cache/mathlib
