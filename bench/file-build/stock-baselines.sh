#!/usr/bin/env bash
# stock-baselines.sh OUT: measure stock instructions and peak PSS for the pinned file-build projects.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
"$here/baseline.sh" "$s/projects/CompPoly" comppoly "$1"
"$here/baseline.sh" "$s/projects/CompStark" compstark "$1"
"$here/baseline.sh" "$s/aeneas-lib/backends/lean" aeneas "$1"
