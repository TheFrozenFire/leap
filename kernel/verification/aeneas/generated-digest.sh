#!/usr/bin/env bash
# The digest of the files translate.sh generates.
set -euo pipefail
cd "$(dirname "$0")/lean/Kernel"
sha256sum Types.lean Funs.lean | sha256sum | cut -d' ' -f1
