#!/usr/bin/env bash
# Compare declaration terms and tactic states on a Boat VM.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# == 0 || " $* " == *" --help "* || " $* " == *" -h "* ]]; then
  exec python3 -B "$here/diverge.py" "$@"
fi
cd "$here/../.."
exec "$HOME/code/leap/bench/remote/remote-run" python3 -B "$here/diverge.py" "$@"
