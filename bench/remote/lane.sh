#!/usr/bin/env bash
# lane.sh SHA OUT: the validation lane's run of commit SHA: validate.sh into OUT; then, when it lost items against the
# previous run, bisect.py into OUT/culprits.txt as a unit of its own (validate-bisect-SHORT, from its own worktree at
# SHA, at most two hours), so that the lane ends with its board and the next head's validation starts. watch-main.sh
# runs lane.sh from a worktree at SHA.
set -euo pipefail
here=$(dirname "$(readlink -f "$0")")
"$here/validate.sh" "$1" "$2"
if [ -s "$2/newly-failing.txt" ]; then
  # The bisection's probes read one generation of the shared data (bisect.py notes one that differs from the
  # validation's).
  systemd-run --user --unit="validate-bisect-${1:0:9}" --collect -p RuntimeMaxSec=7200 -E PATH="$PATH" -E HOME="$HOME" bash -c '
    wt=$(mktemp -d /tmp/bisect.XXXXXX)
    git -C "$HOME/code/leap" worktree add -q --detach "$wt" "$1"
    source "$wt/bench/remote/lib.sh"
    shared_read_lock
    status=0
    REMOTE_SHARED_HELD=1 REMOTE_SHARED_GENERATION=$(shared_generation) python3 "$wt/bench/remote/bisect.py" "$2" || status=$?
    git -C "$HOME/code/leap" worktree remove --force "$wt"
    exit $status' bisect "$1" "$2"
fi
