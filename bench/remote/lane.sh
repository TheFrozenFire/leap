#!/usr/bin/env bash
# lane.sh SHA OUT: the validation lane's run of commit SHA: validate.sh into OUT; then, when it lost items against the
# previous run, bisect.py into OUT/culprits.txt as a unit of its own (validate-bisect-SHORT, from its own worktree at
# SHA; bisect.py stops starting rounds after 90 minutes of probing, waits for VMs not counted, and the unit after six
# hours), so that the lane ends with its board and the next head's validation starts. A bisection that ends without its
# culprits.txt (its unit stopped, or it crashed) writes one saying so and a line of $R/bisect-stopped.log, which the
# infra agent reports. watch-main.sh runs lane.sh from a worktree at SHA.
set -euo pipefail
here=$(dirname "$(readlink -f "$0")")
"$here/validate.sh" "$1" "$2"
if [ -s "$2/newly-failing.txt" ]; then
  # The bisection's probes read the one generation of the shared data it pins (bisect.py notes one that differs from
  # the validation's).
  systemd-run --user --unit="validate-bisect-${1:0:9}" --collect -p RuntimeMaxSec=21600 -E PATH="$PATH" -E HOME="$HOME" bash -c '
    # A stop (the runtime limit) ends bisect.py; the report and the cleanup below still run.
    trap "stopped=1" TERM
    stopped=
    wt=$(mktemp -d /tmp/bisect.XXXXXX)
    git -C "$HOME/code/leap" worktree add -q --detach "$wt" "$1"
    source "$wt/bench/remote/lib.sh"
    shared_pin
    status=0
    REMOTE_SHARED_GENERATION=$SHARED_PINNED python3 "$wt/bench/remote/bisect.py" "$2" || status=$?
    if [ ! -s "$2/culprits.txt" ]; then
      why="exited $status"
      [ -z "$stopped" ] || why="was stopped (its unit runtime limit or a stop)"
      echo "the bisection $why before it finished: no culprits found" > "$2/culprits.txt"
      echo "$(date +%s) $2 bisect.py $why" >> "$R/bisect-stopped.log"
    fi
    shared_unpin
    git -C "$HOME/code/leap" worktree remove --force "$wt"
    exit $status' bisect "$1" "$2"
fi
