#!/usr/bin/env bash
# watch-main.sh: the validation lane. Every minute, when origin/main's head has no validation with a board yet (a run
# that was stopped is followed by another, at most three), none is running and the current generation of the shared
# data has the export identity the head's exporter writes (otherwise the head waits for the regeneration that
# publishes it, and the journal says so once), validates it with lane.sh (from a
# temporary worktree at the head, as systemd user unit validate-lane-SHORT) into
# ~/code/leap-scratch/validate/MMDD-HHMM-SHORT. Every five minutes it fast-forwards the shared checkout ~/code/leap,
# whose bench/remote scripts the workers run, to origin/main. Every ten minutes it returns quarantined VMs that came up
# after all to the pool and gives running VMs that no lease holds the idle stop (lib.sh's requalify and reap), keeps
# the host's disk above 350 GB free (host-disk.sh), warns when the plan's compute runs low (budget_warn), and keeps
# each role at the number of VMs targets.tsv asks for (refill_pool). Runs as the user service validate-watch.
main() {
  local repo=$HOME/code/leap v=$HOME/code/leap-scratch/validate head short running out runs boards n=0 ff_said= err want have why fmt_said=
  source "$repo/bench/remote/lib.sh"
  while :; do
    n=$((n + 1))
    [ $((n % 10)) != 1 ] || { requalify; reap; budget_warn; refill_pool; "$REMOTE_DIR/host-disk.sh" || true; }
    git -C "$repo" fetch -q origin || true
    # Workers run remote-run and land from this checkout: every five minutes it is fast-forwarded to origin/main when it
    # is on main without changes to tracked files; when it cannot be, the journal says why (once per head and reason).
    if [ $((n % 5)) = 1 ]; then
      local why=
      if [ "$(git -C "$repo" symbolic-ref -q --short HEAD)" != main ]; then
        why="it is not on main"
      elif [ -n "$(git -C "$repo" status --porcelain --untracked-files=no)" ]; then
        why="it has changes to tracked files"
      elif ! err=$(git -C "$repo" merge -q --ff-only origin/main 2>&1); then
        why="git merge --ff-only failed: ${err//$'\n'/ }"
      fi
      [ -z "$why" ] || [ "$why $(git -C "$repo" rev-parse origin/main)" = "${ff_said:-}" ] ||
        { echo "not fast-forwarding $repo to origin/main: $why"; ff_said="$why $(git -C "$repo" rev-parse origin/main)"; }
    fi
    head=$(git -C "$repo" rev-parse origin/main)
    short=${head:0:9}
    # Validations in flight: this lane's units and those of validations started by hand (validate-SHORT).
    running=$(systemctl --user list-units --state=active --plain --no-legend 'validate-*' | grep -cE '^validate-(lane-)?[0-9a-f]+\.service' || true)
    # A lane that changed nothing in its run for an hour is stuck: it is stopped, and its revision runs again, taking
    # over the parts it completed (remote/validate.sh).
    for out in $(cat "$v"/.lane-*.out 2>/dev/null); do
      short=${out##*-}
      systemctl --user is-active -q "validate-lane-$short" || continue
      [ $(( $(date +%s) - $(find "$out" -type f -printf '%T@\n' 2>/dev/null | sort -n | tail -1 | cut -d. -f1) )) -lt 3600 ] && continue
      echo "stopping validate-lane-$short: nothing in $out changed for an hour"
      systemctl --user stop "validate-lane-$short"
    done
    short=${head:0:9}
    # The head is taken by a run with its board, or by three runs.
    runs=$(grep -lxF "$head" "$v"/*/revision 2>/dev/null | wc -l)
    boards=$(for r in $(grep -lxF "$head" "$v"/*/revision 2>/dev/null); do [ -e "$(dirname "$r")/passes.txt" ] && echo x; done | wc -l)
    # A head whose exporter writes another export identity than the current generation of the shared data has would
    # be refused (validate.sh): it waits for the regeneration that publishes its data, saying so once; when none is
    # running, once that none is.
    why=
    if [ "$boards" = 0 ] && [ "$runs" -lt 3 ] && [ "$running" -lt 1 ]; then
      want=$(python3 -B "$REMOTE_DIR/export-format.py" rev "$head" 2>&1) || want="none ($want)"
      have=$(python3 -B "$REMOTE_DIR/export-format.py" published "$GENERATIONS/$(shared_generation)" 2>&1) || have="none ($have)"
      if [ "$want" != "$have" ]; then
        if shared_regenerating; then why="waits for the regeneration of the shared data that runs"; else why="waits: no regeneration of the shared data runs"; fi
        why="$why (its exporter writes $want; generation $(shared_generation) has $have)"
        [ "$short $why" = "$fmt_said" ] || { echo "not validating $short yet: $why"; fmt_said="$short $why"; }
      fi
    fi
    if [ -z "$why" ] && [ "$boards" = 0 ] && [ "$runs" -lt 3 ] && [ "$running" -lt 1 ]; then
      out=$v/$(date +%m%d-%H%M)-$short
      echo "$out" > "$v/.lane-$short.out"
      # Four hours at most, however it progresses (its VMs then get the idle stop from reap).
      systemd-run --user --unit="validate-lane-$short" --collect -p RuntimeMaxSec=14400 -E PATH="$PATH" -E HOME="$HOME" bash -c '
        wt=$(mktemp -d /tmp/lane.XXXXXX)
        git -C "$1" worktree add -q --detach "$wt" "$2"
        "$wt/bench/remote/lane.sh" "$2" "$3"
        status=$?
        git -C "$1" worktree remove --force "$wt"
        exit $status' lane "$repo" "$head" "$out"
      echo "validating $short in $out"
      # The unit's validate.sh writes OUT/revision, which marks the head as taken.
      until [ -e "$out/revision" ] || ! systemctl --user is-active -q "validate-lane-$short"; do sleep 5; done
    fi
    sleep 60
  done
}
main "$@"
exit
