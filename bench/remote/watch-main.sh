#!/usr/bin/env bash
# watch-main.sh: the validation lane. Every minute, when origin/main's head has no validation yet and none is
# running, validates it with lane.sh (from a temporary worktree at the head, as systemd user unit
# validate-lane-SHORT) into ~/code/leap-scratch/validate/MMDD-HHMM-SHORT. Every ten minutes it returns quarantined
# VMs that came up after all to the pool and gives running VMs that no lease holds the idle stop (lib.sh's requalify
# and reap), warns when the plan's compute runs low (budget_warn), and keeps each role at the number of VMs
# targets.tsv asks for (refill_pool). Runs as the user service validate-watch.
main() {
  local repo=$HOME/code/leap v=$HOME/code/leap-scratch/validate head short running out n=0
  source "$repo/bench/remote/lib.sh"
  while :; do
    n=$((n + 1))
    [ $((n % 10)) != 1 ] || { requalify; reap; budget_warn; refill_pool; }
    git -C "$repo" fetch -q origin || true
    head=$(git -C "$repo" rev-parse origin/main)
    short=${head:0:9}
    # Validations in flight: this lane's units and those of validations started by hand (validate-SHORT).
    running=$(systemctl --user list-units --state=active --plain --no-legend 'validate-*' | grep -cE '^validate-(lane-)?[0-9a-f]+\.service' || true)
    if ! grep -qxF "$head" "$v"/*/revision 2>/dev/null && [ "$running" -lt 1 ]; then
      out=$v/$(date +%m%d-%H%M)-$short
      # A lane that runs past two hours is stopped (its VMs then get the idle stop from reap).
      systemd-run --user --unit="validate-lane-$short" --collect -p RuntimeMaxSec=7200 -E PATH="$PATH" -E HOME="$HOME" bash -c '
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
