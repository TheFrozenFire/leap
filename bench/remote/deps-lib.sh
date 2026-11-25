# Functions of the dependency lane (deps-lane.sh) and of the dependency sets' rebuild (deps-sets.sh), sourced after
# lib.sh, with OUT (the run's directory) in $out and the checkout in $tree.

# dedupe SET: SET's artifacts become hard links to the same-named artifacts of the published set and other parts' sets.
dedupe() {
  python3 - "$1" "$HOME/code/leap-scratch/deps"/* "$out"/*/set <<'PY'
import os, sys
new, *others = sys.argv[1:]
have = {}
for o in others:
    d = os.path.join(o, 'artifacts')
    if os.path.realpath(o) != os.path.realpath(new) and os.path.isdir(d):
        for f in os.listdir(d):
            have.setdefault(f, os.path.join(d, f))
d = os.path.join(new, 'artifacts')
for f in os.listdir(d):
    p, q = os.path.join(d, f), have.get(f)
    if q and not os.path.samefile(p, q) and os.path.getsize(p) == os.path.getsize(q):
        os.unlink(p)
        os.link(q, p)
PY
}

# part P DEPS ENV...: part P over the set of part DEPS (none for core), with ENV for its remote-run; a part whose DEPS
# part is incomplete is incomplete too.
part() {
  local p=$1 deps=$2 s try t args=()
  shift 2
  [ ! -e "$out/$p.done" ] || return 0
  if [ -n "$deps" ]; then
    [ -e "$out/$deps.done" ] || { echo "$p: not built, $deps incomplete" >> "$out/timing.txt"; return 0; }
    args=("$out/$deps/set")
    set -- "$@" "REMOTE_INPUT=$out/$deps/set"
  fi
  t=$(date +%s)
  for try in 1 2; do
    s=0
    (cd "$tree" && env "$@" "$REMOTE_DIR/remote-run" bench/remote/deps-part.sh "$out" "$p" "${args[@]}") >> "$out/$p.remote.log" 2>&1 || s=$?
    if jq -e '.complete' "$out/$p/summary.json" > /dev/null 2>&1 && [ -d "$out/$p/set" ] && [ "$s" != 255 ]; then
      dedupe "$out/$p/set"
      touch "$out/$p.done"
      # The dashboard's Aeneas end to end reads parts as they complete.
      python3 -B "$HOME/code/leap/bench/dashboard/collect.py" > /dev/null || true
      break
    fi
  done
  echo "$p: exit $s, $(( $(date +%s) - t )) s" >> "$out/timing.txt"
}

# deps_stale: whether the run's complete sets differ from the published ones (deps/P for each project: comppoly and
# aeneas mathlib's set, compstark compstark-deps's), in their format or their modules.
deps_stale() {
  local p part
  for p in comppoly aeneas compstark; do
    part=mathlib
    [ "$p" != compstark ] || part=compstark-deps
    [ -e "$out/$part.done" ] || return 1
    [ "$(cat "$out/$part/set/format" "$out/$part/set/modules.txt" | sha256sum)" = \
      "$(cat "$HOME/code/leap-scratch/deps/$p/format" "$HOME/code/leap-scratch/deps/$p/modules.txt" 2> /dev/null | sha256sum)" ] || return 0
  done
  return 1
}
