#!/usr/bin/env bash
# baseline.sh PROJECT NAME OUT: stock Lean's baseline of a built Lean 4.36 project.
# Rebuilds each file with a built .olean using its Lake target's Lean options and one Lean thread, with the shared
# libraries Lake loads into its `lean` (its precompiled imports', the project's own built ones). A module Lake
# precompiles (`precompileModules`) is built as Lake builds it: its `lean` also writes its C file (`-c`), which the
# toolchain's C compiler compiles and links into the module's shared library with Lake's flags (leap-lake-options
# stock-native).
# Reports each module's instructions, user and kernel cycles (the speed number's weight) and build verdict in
# OUT/NAME/baseline.jsonl (with its kernel instructions and CPU time, diagnostics for models of the speed number), a
# precompiled module's counts including its C compile and link, which its row's `precompile` has on their own;
# refusing counts perf time-shared, and measures
# peak memory of a project build (stock-memory.sh). Modules already measured are skipped.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
name=$2
mkdir -p "$3/$name"
out=$(cd "$3/$name" && pwd)
lean=$(cd "$project" && elan which lean)
export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH)
export project out lean LEAN_NUM_THREADS=1
(cd "$project" && git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "$f"; fi; done) > "$out/files.txt"
sed -e 's/\.lean$//' -e 's#/#.#g' "$out/files.txt" > "$out/modules.txt"
resolver=$here/../../leap/lean-meta/.lake/build/bin/leap-lake-options
# The resolver runs with a Leap githash (LakeOptions refuses any other): its own, from its binary, so that the Lake
# configuration caches it writes are its own too.
(cd "$project" && LEAN_GITHASH=leap-$(sha256sum "$resolver" | cut -c1-16) "$resolver" options "$out/modules.txt" "$("$lean" --print-prefix)") > "$out/lake-options.json"
(cd "$project" && LEAN_GITHASH=leap-$(sha256sum "$resolver" | cut -c1-16) "$resolver" stock-native "$out/modules.txt" "$out/lake-native.json" "$("$lean" --print-prefix)" "$("$lean" --githash)")

mkdir -p "$out/stat"
# counts FILE: the instructions:u, instructions:k, cycles (user and kernel) and CPU time (ns) perf stat wrote to FILE.
counts() {
  # A count perf time-shared with other events (its running share below 100%) undercounts.
  if grep -E ",(instructions|cycles):[uk]," "$1" | cut -d, -f5 | grep -qv "^100[.]00\$"; then
    echo "Counters time-shared in $1" >&2; return 1
  fi
  local instructions kernel cpu cycles_user cycles_kernel
  instructions=$(grep ",instructions:u," "$1" | cut -d, -f1)
  kernel=$(grep ",instructions:k," "$1" | cut -d, -f1)
  cpu=$(grep ",task-clock," "$1" | cut -d, -f1)
  cycles_user=$(grep ",cycles:u," "$1" | cut -d, -f1)
  cycles_kernel=$(grep ",cycles:k," "$1" | cut -d, -f1)
  [[ $instructions =~ ^[1-9][0-9]*$ && $kernel =~ ^[0-9]+$ && $cycles_user =~ ^[1-9][0-9]*$ && $cycles_kernel =~ ^[0-9]+$ &&
     $cpu =~ ^[0-9.]+$ ]] || { echo "No counts in $1" >&2; return 1; }
  echo "$instructions $kernel $((cycles_user + cycles_kernel)) $(( ${cpu%.*} * 1000000 ))"
}
# measure FILE: the row of the module in FILE, into OUT/NAME/stat/MODULE.json.
measure() {
  local f=$1 m tmp ok=true row native precompile part= c=() opts libs compile link dynlib parts step a i
  m=${f%.lean}; m=${m//\//.}
  [ -s "$out/stat/$m.json" ] && return 0
  mapfile -d "" -t opts < <(jq -j --arg module "$m" '.[$module].settings[] | ("-D" + .name + "=" + (.value | tostring)), "\u0000"' "$out/lake-options.json")
  native=$(jq -ce --arg module "$m" '.[$module]' "$out/lake-native.json")
  mapfile -d "" -t libs < <(jq -j '(.dynlibs[] | "--load-dynlib=" + .), (.plugins[] | "--plugin=" + .) | ., "\u0000"' <<< "$native")
  precompile=$(jq '.native != null' <<< "$native")
  tmp=$(mktemp -d)
  trap 'rm -r "$tmp"' EXIT
  rm -f "$out/stat/$m.cc.txt" "$out/stat/$m.link.txt"
  [ "$precompile" = false ] || c=(-c "$tmp/o.c")
  (cd "$project" && perf_stat "$out/stat/$m.txt" "$lean" "${opts[@]}" "${libs[@]}" "$f" -o "$tmp/o.olean" -i "$tmp/o.ilean" "${c[@]}" \
    > "$out/stat/$m.log" 2>&1) || ok=false
  row=$(counts "$out/stat/$m.txt")
  read -r -a row <<< "$row"
  if [ "$precompile" = true ] && $ok; then
    # Lake compiles the C file to the module's object file and links that alone into the module's shared library (the
    # libraries of its imports are loaded beside it, not linked), the link's arguments in a response file.
    mapfile -d "" -t compile < <(jq -j '.native.compile[] | ., "\u0000"' <<< "$native")
    mapfile -d "" -t link < <(jq -j '.native.link[] | ., "\u0000"' <<< "$native")
    dynlib=$tmp/$(jq -r .native.dynlib <<< "$native")
    for a in "$tmp/o.o" "${link[@]}"; do a=${a//\\/\\\\}; printf '"%s"\n' "${a//\"/\\\"}"; done > "$dynlib.rsp"
    perf_stat "$out/stat/$m.cc.txt" "$(jq -r .native.cc <<< "$native")" -c -o "$tmp/o.o" "$tmp/o.c" "${compile[@]}" \
      >> "$out/stat/$m.log" 2>&1 || ok=false
    ! $ok || perf_stat "$out/stat/$m.link.txt" "$(jq -r .native.cc <<< "$native")" -shared -o "$dynlib" "@$dynlib.rsp" \
      >> "$out/stat/$m.log" 2>&1 || ok=false
    parts=(0 0 0 0)
    for step in cc link; do
      [ -f "$out/stat/$m.$step.txt" ] || continue
      a=$(counts "$out/stat/$m.$step.txt")
      read -r -a a <<< "$a"
      for i in 0 1 2 3; do parts[i]=$((parts[i] + a[i])) row[i]=$((row[i] + a[i])); done
    done
    part=$(printf ', "precompile": {"instructions": %s, "instructionsKernel": %s, "cycles": %s, "cpu": %s}' "${parts[@]}")
  fi
  printf '{"module": "%s", "ok": %s, "instructions": %s, "instructionsKernel": %s, "cycles": %s, "cpu": %s%s}\n' \
    "$m" "$ok" "${row[@]}" "$part" > "$out/stat/$m.json.tmp"
  mv "$out/stat/$m.json.tmp" "$out/stat/$m.json"
}
perf_stat() { perf stat -e instructions:u,instructions:k,cycles:u,cycles:k,task-clock -x, -o "$@"; }
export -f counts measure perf_stat
xargs -P4 -I{} bash -c 'set -euo pipefail; measure "$1"' _ {} < "$out/files.txt"
while read -r m; do cat "$out/stat/$m.json"; done < "$out/modules.txt" > "$out/baseline.jsonl"
python3 - "$out/baseline.jsonl" <<'PY'
import json, sys
rs = [json.loads(l) for l in open(sys.argv[1])]
ok = [r for r in rs if r['ok']]
print(f"{len(ok)} of {len(rs)} modules built; {sum(r['instructions'] for r in ok) / 1e9:.1f} G instructions")
PY
bash "$here/stock-memory.sh" "$project" "$name" "$(dirname "$out")"
