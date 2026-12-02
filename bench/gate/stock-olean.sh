#!/usr/bin/env bash
# bench/gate/stock-olean.sh OUT: the CI's cases of stock .olean reuse (shard-core-tests.sh runs it), each a `leap build`
# from a fresh HOME over Lake's own build of the project, leap's cache out of reach; OUT/results.jsonl gets a row per
# case, {case, pass, detail}, which verdict.py checks (every case present and passing).
#   convert     bench/gate/stock-olean/tiny: every module converted; a rebuild does nothing
#   no-olean    then `--no-olean`: every module built by leap, none of the cache's conversions taken
#   overwritten one .olean's bytes changed in place: refused for its hash, the module built from source
#   truncated   one .olean cut short: the same
#   foreign     one .olean's header naming another Lean build, the hashes its build recorded updated to its bytes:
#               refused for the header, the module built from source
#   fault-P     the conversion aborted at phase P (read, decode, records, install; LEAP_TEST_OLEAN_FAULT): the build
#               completes, every module from source, the abort the reason given
#   mathlib     the closure of Mathlib.Logic.Equiv.Array and Mathlib.Computability.TuringMachine.ToPartrec (whose
#               `compile_inductive%` definitions name its inductive types in their `all`) in the shared Mathlib
#               checkout's own build (`lake exe cache get`): every module converted
set -uo pipefail
out=$(realpath -m "$1")
repo=$(pwd)
S=$HOME/code/leap-scratch
BIN=$repo/elab/target/release/leap-elab
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin
set=$S/deps/leap/$(python3 -B bench/remote/leapmeta-key.py dir HEAD)
w=/tmp/gate-stock-olean
rm -rf "$out" "$w"; mkdir -p "$out" "$w"
trap 'rm -rf "$w"' EXIT
results=$out/results.jsonl
row() { python3 -c 'import json, sys; print(json.dumps({"case": sys.argv[1], "pass": sys.argv[2] == "1", "detail": sys.argv[3]}))' "$@" >> "$results"; }
# A `leap build` in DIR with the HOME of HOME_NAME (by default NAME, a fresh one), its output in OUT/NAME.log; the leap
# cache out of reach.
build() {
  local name=$1 dir=$2 home=$w/home-${HOME_NAME:-$1}; shift 2
  mkdir -p "$home/.cache/leap/toolchains"
  ln -sfn "$set" "$home/.cache/leap/toolchains/leanprover--lean4---v4.35.0"
  (cd "$dir" && HOME="$home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build "$@") > "$out/$name.log" 2>&1
}
# The rows of the build in DIR converted from stock's .olean files, and all its rows.
converted() { cat "$1"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"olean":true'; }
rows() { cat "$1"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"module"'; }
refused() { grep -h "$2: its stock .olean is not used" "$out/$1.log" "$w/$1"/.lake/leap/*.log 2>/dev/null | head -1; }
cp -r bench/gate/stock-olean/tiny "$w/base"
(cd "$w/base" && "$TC/lake" build) > "$out/lake.log" 2>&1 || { row lake 0 "lake build of the tiny project failed"; exit 1; }
A=.lake/build/lib/lean/Tiny/A

cp -r "$w/base" "$w/convert"
build convert "$w/convert"; code=$?
n=$(converted "$w/convert")
s=$(date +%s%N); HOME_NAME=convert build convert-again "$w/convert"; again=$?; ms=$(( ($(date +%s%N) - s) / 1000000 ))
[ $code = 0 ] && [ "$n" = 3 ] && [ $again = 0 ] && ! grep -q "Built Tiny" "$out/convert-again.log"
row convert $(( $? == 0 )) "exit $code, $n of 3 converted; rebuild exit $again in $ms ms"
# `--no-olean` over the conversions the cache kept: every module built by leap, none taken from the cache.
HOME_NAME=convert build no-olean "$w/convert" --no-olean; code=$?
n=$(converted "$w/convert"); cached=$(cat "$w/convert"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"cached":true')
[ $code = 0 ] && [ "$n" = 0 ] && [ "$cached" = 0 ] && [ "$(rows "$w/convert")" -ge 3 ]
row no-olean $(( $? == 0 )) "exit $code, $n converted, $cached from the cache"

case_refused() {
  local name=$1 want=$2
  build "$name" "$w/$name"; local code=$?
  local why; why=$(refused "$name" Tiny.A)
  [ $code = 0 ] && [[ $why == *"$want"* ]] && grep -q '"module":"Tiny.A","status":"built"' "$w/$name"/.lake/leap/build/status.jsonl
  row "$name" $(( $? == 0 )) "exit $code; ${why:-Tiny.A not refused}"
}
cp -r "$w/base" "$w/overwritten"
python3 -c "import sys; p=sys.argv[1]; b=bytearray(open(p,'rb').read()); b[200]^=0xff; open(p,'wb').write(b)" "$w/overwritten/$A.olean"
case_refused overwritten "its build recorded"
cp -r "$w/base" "$w/truncated"
truncate -s 4096 "$w/truncated/$A.olean"
case_refused truncated "its build recorded"
cp -r "$w/base" "$w/foreign"
python3 - "$w/foreign/$A" <<'PY'
import json, sys
M, MASK = 0xc6a4a7935bd1e995, (1 << 64) - 1
def murmur(key, seed=11):
    h = (seed ^ (len(key) * M)) & MASK
    for i in range(len(key) // 8):
        k = (int.from_bytes(key[i * 8:i * 8 + 8], 'little') * M) & MASK
        k ^= k >> 47
        h = ((h ^ ((k * M) & MASK)) * M) & MASK
    tail, rem = key[len(key) // 8 * 8:], len(key) & 7
    for j in range(rem - 1, -1, -1): h ^= tail[j] << (8 * j)
    if rem: h = (h * M) & MASK
    h ^= h >> 47; h = (h * M) & MASK; h ^= h >> 47
    return h
def lake_hash(b):
    k = (murmur(b) * M) & MASK; k ^= k >> 47; k ^= M
    return format(((1723 ^ k) * M) & MASK, '016x')
base = sys.argv[1]
b = bytearray(open(base + '.olean', 'rb').read())
b[40:80] = b'0123456789abcdef0123456789abcdef01234567'
open(base + '.olean', 'wb').write(b)
old, new = open(base + '.olean.hash').read().strip(), lake_hash(bytes(b))
open(base + '.olean.hash', 'w').write(new)
trace = json.load(open(base + '.trace'))
outputs = trace['outputs']
outputs['o'] = [new + '.olean' if o == old + '.olean' else o for o in outputs['o']] if isinstance(outputs['o'], list) else new + '.olean'
json.dump(trace, open(base + '.trace', 'w'))
PY
case_refused foreign "written by the Lean build"

for phase in read decode records install; do
  cp -r "$w/base" "$w/fault-$phase"
  LEAP_TEST_OLEAN_FAULT=$phase build "fault-$phase" "$w/fault-$phase"; code=$?
  n=$(converted "$w/fault-$phase"); all=$(rows "$w/fault-$phase")
  why=$(refused "fault-$phase" Tiny.A)
  [ $code = 0 ] && [ "$n" = 0 ] && [ "$all" -ge 3 ] && [[ $why == *SIGABRT* ]]
  row "fault-$phase" $(( $? == 0 )) "exit $code, $n converted of $all rows; ${why:-no reason given}"
done

cp -al "$S/ml-check" "$w/mathlib" 2>/dev/null || { rm -rf "$w/mathlib"; cp -r "$S/ml-check" "$w/mathlib"; }
rm -rf "$w/mathlib/.lake/leap"
build mathlib "$w/mathlib" Mathlib.Logic.Equiv.Array Mathlib.Computability.TuringMachine.ToPartrec; code=$?
n=$(converted "$w/mathlib"); all=$(rows "$w/mathlib")
[ $code = 0 ] && [ "$n" -gt 0 ] && [ "$n" = "$all" ]
row mathlib $(( $? == 0 )) "exit $code, $n of $all converted"
