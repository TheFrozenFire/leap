#!/usr/bin/env bash
# bench/gate/stock-olean.sh OUT: the CI's cases of stock .olean reuse (shard-checks.sh runs it), each a `leap build`
# from a fresh HOME over Lake's own build of the project, leap's cache out of reach; OUT/results.jsonl gets a row per
# case, {case, pass, detail}, which verdict.py checks (every case present and passing).
#   convert     bench/gate/stock-olean/tiny: every module converted, stock's messages replayed; a rebuild does nothing
#   edit        then an edit of Tiny/B.lean: it builds from source, the rest from the cache, without Lake's check
#   no-olean    then `--no-olean`: every module built by leap, none of the cache's conversions taken
#   mix-undefined  a call no import defines, one of a declaration with no compiled code (LEAP_TEST_IR_USE), ones of
#                  functions stock's build of the import has no compiled code of (LEAP_TEST_STOCK_IR_DROP), and ones
#                  over a damaged stock .olean of the import: refused
#   mix-again   a second build of the mix project: nothing built or converted again
#   dep-set     the mixing rule over a dependency package leap built (bench/gate/stock-olean/dep): calls of its
#               declaration and its _redArg form convert, and run
#   mix-*       the mixing rule (bench/gate/stock-olean/mix): over a Mix.A and a module Mix.ModA leap built, modules
#               that use their declarations, their boxed and reduced-arity (_redArg) forms, in calls and closures (from a
#               module importing a module too), an auxiliary theorem, and auxiliary definitions that are stock's
#               (mentioned, its own or a module's leap built over a conversion, or called: one of a hygienic name)
#               convert, and run; ones that call a specialisation its compiler made, or mention an auxiliary definition
#               stock's build has another of (LEAP_TEST_STOCK_AUX_OTHER), are refused
#   overwritten one .olean's bytes changed in place: refused for its hash, the module built from source
#   truncated   one .olean cut short: the same
#   foreign     one .olean's header naming another Lean build, the hashes its build recorded updated to its bytes:
#               refused for the header, the module built from source
#   fault-P     the conversion aborted at phase P (read, decode, records, install; LEAP_TEST_OLEAN_FAULT): the build
#               completes, every module from source, the abort the reason given
#   mathlib     the closure of Mathlib.Logic.Equiv.Array and Mathlib.Computability.TuringMachine.ToPartrec (whose
#               `compile_inductive%` definitions name its inductive types in their `all`) in the shared Mathlib
#               checkout's own build (`lake exe cache get`): over a toolchain set of this revision's Lean core every module
#               converted, over one of an earlier core every module converted or refused with a reason, at least 870
set -uo pipefail
out=$(realpath -m "$1")
repo=$(pwd)
source "$repo/bench/lean-version.sh"
S=$HOME/code/leap-scratch
BIN=$repo/elab/target/release/leap-elab
TC=$HOME/.elan/toolchains/$LEAN_ELAN/bin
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
  ln -sfn "$set" "$home/.cache/leap/toolchains/$LEAN_ELAN"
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
# Lake's log of the stock build is replayed: Tiny.B's `#eval`.
grep -q "info: Tiny/B.lean:.*55" "$out/convert.log"; replayed=$?
[ $code = 0 ] && [ "$n" = 3 ] && [ $replayed = 0 ] && [ $again = 0 ] && ! grep -q "Built Tiny" "$out/convert-again.log"
row convert $(( $? == 0 )) "exit $code, $n of 3 converted, messages $([ $replayed = 0 ] && echo replayed || echo missing); rebuild exit $again in $ms ms"
# An edit over the conversions the cache kept: the edited module builds from source, the others come from the cache,
# and Lake's check of the stock .olean files does not run (none is both up to date and missing from the cache).
cp -r "$w/convert" "$w/edit"
echo '-- an edit' >> "$w/edit/Tiny/B.lean"
s=$(date +%s%N); HOME_NAME=convert build edit "$w/edit"; code=$?; ms=$(( ($(date +%s%N) - s) / 1000000 ))
b=$(grep -h '"module":"Tiny.B"' "$w/edit"/.lake/leap/*/status.jsonl)
[ $code = 0 ] && ! grep -q "Converting" "$out/edit.log" && [[ $b == *'"status":"built"'* && $b != *'"olean":true'* ]]
row edit $(( $? == 0 )) "exit $code in $ms ms; $(grep -c Converting "$out/edit.log") Converting lines; Tiny.B: ${b:0:80}"

# The mixing rule, over an import leap built: bench/gate/stock-olean/mix's Mix.A built by leap alone, then the rest
# converted over it with the same cache. Mix.Run is edited, so that leap builds it and runs Mix.Pos's converted code.
cp -r bench/gate/stock-olean/mix "$w/mix-base"
(cd "$w/mix-base" && "$TC/lake" build) > "$out/mix-lake.log" 2>&1 || { row mix 0 "lake build of the mix project failed"; exit 1; }
cp -r "$w/mix-base" "$w/mix"
echo '-- an edit' >> "$w/mix/Mix/Run.lean"
HOME_NAME=mix build mix-a "$w/mix" --no-olean Mix.A Mix.ModA; a=$?
build mix "$w/mix"; code=$?
mrow() { grep -h "\"module\":\"$1\"" "$w/mix"/.lake/leap/build/status.jsonl; }
taken() { [[ $(mrow "$1") == *'"olean":true'* ]]; }
refused_for() { [[ $(refused mix "$1") == *"$2"* ]]; }
state() { taken "$1" && echo converted || echo "built: $(refused mix "$1" | sed 's/.*not used: //' | cut -c1-120)"; }
# What Mix.Pos's compiled code calls, in stock's build: A's declaration `scale` and the boxed form `bump._boxed`.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Pos useScale bumpFns 2>&1)
[ $a = 0 ] && [ $code = 0 ] && ! taken Mix.A && taken Mix.Pos && taken Mix.Thm \
  && [[ $uses == *"useScale: #[scale"* && $uses == *"bumpFns: #[bump._boxed]"* ]]
row mix-taken $(( $? == 0 )) "exit $a, $code; Mix.A $(taken Mix.A && echo converted || echo leap-built); Mix.Pos $(state Mix.Pos), calling ${uses//$'\n'/; }; Mix.Thm $(state Mix.Thm)"
grep -q '27, \[2, 3\], 5, \[8, 7\], 4, "a", "b", 1, \[2\]' "$out/mix.log" && grep -q "info: Mix/Run.lean:.*report 3" "$out/mix.log" && grep -q "info: Mix/Run.lean:.*\[11, 21\]" "$out/mix.log" && ! taken Mix.Run
row mix-run $(( $? == 0 )) "Mix.Run $(state Mix.Run); $(grep -h 'info: Mix/Run' "$out/mix.log" | tr '\n' ';')"
# Mix.Red calls the reduced-arity forms of lenA and pick in full (pick's drops parameters between kept ones and takes a
# scalar): taken.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Red useLen usePick 2>&1)
taken Mix.Red && [[ $uses == *"useLen: #[lenA._redArg,"* && $uses == *"usePick: #[pick._redArg]"* ]]
row mix-redarg $(( $? == 0 )) "Mix.Red $(state Mix.Red), calling ${uses//$'\n'/; }"
# Mix.Io calls a function in IO and emptyA's reduced-arity form of a single void parameter, passing ◾ for each: taken.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Io useReport emptyCount 2>&1)
taken Mix.Io && [[ $uses == *"useReport: #[Nat.add, report]"* && $uses == *"emptyA._redArg]"* ]]
row mix-io $(( $? == 0 )) "Mix.Io $(state Mix.Io), calling ${uses//$'\n'/; }"
# Mix.ModB, a module importing the module Mix.ModA at the exported level (whose IR its view holds as bodiless externs),
# calls boxMap._redArg, whose kept parameters leap's own IR of Mix.ModA shows: taken.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.ModB useBox 2>&1)
taken Mix.ModB && [[ $uses == *"useBox: #[boxMap._redArg"* ]]
row mix-module $(( $? == 0 )) "Mix.ModB $(state Mix.ModB), calling ${uses//$'\n'/; }"
# Mix.Lens's closure of lenA is a partial application of its reduced-arity form's boxed form: taken, and run by Mix.Run.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Lens lenFns 2>&1)
taken Mix.Lens && [[ $uses == *"lenFns: #[lenA._redArg._boxed]"* ]]
row mix-closure $(( $? == 0 )) "Mix.Lens $(state Mix.Lens), calling ${uses//$'\n'/; }"
refused_for Mix.Spec "leap's compiler made in Mix.A"
row mix-specialised $(( $? == 0 )) "Mix.Spec $(state Mix.Spec)"
taken Mix.Q && taken Mix.R
row mix-chain $(( $? == 0 )) "Mix.Q $(state Mix.Q); Mix.R $(state Mix.R)"
# Mix.Hyg calls the reduced-arity form of Mix.A's definition of a hygienic name, which is stock's, and holds a closure
# of its boxed form: taken, and run by Mix.Run.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Hyg useHyg hygFns 2>&1)
taken Mix.Hyg && [[ $uses == *"useHyg: #[hygLen._redArg._@.Mix.A."*"._hyg."* && $uses == *"hygFns: #[hygLen._redArg."*"_@"*".Mix.A."*"._boxed]"* ]] \
  && grep -q 'info: Mix/Run.lean:.*hyg 7 \[4\]' "$out/mix.log"
row mix-hygienic $(( $? == 0 )) "Mix.Hyg $(state Mix.Hyg), calling ${uses//$'\n'/; }; $(grep -h 'info: Mix/Run.lean:.*hyg' "$out/mix.log")"
# Mix.HygExt calls Mix.A's hygienic `@[extern]` hygAdd: equal to stock's, but its compiled code is the attribute's:
# refused.
refused_for Mix.HygExt "an \`@[extern]\` definition"
row mix-hygienic-extern $(( $? == 0 )) "Mix.HygExt $(state Mix.HygExt)"
# Stock's ackA.match_1 read as another definition (LEAP_TEST_STOCK_AUX_OTHER): Mix.Q, which mentions it, is refused;
# Mix.R, which mentions Mix.Q's qf.match_1, is taken over the Mix.Q leap built.
cp -r "$w/mix-base" "$w/mix-other"
HOME_NAME=mix-other build mix-other-a "$w/mix-other" --no-olean Mix.A
LEAP_TEST_STOCK_AUX_OTHER=ackA.match_1 HOME_NAME=mix-other build mix-other "$w/mix-other"
q=$(refused mix-other Mix.Q); r=$(grep -h '"module":"Mix.R"' "$w/mix-other"/.lake/leap/build/status.jsonl)
[[ $q == *"it mentions ackA.match_1, an auxiliary definition of Mix.A, which leap built: stock's is another"* && $r == *'"olean":true'* ]]
row mix-aux-other $(( $? == 0 )) "Mix.Q: ${q#*not used: }; Mix.R: ${r:0:80}"
rm -rf "$w/mix-other" "$w/home-mix-other"

# Calls the fixture cannot write (LEAP_TEST_IR_USE adds one to each converted module's compiled code): of a function no
# import defines, and of Mix.A's theorem scale_zero, which has no compiled code. Mix.Pos is refused for each.
for use in Mix.nowhere scale_zero; do
  cp -r "$w/mix-base" "$w/mix-$use"
  HOME_NAME=mix-$use build "mix-$use-a" "$w/mix-$use" --no-olean Mix.A
  LEAP_TEST_IR_USE=$use HOME_NAME=mix-$use build "mix-$use" "$w/mix-$use"
  grep -h "Mix.Pos: its stock .olean is not used" "$w/mix-$use"/.lake/leap/*.log 2>/dev/null | head -1 > "$out/mix-$use.why"
  rm -rf "$w/mix-$use" "$w/home-mix-$use"
done
# Stock's build of Mix.A without the compiled code of a function (LEAP_TEST_STOCK_IR_DROP): scale, which Mix.Pos calls,
# and lenA, the wrapper of the lenA._redArg Mix.Red calls; and Mix.A's stock .olean damaged after Lake's build, which
# Lake still offers Mix.Pos over and the rule does not read. Each refuses its importer.
cases=("scale Mix.Pos" "lenA Mix.Red" "damaged Mix.Pos")
for i in 0 1 2; do
  read -r drop caller <<< "${cases[$i]}"
  cp -r "$w/mix-base" "$w/mix-head-$i"
  HOME_NAME=mix-head-$i build "mix-head-$i-a" "$w/mix-head-$i" --no-olean Mix.A
  if [ "$drop" = damaged ]; then
    python3 -c "import sys; p=sys.argv[1]; b=bytearray(open(p,'rb').read()); b[200]^=0xff; open(p,'wb').write(b)" "$w/mix-head-$i/.lake/build/lib/lean/Mix/A.olean"
    HOME_NAME=mix-head-$i build "mix-head-$i" "$w/mix-head-$i"
  else
    LEAP_TEST_STOCK_IR_DROP=$drop HOME_NAME=mix-head-$i build "mix-head-$i" "$w/mix-head-$i"
  fi
  grep -h "$caller: its stock .olean is not used" "$w/mix-head-$i"/.lake/leap/*.log 2>/dev/null | head -1 > "$out/mix-head-$i.why"
  rm -rf "$w/mix-head-$i" "$w/home-mix-head-$i"
done
grep -q "calls Mix.nowhere, which none of its imports defines" "$out/mix-Mix.nowhere.why" \
  && grep -q "calls scale_zero, of which leap's build of Mix.A has no compiled code" "$out/mix-scale_zero.why" \
  && grep -q "calls scale, which leap's build of Mix.A compiles to (@& tobj, @& tobj) → tobj, stock's to none" "$out/mix-head-0.why" \
  && grep -q "calls lenA._redArg, whose declaration leap's build of Mix.A compiles to (◾, @& tobj) → tobj via (1), stock's to none" "$out/mix-head-1.why" \
  && grep -q "of Mix.A, whose stock build is not read: .*Mix/A.olean: its hash" "$out/mix-head-2.why"
row mix-undefined $(( $? == 0 )) "$(cat "$out"/mix-Mix.nowhere.why "$out"/mix-scale_zero.why "$out"/mix-head-*.why | sed 's/.*not used: //' | tr '\n' ';')"

# A second build of the mix project, with the same cache: nothing is built or converted again.
HOME_NAME=mix build mix-again "$w/mix"; again=$?
[ $again = 0 ] && ! grep -q "Built Mix\|Converted Mix" "$out/mix-again.log"
row mix-again $(( $? == 0 )) "exit $again; $(grep -c 'Built Mix\|Converted Mix' "$out/mix-again.log") modules built or converted again"

# The mixing rule over an import of the dependency set that leap built: dep/top's modules over dep/base's Base, a path
# dependency, which leap builds alone first. Top.Ok, which calls Base's declaration, and Top.Red, which calls
# lenB._redArg, convert; Top.Run is edited, so that leap builds it and runs their converted code.
cp -r bench/gate/stock-olean/dep "$w/dep-base"
(cd "$w/dep-base/top" && "$TC/lake" build) > "$out/dep-lake.log" 2>&1 || { row dep-set 0 "lake build of the dep project failed"; exit 1; }
cp -r "$w/dep-base" "$w/dep"
echo '-- an edit' >> "$w/dep/top/Top/Run.lean"
HOME_NAME=dep build dep-base "$w/dep/top" --no-olean Base; a=$?
HOME_NAME=dep build dep "$w/dep/top"; code=$?
drow() { cat "$w/dep/top"/.lake/leap/*/status.jsonl 2>/dev/null | grep -h "\"module\":\"$1\""; }
dwhy() { grep -h "$1: its stock .olean is not used" "$w/dep/top"/.lake/leap/*.log 2>/dev/null | head -1; }
uses=$(cd "$w/dep-base/top" && "$TC/lake" env "$TC/lean" --run "$w/mix-base/IrUses.lean" Top.Red useLenB 2>&1)
[ $a = 0 ] && [ $code = 0 ] && [[ $(drow Base) != *'"olean":true'* && $(drow Top.Ok) == *'"olean":true'* && $(drow Top.Red) == *'"olean":true'* ]] \
  && grep -q "info: Top/Run.lean:.*(8, 4)" "$out/dep.log" \
  && [[ $uses == *"useLenB: #[lenB._redArg,"* ]]
row dep-set $(( $? == 0 )) "exit $a, $code; Base $([[ $(drow Base) == *'"olean":true'* ]] && echo converted || echo leap-built); Top.Ok $([[ $(drow Top.Ok) == *'"olean":true'* ]] && echo converted || echo built); Top.Red $([[ $(drow Top.Red) == *'"olean":true'* ]] && echo converted || echo "built: $(dwhy Top.Red | sed 's/.*not used: //' | cut -c1-120)"), calling $uses"

# `--no-olean` over the conversions the cache kept: every module built by leap, none taken from the cache.
HOME_NAME=convert build no-olean "$w/convert" --no-olean; code=$?
n=$(converted "$w/convert"); cached=$(cat "$w/convert"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"cached":true')
[ $code = 0 ] && [ "$n" = 0 ] && [ "$cached" = 0 ] && [ "$(rows "$w/convert")" -ge 3 ]
row no-olean $(( $? == 0 )) "exit $code, $n converted, $cached from the cache"
rm -rf "$w/convert" "$w/home-convert"

case_refused() {
  local name=$1 want=$2
  build "$name" "$w/$name"; local code=$?
  local why; why=$(refused "$name" Tiny.A)
  [ $code = 0 ] && [[ $why == *"$want"* ]] && grep -q '"module":"Tiny.A","status":"built"' "$w/$name"/.lake/leap/build/status.jsonl
  row "$name" $(( $? == 0 )) "exit $code; ${why:-Tiny.A not refused}"
  rm -rf "$w/$name" "$w/home-$name"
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
  rm -rf "$w/fault-$phase" "$w/home-fault-$phase"
done

cp -al "$S/ml-check" "$w/mathlib" 2>/dev/null || { rm -rf "$w/mathlib"; cp -r "$S/ml-check" "$w/mathlib"; }
rm -rf "$w/mathlib/.lake/leap"
build mathlib "$w/mathlib" Mathlib.Logic.Equiv.Array Mathlib.Computability.TuringMachine.ToPartrec; code=$?
n=$(converted "$w/mathlib"); all=$(rows "$w/mathlib")
# Over a toolchain set of this revision's Lean core (its core key, leapmeta-key.py core) leap's build names every
# declaration as stock's and every module converts. A set of an earlier core may name toolchain declarations apart
# (its recorded renames): the modules that call them, and those over the modules leap then built, are refused with
# that reason, and at least 870 convert.
grep -h "its stock .olean is not used" "$w/mathlib"/.lake/leap/*.log > "$out/mathlib-refused.txt" 2>/dev/null
nrefused=$(grep -h "its stock .olean is not used" "$w/mathlib"/.lake/leap/*.log 2>/dev/null | cut -d: -f1 | sort -u | wc -l)
renamed=$(grep -h "names apart" "$w/mathlib"/.lake/leap/*.log 2>/dev/null | wc -l)
if [ "$(cat "$set/core-key" 2>/dev/null)" = "$(python3 -B bench/remote/leapmeta-key.py core HEAD)" ]; then
  [ $code = 0 ] && [ "$n" = "$all" ]
else
  [ $code = 0 ] && [ "$n" -ge 870 ] && [ $(( n + nrefused )) = "$all" ]
fi
row mathlib $(( $? == 0 )) "exit $code, $n of $all converted, $nrefused refused with a reason ($renamed for names leap's toolchain renames)"
rm -rf "$w/mathlib" "$w/home-mathlib"

# LSP end-to-end on a `lake build`-only workspace: open Tiny/B.lean via `leap serve` and wait for fileProgress.
lsp_open() {
  local name=$1 dir=$2 mode=$3 rel=${4:-Tiny/B.lean} home=$w/home-${HOME_NAME:-$1}
  mkdir -p "$home/.cache/leap/toolchains"
  ln -sfn "$set" "$home/.cache/leap/toolchains/$LEAN_ELAN"
  HOME="$home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    python3 - "$BIN" "$dir" "$mode" "$rel" > "$out/$name.log" 2>&1 <<'PY'
import json, os, pathlib, select, subprocess, sys, time

bin_path, ws_dir, mode, rel = sys.argv[1], pathlib.Path(sys.argv[2]).resolve(), sys.argv[3], sys.argv[4]
b_path = ws_dir / rel
b_uri = b_path.as_uri()
b_text = b_path.read_text()

proc = subprocess.Popen(
    ["bash", "-c", 'exec -a leap "$0" serve', bin_path],
    cwd=str(ws_dir),
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    bufsize=0,
)

def send(msg):
    body = json.dumps(msg).encode("utf-8")
    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    proc.stdin.flush()

rx_buf = bytearray()

def recv(deadline):
    while True:
        sep = rx_buf.find(b"\r\n\r\n")
        if sep != -1:
            headers = {}
            for line in rx_buf[:sep].decode("ascii", "replace").split("\r\n"):
                k, _, v = line.partition(":")
                headers[k.strip().lower()] = v.strip()
            n = int(headers.get("content-length", "0"))
            end = sep + 4 + n
            if len(rx_buf) >= end:
                body = bytes(rx_buf[sep + 4:end])
                del rx_buf[:end]
                return json.loads(body.decode("utf-8"))
        rem = deadline - time.time()
        if rem <= 0 or not select.select([proc.stdout], [], [], rem)[0]:
            return None
        chunk = os.read(proc.stdout.fileno(), 65536)
        if not chunk:
            return None
        rx_buf.extend(chunk)

send({
    "jsonrpc": "2.0", "id": 1, "method": "initialize",
    "params": {"processId": None, "rootUri": ws_dir.as_uri(), "capabilities": {}},
})
deadline = time.time() + 180
init_ok = False
while time.time() < deadline:
    msg = recv(deadline)
    if msg is None:
        break
    if msg.get("id") == 1:
        init_ok = "result" in msg
        break
assert init_ok, "initialize failed"
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
open_params = {
    "textDocument": {"uri": b_uri, "languageId": "lean4", "version": 1, "text": b_text},
}
if mode != "default":
    open_params["dependencyBuildMode"] = mode
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": open_params})

diags = None
saw_progress = False
saw_empty_progress = False
done = False
while time.time() < deadline:
    msg = recv(deadline)
    if msg is None:
        break
    m = msg.get("method")
    if m == "textDocument/publishDiagnostics" and msg["params"].get("uri") == b_uri:
        diags = msg["params"].get("diagnostics", [])
        if saw_empty_progress:
            done = True
            break
    elif m == "$/lean/fileProgress" and msg["params"].get("textDocument", {}).get("uri") == b_uri:
        proc_list = msg["params"].get("processing", [])
        if any(p.get("kind", 1) == 1 for p in proc_list):
            saw_progress = True
            saw_empty_progress = False
        else:
            saw_empty_progress = True
            if saw_progress or diags is not None or any(p.get("kind") == 2 for p in proc_list):
                done = True
                break

send({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
send({"jsonrpc": "2.0", "method": "exit", "params": None})
try:
    proc.wait(timeout=10)
except subprocess.TimeoutExpired:
    proc.kill()
stderr_text = proc.stderr.read().decode("utf-8", "replace")
errs = [d for d in (diags or []) if d.get("severity", 1) == 1]
infos = [d.get("message", "") for d in (diags or []) if d.get("severity") == 3]
panicked = "panicked at" in stderr_text
if not done or panicked:
    sys.stderr.write(stderr_text[-2000:])
print(json.dumps({"done": done, "errors": len(errs), "infos": infos, "panicked": panicked, "firstError": errs[0]["message"] if errs else None}))
sys.exit(0 if (done and not panicked) else 1)
PY
}

# lsp-never: fresh `lake build`-only workspace converts Tiny.A from stock .olean without from-source elaboration;
# when Tiny.A.lean is edited (stale .olean), dependencyBuildMode=never refuses to elaborate Tiny.A from source.
cp -r "$w/base" "$w/lsp-never"
lsp_open lsp-never "$w/lsp-never" never; code=$?
n=$(converted "$w/lsp-never")
errs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-never.log" 2>/dev/null || echo 99)
rm -rf "$w/lsp-never" "$w/home-lsp-never"
cp -r "$w/base" "$w/lsp-never-stale"
printf '\ndef extraStale : Nat := 7\n' >> "$w/lsp-never-stale/Tiny/A.lean"
lsp_open lsp-never-stale "$w/lsp-never-stale" never; scode=$?
serrs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-never-stale.log" 2>/dev/null || echo 0)
stale_built=$(cat "$w/lsp-never-stale"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"module":"Tiny.A","status":"built"' || true)
stale_built=${stale_built:-0}
[ $code = 0 ] && [ "$errs" = 0 ] && [ "$n" -ge 1 ] && [ $scode = 0 ] && [ "$serrs" -ge 1 ] && [ "$stale_built" = 0 ]
row lsp-never $(( $? == 0 )) "exit $code, errors $errs, $n converted; stale exit $scode, errors $serrs, built $stale_built"
rm -rf "$w/lsp-never-stale" "$w/home-lsp-never-stale"

# lsp-always: fresh `lake build`-only workspace converts Tiny.A from stock .olean, and a second open reuses it.
cp -r "$w/base" "$w/lsp-always"
lsp_open lsp-always "$w/lsp-always" always; code=$?
n=$(converted "$w/lsp-always")
errs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-always.log" 2>/dev/null || echo 99)
t0=$(stat -c %Y "$w/lsp-always/.lake/leap/build/status.jsonl" 2>/dev/null || echo 0)
HOME_NAME=lsp-always lsp_open lsp-always-again "$w/lsp-always" always; acode=$?
t1=$(stat -c %Y "$w/lsp-always/.lake/leap/build/status.jsonl" 2>/dev/null || echo 1)
aerrs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-always-again.log" 2>/dev/null || echo 99)
[ $code = 0 ] && [ "$errs" = 0 ] && [ "$n" -ge 1 ] && [ $acode = 0 ] && [ "$aerrs" = 0 ] && [ "$t0" = "$t1" ]
row lsp-always $(( $? == 0 )) "exit $code, errors $errs, $n converted; reopen exit $acode, errors $aerrs, mtime $t0==$t1"
rm -rf "$w/lsp-always" "$w/home-lsp-always"

# native-olean-only & lsp-native-never-always: pure-C native fixture prebuilt with stock `lake build`.
make_native_fixture() {
  local dir=$1
  rm -rf "$dir" && mkdir -p "$dir/c" "$dir/NatLib"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$dir/lean-toolchain"
  cat > "$dir/c/add.c" <<'E'
#include <stdint.h>
uint32_t natlib_add(uint32_t a, uint32_t b) { return a + b + 10; }
E
  cat > "$dir/lakefile.lean" <<'E'
import Lake
open Lake DSL

package natproj

target add.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "add.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "add.c"
  buildO oFile srcJob #[] #["-fPIC", "-O2"] "cc"

lean_lib NatLib where
  precompileModules := true
  moreLinkObjs := #[add.o]

lean_lib NatUse where
  roots := #[`NatUse]

@[default_target]
lean_lib NatPure where
  roots := #[`NatPure]
E
  cat > "$dir/NatLib/Basic.lean" <<'E'
namespace NatLib
@[extern "natlib_add"]
opaque add (a b : UInt32) : UInt32
end NatLib
E
  cat > "$dir/NatLib.lean" <<'E'
import NatLib.Basic
E
  cat > "$dir/NatUse.lean" <<'E'
import NatLib
#eval NatLib.add 2 3
E
  cat > "$dir/NatPure.lean" <<'E'
#eval 42
E
  (cd "$dir" && "$TC/lake" build NatLib NatUse NatPure) > "$out/native-lake.log" 2>&1
}

make_native_fixture "$w/native-base" || {
  row native-olean-only 0 "lake build of native fixture failed"
  row lsp-native-never-always 0 "lake build of native fixture failed"
}
if [ -f "$w/native-base/.lake/build/c/add.o" ]; then
  # native-olean-only: cold --olean-only never triggers inline native builds or writes natives*.json or panics;
  # missing add.o under --olean-only does not rebuild or panic; normal build after --olean-only builds & links
  # natives and evaluates C FFI; stale natives.json is rejected under --olean-only and rebuilt under normal build.
  cp -r "$w/native-base" "$w/nat-cli"
  nat_o="$w/nat-cli/.lake/build/c/add.o"
  st0=$(stat -c '%Y:%i' "$nat_o")
  HOME_NAME=nat-cli build nat-olean-cold "$w/nat-cli" --no-ansi --olean-only NatLib NatUse NatPure; c1=$?
  st1=$(stat -c '%Y:%i' "$nat_o")
  no_nat1=0
  [ "$st0" = "$st1" ] && [ ! -e "$w/nat-cli/.lake/leap/natives.json" ] && [ ! -e "$w/nat-cli/.lake/leap/natives-built.json" ] \
    && ! grep -q "Building native libraries" "$out/nat-olean-cold.log" && ! grep -q "panicked at" "$out/nat-olean-cold.log" && no_nat1=1
  rm -f "$nat_o"
  HOME_NAME=nat-cli build nat-olean-missing "$w/nat-cli" --no-ansi --olean-only NatLib; c2=$?
  no_nat2=0
  [ ! -e "$nat_o" ] && [ ! -e "$w/nat-cli/.lake/leap/natives.json" ] && ! grep -q "panicked at" "$out/nat-olean-missing.log" && no_nat2=1
  printf '\n#eval NatLib.add 10 20\n' >> "$w/nat-cli/NatUse.lean"
  HOME_NAME=nat-cli build nat-normal-after "$w/nat-cli" --no-ansi NatUse; c3=$?
  ok3=0
  [ -f "$nat_o" ] && [ -f "$w/nat-cli/.lake/leap/natives.json" ] && grep -q "info: NatUse.lean:.*40" "$out/nat-normal-after.log" && ok3=1
  rm -f "$nat_o"
  HOME_NAME=nat-cli build nat-stale-olean "$w/nat-cli" --no-ansi --olean-only NatLib; c4=$?
  ok4=0
  [ ! -e "$nat_o" ] && ! grep -q "panicked at" "$out/nat-stale-olean.log" && ok4=1
  printf '\n#eval NatLib.add 30 40\n' >> "$w/nat-cli/NatUse.lean"
  HOME_NAME=nat-cli build nat-stale-rebuild "$w/nat-cli" --no-ansi NatUse; c5=$?
  ok5=0
  [ -f "$nat_o" ] && grep -q "info: NatUse.lean:.*80" "$out/nat-stale-rebuild.log" && ok5=1
  [ $c1 = 0 ] && [ $no_nat1 = 1 ] && [ $c2 = 0 ] && [ $no_nat2 = 1 ] && [ $c3 = 0 ] && [ $ok3 = 1 ] && [ $c4 = 0 ] && [ $ok4 = 1 ] && [ $c5 = 0 ] && [ $ok5 = 1 ]
  row native-olean-only $(( $? == 0 )) "cold($c1,$no_nat1) missing($c2,$no_nat2) normal($c3,$ok3) stale-olean($c4,$ok4) stale-rebuild($c5,$ok5)"
  rm -rf "$w/nat-cli" "$w/home-nat-cli"

  # lsp-native-never-always: LSP never converts without building natives or panicking, reopen skips child build,
  # then LSP always builds natives and evaluates C FFI (both after never and after stale natives.json).
  cp -r "$w/native-base" "$w/nat-lsp"
  nat_o="$w/nat-lsp/.lake/build/c/add.o"
  st0=$(stat -c '%Y:%i' "$nat_o")
  HOME_NAME=nat-lsp lsp_open nat-lsp-pure "$w/nat-lsp" never NatPure.lean; l1=$?
  HOME_NAME=nat-lsp lsp_open nat-lsp-use-never "$w/nat-lsp" never NatUse.lean; l2=$?
  st1=$(stat -c '%Y:%i' "$nat_o")
  mt1=$(stat -c '%Y.%N' "$w/nat-lsp/.lake/leap/build/status.jsonl" 2>/dev/null || echo 0)
  sleep 0.05
  HOME_NAME=nat-lsp lsp_open nat-lsp-use-never2 "$w/nat-lsp" never NatUse.lean; l3=$?
  mt2=$(stat -c '%Y.%N' "$w/nat-lsp/.lake/leap/build/status.jsonl" 2>/dev/null || echo 1)
  ok_never=0
  [ $l1 = 0 ] && [ $l2 = 0 ] && [ $l3 = 0 ] && [ "$st0" = "$st1" ] && [ "$mt1" = "$mt2" ] \
    && [ ! -e "$w/nat-lsp/.lake/leap/natives.json" ] && [ ! -e "$w/nat-lsp/.lake/leap/natives-built.json" ] \
    && python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); assert d["errors"]==0 and d["infos"]==["42"]' "$out/nat-lsp-pure.log" 2>/dev/null \
    && ok_never=1
  HOME_NAME=nat-lsp lsp_open nat-lsp-use-always "$w/nat-lsp" always NatUse.lean; l4=$?
  ok_always=0
  [ $l4 = 0 ] && [ -f "$w/nat-lsp/.lake/leap/natives.json" ] \
    && python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); assert d["errors"]==0 and d["infos"]==["15"]' "$out/nat-lsp-use-always.log" 2>/dev/null \
    && ok_always=1
  rm -f "$nat_o"
  HOME_NAME=nat-lsp lsp_open nat-lsp-stale-never "$w/nat-lsp" never NatUse.lean; l5=$?
  ok_sn=0
  [ $l5 = 0 ] && [ ! -e "$nat_o" ] && ok_sn=1
  HOME_NAME=nat-lsp lsp_open nat-lsp-stale-always "$w/nat-lsp" always NatUse.lean; l6=$?
  ok_sa=0
  [ $l6 = 0 ] && [ -f "$nat_o" ] \
    && python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); assert d["errors"]==0 and d["infos"]==["15"]' "$out/nat-lsp-stale-always.log" 2>/dev/null \
    && ok_sa=1
  [ $ok_never = 1 ] && [ $ok_always = 1 ] && [ $ok_sn = 1 ] && [ $ok_sa = 1 ]
  row lsp-native-never-always $(( $? == 0 )) "never($l1/$l2/$l3,$ok_never) always($l4,$ok_always) stale-never($l5,$ok_sn) stale-always($l6,$ok_sa)"
  rm -rf "$w/nat-lsp" "$w/home-nat-lsp"
fi
rm -rf "$w/native-base"

# concurrent-plans: concurrent CLI (normal, --no-olean, --olean-only, same-key, >KEEP distinct targets) + LSP
# (never, always) on one workspace without clobbering plan flags, panicking on eviction/refresh, or leaking temps.
mkdir -p "$w/conc/Mod"
printf '%s\n' "$LEAN_TOOLCHAIN" > "$w/conc/lean-toolchain"
{
  echo 'import Lake'
  echo 'open Lake DSL'
  echo 'package concproj'
  echo '@[default_target]'
  echo 'lean_lib Mod.M0 where'
  echo '  roots := #[`Mod.M0]'
  for i in $(seq 1 10); do
    echo "lean_lib Mod.M$i where"
    echo "  roots := #[\`Mod.M$i]"
  done
} > "$w/conc/lakefile.lean"
for i in $(seq 0 10); do
  printf 'def m%d : Nat := %d\n#eval m%d\n' "$i" "$i" "$i" > "$w/conc/Mod/M$i.lean"
done
if (cd "$w/conc" && "$TC/lake" build Mod.M0 Mod.M1 Mod.M2 Mod.M3 Mod.M4 Mod.M5 Mod.M6 Mod.M7 Mod.M8 Mod.M9 Mod.M10) > "$out/conc-lake.log" 2>&1; then
  # Warm resolver and lsp-server once so all 14 concurrent processes race directly on plan_cache, build, and set.
  HOME_NAME=conc build conc-warm "$w/conc" --no-ansi --olean-only Mod.M0 >/dev/null 2>&1 || true
  HOME_NAME=conc lsp_open conc-warm-lsp "$w/conc" never Mod/M0.lean >/dev/null 2>&1 || true
  rm -rf "$w/conc/.lake/leap"
  conc_pids=()
  for i in 1 2 3 4 5; do
    HOME_NAME=conc build "conc-norm-$i" "$w/conc" --no-ansi "Mod.M$i" &
    conc_pids+=($!)
  done
  for i in 6 7; do
    HOME_NAME=conc build "conc-noolean-$i" "$w/conc" --no-ansi --no-olean "Mod.M$i" &
    conc_pids+=($!)
  done
  for i in 8 9; do
    HOME_NAME=conc build "conc-oleanonly-$i" "$w/conc" --no-ansi --olean-only "Mod.M$i" &
    conc_pids+=($!)
  done
  HOME_NAME=conc build conc-same-norm "$w/conc" --no-ansi Mod.M10 & conc_pids+=($!)
  HOME_NAME=conc build conc-same-noolean "$w/conc" --no-ansi --no-olean Mod.M10 & conc_pids+=($!)
  HOME_NAME=conc build conc-same-oleanonly "$w/conc" --no-ansi --olean-only Mod.M10 & conc_pids+=($!)
  HOME_NAME=conc lsp_open conc-lsp-never "$w/conc" never Mod/M0.lean & conc_pids+=($!)
  HOME_NAME=conc lsp_open conc-lsp-always "$w/conc" always Mod/M1.lean & conc_pids+=($!)
  conc_fail=0
  for pid in "${conc_pids[@]}"; do
    wait "$pid" || conc_fail=$((conc_fail + 1))
  done
  conc_check=$(python3 - "$out" "$w/conc/.lake/leap" <<'PY' 2>&1
import json, pathlib, sys
out, state = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
for p in sorted(out.glob("conc-*.log")):
    txt = p.read_text(errors="replace")
    assert "panicked at" not in txt, f"panic in {p.name}"
for name in ("conc-noolean-6.log", "conc-noolean-7.log", "conc-same-noolean.log"):
    txt = (out / name).read_text(errors="replace")
    assert "from stock .olean" not in txt, f"--no-olean used stock olean in {name}"
for name, expected in (("conc-lsp-never.log", ["0"]), ("conc-lsp-always.log", ["1"])):
    d = json.loads((out / name).read_text().splitlines()[-1])
    assert d["done"] and not d["panicked"] and d["errors"] == 0 and d["infos"] == expected, f"{name}: {d}"
plans = state / "plans"
entries = [p for p in plans.iterdir() if p.name != ".lock"]
assert 1 <= len(entries) <= 8, f"plan_cache entries={len(entries)}"
for p in entries:
    assert p.is_dir() and len(p.name) == 32 and all(c in "0123456789abcdef" for c in p.name), f"bad plan dir {p.name}"
    for f in ("plan.json", "observed.json", "snapshot.json"):
        json.loads((p / f).read_text())
leaked = [p.name for p in state.iterdir() if ".tmp-" in p.name or p.name.startswith(("plan-run-", "meta-", "stock-", "build-"))]
assert not leaked, f"leaked temps: {leaked}"
print(f"ok ({len(entries)} plan entries, 0 leaks)")
PY
  ); conc_py=$?
  [ "$conc_fail" = 0 ] && [ "$conc_py" = 0 ]
  row concurrent-plans $(( $? == 0 )) "failed $conc_fail of ${#conc_pids[@]}; $conc_check"
else
  row concurrent-plans 0 "lake build of conc fixture failed"
fi
rm -rf "$w/conc" "$w/home-conc"
