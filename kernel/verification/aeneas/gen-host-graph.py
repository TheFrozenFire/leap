#!/usr/bin/env python3
"""Generate typed host instructions and consuming equations from the stamped Lean image."""
import csv
import hashlib
from pathlib import Path
import re
import textwrap
import sys

ROOT = Path(__file__).resolve().parents[1] / "refinement"
GEN = ROOT / "generated/Kernel"
sys.path.insert(0, str(ROOT / "scripts"))
from check_external_templates import linked_declarations, parse_template_decls, split_binders_and_type


# Monomorphic host operations. The receiver of a wait is selected by the
# generated Dispatched field, including the complete worker outcome type.
BOUNDARIES = {
    "limits.Limits.declaring": "declaring",
    "parse.claim_range": "claim",
    "parse.transaction.next_checkpoint": "draw",
    "parse.checkers.Handle.wait": "wait",
    "parse.checkers.Checkers.run": "run",
    "parse.catch_worker": "catchWorker",
}


# Proof-device externals and site-only kernel functions: no generated body core or arm equation may call them, so
# every runtime reach goes through a wired host site.
REFUSED = {
    "alloc.sync.Arc.get_mut",
    "alloc.vec.Vec.capacity",
    "alloc.string.String.capacity",
    "std.collections.hash.map.HashMap.capacity",
    "std.sync.once_lock.OnceLock.new",
    "std.sync.once_lock.OnceLock.get_or_init",
    "std.sync.once_lock.OnceLock.get_mut",
    "std.sync.once_lock.OnceLock.take",
    "std.sync.poison.mutex.Mutex.new",
    "std.sync.poison.mutex.Mutex.lock",
    "core.mem.size_of_val",
    "nbe.Store.size",
    "snapshot.pages.decoded_bytes",
    "storage.page_cache.unlock",
    "std.fs.OpenOptions.open",
    "std.fs.File.Insts.CoreIoWriteWrite.write",
    "std.fs.File.Insts.CoreIoWriteWrite.write_all",
    "std.fs.File.Insts.CoreIoWriteWrite.flush",
    "std.fs.File.Insts.CoreIoSeekSeek.seek",
    "std.fs.File.Insts.CoreIoSeekSeek.stream_position",
    "std.fs.File.sync_all",
    "std.fs.rename",
    "std.fs.remove_file",
    "std.process.id",
    "alloc.io.buffered.bufwriter.BufWriter.with_capacity",
    "alloc.io.buffered.bufwriter.BufWriter.into_inner",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.write",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.write_all",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.flush",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek.seek",
    "alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek.stream_position",
}


def refused_present():
    """The refused symbols the stamped image defines."""
    text = "\n".join((p.read_text() for p in [GEN / "Funs.lean", GEN / "FunsExternal.lean", *(ROOT / "models").rglob("*.lean")]))
    return sorted(n for n in REFUSED
                  if re.search(r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:def|axiom)\s+" + re.escape(n) + r"\b", text, re.M))


def refusal(extra):
    """`refuse_in_cores` over the module's definitions and `extra`."""
    return "\nrefuse_in_cores [" + ", ".join(refused_present()) + "] with [" + ", ".join(sorted(set(extra))) + "]"


def core_gates():
    """The gates of a fine core module: the refusal gate and the site-set gate."""
    return refusal([]) + "\n\ncheck_core_sites Generated within @id Leap.Host.Generated.Site"

def check_inputs():
    stamp = (ROOT / "inventory/m1-closure.stamp").read_text()
    image = stamp.split("[generated_stamp]\n", 1)[1].split("\n\n", 1)[0]
    if image.splitlines() != (GEN / "Generated.stamp").read_text().splitlines():
        raise ValueError("call-site inventory belongs to a different kernel image")
    for line in stamp.split("[sha256]\n", 1)[1].splitlines():
        digest, name = line.split("  ", 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"input differs from the elaborated inventory: {name}")


def declarations():
    # Aeneas separates declarations by top-level documentation comments. Keep
    # the complete declaring body, including nested branches and line breaks.
    text = (GEN / "Funs.lean").read_text()
    result = {}
    for block in re.split(r"^/-- ", text, flags=re.M)[1:]:
        found = re.search(r"^def\s+([^\s:(]+)", block, re.M)
        if found:
            result[found[1]] = block[found.start():].strip()
    return result



def callees(bodies):
    """The generated functions each generated body names."""
    token = re.compile(r"(?<![\w.])([A-Za-z_][\w.«»]*)")
    result = {}
    for name, body in bodies.items():
        found = set()
        for t in token.findall(body.partition(":=")[2]):
            parts = t.split(".")
            for k in range(len(parts), 0, -1):
                candidate = ".".join(parts[:k])
                if candidate in bodies and candidate != name:
                    found.add(candidate)
                    break
        result[name] = found
    return result


# The type layout, a constant of the stamped target, which `Store::size` multiplies capacities by.
LAYOUT = {"core.mem.size_of"}
CAPACITY = {"alloc.vec.Vec.capacity", "std.collections.hash.map.HashMap.capacity"}


def pure_closure(bodies, roots, allowed, methods, label):
    """The functions `roots` reach (trait dictionaries are passed, not followed): each names no host boundary and no
    refused or opaque symbol outside `allowed`, and calls no dictionary method outside `methods`."""
    graph = callees(bodies)
    _, linked = linked_declarations()
    token = re.compile(r"(?<![\w.])([A-Za-z_][\w.«»]*)")
    dictionary = {name for name, body in bodies.items() if body.partition(":=")[2].lstrip().startswith("{")}
    closure, stack = set(), list(roots)
    while stack:
        name = stack.pop()
        if name in closure or name in dictionary:
            continue
        closure.add(name)
        stack.extend(graph[name])
    for name in sorted(closure):
        body = bodies[name].partition(":=")[2]
        if called := [m for m in re.findall(r"(?<![\w.])\w+Inst\d*\.(\w+)", body) if m not in methods]:
            raise ValueError(f"{label} calls the dictionary methods {called} in {name}")
        for symbol in set(token.findall(body)) - dictionary - allowed - set(roots):
            if symbol in BOUNDARIES or symbol in REFUSED:
                raise ValueError(f"{label} reaches the site symbol {symbol} through {name}")
            if linked.get(symbol, ("",))[0] == "axiom":
                raise ValueError(f"{label} reaches the opaque symbol {symbol} through {name}")
    return graph


def check_site_functions(bodies):
    """The whole-function sites read only what their replies are allowed to depend on, from their one reader:
    `Store::size` (capacity and layout reads, read by `parse::check_one`) and `snapshot::pages::decoded_bytes`
    (layout, `String::capacity` and `BigUint::bits`, through the page records' `decoded_bytes` from
    `Cache::decode_page`). `page_cache::unlock` is the drop of its guard."""
    # A sealed stand-in's value is its `source` definition.
    graph = pure_closure(bodies, ["nbe.Store.size.source"], LAYOUT | CAPACITY, set(), "Store::size")
    readers = sorted(name for name, called in graph.items() if "nbe.Store.size" in called)
    if readers != ["parse.check_one"]:
        raise ValueError(f"Store::size has readers besides parse::check_one: {readers}")

    footprints = sorted(n for n in bodies if n.endswith("Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes")
                        or n == "snapshot.pages.Footprint.indirect_bytes.default")
    pure_closure(bodies, ["snapshot.pages.decoded_bytes.source", *footprints],
                 LAYOUT | {"core.mem.size_of_val", "alloc.string.String.capacity", "num_bigint.biguint.BigUint.bits"},
                 {"indirect_bytes"}, "decoded_bytes")
    wrappers = sorted(name for name, called in graph.items() if "snapshot.pages.decoded_bytes" in called)
    for name in wrappers:
        body = " ".join(bodies[name].partition(":=")[2].split())
        if not name.endswith(".Insts.Leap_kernelStoragePageRecord.decoded_bytes") or not re.fullmatch(
                r"do snapshot\.pages\.decoded_bytes (?:[\w.]+|\([\w. ]+\)) page", body):
            raise ValueError(f"{name} is not a page record's delegation to decoded_bytes: {body}")
    record_calls = sorted(name for name, body in bodies.items()
                          if re.search(r"(?<![\w.])\w+Inst\d*\.decoded_bytes(?![\w.])", body.partition(":=")[2]))
    if record_calls != ["storage.page_cache.Cache.decode_page"]:
        raise ValueError(f"PageRecord::decoded_bytes has callers besides Cache::decode_page: {record_calls}")

    # The write-back of `OnceLock::get_mut` is its borrow's end: `take_slot`, its one reader, applies the back
    # function exactly once on every returning arm, binds the result, and never returns the function itself.
    readers = sorted(n for n, b in bodies.items()
                     if re.search(r"(?<![\w.])std\.sync\.once_lock\.OnceLock\.get_mut(?![\w.])", b.partition(":=")[2]))
    if readers != ["storage.page_cache.take_slot"]:
        raise ValueError(f"OnceLock::get_mut has readers besides take_slot: {readers}")
    slot = bodies["storage.page_cache.take_slot"].partition(":=")[2]
    bound = re.search(r"let \(\w+, (\w+)\) ← std\.sync\.once_lock\.OnceLock\.get_mut \w+\n", slot)
    if not bound:
        raise ValueError("take_slot does not bind OnceLock::get_mut's back function")
    back = bound[1]
    arms = re.split(r"\n\s*\| (?:none|some \w+) =>", slot[bound.end():])
    if len(arms) != 3 or not arms[0].strip().startswith("match "):
        raise ValueError(f"take_slot does not match on OnceLock::get_mut's reply: {arms[0]!r}")
    for arm in arms[1:]:
        applied = re.findall(rf"^\s*let (\w+) := {back} (?:none|\(some \w+\))$", arm, re.M)
        if len(applied) != 1 or len(re.findall(rf"\b{back}\b", arm)) != 1:
            raise ValueError(f"take_slot does not apply {back} exactly once on an arm: {arm}")
        if not re.search(rf"\b{applied[0]}\b", arm.split(f"let {applied[0]} :=", 1)[1]):
            raise ValueError(f"take_slot drops the write-back {applied[0]}: {arm}")
        if any(back in line for line in arm.splitlines() if line.strip().startswith("ok ")):
            raise ValueError(f"take_slot returns {back}: {arm}")

    unlock = " ".join(bodies["storage.page_cache.unlock.source"].partition(":=")[2].split())
    if unlock != "do core.mem.drop guard" or "(guard : std.sync.poison.mutex.MutexGuard" not in bodies["storage.page_cache.unlock.source"]:
        raise ValueError(f"page_cache::unlock is not the drop of its guard: {unlock}")

def instructions(bodies):
    check_site_functions(bodies)
    with (ROOT / "inventory/m1-callsites.tsv").open() as f:
        edges = {(r["target"], r["caller"]) for r in csv.DictReader(f, delimiter="\t")}
    sites = []
    for target, label in BOUNDARIES.items():
        seen = set()
        for caller, body in bodies.items():
            uses = list(re.finditer(r"(?<![.\w])" + re.escape(target) + r"(?![.\w])", body))
            if not uses:
                continue
            # The compiler tables name mutually recursive groups and their
            # generated proofs; the source body identifies the instruction.
            identity = "Kernel." + caller
            for key in (identity, identity + ".mutual"):
                if (target, key) in edges:
                    seen.add(key)
            for i, use in enumerate(uses):
                parts = caller.split(".")
                tag = label + "_" + "_".join(parts)
                if len(uses) > 1:
                    tag += "_" + str(i)
                sites.append((tag, target, caller))
        expected = {c for t, c in edges if t == target and "._proof_" not in c}
        if seen != expected:
            raise ValueError(f"unmatched compiler edge for {target}: {expected ^ seen}")
    # A target called at several places without a callback dictionary is one site: its calls share one argument and
    # reply type, so a label per caller would carry no information.
    plain = {}
    for tag, target, caller in sites:
        if not callback_instances(target, caller, bodies[caller], bodies):
            plain.setdefault(target, []).append(tag)
    merged = {target for target, tags in plain.items() if len(tags) > 1}
    return [(BOUNDARIES[target], target, None) for target in sorted(merged)] + [
        site for site in sites if site[1] not in merged]


def top_split(text, sep):
    """Split at `sep` outside parentheses."""
    parts, depth, cur, i = [], 0, "", 0
    while i < len(text):
        c = text[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if depth == 0 and text.startswith(sep, i):
            parts.append(cur)
            cur, i = "", i + len(sep)
            continue
        cur += c
        i += 1
    return parts + [cur]


def unparen(text):
    """`text` without parentheses that enclose all of it."""
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        for i, c in enumerate(text):
            depth += c == "("
            depth -= c == ")"
            if depth == 0 and i < len(text) - 1:
                return text
        text = text[1:-1].strip()
    return text


def fnonce(bodies, inst):
    """The closure, argument and output types of a closure dictionary, applied to its arguments."""
    name, *applied = unparen(inst).split()
    header = " ".join(bodies[name].partition(":=")[0].split()[1:]).removeprefix(name).strip()
    binders, ty = split_binders_and_type(header)
    for value, param in zip(applied, re.findall(r"\((\w+) : [^)]*\)", binders)):
        bound = re.search(r"\{(\w+) : Type _\}", binders)
        target = " ".join(bodies[value].partition(":=")[0].split()[1:]).removeprefix(value)
        arg = re.search(r":\s*\S+\s+(\S+)\s*$", target)
        if not bound or not arg:
            raise ValueError(f"unresolved dictionary {inst}")
        ty = re.sub(rf"\b{bound[1]}\b", arg[1], ty)
    head, *args = [a for a in top_split(ty, " ") if a]
    if head != "core.ops.function.FnOnce" or len(args) != 3:
        raise ValueError(f"{inst} is not a FnOnce dictionary: {ty}")
    return [unparen(a) for a in args]


def split_signature(sig):
    parameters, ty = split_binders_and_type(sig)
    if parameters:
        raise ValueError(f"expected a monomorphic instruction: {sig}")
    parts = ty.split(" → ")
    if not parts[-1].startswith("Result "):
        raise ValueError(f"instruction does not return Result: {sig}")
    return parts[:-1], parts[-1].removeprefix("Result ")


def concrete_arguments(bodies, callee):
    """First dictionary argument at each concrete invocation of a generic caller."""
    uses = []
    for name, body in bodies.items():
        # Restrict to the RHS; the declaration header also names the callee.
        rhs = body.partition(":=")[2]
        for m in re.finditer(re.escape(callee) + r"(?![.\w])\s+(\S+)", rhs):
            inst = m[1]
            if inst not in bodies:
                raise ValueError(f"{name}: unresolved specialization of {callee}: {inst}")
            if inst not in uses:
                uses.append(inst)
    if not uses:
        raise ValueError(f"no concrete invocation of {callee}")
    return uses


def callback_instances(target, caller, body, bodies):
    if target == "parse.catch_worker":
        m = re.search(r"parse\.catch_worker\s+(?:\(([\w.]+)\s+(\w+)\)|([\w.]+))", body)
        if not m:
            raise ValueError(f"{caller}: unrecognized catch dictionary")
        if m[3] in bodies:
            return [("catch", m[3])]
        dictionary, parameter = m[1], m[2]
        if dictionary not in bodies or parameter != "RangesInst":
            raise ValueError(f"{caller}: unresolved catch dictionary {m[0]}")
        return [("catch", f"({dictionary} {inst})") for inst in concrete_arguments(bodies, caller)]
    return []


def pointwise_body(label, source, implementations, reads=(), *, program=False):
    """Elaborate the implementation type and control flow from the source declaration."""
    family = "body_impl%" if program else "host_impl% signature sourceCall"
    binders = [
        f"    ({arg} : {family} for {callee})"
        for callee, arg in implementations
    ]
    rules = [f"{callee} := {arg}" for callee, arg in implementations] + list(reads)
    print(f"\ndef {label}")
    for binder in binders:
        print(binder)
    print(f"    : {family} for {source} := by")
    print(f"  intros; unfold {source}")
    print("  derive_host_body [" + ",\n    ".join(rules) + "]")


def receive_loop(label, source, tag):
    """The iterator loses one element on every returning recursive branch."""
    print(f"""
def {label} : body_impl% for {source} := by
  intro iter
  generalize he : iter.val = xs
  induction xs generalizing iter with
  | nil =>
    intros
    rw [{source}, dispatchedNextNil iter he]
    simp only [bind_ok, uncurry_apply_pair]
    exact .lift _
  | cons d ds ih =>
    let tail := dispatchedTail iter he
    have hn := dispatchedNextCons iter he
    change alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some d, tail) at hn
    have recur := ih tail (dispatchedTail_val iter he)
    intros
    rw [{source}, hn]
    simp only [bind_ok, uncurry_apply_pair]
    derive_host_body [
      parse.checkers.Handle.wait := fun h =>
        BodyImplementation.read .{tag} h,
      {source} := recur]
""".rstrip())


def counted_worker_loop(label, source, args, changing):
    """Both loops visit each usize position below the fixed upper bound."""
    inputs = " ".join(args)
    carried = " ".join(changing)
    print(f"""
def {label} (checkOne : body_impl% for parse.check_one) :
    body_impl% for {source} := by
  intro {inputs}
  generalize he : stop.val - pos.val = remaining
  induction remaining using Nat.strongRecOn generalizing pos {carried} with
  | ind remaining ih =>
    rw [{source}]
    split
    · rename_i hlt
      change pos.val < stop.val at hlt
      have inc := Leap.Refinement.Models.usize_wrapping_succ_val pos hlt (by scalar_tac)
      have lt : stop.val - (pos.wrapping_add 1#usize).val < remaining := by omega
      have recur := fun {carried} =>
        ih _ lt {carried} (pos.wrapping_add 1#usize) rfl
      simp only [lift, bind_ok]
      derive_host_body [parse.check_one := checkOne, {source} := recur]
    · exact .lift _
""".rstrip())


def retry_loop(bodies, query):
    """Factor a complete pass, including the verifier call and its writeback on retry."""
    if query:
        stem = "query"
        loop = "parse.query.Input.query_loop"
        state = "parse.Input × nbe.Store"
        result = "core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic) × parse.Input"
        fixed = "(params : alloc.vec.Vec U32) (query : parse.query.Query) (n : Usize)"
        args = "params query n"
        mutable = "self"
        def source(first, store):
            return f"{loop} {first} params query n {store}"
        split = ["⟨t, takenTerms⟩", "v", "ck", "e", "⟨r, ck1⟩", "wanted", "⟨t1, store1⟩"]
        end = "ok (r, { self with t := t1 })"
        next_state = "({ self with t := t2 }, store2)"
        rules = [("parse.query.answer", "answer"), ("native.authorized", "authorize")]
        intros = "self params query n store"
    else:
        stem = "declaration"
        loop = "check.check_declaration_loop"
        state = "term.Terms × nbe.Store"
        result = "term.Terms × nbe.Store × core.result.Result Unit (error_ast.Error error.Diagnostic)"
        fixed = "(env1 : env.Environment) (context : synthetic.Context) (d : env.Decl) (value : Option U32) (thm : Bool) (limits1 : limits.Limits)"
        args = "env1 context d value thm limits1"
        mutable = "t"
        def source(first, store):
            return f"{loop} {first} env1 context {store} d value thm limits1"
        split = ["frozen", "b", "b1", "v", "en", "en1", "i", "en2", "budget", "⟨r, en3⟩", "r1", "wanted", "⟨t1, store1⟩"]
        end = "ok (t1, store1, r1)"
        next_state = "(t2, store2)"
        rules = [("limits.Budget.from", "budget"), ("check.check_typed", "checkTyped"), ("native.authorized", "authorize")]
        intros = "t env1 context store d value thm limits1"
    _, body = bodies[loop].split(":= do\n", 1)
    body = body.removesuffix("\npartial_fixpoint").replace("«theorem»", "thm")
    if body.count(end) != 1 or body.count(loop) != 1:
        raise ValueError(f"{loop}: unexpected return or retry")
    body = body.replace(end, "ok (Sum.inl " + end[3:] + ")")
    body = re.sub(re.escape(loop) + r"[^\n]*(?:\n      limits1)?$", f"ok (Sum.inr {next_state})", body)
    prefix = f"{stem}Pass {args}"
    def take(h, indent):
        for i, pattern in enumerate(split):
            print(f"{indent}obtain ⟨{pattern}, h{i}, {h}⟩ := bind_eq_ok {h}")
    hnames = ", ".join(f"h{i}" for i in range(len(split)))
    print(f"""
def {stem}Pass {fixed} (state : {state}) : Result (Sum ({result}) ({state})) := do
  let ({mutable}, store) := state
{body}

theorem {stem}Pass_returns {fixed} : ∀ {mutable} store out,
    {source(mutable, "store")} = ok out →
    repeatSource ({prefix}) ({mutable}, store) = ok out := by
  partial_induct {loop}
  intro loop ih {mutable} store out call""")
    take("call", "  ")
    print(f"""  rw [repeatSource, {stem}Pass]
  simp only [uncurry_apply_pair, {hnames}, bind_ok]
  cases wanted with
  | none => simpa only [uncurry_apply_pair, bind_ok] using call
  | some op =>
    obtain ⟨⟨hm, back⟩, readMap, call⟩ := bind_eq_ok call
    obtain ⟨⟨answer, resumed, updated⟩, verified, call⟩ := bind_eq_ok call
    simpa only [readMap, verified, uncurry_apply_pair, bind_ok] using ih _ _ _ call

theorem {stem}Pass_recovers {fixed} : ∀ (state : {state}) out,
    repeatSource ({prefix}) state = ok out →
    {source("state.1", "state.2")} = ok out := by
  partial_induct repeatSource
  intro loop ih state out call
  obtain ⟨{mutable}, store⟩ := state
  obtain ⟨action, taken, call⟩ := bind_eq_ok call
  unfold {stem}Pass at taken""")
    take("taken", "  ")
    print(f"""  rw [{loop}]
  simp only [uncurry_apply_pair, {hnames}, bind_ok]
  cases wanted with
  | none => cases Result.ok_injective taken; exact call
  | some op =>
    obtain ⟨⟨hm, back⟩, readMap, taken⟩ := bind_eq_ok taken
    obtain ⟨⟨answer, resumed, updated⟩, verified, taken⟩ := bind_eq_ok taken
    cases Result.ok_injective taken
    simp only [readMap, verified, uncurry_apply_pair, bind_ok]
    exact ih _ _ call
""".rstrip())
    print(f"\ndef {stem}Round")
    for decl, label in rules:
        print(f"    ({label} : body_impl% for {decl})")
    print(f"""    {fixed} (st : {state}) : BodyImplementation (({prefix}) st) := by
  obtain ⟨{mutable}, store⟩ := st
  unfold {stem}Pass
  dsimp only [uncurry_apply_pair]
  derive_host_body [{", ".join(f"{decl} := {label}" for decl, label in rules)}]
""".rstrip())
    print(f"\ndef {stem}Attempts")
    for decl, label in rules:
        print(f"    ({label} : body_impl% for {decl})")
    round_args = " ".join(label for _, label in rules)
    print(f"""    : body_impl% for {loop} := by
  intro {intros}
  exact BodyImplementation.iterate ({stem}Round {round_args} {args}) ({mutable}, store) (fun out =>
    ⟨{stem}Pass_returns {args} _ _ out, {stem}Pass_recovers {args} ({mutable}, store) out⟩)
""".rstrip())


def worker_round(bodies):
    loop = "parse.worker_loop_loop"
    _, body = bodies[loop].split(":= do\n", 1)
    body = body.removesuffix("\npartial_fixpoint")
    call = r"parse\.worker_loop_loop RangesInst jobs order (\w+) (\w+) env1 (\w+)\s+base (\{[^}]+\}) (\w+)"
    body, hits = re.subn(call, r"ok (Sum.inr (\1, \2, \3, \4, \5))", body)
    if hits != 1:
        raise ValueError(f"{loop}: expected one tail call")
    body, outs = re.subn(r"ok (\(terms1?, store1?, [^\n]+\))", r"ok (Sum.inl \1)", body)
    if outs != 2:
        raise ValueError(f"{loop}: expected two exits")
    print("""
abbrev Coverage := alloc.vec.Vec (Usize × Usize)
abbrev RangeState (R : Type) := R × term.Terms × nbe.Store × parse.Progress × Coverage
abbrev RangeResult (R : Type) := term.Terms × nbe.Store ×
  core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) × R × parse.Progress × Coverage

def rangeRound {R : Type} (RangesInst : parse.Ranges R) (jobs : Slice parse.Job)
    (order : Slice Usize) (env1 : env.Environment) (base : Usize × Usize) (state : RangeState R) :
    Result (Sum (RangeResult R) (RangeState R)) := do
  let (ranges, terms, store, progress, covered) := state""")
    print(body)
    print("""
theorem rangeRound_returns {R : Type} (inst : parse.Ranges R) (jobs : Slice parse.Job)
    (order : Slice Usize) (env : env.Environment) (base : Usize × Usize) :
    ∀ ranges terms store progress covered out,
      parse.worker_loop_loop inst jobs order ranges terms env store base progress covered = ok out →
      repeatSource (rangeRound inst jobs order env base) (ranges, terms, store, progress, covered) = ok out := by
  partial_induct parse.worker_loop_loop
  intro loop ih ranges terms store progress covered out h
  obtain ⟨⟨range, next⟩, got, h⟩ := bind_eq_ok h
  rw [repeatSource, rangeRound]
  simp only [uncurry_apply_pair, got, bind_ok]
  cases range with
  | none => simpa only [uncurry_apply_pair, bind_ok] using h
  | some pair =>
    obtain ⟨lo, hi⟩ := pair
    obtain ⟨idx, index, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨t, st, verdict⟩, cov, budget⟩, run, h⟩ := bind_eq_ok h
    obtain ⟨b, check, h⟩ := bind_eq_ok h
    simp only [index, run, check, bind_ok, uncurry_apply_pair]
    cases b with
    | true => simpa only [↓reduceIte, bind_ok] using h
    | false => simpa only [Bool.false_eq_true, ↓reduceIte, bind_ok] using ih _ _ _ _ _ _ h

theorem rangeRound_recovers {R : Type} (inst : parse.Ranges R) (jobs : Slice parse.Job)
    (order : Slice Usize) (env : env.Environment) (base : Usize × Usize) :
    ∀ (state : RangeState R) out,
      repeatSource (rangeRound inst jobs order env base) state = ok out →
      parse.worker_loop_loop inst jobs order state.1 state.2.1 env state.2.2.1 base
        state.2.2.2.1 state.2.2.2.2 = ok out := by
  partial_induct repeatSource
  intro loop ih state out h
  obtain ⟨ranges, terms, store, progress, covered⟩ := state
  obtain ⟨action, taken, h⟩ := bind_eq_ok h
  unfold rangeRound at taken
  obtain ⟨⟨range, next⟩, got, taken⟩ := bind_eq_ok taken
  rw [parse.worker_loop_loop]
  simp only [got, bind_ok, uncurry_apply_pair]
  cases range with
  | none => cases Result.ok_injective taken; exact h
  | some pair =>
    obtain ⟨lo, hi⟩ := pair
    obtain ⟨idx, index, taken⟩ := bind_eq_ok taken
    obtain ⟨⟨⟨t, st, verdict⟩, cov, budget⟩, run, taken⟩ := bind_eq_ok taken
    obtain ⟨b, check, taken⟩ := bind_eq_ok taken
    simp only [index, run, check, bind_ok, uncurry_apply_pair]
    cases b with
    | true => cases Result.ok_injective taken; exact h
    | false =>
      cases Result.ok_injective taken
      exact ih _ _ h
""".rstrip())

    print("""
def rangeLoopBody {R : Type} (inst : parse.Ranges R)
    (round : body_impl% for (rangeRound inst)) :
    body_impl% for (parse.worker_loop_loop inst) := by
  intro jobs order ranges terms env store base progress covered
  let body := round jobs order env base
  let state : RangeState R := (ranges, terms, store, progress, covered)
  exact BodyImplementation.iterate body state (fun out =>
    ⟨rangeRound_returns inst jobs order env base _ _ _ _ _ out,
      rangeRound_recovers inst jobs order env base state out⟩)
""".rstrip())
    for i, inst in enumerate(concrete_arguments(bodies, "parse.worker_entry")):
        name = inst.split(".")[1]
        if name not in ("Shared", "Cursor"):
            raise ValueError(f"unhandled worker range dictionary {inst}")
        rules = ["parse.check_positions := positionsBody (positionsLoop checkOne)"]
        if name == "Shared":
            rules.append(f"{inst}.next_range := nextRange")
        print(f"""
def {name.lower()}Round (checkOne : body_impl% for parse.check_one) :
    body_impl% for (rangeRound {inst}) := by
  intro jobs order env base state
  obtain ⟨ranges, t, store, progress, covered⟩ := state
  unfold rangeRound
  dsimp only [uncurry_apply_pair, {inst}]
  derive_host_body [{", ".join(rules)}]
""".rstrip())
        impl = f"rangeLoopBody {inst} ({name.lower()}Round checkOne)"
        callbacks = callback_instances("parse.catch_worker", "parse.worker_entry", bodies["parse.worker_entry"], bodies)
        dictionary = callbacks[i][1].removeprefix("(").split()[0]
        for src, label, parent in [("parse.worker_loop", "WorkerLoop", "parse.worker_loop_loop"),
                                  ("parse.worker_run", "WorkerRun", "parse.worker_loop"),
                                  (dictionary + ".call_once", "CatchClosure", "parse.worker_run")]:
            label = name.lower() + label
            print(f"""
def {label} (checkOne : body_impl% for parse.check_one) :
    body_impl% for ({src} {inst}) := by
  intros; unfold {src}
  derive_host_body [{parent} := {impl}]
""".rstrip())
            impl = label + " checkOne"



def page_record_kinds(bodies):
    """The page record element types of the image, imageless ones included: each `PageRecord` impl's constructor
    name, element type and dictionary, read from its `decoded_bytes`."""
    kinds = []
    suffix = ".Insts.Leap_kernelStoragePageRecord.decoded_bytes"
    for name in sorted(n for n in bodies if n.endswith(suffix)):
        prefix = name.removesuffix(".decoded_bytes")
        element = re.search(r"\(\w+ : Slice (.+?)\) :\s*Result", " ".join(bodies[name].split()))
        if not element:
            raise ValueError(f"{name}: no page argument")
        kinds.append((prefix.removesuffix(".Insts.Leap_kernelStoragePageRecord").rsplit(".", 1)[-1], element[1], prefix))
    if not kinds:
        raise ValueError("no PageRecord implementation in the image")
    if len({ctor for ctor, _, _ in kinds}) != len(kinds):
        raise ValueError(f"page record kinds share a name: {[ctor for ctor, _, _ in kinds]}")
    return kinds


def emit_page_record_kinds(bodies):
    """The page record kinds of the image, with their element types and records."""
    kinds = page_record_kinds(bodies)
    lines = ["inductive PageRecordKind where"]
    lines += [f"  | {ctor}" for ctor, _, _ in kinds]
    lines += ["", "abbrev PageRecordKind.Elem : PageRecordKind → Type"]
    lines += [f"  | .{ctor} => {element}" for ctor, element, _ in kinds]
    lines += ["", "def PageRecordKind.record : (k : PageRecordKind) → storage.PageRecord k.Elem"]
    lines += [f"  | .{ctor} => {prefix}" for ctor, _, prefix in kinds]
    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import Kernel

@[expose] public section
noncomputable section
open Aeneas Aeneas.Std Result Kernel
namespace Leap.Host.Generated

""" + "\n".join(lines) + "\n\nend Leap.Host.Generated")


def kind_definitions(bodies):
    """The two once-cell levels of the page cache and the mutex kinds."""
    lines = ["""/-- The page cache's two once-cell levels: a super-block of page slots, and a decoded page. -/
inductive OnceLockLevel where
  | super | page

abbrev OnceLockLevel.Value (k : PageRecordKind) : OnceLockLevel → Type
  | .super => Slice (std.sync.once_lock.OnceLock (Slice k.Elem))
  | .page => Slice k.Elem

/-- The initializer closure `Cache::get` passes at each level. -/
abbrev OnceLockLevel.Closure (k : PageRecordKind) : OnceLockLevel → Type
  | .super => storage.page_cache.Cache.get.closure k.Elem
  | .page => storage.page_cache.Cache.get.closure_1 k.Elem

def OnceLockLevel.init (k : PageRecordKind) :
    (l : OnceLockLevel) → core.ops.function.FnOnce (l.Closure k) Unit (l.Value k)
  | .super => storage.page_cache.Cache.get.closure.Insts.CoreOpsFunctionFnOnceTupleBoxSliceOnceLockBoxSlice k.record
  | .page => storage.page_cache.Cache.get.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSlice k.record

/-- A page cache's resident ledger, or a claim queue of the worker dispatch. -/
inductive MutexKind where
  | residents (k : PageRecordKind)
  | claimQueue

abbrev MutexKind.Value : MutexKind → Type
  | .residents k => storage.page_cache.Residents k.Elem
  | .claimQueue => Std.Usize × Std.Usize"""]
    return "\n".join(lines)

def emit_instructions(bodies, sites):
    signatures = dict(parse_template_decls(GEN / "FunsExternal_Template.lean")[0])
    types = (GEN / "Types.lean").read_text()
    handle = re.search(r"^structure parse.Dispatched where\s+handle : parse.checkers.Handle (.*?)\n  lease :", types, re.M | re.S)
    if not handle:
        raise ValueError("missing Dispatched.handle specialization")
    outcome = " ".join(handle[1].split())
    wait_binders, wait_type = split_binders_and_type(signatures["parse.checkers.Handle.wait"])
    if wait_binders != "{T : Type _}":
        raise ValueError("changed type parameters of Handle.wait")
    signatures["parse.checkers.Handle.wait"] = ": " + re.sub(r"\bT\b", outcome, wait_type)

    ctors, args, replies, calls = [], [], [], []
    for tag, target, caller in sites:
        callbacks = callback_instances(target, caller, bodies[caller], bodies) if caller else []
        if callbacks:
            # The site fixes the closure's dictionary: the argument is the closure's captures.
            for index, (kind, inst) in enumerate(callbacks):
                label = f"{tag}_{index}"
                closure, inputs, output = fnonce(bodies, inst)
                ctors.append("  | " + label)
                state, carried = top_split(inputs, " × ")
                result, back = top_split(output, " × ")
                if carried.strip() != back.strip():
                    raise ValueError(f"{inst}: catch closure does not return its carried state: {output}")
                args.append(f"  | .{label} => {state} × {carried} × {closure}")
                replies.append(f"  | .{label} => core.result.Result {result} Unit × {carried}")
                calls.append(f"  | .{label}, (s, o, f) => parse.catch_worker {inst} s o f")
            continue
        parameters, result = split_signature(signatures[target])
        ctors.append("  | " + tag)
        args.append(f"  | .{tag} => " + (" × ".join(parameters) or "Unit"))
        replies.append(f"  | .{tag} => {result}")
        names = [f"a{i}" for i in range(len(parameters))]
        pattern = ("(" + ", ".join(names) + ")" if len(names) > 1 else names[0] if names else "()")
        calls.append(f"  | .{tag}, {pattern} => " + " ".join([target, *names]))

    # The call sites the `exclusive` and `vecCapacity` sites cover.
    for caller, operation, receivers in (
        ("verified_exclusive.arc_exclusive_mut", "alloc.sync.Arc.get_mut", ["a"]),
        ("storage.Base.append", "alloc.vec.Vec.capacity", ["tail", "values"]),
    ):
        actual = re.findall(re.escape(operation) + r"\s+alloc\.alloc\.Global\s+(\w+)", bodies[caller])
        if actual != receivers:
            raise ValueError(f"{caller}: unexpected {operation} receivers: {actual}")
    ctors.append("  | exclusive (k : OpeningArc)")
    args.append("  | .exclusive k => alloc.sync.Arc k.Value")
    replies.append("  | .exclusive k => Option k.Value × (Option k.Value → alloc.sync.Arc k.Value)")
    calls.append("  | .exclusive _, arc => alloc.sync.Arc.get_mut alloc.alloc.Global arc")
    ctors.append("  | vecCapacity (k : ArenaVector)")
    args.append("  | .vecCapacity k => alloc.vec.Vec k.Element")
    replies.append("  | .vecCapacity _ => Std.Usize")
    calls.append("  | .vecCapacity _, v => alloc.vec.Vec.capacity alloc.alloc.Global v")

    # A pass records the token consumed by this invocation of Budget::from.
    # The source projection uses the captured token in the stamped budget.
    budget_callers = [name for name, body in bodies.items()
                      for _ in re.finditer(r"(?<![.\w])limits\.Budget\.from(?![.\w])", body.partition(":=")[2])]
    if budget_callers != ["check.check_declaration_loop"]:
        raise ValueError(f"unaccounted Budget::from sites: {budget_callers}")
    ctors.append("  | pass_check_check_declaration_loop")
    args.append("  | .pass_check_check_declaration_loop => limits.CancelToken")
    replies.append("  | .pass_check_check_declaration_loop => limits.CancelToken")
    calls.append("  | .pass_check_check_declaration_loop, token => ok token")

    # Capacity reads on the term store's hint maps and caches, and the two whole-function sites.
    fx = "rustc_hash.FxBuildHasher alloc.alloc.Global"
    for tag, key in (("hintTailCapacity", "Std.U32"), ("cacheCapacity", "Std.U128")):
        ctors.append(f"  | {tag}")
        args.append(f"  | .{tag} => std.collections.hash.map.HashMap {key} Std.U32 {fx}")
        replies.append(f"  | .{tag} => Std.Usize")
        calls.append(f"  | .{tag}, m => std.collections.hash.map.HashMap.capacity m")
    ctors.append("  | storeSize")
    args.append("  | .storeSize => nbe.Store")
    replies.append("  | .storeSize => Std.Usize")
    calls.append("  | .storeSize, s => nbe.Store.size s")
    ctors.append("  | decodedBytes (k : PageRecordKind)")
    args.append("  | .decodedBytes k => Slice k.Elem")
    replies.append("  | .decodedBytes _ => Std.Usize")
    calls.append("  | .decodedBytes k, page => k.record.decoded_bytes page")

    # The std synchronization cells of the page cache and the claim queues (host-interface.md, the generic rows).
    once = "std.sync.once_lock.OnceLock"
    mutex = "std.sync.poison.mutex"
    for ctor, arg, reply, call in (
        ("onceLockNew (k : PageRecordKind) (l : OnceLockLevel)", ".onceLockNew k l => Unit",
         f".onceLockNew k l => {once} (l.Value k)", f".onceLockNew k l, () => {once}.new (l.Value k)"),
        ("onceLockGetOrInit (k : PageRecordKind) (l : OnceLockLevel)",
         f".onceLockGetOrInit k l => {once} (l.Value k) × l.Closure k", ".onceLockGetOrInit k l => l.Value k",
         f".onceLockGetOrInit k l, (c, f) => {once}.get_or_init (l.init k) c f"),
        ("onceLockGetMut (k : PageRecordKind)", f".onceLockGetMut k => {once} (OnceLockLevel.super.Value k)",
         f".onceLockGetMut k => Option (OnceLockLevel.super.Value k) × "
         f"(Option (OnceLockLevel.super.Value k) → {once} (OnceLockLevel.super.Value k))",
         f".onceLockGetMut _, c => {once}.get_mut c"),
        ("onceLockGetMutBack (k : PageRecordKind)",
         f".onceLockGetMutBack k => (Option (OnceLockLevel.super.Value k) → {once} (OnceLockLevel.super.Value k)) × "
         "Option (OnceLockLevel.super.Value k)",
         f".onceLockGetMutBack k => {once} (OnceLockLevel.super.Value k)",
         ".onceLockGetMutBack _, (back, v) => ok (back v)"),
        ("onceLockTake (k : PageRecordKind)", f".onceLockTake k => {once} (OnceLockLevel.page.Value k)",
         f".onceLockTake k => Option (OnceLockLevel.page.Value k) × {once} (OnceLockLevel.page.Value k)",
         f".onceLockTake _, c => {once}.take c"),
        ("mutexNew (m : MutexKind)", ".mutexNew m => m.Value", f".mutexNew m => {mutex}.Mutex m.Value",
         f".mutexNew _, v => {mutex}.Mutex.new v"),
        ("mutexLock (m : MutexKind)", f".mutexLock m => {mutex}.Mutex m.Value",
         f".mutexLock m => core.result.Result ({mutex}.MutexGuard m.Value) "
         f"(std.sync.poison.PoisonError ({mutex}.MutexGuard m.Value))", f".mutexLock _, m => {mutex}.Mutex.lock m"),
        ("mutexUnlock (k : PageRecordKind)", f".mutexUnlock k => {mutex}.MutexGuard (storage.page_cache.Residents k.Elem)",
         ".mutexUnlock _ => Unit", ".mutexUnlock _, g => storage.page_cache.unlock g"),
    ):
        ctors.append("  | " + ctor)
        args.append("  | " + arg)
        replies.append("  | " + reply)
        calls.append("  | " + call)

    # The files the bootstrap snapshot is written through: the general std::fs rows, and `BufWriter`'s public
    # contract over a file (a pending buffer that its writes append to and its flushes empty into the file).
    err = "core.io.error.Error"
    pathbuf = "(Shared0T.Insts.CoreConvertAsRef std.path.PathBuf.Insts.CoreConvertAsRefPath)"
    path = "(Shared0T.Insts.CoreConvertAsRef std.path.Path.Insts.CoreConvertAsRefPath)"
    file = "std.fs.File"
    write, seek = f"{file}.Insts.CoreIoWriteWrite", f"{file}.Insts.CoreIoSeekSeek"
    buf = "alloc.io.buffered.bufwriter.BufWriter"
    bw = f"({buf} {file})"
    for ctor, arg, reply, call in (
        ("processId", "Unit", "Std.U32", "() => std.process.id"),
        # The path leads: a rule's leading binders of finite types range over their values, as site kinds do.
        ("fileOpen", "std.path.PathBuf × std.fs.OpenOptions", f"core.result.Result {file} {err}",
         f"(p, o) => std.fs.OpenOptions.open {pathbuf} o p"),
        ("fileSyncAll", file, f"core.result.Result Unit {err}", f"f => {file}.sync_all f"),
        ("fsRename", "std.path.PathBuf × std.path.Path", f"core.result.Result Unit {err}",
         f"(a, b) => std.fs.rename {pathbuf} {path} a b"),
        ("bufNew", f"Std.Usize × {file}", bw, f"(n, f) => {buf}.with_capacity {write} n f"),
        ("bufWriteAll", f"{bw} × Slice Std.U8", f"(core.result.Result Unit {err}) × {bw}",
         f"(w, b) => {buf}.Insts.CoreIoWriteWrite.write_all {write} w b"),
        ("bufFlush", bw, f"(core.result.Result Unit {err}) × {bw}", f"w => {buf}.Insts.CoreIoWriteWrite.flush {write} w"),
        ("bufSeek", f"{bw} × core.io.seek.SeekFrom", f"(core.result.Result Std.U64 {err}) × {bw}",
         f"(w, s) => {buf}.Insts.CoreIoSeekSeek.seek {write} {seek} w s"),
        ("bufStreamPosition", bw, f"(core.result.Result Std.U64 {err}) × {bw}",
         f"w => {buf}.Insts.CoreIoSeekSeek.stream_position {write} {seek} w"),
        ("bufIntoInner", bw, f"core.result.Result {file} (alloc.io.buffered.IntoInnerError {bw})",
         f"w => {buf}.into_inner {write} w"),
    ):
        ctors.append("  | " + ctor)
        args.append(f"  | .{ctor} => {arg}")
        replies.append(f"  | .{ctor} => {reply}")
        calls.append(f"  | .{ctor}, {call}")

    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import Kernel
public import LeapRefinement.Host.Recorded
public import LeapRefinement.Host.WorkerResources

@[expose] public section
noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
namespace Leap.Host.Generated

{kinds}

inductive Site where""".replace("{kinds}", kind_definitions(bodies)))
    print("\n".join(ctors))
    for name, body in (("Arg", args), ("Reply", replies)):
        print(f"\ndef {name} : Site → Type\n" + "\n".join(body))
    print("\nabbrev signature : Signature := ⟨Site, Arg, Reply⟩")
    print("\ndef sourceCall : (k : Site) → Arg k → Result (Reply k)\n" + "\n".join(calls))

    print("\nend Leap.Host.Generated")


def main():
    check_inputs()
    bodies = declarations()
    sites = instructions(bodies)
    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.Host.BodyComposition
public import LeapRefinement.Host.Repeat
public import LeapRefinement.Models.Host
public meta import LeapRefinement.Host.Derive
public meta import LeapRefinement.Host.Refused

@[expose] public section
noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host.Occurrence
namespace Leap.Host.Generated""")
    print("""
def exclusiveBody (k : OpeningArc) (arc : alloc.sync.Arc k.Value) :
    BodyImplementation (verified_exclusive.arc_exclusive_mut arc) := by
  unfold verified_exclusive.arc_exclusive_mut
  derive_host_body [alloc.sync.Arc.get_mut := BodyImplementation.read (.exclusive k) arc]

def baseAppendBody (k : ArenaVector) (base : storage.Base k.Element) (tail : alloc.vec.Vec k.Element) :
    BodyImplementation (storage.Base.append base tail) := by
  unfold storage.Base.append
  derive_host_body [alloc.vec.Vec.capacity := BodyImplementation.read (.tailCapacity k) tail,
    alloc.vec.Vec.capacity := BodyImplementation.read (.baseCapacity k)]
""".rstrip())
    print("""
def levelInsertBody : body_impl% for
    (verified_interner.Interner.insert (V := Std.U32) level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone) := by
  intros; unfold verified_interner.Interner.insert
  derive_host_body [verified_exclusive.arc_exclusive_mut := exclusiveBody .levelInterner]
""".rstrip())
    for name, source, rules in [
        ("levelInternBody", "verified_level_store.intern", [("verified_interner.Interner.insert", "levelInsertBody")]),
        ("universeLevelBody", "term.Universes.level", [("verified_level_store.intern", "levelInternBody")]),
        ("universeDefaultBody", "term.Universes.Insts.CoreDefaultDefault.default", [("term.Universes.level", "universeLevelBody")]),
        ("termsDefaultBody", "term.Terms.Insts.CoreDefaultDefault.default",
         [("term.Universes.Insts.CoreDefaultDefault.default", "universeDefaultBody")]),
        ("termsNewBody", "term.Terms.new", [("term.Terms.Insts.CoreDefaultDefault.default", "termsDefaultBody")]),
        ("storeDefaultBody", "nbe.Store.Insts.CoreDefaultDefault.default",
         [("term.Universes.Insts.CoreDefaultDefault.default", "universeDefaultBody")]),
        ("inputNewBody", "parse.Input.new",
         [("term.Terms.new", "termsNewBody"), ("nbe.Store.Insts.CoreDefaultDefault.default", "storeDefaultBody")]),
    ]:
        pointwise_body(name, source, [], [f"{callee} := {impl}" for callee, impl in rules], program=True)

    print("\ndef inputNewCore threads := (inputNewBody threads).implementation")

    for kind, arc in (("level", "levelBase"), ("name", "nameBase"), ("nameKey", "nameKeyBase")):
        print(f"""
def {kind}ArenaFreezeBody : body_impl% for (@verified_arena.Arena.freeze (ArenaVector.Element .{kind})) := by
  intros; unfold verified_arena.Arena.freeze
  derive_host_body [verified_exclusive.arc_exclusive_mut := exclusiveBody .{arc},
    storage.Base.append := baseAppendBody .{kind}]
""".rstrip())
    pointwise_body("universeFreezeBody", "term.Universes.freeze", [],
                   ["verified_arena.Arena.freeze := levelArenaFreezeBody"], program=True)
    pointwise_body("termsFreezeBody", "term.Terms.freeze", [],
                   ["term.Universes.freeze := universeFreezeBody"], program=True)
    pointwise_body("envBeginBody", "env.Environment.begin_transaction", [], [
        "verified_arena.Arena.freeze := nameArenaFreezeBody", "verified_arena.Arena.freeze := nameKeyArenaFreezeBody",
        "verified_exclusive.arc_exclusive_mut := exclusiveBody .declMap",
        "verified_exclusive.arc_exclusive_mut := exclusiveBody .nameMap",
    ], program=True)
    pointwise_body("afterFlushBody", "parse.transaction.Input.checkpoint_after_flush", [], [
        "term.Terms.freeze := termsFreezeBody", "env.Environment.begin_transaction := envBeginBody",
    ], program=True)

    caller = "parse.Shared.Insts.Leap_kernelParseRanges.next_range"
    tag, = [tag for tag, target, c in sites if c == caller and target == "parse.claim_range"]
    pointwise_body("nextRange", caller, [], [
        f"parse.claim_range := fun queues worker => BodyImplementation.read .{tag} (queues, worker)"
    ], program=True)

    checkpoint = "parse.transaction.Input.checkpoint"
    tag, = [tag for tag, target, c in sites if c == checkpoint and target == "parse.transaction.next_checkpoint"]
    head, body = bodies[checkpoint].split(":= do\n", 1)
    deps = """(flush : ∀ i, Implementation (σ := signature) sourceCall (parse.Input.flush i))
  (afterFlush : ∀ i owner, Implementation (σ := signature) sourceCall
    (parse.transaction.Input.checkpoint_after_flush i owner))"""
    head = head.replace("def " + checkpoint, "def checkpointEquation\n  " + deps)
    head = head.replace("Result ((", "Equation (σ := signature) sourceCall ((", 1)
    for pattern, replacement in (
        (r"parse\.Input\.flush (\w+)", r"(flush \1).equation"),
        (r"parse\.transaction\.next_checkpoint (\w+)", rf"Equation.read (σ := signature) .{tag} \1"),
        (r"parse\.transaction\.Input\.checkpoint_after_flush (\w+) (\w+)", r"(afterFlush \1 \2).equation"),
    ):
        body, count = re.subn(pattern, replacement, body)
        if count != 1:
            raise ValueError(f"unmatched checkpoint instruction: {pattern}")
    print("\n" + head + ":= do\n" + body)
    print(f"""
theorem checkpoint_factors
    {deps} (i : parse.Input) :
    Factors (σ := signature) sourceCall ({checkpoint} i) (checkpointEquation flush afterFlush i).core := by
  have eq : (checkpointEquation flush afterFlush i).source = {checkpoint} i := by
    change Std.bind (parse.Input.flush i) _ = Std.bind (parse.Input.flush i) _
    congr 1
    funext x
    obtain ⟨r, j⟩ := x
    cases r <;> rfl
  exact eq ▸ (checkpointEquation flush afterFlush i).factors

""".rstrip())

    print("""
theorem dispatchedNextNil (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
    (he : iter.val = []) : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none, iter) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i hd tl hh
    cases he.symm.trans hh

def dispatchedTail (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
    {d ds} (he : iter.val = d :: ds) : alloc.vec.into_iter.IntoIter parse.Dispatched :=
  alloc.vec.Vec.from ds (by
    have h := iter.property
    rw [he] at h
    exact Nat.le_trans (Nat.le_succ ds.length) h)

theorem dispatchedTail_val (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
    {d ds} (he : iter.val = d :: ds) : (dispatchedTail iter he).val = ds := by
  simp [dispatchedTail, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]

theorem dispatchedNextCons (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
    {d ds} (he : iter.val = d :: ds) :
    alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some d, dispatchedTail iter he) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i hh
    cases he.symm.trans hh
  · rename_i hd tl hh
    obtain ⟨rfl, rfl⟩ := List.cons.inj (he.symm.trans hh)
    rfl
""".rstrip())

    drop = "parse.Input.Insts.CoreOpsDropDrop.drop_loop"
    tag, = [tag for tag, target, c in sites if c == drop and target == "parse.checkers.Handle.wait"]
    head, body = bodies[drop].split(":= do\n", 1)
    head = head.replace("def " + drop, "def dropWaitLoop").replace(": Result Unit", "(q : Cursor signature) : Result (Unit × Cursor signature)")
    body = body.replace("ok ()", "ok ((), q)").replace(
        "let _ ← parse.checkers.Handle.wait dispatched.handle",
        f"let (_, rest) ← takeReply (σ := signature) .{tag} dispatched.handle q",
    ).replace(f"{drop} iter1", "dropWaitLoop iter1 rest")
    print("\n" + head + ":= do\n" + body)
    print(f"""
theorem dropWaitLoop_factors (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) :
    Factors (σ := signature) sourceCall ({drop} iter) (dropWaitLoop iter) := by
  generalize he : iter.val = xs
  induction xs generalizing iter with
  | nil =>
    have hn := dispatchedNextNil iter he
    have hs : {drop} iter = ok () := by
      rw [{drop}]; simp [hn]
    have hc : dropWaitLoop iter = liftCore (σ := signature) (ok ()) := by
      funext q
      rw [dropWaitLoop]; simp [hn, liftCore]
    rw [hs, hc]
    exact .liftCore _
  | cons d ds ih =>
    let tail := dispatchedTail iter he
    have hn := dispatchedNextCons iter he
    change alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some d, tail) at hn
    have hs : {drop} iter = (parse.checkers.Handle.wait d.handle >>= fun _ => {drop} tail) := by
      rw [{drop}]; simp [hn]; rfl
    have hc : dropWaitLoop iter =
        bindCore (takeReply (σ := signature) .{tag} d.handle) (fun _ => dropWaitLoop tail) := by
      funext q
      rw [dropWaitLoop]; simp [hn, bindCore]
    rw [hs, hc]
    exact (Factors.takeReply (σ := signature) (call := sourceCall) .{tag} d.handle).bind
      (fun _ => ih tail (dispatchedTail_val iter he))

""".rstrip())
    for name, source in [("abandonedReceives", "parse.Input.join_abandoned_loop"),
                         ("batchReceives", "parse.Input.settle_batch_loop")]:
        tag, = [t for t, target, c in sites if c == source and target == "parse.checkers.Handle.wait"]
        receive_loop(name, source, tag)

    counted_worker_loop("positionsLoop", "parse.check_positions_loop",
                        "jobs order t env store covered base budget stop pos".split(),
                        "t store covered budget".split())
    counted_worker_loop("recheckLoop", "parse.recheck_run_loop",
                        "state t store batch stop base progress pos".split(),
                        "t store batch progress".split())
    pointwise_body("recheckRun", "parse.recheck_run", [
        ("parse.recheck_run_loop", "loop"),
    ], program=True)
    [(kind, recheck_inst)] = callback_instances("parse.catch_worker", "parse.Input.recheck",
                                                bodies["parse.Input.recheck"], bodies)
    if kind != "catch":
        raise ValueError("unexpected recheck callback")
    pointwise_body("recheckCatchClosure", recheck_inst + ".call_once", [
        ("parse.recheck_run", "recheck"),
    ], program=True)
    retry_loop(bodies, query=False)
    retry_loop(bodies, query=True)
    pointwise_body("checkDeclarationBody", "check.check_declaration", [
        ("check.check_declaration_loop", "attempts"),
    ], program=True)
    pointwise_body("validatedBody", "parse.check_validated", [
        ("parse.validate_worker_signature", "validate"), ("check.check_declaration", "declaration"),
    ], program=True)
    pointwise_body("checkJobBody", "parse.check_job", [("parse.check_validated", "validated")], program=True)
    pointwise_body("checkOneBody", "parse.check_one", [("parse.check_job", "job")], program=True)
    print("""
/-- Budget creation at the actual attempt; all other budget fields come from the captured limits. -/
def passBudget (lim : limits.Limits) :
    BodyImplementation (limits.Budget.from lim) := by
  let pass := (BodyImplementation.read .pass_check_check_declaration_loop lim.cancel).bind
    (fun token => .lift (limits.Budget.from { lim with cancel := token }))
  have source : (sourceCall .pass_check_check_declaration_loop lim.cancel >>= fun token =>
      limits.Budget.from { lim with cancel := token }) = limits.Budget.from lim := by
    exact bind_ok lim.cancel (fun (t : limits.CancelToken) => limits.Budget.from { lim with cancel := t })
  exact ⟨⟨pass.implementation.core, source ▸ pass.implementation.factors⟩, pass.body, pass.agrees⟩

def declarationLoopProgram := declarationAttempts passBudget
  (fun en d value thm => .lift (check.check_typed en d value thm))
  (fun t env ctx vs n => .lift (native.authorized t env ctx vs n))

def checkOneProgram :=
  checkOneBody (checkJobBody (validatedBody
    (fun t env ctx d => .lift (parse.validate_worker_signature t env ctx d))
    (checkDeclarationBody declarationLoopProgram)))

def queryLoopProgram := queryAttempts
  (fun ck query n => .lift (parse.query.answer ck query n))
  (fun t env ctx vs n => .lift (native.authorized t env ctx vs n))

""".rstrip())
    pointwise_body("positionsBody", "parse.check_positions", [
        ("parse.check_positions_loop", "positions"),
    ], program=True)
    worker_round(bodies)

    print("""
def sharedWorkerCallback := sharedCatchClosure checkOneProgram

def cursorWorkerCallback := cursorCatchClosure checkOneProgram

def recheckCallback := recheckCatchClosure (recheckRun (recheckLoop checkOneProgram))
""".rstrip())

    for target, leaf in [("parse.Input.recheck", "recheckBody"), ("parse.worker_entry", "workerBody")]:
        tag, = [t for t, seam, c in sites if c == target and seam == "parse.catch_worker"]
        specs = callback_instances("parse.catch_worker", target, bodies[target], bodies)
        for index, (_, dictionary) in enumerate(specs):
            name = leaf
            callee = target
            if target == "parse.worker_entry":
                ranges = concrete_arguments(bodies, target)[index]
                callee = f"({target} {ranges})"
                name += f"_{index}"
            catch_tag = f"{tag}_{index}"
            rule = (f"parse.catch_worker := fun (s : _) (o : _) (f : _) => "
                    f"BodyImplementation.read .{catch_tag} "
                    f"({dictionary}, s, o, f)")
            print(f"\ndef {name} : body_impl% for {callee} := by")
            print(f"  intros; unfold {target}")
            print(f"  derive_host_body [{rule}]")
    pointwise_body("settleBody", "parse.Input.settle_batch", [], [
        "parse.Input.settle_batch_loop := batchReceives",
        "parse.Input.recheck := recheckBody",
    ], program=True)
    pointwise_body("finishBody", "parse.Input.finish", [("parse.Input.settle_batch", "settle")], program=True)
    pointwise_body("submitBody", "parse.Input.submit", [
        ("parse.Input.finish", "finish"),
        ("parse.Input.submit_jobs", "jobs"),
    ], program=True)
    pointwise_body("flushCallbackBody",
        "parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once",
        [("parse.Input.finish", "finish")], program=True)
    pointwise_body("flushContinuationBody", "core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure", [
        ("parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once", "callback"),
    ], program=True)
    pointwise_body("flushBody", "parse.Input.flush", [
        ("parse.Input.submit", "submit"),
        ("core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure", "cont"),
    ], program=True)
    pointwise_body("joinAbandonedBody", "parse.Input.join_abandoned", [], [
        "parse.Input.join_abandoned_loop := abandonedReceives",
    ], program=True)
    pointwise_body("dropBody", "parse.Input.Insts.CoreOpsDropDrop.drop", [("parse.Input.finish", "finish")], [
        "parse.Input.Insts.CoreOpsDropDrop.drop_loop := fun iter => "
        "(⟨dropWaitLoop iter, dropWaitLoop_factors iter⟩ : Implementation (σ := signature) sourceCall _)"
    ])
    dispatch = "parse.Input.dispatch"
    loop = dispatch + "_loop"
    tag, = [t for t, target, c in sites if c == loop and target == "parse.checkers.run"]
    dictionaries = re.findall(r"(?<![.\w])parse\.Input\.dispatch\s+([.\w]+)\s+([.\w]+)",
                              bodies["parse.Input.submit_jobs"])
    if [once for once, _ in dictionaries] != concrete_arguments(bodies, dispatch):
        raise ValueError("unaccounted dispatch specialization")
    print("""
theorem dispatchRangeReturns (iter : core.ops.range.Range Usize) :
    ∃ picked, core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok picked := by
  have hs := core.iter.range.IteratorRange.next_UScalar_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hs
  cases h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter using Result.cases with
  | ret v => exact ⟨v, rfl⟩
  | vis i k => rw [h] at hs; simp at hs
  | div => rw [h] at hs; simp at hs

theorem dispatchRangeShrinks {iter rest : core.ops.range.Range Usize} {worker : Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some worker, rest)) :
    rest.end.val - rest.start.val < iter.end.val - iter.start.val := by
  have hs := core.iter.range.IteratorRange.next_UScalar_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hs
  rw [h, WP.spec_ok] at hs
  obtain ⟨step, endEq⟩ := hs
  split at step
  · rw [step.2, endEq]; omega
  · cases step.1
""".rstrip())
    for i, (once, make) in enumerate(dictionaries):
        print(f"""
def dispatchLoop_{i} : body_impl% for ({loop} {once} {make}) := by
  intro iter
  generalize he : iter.end.val - iter.start.val = count
  induction count using Nat.strongRecOn generalizing iter with
  | ind count ih =>
    intros
    rw [{loop}]
    cases hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter using Result.cases with
    | vis e k =>
      exfalso
      obtain ⟨_, eq⟩ := dispatchRangeReturns iter
      exact False.elim (vis_not_ok (hn.symm.trans eq))
    | div =>
      exfalso
      obtain ⟨_, eq⟩ := dispatchRangeReturns iter
      exact False.elim (div_not_ok (hn.symm.trans eq))
    | ret picked =>
      obtain ⟨o, rest⟩ := picked
      cases o with
      | none => exact .lift _
      | some worker =>
        have lt := dispatchRangeShrinks hn
        rw [he] at lt
        have recur := ih _ lt rest rfl
        simp only [bind_ok, uncurry_apply_pair]
        derive_host_body [parse.checkers.run := fun f =>
          BodyImplementation.read .{tag}_{i} ({once}, f),
          {loop} := recur, parse.Input.join_abandoned := joinAbandonedBody]

def dispatch_{i} : body_impl% for ({dispatch} {once} {make}) := by
  intros; unfold {dispatch}
  derive_host_body [{loop} := dispatchLoop_{i}]
""".rstrip())
    pointwise_body("submitJobsBody", "parse.Input.submit_jobs", [], [
        f"{dispatch} := dispatch_{i}" for i in range(len(dictionaries))
    ], program=True)
    install_tag, = [t for t, target, _ in sites if target == "limits.Limits.declaring"]
    pointwise_body("installBody", "parse.Input.install", [("parse.Input.submit", "submit")], [
        f"limits.Limits.declaring := BodyImplementation.read .{install_tag} ()"
    ], program=True)
    print("""
def finishProgram := finishBody settleBody

def finishCore (i : parse.Input) := (finishProgram i).implementation

def submitProgram := submitBody finishProgram submitJobsBody

def submitCore (i : parse.Input) (budget : Usize) := (submitProgram i budget).implementation

def flushProgram := flushBody submitProgram (flushContinuationBody (flushCallbackBody finishProgram))

def flushCore (i : parse.Input) := (flushProgram i).implementation

def checkpointCore (i : parse.Input) :=
  checkpointEquation flushCore (fun j owner => (afterFlushBody j owner).implementation) i

theorem checkpointCore_factors (i : parse.Input) :
    Factors (σ := signature) sourceCall (parse.transaction.Input.checkpoint i) (checkpointCore i).core :=
  checkpoint_factors _ _ i
""".rstrip())
    print("\ndef installProgram := installBody submitProgram")
    parents = [
        ("parse.Input.declaration", "declarationCore"),
        ("parse.Input.typed_theorem", "typedTheoremCore"),
        ("declaration.Input.declare_inner", "declareInnerCore"),
        ("declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once",
         "declareCallbackCore"),
        ("core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1", "declareContinuationCore"),
        ("declaration.Input.declare", "declareCore"),
        ("parse.query.Input.query", "queryCore"),
        ("parse.query.Input.infer_under", "inferCore"),
        ("parse.query.Input.whnf_under", "whnfCore"),
        ("parse.query.Input.is_def_eq_under", "defEqCore"),
        ("parse.transaction.Input.commit_checkpoint", "commitCore"),
        ("parse.transaction.Input.rollback", "rollbackCore"),
    ]
    programs = {
        "parse.Input.install": "installProgram",
        "parse.query.Input.query_loop": "queryLoopProgram",
        "parse.Input.flush": "flushProgram",
        "parse.Input.finish": "finishProgram",
        "parse.Input.submit": "submitProgram",
    }
    exported = {
        "declareCore": "i d", "commitCore": "i token", "rollbackCore": "i token",
        "whnfCore": "i params e n", "inferCore": "i params e n",
        "defEqCore": "i params a b n",
    }
    for callee, label in parents:
        references = set(re.findall(r"[\w.]+", bodies[callee].partition(":=")[2]))
        rules = [f"{dependency} := {impl}" for dependency, impl in programs.items() if dependency in references]
        if not rules:
            raise ValueError(f"{callee}: no affected callee in the stamped body")
        name = label.removesuffix("Core") + "Program"
        pointwise_body(name, callee, [], rules, program=True)
        programs[callee] = name
        if label in exported:
            args = exported[label]
            print(f"\ndef {label} : host_impl% signature sourceCall for {callee} :="
                  f"\n  fun {args} => ({name} {args}).implementation")
    for i, (once, _) in enumerate(dictionaries):
        entry = once + ".call_once"
        [ranges] = re.findall(r"parse\.worker_entry\s+([.\w]+)", bodies[entry])
        j = concrete_arguments(bodies, "parse.worker_entry").index(ranges)
        pointwise_body(f"runClosureProgram_{i}", entry, [], [f"parse.worker_entry := workerBody_{j}"], program=True)
        print(f"\ndef runClosure_{i} (capture : {once.split('.Insts.')[0]}) (arg : Unit) := "
              f"(runClosureProgram_{i} capture arg).implementation")
    print(refusal([]))
    print("\nend Leap.Host.Generated")


def emit_rules():
    """One read rule per site constructor, at its kind binders, from the generated `sourceCall` table. A rule is indexed
    by the source call it implements, so this is a specification module: the cores built from its rules name only
    their bodies."""
    text = (ROOT / "src/LeapRefinement/Host/Instructions.lean").read_text()
    site = text.split("inductive Site where\n", 1)[1].split("\n\n", 1)[0]
    binders = {m[1]: m[2].strip() for m in re.finditer(r"^  \| (\w+)(.*)$", site, re.M)}
    calls = text.split("def sourceCall : (k : Site) → Arg k → Result (Reply k)\n", 1)[1].split("\n\n", 1)[0]
    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.Host.BodyComposition
public meta import LeapRefinement.Host.ReadCheck

@[expose] public section
noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated Leap.Host.Occurrence
namespace Leap.Host.Generated.Rule""")
    for m in re.finditer(r"^  \| \.(\w+)((?: \w+)*), (\(\)|\([\w, ]+\)|\w+) => (.+)$", calls, re.M):
        ctor, _, pattern, rhs = m.groups()
        if ctor == "pass_check_check_declaration_loop":
            continue
        params = binders[ctor]
        kinds = " ".join(re.findall(r"\((\w+) :", params))
        site_expr = f"(.{ctor} {kinds})" if kinds else f".{ctor}"
        if pattern in kinds.split():
            rhs = re.sub(rf"\b{pattern}\b", "x", rhs)
            pattern = "x"
        if ctor == "onceLockGetMutBack":
            # The write-back applies the back function the `onceLockGetMut` reply handed out.
            value = "Option (OnceLockLevel.super.Value k)"
            print(f"\ndef {ctor} {params} (back : {value} → std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))"
                  f" (v : {value}) :\n    BodyImplementation ({rhs}) :=\n"
                  f"  BodyImplementation.read {site_expr} (back, v)")
        elif pattern == "()":
            print(f"\ndef {ctor} {params} : BodyImplementation ({rhs}) :=\n  BodyImplementation.read {site_expr} ()")
        elif pattern.startswith("("):
            vs = " ".join(v.strip() for v in pattern[1:-1].split(","))
            print(f"\ndef {ctor} {params} : ∀ {vs}, BodyImplementation ({rhs}) :=\n"
                  f"  fun {vs} => BodyImplementation.read {site_expr} {pattern}")
        else:
            print(f"\ndef {ctor} {params} ({pattern} : Arg {site_expr}) : BodyImplementation ({rhs}) :=\n"
                  f"  BodyImplementation.read {site_expr} {pattern}")
    print("\nend Leap.Host.Generated.Rule")
    # The write-back's reply is the back function an `onceLockGetMut` reply handed out, confined by the core check.
    print("\ncheck_host_rules Generated within @id Leap.Host.Generated.Site\n\ncheck_site_heads Generated except [Leap.Host.Generated.Site.onceLockGetMutBack]")


# The entry points of the multi-module ABI (`m6EntryCode`): module views, module artifacts, the bootstrap snapshot, and
# freezing and thawing an input.
MODULE_ENTRIES = [
    "parse.Input.new_root",
    "parse.views.Input.name_native_module",
    "parse.views.Input.enter_root_view",
    "parse.artifact.Input.begin_module_artifact",
    "parse.artifact.io.Input.commit_module_artifact",
    "parse.artifact.Input.rollback_module_artifact",
    "parse.artifact.io.Input.import_module_artifact",
    "snapshot.write_bootstrap",
    "snapshot.load_bootstrap_mapped",
    "snapshot.load_bootstrap_mapped_root",
    "snapshot.thaw.freeze",
    "snapshot.thaw.thaw",
]


def site_reaching(bodies):
    """The functions on `Call` paths that reach a host site, below the whole-function sites, and the call graph."""
    graph = callees(bodies)
    calls = (ROOT / "src/LeapRefinement/EndStatement/Calls.lean").read_text()
    # The work the checking pool runs (`workerEntryCode`) is called only by the opaque pool.
    roots = sorted(n for n in set(re.findall(r"Kernel\.([\w.]+)", calls)) | {"parse.Work.run"} | set(MODULE_ENTRIES)
                   if n in bodies)
    barrier = {"nbe.Store.size", "snapshot.pages.decoded_bytes", "storage.page_cache.unlock"}
    reach, stack = set(), list(roots)
    while stack:
        n = stack.pop()
        if n in reach:
            continue
        reach.add(n)
        if n not in barrier and not n.endswith(".Insts.Leap_kernelStoragePageRecord.decoded_bytes"):
            stack.extend(graph[n])
    token = re.compile(r"(?<![\w.])([A-Za-z_][\w.«»]*)")
    symbols = set(BOUNDARIES) | REFUSED | {"limits.Budget.from"}
    direct = {n for n in reach if set(token.findall(bodies[n].partition(":=")[2])) & symbols
              or re.search(r"Inst\d*\.decoded_bytes", bodies[n].partition(":=")[2])}
    callers = {}
    for a, bs in graph.items():
        for b in bs:
            callers.setdefault(b, set()).add(a)
    up, stack = set(), list(direct)
    while stack:
        n = stack.pop()
        if n in up:
            continue
        up.add(n)
        stack.extend(callers.get(n, ()))
    wrappers = {n for n in reach if n.endswith(".Insts.Leap_kernelStoragePageRecord.decoded_bytes")}
    return (up & reach) - barrier - wrappers, graph


def generic(body):
    """A function with type or dictionary binders: its bodies are derived per instance where it is called."""
    return bool(re.search(r"[{(]\w+ : Type|\(\w*Inst\d* :", body.partition(":=")[0]))


def computes(body):
    """A function returning a `Result`, not a dictionary or a constant."""
    _, ty = split_binders_and_type(" ".join(body.partition(":=")[0].split()[2:]))
    return ty.split(" → ")[-1].startswith("Result ")


# The Aeneas library's `partial_fixpoint`s a body derives through (`Vec::from_iter`'s `iterToList`) are not exposed by
# their module: the derivation modules import its private scope to unfold them and realize their equations.
LIBRARY_FIXPOINTS = "import all Aeneas.Std.Alloc.Vec.IntoIter"


def emit_bodies(out):
    """`derive_host_bodies` over the monomorphic site-reaching functions, one core module per chunk of a topological
    layer, importing the modules of the monomorphic functions its functions reach through generic ones; and beside
    each, a recovery module with `derive_host_recovers` over the same functions."""
    check_inputs()
    bodies = declarations()
    reaching, graph = site_reaching(bodies)
    mono = {n for n in reaching if not generic(bodies[n]) and computes(bodies[n])}
    deps = {}
    def mono_deps(n):
        found, stack, seen = set(), list(graph[n]), set()
        while stack:
            c = stack.pop()
            if c in seen or c not in reaching:
                continue
            seen.add(c)
            if c in mono:
                found.add(c)
            else:
                stack.extend(graph[c])
        return found - {n}
    for n in mono:
        deps[n] = mono_deps(n)
    # Strongly connected groups are one unit: a mutual block's members are derived together.
    index, low, onstack, stack, comp, counter = {}, {}, set(), [], {}, [0]
    sys.setrecursionlimit(100000)
    def strong(v):
        index[v] = low[v] = counter[0]; counter[0] += 1; stack.append(v); onstack.add(v)
        for w in deps[v]:
            if w not in index:
                strong(w); low[v] = min(low[v], low[w])
            elif w in onstack:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            group = []
            while True:
                w = stack.pop(); onstack.discard(w); group.append(w)
                if w == v:
                    break
            for w in group:
                comp[w] = v
    for v in sorted(mono):
        if v not in index:
            strong(v)
    layer = {}
    def depth(v):
        if v in layer:
            return layer[v]
        layer[v] = 0
        layer[v] = 1 + max((depth(comp[d]) for d in deps_of[v]), default=-1)
        return layer[v]
    groups = {}
    for v in mono:
        groups.setdefault(comp[v], set()).add(v)
    deps_of = {g: {comp[d] for v in members for d in deps[v]} - {g} for g, members in groups.items()}
    for g in sorted(groups):
        depth(g)
    chunk = 12
    modules, module_of = [], {}
    for d in range(max(layer.values()) + 1):
        level = sorted(g for g in groups if layer[g] == d)
        for i in range(0, len(level), chunk):
            name = f"L{d:03d}_{i // chunk}"
            modules.append((name, level[i:i + chunk]))
            for g in level[i:i + chunk]:
                module_of[g] = name
    recovers = out.parent / "Recovers"
    for d in (out, recovers):
        d.mkdir(parents=True, exist_ok=True)
        for old in d.glob("L*.lean"):
            old.unlink()
    refused = "[" + ", ".join(sorted(REFUSED)) + "]"
    header = ["-- Generated by kernel/verification/aeneas/gen-host-graph.py.", "module", ""]
    options = ["", "@[expose] public section", "noncomputable section", "open Aeneas Aeneas.Std Result Kernel", "",
               "set_option maxHeartbeats 0 in",
               "-- Deriving a body unfolds its whole source and every instance it reaches.",
               "set_option maxRecDepth 100000 in"]
    for name, gs in modules:
        imports = sorted({module_of[d] for g in gs for d in deps_of[g]} - {name})
        functions = "  " + " ".join(f"Kernel.{f}" for f in sorted(v for g in gs for v in groups[g]))
        core = header + ["public import LeapRefinement.Host.Generated.Rules",
                         "public import LeapRefinement.Host.Generated.Equations"]
        core += [f"public import LeapRefinement.Host.Generated.Bodies.{m}" for m in imports]
        core += [LIBRARY_FIXPOINTS, "public meta import LeapRefinement.Host.DeriveBodies",
                 "public meta import LeapRefinement.Host.Refused"]
        core += options + [f"derive_host_bodies Generated {refused}", functions]
        (out / f"{name}.lean").write_text("\n".join(core) + "\n" + core_gates() + "\n")
        spec = header + [f"public import LeapRefinement.Host.Generated.Bodies.{name}"]
        spec += [f"public import LeapRefinement.Host.Generated.Recovers.{m}" for m in imports]
        spec += [LIBRARY_FIXPOINTS, "public meta import LeapRefinement.Host.DeriveBodies",
                 "public meta import LeapRefinement.Host.ReadCheck"]
        spec += options + [f"derive_host_recovers Generated {refused}", functions, "", "set_option maxHeartbeats 0 in",
                           "-- The walk is linear in the module's recoveries, which the nbe block makes large.",
                           "check_host_reads Generated"]
        (recovers / f"{name}.lean").write_text("\n".join(spec) + "\n")
    (out.parent / "Equations.lean").write_text("\n".join(header + [
        "public import Kernel", LIBRARY_FIXPOINTS, "public meta import LeapRefinement.Host.DeriveBodies", "",
        "/-! The unfolding equations of the kernel's `partial_fixpoint`s, realized once for every core module. -/", "",
        "realize_unfold_equations"]) + "\n")
    for d, what in ((out, "Bodies"), (recovers, "Recovers")):
        (d.parent / f"{what}.lean").write_text("\n".join(header +
            [f"public import LeapRefinement.Host.Generated.{what}.{name}" for name, _ in modules]) + "\n")
    print(f"{len(mono)} monomorphic site-reaching functions in {len(groups)} groups, {len(modules)} modules, "
          f"{max(layer.values()) + 1} layers", file=sys.stderr)
    emit_site_code(header, options, refused)
    emit_unreached(header, bodies)


# The opaque in-house declarations no statement root reaches (`unused-opaque.tsv`, which check-opaque-sources.py also
# reads), and the pinned ones that the statement does not use either: the cancellation flag's static, the declaring
# limits' thread-local and the token's `Clone`, which only unused code reaches.
UNUSED_TABLE = [line.split("\t") for line in (Path(__file__).resolve().parent / "unused-opaque.tsv")
                .read_text().splitlines() if line and not line.startswith("#")]
UNUSED = [lean for _, _, lean in UNUSED_TABLE] + [
    "limits.NEVER", "limits.DECLARING", "limits.CancelToken.Insts.CoreCloneClone.clone"]


def rust_segments(path):
    """A Rust item path's segments: split at the `::` outside `{…}`, `<…>` and `[…]`."""
    out, depth, current, i = [], 0, "", 0
    while i < len(path):
        if depth == 0 and path.startswith("::", i):
            out.append(current)
            current, i = "", i + 2
            continue
        ch = path[i]
        if ch in "{<[":
            depth += 1
        elif ch in "}]" or (ch == ">" and not current.endswith("-")):
            depth -= 1
        current += ch
        i += 1
    return out + [current]


def segments_match(segments, pattern):
    """Whether a path's segments are the pattern's, `{impl}` matching one impl or instance segment."""
    return len(segments) == len(pattern) and all(
        p == s or (p == "{impl}" and s[:1] in "{<") for s, p in zip(segments, pattern))


def template_axioms(template):
    """The external template's axioms with the Rust path in the documentation of their own declaration block."""
    out = []
    for block in template.split("\n/-- ")[1:]:
        head, _, rest = block.partition("\n")
        declared = re.search(r"^(\w+)\s+(\S+)", rest, re.M)
        if head.startswith("[") and declared and declared[1] == "axiom":
            out.append((rust_segments(head[1:].rstrip(":").rstrip("]")), declared[2]))
    return out


def unused_table_error(table, axioms):
    """Why `table` does not match the translated axioms row for row, or None: each row's pattern names exactly one
    axiom, the row's Lean name; and every axiom of a row's family (its pattern without a trailing `{impl}`, and below it)
    is some row's."""
    listed = {lean for _, _, lean in table}
    for _, path, lean in table:
        pattern = rust_segments(path)
        named = [name for segments, name in axioms if segments_match(segments, pattern)]
        if named != [lean]:
            return f"the row {path} names {lean}, but the template translates {named} there"
        base = pattern[:-1] if pattern[-1] == "{impl}" else pattern
        for segments, name in axioms:
            if segments_match(segments[:len(base)], base) and name not in listed:
                return f"{name} translates {'::'.join(segments)}, under the unused {path}, but unused-opaque.tsv lacks it"
    return None


def check_unused_table():
    """The unused table against the external template, with its two controls: a family member the table lacks, and a
    wrong Lean name on an impl row, are each refused."""
    template = (GEN / "FunsExternal_Template.lean").read_text()
    axioms = template_axioms(template)
    # Every axiom is read with its documentation: a block the reader skips would hide a declaration from the table.
    declared = len(re.findall(r"^axiom\s", template, re.M))
    if len(axioms) != declared:
        raise ValueError(f"the template has {declared} axioms, but {len(axioms)} documented ones were read")
    error = unused_table_error(UNUSED_TABLE, axioms)
    if error:
        raise ValueError(error)
    without_closure = [row for row in UNUSED_TABLE if row[2] != "ingest.blocksT0read_innerclosure"]
    if "lacks it" not in (unused_table_error(without_closure, axioms) or ""):
        raise ValueError("the unused table's check accepts a table without the block reader's instance")
    renamed = [[k, p, "parse.Input.fast_line_other" if l == "parse.Input.fast_lines_block" else l]
               for k, p, l in UNUSED_TABLE]
    if "names parse.Input.fast_line_other" not in (unused_table_error(renamed, axioms) or ""):
        raise ValueError("the unused table's check accepts a wrong Lean name on an impl row")


def session_sources():
    """The kernel functions `sessionEntryCode` dispatches the session calls to: each arm's derived core or lifted
    entry function."""
    text = (ROOT / "src/LeapRefinement/Host/SessionProgram.lean").read_text()
    code = text[text.index("noncomputable def sessionEntryCode"):text.index("theorem sessionEntry_eval_iff")]
    cores = set(re.findall(r"Leap\.Host\.Generated\.Body\.Kernel\.([\w.]+?)(?:\.recovers)?\s", code))
    lifted = set(re.findall(r"Body\.lift \((?:Kernel\.)?([\w.]+)", code))
    if not cores or not lifted:
        raise ValueError("sessionEntryCode dispatches to no derived core or no lifted entry function")
    return cores | lifted


def emit_unreached(header, bodies):
    """`unreached` from the statement's entries: the session dispatch, the worker program and the module dispatch as
    Lean constants, and the kernel functions they run (every function `sessionEntryCode` dispatches to, the pool's
    work and the module entries), each of which must be a generated function. A control root reaches one item."""
    check_unused_table()
    roots = sorted(session_sources() | {"parse.Work.run"} | set(MODULE_ENTRIES))
    missing = [n for n in roots if n not in bodies]
    if missing:
        raise ValueError(f"statement roots that are no generated function: {missing}")
    dispatches = ["Leap.EndStatement.sessionEntryCode", "Leap.Host.Occurrence.workerEntryCode",
                  "Leap.EndStatement.armEquation"]
    # The opaque items are FunsExternal's, which declares them at the root.
    unused = ", ".join(UNUSED)
    (ROOT / "src/LeapRefinement/Host/Unreached.lean").write_text("\n".join(header + [
        "public import LeapRefinement.Host.SessionProgram", "public import LeapRefinement.Host.WorkerProgram",
        "public import LeapRefinement.Host.Boundary", "public meta import LeapRefinement.Host.Refused",
        "public meta import LeapRefinement.Host.ReadCheck", "",
        "/-! The opaque in-house items the statement does not use: no constant the statement's entries reach names one. -/",
        "", f"unreached [{unused}] from [{', '.join(dispatches + [f'Kernel.{n}' for n in roots])}]", "",
        "-- A root that reaches one: the export-text reader's line loop calls the fast path.",
        "fails_closed \"reaches the unused parse.Input.fast_lines_block\"",
        f"unreached [{unused}] from [Kernel.parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared6SliceU8ResultTupleErrorDiagnostic.call_mut_loop]", "",
        "-- The reader's own instance of the block reader, a separate declaration from `ingest.blocks`.",
        "fails_closed \"reaches the unused ingest.blocksT0read_innerclosure\"",
        "unreached [ingest.blocksT0read_innerclosure] from [Kernel.parse.Input.read_inner]"]) + "\n")
    # The multi-module dispatch lives downstream of the host library, in the layered proofs.
    (ROOT / "layered/Layered/Stateful/M6Unreached.lean").write_text("\n".join([
        "-- Generated by kernel/verification/aeneas/gen-host-graph.py.",
        "import Layered.Stateful.DagHost", "import LeapRefinement.Host.Refused", "",
        "/-! The opaque in-house items the multi-module dispatch `m6EntryCode` does not use, as `Host/Unreached` checks",
        "them for the session, worker and arm dispatches. -/", "",
        "set_option maxHeartbeats 0 in", "-- The closure runs through the whole multi-module dispatch.",
        f"unreached [{unused}] from [Layered.Stateful.m6EntryCode]"]) + "\n")


# The closures a body-executing site runs: the two worker loops' `catch_worker` closures, at the ranges instance each
# worker loop passes. The recheck closure and the work closures are monomorphic and have cores of their own.
WORKER_RUN = ("parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTuple"
              "ResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize")
RECHECK_RUN = "parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore"


def emit_site_code(header, options, refused):
    """The code every site runs (`siteEntryCode`): the cores of the closures body-executing sites call, derived from
    monomorphic wrappers (`SiteSources`), in a core and a recovery module of their own."""
    kinds = re.findall(r"^  \| (\w+)$", (ROOT / "src/LeapRefinement/Host/PageRecordKind.lean").read_text()
                       .split("inductive PageRecordKind where\n", 1)[1].split("\n\n", 1)[0], re.M)
    levels = ("super", "page")
    # Each worker loop's catch site, by the ranges its state is over.
    instructions = (ROOT / "src/LeapRefinement/Host/Instructions.lean").read_text()
    CATCH_WORKERS = dict(re.findall(r"^  \| \.(catchWorker_parse_worker_entry_\d+) => \(parse\.WorkerState parse\.(\w+)\) ×",
                                    instructions, re.M))
    if sorted(CATCH_WORKERS.values()) != ["Cursor", "Shared"]:
        raise ValueError(f"unexpected worker catch sites: {CATCH_WORKERS}")
    wrappers = [f"catchWorker{ranges}" for ranges in CATCH_WORKERS.values()]
    wrappers += [f"onceLockInit_{k}_{l}" for k in kinds for l in levels]
    sources = header + ["public import LeapRefinement.Host.Instructions", "",
        "/-! Monomorphic wrappers of the closures the body-executing sites run, so that each has a derived core. -/", "",
        "@[expose] public section", "noncomputable section", "open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated",
        "namespace SiteSource"]
    for ranges in CATCH_WORKERS.values():
        sources += ["", f"/-- The `catch_worker` closure of the worker loop over `parse.{ranges}` ranges. -/",
                    f"def catchWorker{ranges} (s : parse.WorkerState parse.{ranges}) (o : parse.Progress) (f : Unit) :=",
                    f"  ({WORKER_RUN} parse.{ranges}.Insts.Leap_kernelParseRanges).call_once f (s, o)"]
    # Each initializer at its concrete instance: `OnceLockLevel.init` covers both levels, and the page level's decode
    # reaches the page cache's unlock.
    records = dict(re.findall(r"^  \| \.(\w+) => (\S+)$", (ROOT / "src/LeapRefinement/Host/PageRecordKind.lean").read_text()
                              .split("def PageRecordKind.record", 1)[1].split("\n\n", 1)[0], re.M))
    closures = dict(re.findall(r"^  \| \.(\w+) => (\S+) k\.record$", (ROOT / "src/LeapRefinement/Host/Instructions.lean")
                               .read_text().split("def OnceLockLevel.init", 1)[1].split("\n\n", 1)[0], re.M))
    for k in kinds:
        for l in levels:
            sources += ["", f"/-- The `{l}`-level initializer of a `{k}` page cache. -/",
                        f"def onceLockInit_{k}_{l} (f : OnceLockLevel.Closure .{k} .{l}) : Result (OnceLockLevel.Value .{k} .{l}) :=",
                        f"  ({closures[l]} {records[k]}).call_once f ()"]
    sources += ["", "end SiteSource"]
    (ROOT / "src/LeapRefinement/Host/SiteSources.lean").write_text("\n".join(sources) + "\n")
    functions = "  " + " ".join(f"SiteSource.{w}" for w in wrappers)
    core = header + ["public import LeapRefinement.Host.Generated.Bodies", "public import LeapRefinement.Host.SiteSources",
                     LIBRARY_FIXPOINTS, "public meta import LeapRefinement.Host.DeriveBodies",
                     "public meta import LeapRefinement.Host.Refused"]
    core += options + [f"derive_host_bodies Generated {refused}", functions]
    out = ROOT / "src/LeapRefinement/Host/Generated"
    (out / "Bodies/Sites.lean").write_text("\n".join(core) + "\n" + core_gates() + "\n")
    spec = header + ["public import LeapRefinement.Host.Generated.Bodies.Sites",
                     "public import LeapRefinement.Host.Generated.Recovers", LIBRARY_FIXPOINTS,
                     "public meta import LeapRefinement.Host.DeriveBodies", "public meta import LeapRefinement.Host.ReadCheck"]
    spec += options + [f"derive_host_recovers Generated {refused}", functions, "", "set_option maxHeartbeats 0 in",
                       "-- The walk is linear in the module's recoveries.", "check_host_reads Generated"]
    (out / "Recovers/Sites.lean").write_text("\n".join(spec) + "\n")
    body = "Leap.Host.Generated.Body.SiteSource"
    init = "\n".join(f"  | .{k}, .{l}, f => {body}.onceLockInit_{k}_{l} f" for k in kinds for l in levels)
    catch = "\n".join(f"  | .{site}, (s, o, f) =>\n    ⟨_, Body.bind ({body}.catchWorker{ranges} s o f) "
                      f"(fun r => Body.lift (ok (.Ok r.1, r.2))), id⟩" for site, ranges in CATCH_WORKERS.items())
    (ROOT / "src/LeapRefinement/Host/SiteCode.lean").write_text("\n".join(header) + f"""
public import LeapRefinement.Host.Generated.Recovers.Sites
public import LeapRefinement.Host.DrawHistory
public meta import LeapRefinement.Host.Refused

/-!
# The code of every site

`siteEntryCode k a` is what an activation entered at site `k` runs:
* a checkpoint draw consumes its own counter observation (`drawEntryCode`);
* `declaring` and `pass_check`, resource leaves, read their own reply on return;
* a `catch_worker` site runs its worker closure's core and returns its result as `Ok` (a caught panic returns without
  consulting the code);
* a `OnceLock::get_or_init` site runs its initializer closure's core;
* every other site is a host primitive: it finishes without reading, and only its cell row constrains its reply.
-/

@[expose] public section
noncomputable section
namespace Leap.Host.Occurrence

open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated

/-- The core of a page cache's initializer closure at each kind and level. -/
def onceLockInitCode : (k : PageRecordKind) → (l : OnceLockLevel) → l.Closure k → Body (l.Value k)
{init}

/-- A resource leaf's code: it reads its own reply when it returns. -/
def leafEntryCode {{A : ABI}} (k : Site) (a : Arg k) : EntryCode (Entry.site (A := A) k a) :=
  ⟨Unit, ⟨Bool, false, fun f => if f then .done () else .read k a (fun _ => true)⟩, fun _ => ()⟩

/-- A host primitive's code: it finishes without reading. -/
def primitiveEntryCode {{A : ABI}} (k : Site) (a : Arg k) : EntryCode (Entry.site (A := A) k a) :=
  ⟨Unit, ⟨Unit, (), fun _ => .done ()⟩, fun _ => ()⟩

/-- The code an activation entered at site `k` with argument `a` runs. -/
def siteEntryCode {{A : ABI}} : (k : Site) → (a : Arg k) → EntryCode (Entry.site (A := A) k a)
  | .draw_parse_transaction_Input_checkpoint, a => drawEntryCode a
  | .declaring_parse_Input_install, a => leafEntryCode _ a
  | .pass_check_check_declaration_loop, a => leafEntryCode _ a
{catch}
  | .catchWorker_parse_Input_recheck_0, (s, o, f) =>
    ⟨_, Body.bind (Leap.Host.Generated.Body.Kernel.{RECHECK_RUN}.call_once f (s, o))
      (fun r => Body.lift (ok (.Ok r.1, r.2))), id⟩
  | .onceLockGetOrInit k l, (_, f) => ⟨_, onceLockInitCode k l f, id⟩
  | k, a => primitiveEntryCode k a

/-- The sites whose code runs a body: the `catch_worker` closures, the `OnceLock` initializers and the checkpoint
draw. -/
def bodySite : Site → Bool
  | .catchWorker_parse_worker_entry_0 | .catchWorker_parse_worker_entry_1 | .catchWorker_parse_Input_recheck_0
  | .onceLockGetOrInit .. | .draw_parse_transaction_Input_checkpoint => true
  | _ => false

/-- Every other site's code finishes on its return's inputs with any reply. -/
theorem siteEntryCode_finished {{A : ABI}} (k : Site) (a : Arg k) (v : Reply k) (t : Nat) (hk : bodySite k = false) :
    FinishedFrom (siteEntryCode (A := A) k a).body (.running (siteEntryCode (A := A) k a).body.entry)
      (returnInputs ⟨k, a, v, t⟩) ((siteEntryCode (A := A) k a).pack v) := by
  cases k <;> simp only [bodySite, Bool.true_eq_false] at hk <;> first
    | exact ⟨(), .stop _, rfl⟩
    | exact ⟨true, .enter rfl (.leave rfl (.stop _)), rfl⟩
{refusal([])}

end Leap.Host.Occurrence
""")


def live_pattern(pattern, variables, rhs):
    used = set(re.findall(r"[\w']+", rhs))
    return re.sub(r"[\w']+", lambda m: "_" if m[0] in variables and m[0] not in used else m[0], pattern)


def emit_boundary():
    """Split the existential witnesses and returning equation of each StepGraph arm."""
    check_inputs()
    calls = (ROOT / "src/LeapRefinement/EndStatement/Calls.lean").read_text()
    graph = calls.split("def StepGraph ", 1)[1].split("\n/-!", 1)[0]
    entry = re.compile(r"^  \| ⟨\.(\w+)([^,]*), pre, ret, post, (obs|_)⟩ =>\n", re.M)
    arms = list(entry.finditer(graph))
    input_ty = "Kernel.parse.Input"
    cp_ty = "Kernel.parse.transaction.Checkpoint"
    pair_ty = f"{input_ty} × {input_ty}"
    # The functions with a derived core: every site-reaching monomorphic function the body modules list.
    derived = set()
    for module in sorted((ROOT / "src/LeapRefinement/Host/Generated/Bodies").glob("L*.lean")):
        listed = re.search(r"^derive_host_bodies Generated \[.*?\]\n(.*?)\n", module.read_text(), re.M | re.S)
        derived |= set(listed[1].split())
    # An arm calling `op.run` takes one equation per operation, so each operation's function gets its own core.
    operations = {}
    for kind in ("InspectOp", "ViewCallOp"):
        run = calls.split(f"noncomputable def {kind}.run ", 1)[1].split("\n\n", 1)[0]
        operations[kind] = re.findall(r"^  \| (\.\w+[^=]*?) => (.+)$", run, re.M)
    witnesses, frames, equations, checks = [], [], [], []
    for i, match in enumerate(arms):
        arm, args, obs = match.groups()
        pat = "." + arm + args
        arg_names = args.split()
        bound = "s.toUTF8.size ≤ Usize.max" if arm == "strName" else (
            "params.length ≤ Usize.max" if arm in ("inferUnder", "whnfUnder", "defEqUnder") else None)
        first = "inp'" if arm == "newInput" else "inp"
        fields, ty = [first], input_ty
        if arm not in ("newInput", "inspect"):
            fields, ty = ["inp", "inp'"], pair_ty
        if arm == "checkpoint":
            fields.append("rawRet")
            ty += f" × (core.result.Result {cp_ty} KernelError)"
        if arm in ("commitCp", "rollbackCp"):
            fields.append("cp")
            ty += f" × {cp_ty}"
        pack = "⟨" + ", ".join(fields) + "⟩" if len(fields) > 1 else first
        if bound:
            proof = "hs" if arm == "strName" else "hp"
            ty = f"Subtype (fun _ : {ty} => {bound})"
            pack = f"⟨{pack}, {proof}⟩"
            fields.append(proof)
        wpat = " ".join(x if x in re.findall(r"\w+", bound or "") else "_" for x in arg_names)
        witnesses.append(f"  | .{arm} {wpat} => {ty}")
        block = graph[match.end():arms[i + 1].start() if i + 1 < len(arms) else len(graph)].strip()
        binders, content = re.split(r",\s*(?=Kernel\.|pre\.)", block, maxsplit=1)
        content = "      " + content
        if not binders.startswith("∃ "):
            raise ValueError(f"{arm}: missing witness")
        eq = re.search(r"^ +((?:Kernel\.|op\.run)[^\n]+) = Result\.ok (.+) ∧\n", content, re.M)
        if not eq:
            raise ValueError(f"{arm}: missing entry result")
        prefix, suffix = content[:eq.start()], content[eq.end():].strip()
        original, output = eq[1], eq[2]
        variables = set(arg_names + fields + ["pre", "post", "ret", "obs"])
        if original.startswith("op.run "):
            if original != "op.run inp" or arg_names[-1] != "op":
                raise ValueError(f"{arm}: unexpected operation call {original}")
            kind = re.search(r"\(op : (\w+)\)", calls[calls.index(f"  | {arm} "):].split("\n", 1)[0])[1]
            cases = [(" ".join(arg_names[:-1] + [f"({op})"]), run, op.split()[1:]) for op, run in operations[kind]]
        else:
            cases = [(" ".join(arg_names), original, [])]
        for case_args, case_original, op_names in cases:
            args_only = case_original.partition(" ")[2]
            function = case_original.split()[0]
            if function in derived:
                core = f"Leap.Host.Generated.Body.{function}"
                body = f"(BodyImplementation.mk ({core} {args_only}) ({core}.recovers {args_only})).implementation"
            else:
                body = f"Implementation.lift (σ := signature) (call := sourceCall) ({case_original})"
            rhs = f"⟨_, {output}, {case_original}, {body}⟩"
            case_pat = "." + arm + (" " + case_args if case_args else "")
            equation_pattern = live_pattern(f"⟨{case_pat}, _, ret, _, _⟩, {pack}", variables | set(op_names), rhs)
            equations.append(f"  | {equation_pattern} =>\n    {rhs}")
        frame = (prefix + "      " + suffix).strip()
        frame_pattern = live_pattern(f"⟨{pat}, pre, ret, post, {obs}⟩, {pack}", variables, frame)
        frames.append(f"  | {frame_pattern} =>\n    {frame}")
        before = [f"h{n}" for n in range(prefix.count(" ∧\n"))]
        old = ", ".join(fields + before + ["eq", "rest"])
        rebuilt = ", ".join(before + ["rest"])
        kept = f"⟨{rebuilt}⟩" if before else "rest"
        steps = (f"apply and_congr_right; intro _\nconstructor\n"
                 f"· rintro ⟨{old}⟩\n  exact ⟨{pack}, {kept}, eq⟩\n"
                 f"· rintro ⟨{pack}, {kept}, eq⟩\n  exact ⟨{old}⟩")
        if len(cases) > 1:
            steps = "cases op\nall_goals\n" + textwrap.indent(steps, "  ")
            checks.append(f"  | {arm} {' '.join(['_'] * (len(arg_names) - 1))} op =>\n" + textwrap.indent(steps, "    "))
        else:
            checks.append(f"  | {arm} =>\n" + textwrap.indent(steps, "    "))
    print("""-- Generated by kernel/verification/aeneas/gen-host-graph.py.
module

public import LeapRefinement.EndStatement.Calls
public import LeapRefinement.Host.Generated.Recovers
public meta import LeapRefinement.Host.Refused

@[expose] public section
noncomputable section
namespace Leap.EndStatement

open Aeneas Aeneas.Std Leap.Host Leap.Host.Generated Leap.Host.Occurrence

def ArmWitness : Call → Type""")
    print("\n".join(witnesses))
    print("\ndef RetainedFrame : (ev : CallEvent) → ArmWitness ev.call → Prop")
    print("\n".join(frames))
    print("""
structure ArmEquation where
  Return : Type
  value : Return
  original : Result Return
  body : Implementation (σ := signature) sourceCall original

def armEquation : (ev : CallEvent) → ArmWitness ev.call → ArmEquation""")
    print("\n".join(equations))
    print("""
def SourceEq (ev : CallEvent) (w : ArmWitness ev.call) : Prop :=
  let arm := armEquation ev w
  arm.original = Result.ok arm.value

def BodyEq (ev : CallEvent) (w : ArmWitness ev.call) (received : Cursor signature) : Prop :=
  let arm := armEquation ev w
  arm.body.core received = Result.ok (arm.value, [])

theorem stepGraph_iff_retained (st : HostState) (ev : CallEvent) :
    StepGraph st ev ↔ HostFrameBetween st ev.hostObs ev.pre ∧
      ∃ w : ArmWitness ev.call, RetainedFrame ev w ∧ SourceEq ev w := by
  obtain ⟨call, pre, ret, post, obs⟩ := ev
  cases call with""")
    print("\n".join(checks))
    print("""
/-- A body run whose replies are the stand-ins' answers recovers the source's return. -/
theorem sourceEq_of_bodyEq (ev : CallEvent) (w : ArmWitness ev.call) (received : Cursor signature)
    (hm : Matches sourceCall received) (h : BodyEq ev w received) : SourceEq ev w := by
  let arm := armEquation ev w
  obtain ⟨used, eq, recover⟩ := arm.body.recovers received arm.value [] h
  exact recover fun r hr => hm r (by rw [eq, List.append_nil]; exact hr)""".rstrip())
    # The Boundary does not open `Kernel`: the kernel's own refused functions take their namespace.
    funs = (GEN / "Funs.lean").read_text()
    qualified = ["Kernel." + n if re.search(r"^def " + re.escape(n) + r"\b", funs, re.M) else n for n in refused_present()]
    print("\nrefuse_in_arms [" + ", ".join(qualified) + "] at armEquation")
    print("\nend Leap.EndStatement")


if __name__ == "__main__":
    if sys.argv[1:] == ["boundary"]:
        emit_boundary()
    elif sys.argv[1:] == ["pagekinds"]:
        check_inputs()
        emit_page_record_kinds(declarations())
    elif sys.argv[1:] == ["bodies"]:
        emit_bodies(ROOT / "src/LeapRefinement/Host/Generated/Bodies")
    elif sys.argv[1:] == ["rules"]:
        emit_rules()
    elif sys.argv[1:] == ["instructions"]:
        check_inputs()
        bodies = declarations()
        emit_instructions(bodies, instructions(bodies))
    elif not sys.argv[1:]:
        main()
    else:
        sys.exit("usage: gen-host-graph.py [boundary|bodies|instructions|pagekinds|rules]")
