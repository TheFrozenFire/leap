#!/usr/bin/env python3
"""Refuse a kernel that violates the staging-lock uniqueness, file-site confinement, or unwind drop-order invariants.

Usage: check-staging-lock.py ELABORATED.llbc

On the drop-elaborated MIR (`--mir elaborated`):
1. Unique staging mutex (`Mutex<()>`): every call to `std::sync::poison::mutex::Mutex::new` whose payload type is `()`
   or a type variable occurs only inside `leap_kernel::snapshot::STAGING_LOCK`.
2. Production file-site confinement:
   * `std::fs::OpenOptions::open` occurs only in `leap_kernel::snapshot::{impl}::create`;
   * `std::fs::rename` occurs only in `leap_kernel::snapshot::{impl}::rename`;
   * `std::fs::remove_file` occurs only in `leap_kernel::snapshot::{impl}::discard` and `::drop`.
3. Unwind and normal drop ordering:
   * In `write_staged`, on every path (normal or unwind), no `Staged` drop precedes a `BufWriter` or `File` drop.
   * In `write_bootstrap`, `write_staged` and `Staged::rename` occur strictly between `STAGING_LOCK.lock()` and
     `storage::page_cache::unlock(guard)`, and on every path (normal or unwind), no `MutexGuard` drop precedes a
     `Staged`, `BufWriter`, or `File` drop.
4. Lexeme pinning: `STAGING_LOCK` and `write_bootstrap` read the exact reviewed source lexemes.
"""
import importlib.util
import json
import pathlib
import sys

here = pathlib.Path(__file__).resolve().parent


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, here / file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


guards = load("guards", "check-guard-drops.py")
sources = load("sources", "check-opaque-sources.py")

STAGING_LOCK = "leap_kernel::snapshot::STAGING_LOCK"
WRITE_BOOTSTRAP = "leap_kernel::snapshot::write_bootstrap"
WRITE_STAGED = "leap_kernel::snapshot::write_staged"
MUTEX_NEW = "std::sync::poison::mutex::{impl}::new"
MUTEX_LOCK = "std::sync::poison::mutex::{impl}::lock"
UNLOCK = "leap_kernel::storage::page_cache::unlock"
STAGED = "leap_kernel::snapshot::Staged"
FILE = "std::fs::File"
BUFWRITER = "alloc::io::buffered::bufwriter::BufWriter"
GUARD = "std::sync::poison::mutex::MutexGuard"

ALLOWED_FILE_OPS = {
    "std::fs::{impl}::open": {"leap_kernel::snapshot::{impl}::create"},
    "std::fs::rename": {"leap_kernel::snapshot::{impl}::rename"},
    "std::fs::remove_file": {
        "leap_kernel::snapshot::{impl}::discard",
        "leap_kernel::snapshot::{impl}::drop",
    },
}

PINNED = [
    ("global", STAGING_LOCK, "static STAGING_LOCK : Mutex <()> = Mutex :: new (());"),
    ("fun", WRITE_BOOTSTRAP,
     "pub fn write_bootstrap ( input : & Input , destination : & Path , sections : &[( u32 , Digest )], toolchain : Digest , ) "
     "-> io :: Result <()> { input . ensure_quiescent ()?; let registry = match encode_bootstrap_registry ( input , sections , "
     "toolchain ) { Ok ( registry ) => registry , Err ( error ) => return Err ( thaw :: refused (& error . to_string ())), }; "
     "let guard = STAGING_LOCK . lock (). unwrap_or_else ( PoisonError :: into_inner ); let result = match write_staged ( "
     "destination , input , & registry , BOOTSTRAP_SOURCE ) { Ok ( staged ) => staged . rename ( destination ), Err ( error ) "
     "=> Err ( error ), }; crate :: storage :: page_cache :: unlock ( guard ); result }"),
]


def is_unit_or_typevar(ty, resolve):
    ty = resolve(ty)
    head = guards.type_head(ty)
    if head == "TypeVar":
        return True
    if head == "Adt":
        adt = ty["Adt"]
        return adt.get("builtin") == "Tuple" and len(adt["generics"]["types"]) == 0
    return False


def main(llbc):
    translated = json.load(open(llbc))["translated"]
    shared = {}

    def collect(node):
        if isinstance(node, dict):
            value = node.get("Value")
            if isinstance(value, list) and len(value) == 2 and isinstance(value[0], int) and guards.type_head(value[1]):
                if shared.setdefault(value[0], value[1]) != value[1]:
                    raise SystemExit(f"two types share the id {value[0]}")
            for child in node.values():
                collect(child)
        elif isinstance(node, list):
            for child in node:
                collect(child)

    collect(translated)

    def resolve(ty):
        while isinstance(ty, dict) and ("Deduplicated" in ty or "Value" in ty):
            ty = shared[ty["Deduplicated"]] if "Deduplicated" in ty else ty["Value"][1]
        if not guards.type_head(ty):
            raise SystemExit(f"a type position holds a term that is no type: {json.dumps(ty)[:200]}")
        return ty

    type_decls = translated["type_decls"]
    fun_decls = translated["fun_decls"]
    global_decls = translated["global_decls"]
    names = {i: guards.path(d["item_meta"]) for i, d in enumerate(fun_decls) if d}
    t_names = {i: guards.path(d["item_meta"]) for i, d in enumerate(type_decls) if d}

    def type_owns(ty, target_names, seen=frozenset()):
        ty = resolve(ty)
        head = guards.type_head(ty)
        if head == "Adt":
            adt = ty["Adt"]
            tid = adt["id"]
            if isinstance(tid, int) and t_names.get(tid) in target_names:
                return True
            if isinstance(tid, dict) and "Adt" in tid and t_names.get(tid["Adt"]) in target_names:
                return True
            for arg in adt["generics"]["types"]:
                if type_owns(arg, target_names, seen):
                    return True
            if isinstance(tid, int) and tid not in seen:
                decl = type_decls[tid]
                if decl and isinstance(decl.get("kind"), dict):
                    fields = []
                    if "Struct" in decl["kind"]:
                        fields = [f["ty"] for f in decl["kind"]["Struct"]]
                    elif "Enum" in decl["kind"]:
                        fields = [f["ty"] for v in decl["kind"]["Enum"] for f in v["fields"]]
                    for fty in fields:
                        if type_owns(fty, target_names, seen | {tid}):
                            return True
        elif head in ("Array", "Slice"):
            return type_owns(ty[head][0] if isinstance(ty[head], list) else ty[head]["ty"], target_names, seen)
        return False

    errors = []

    # 1 & 2: Unique Mutex::new(()) and production file-site confinement
    mutex_new_ids = {i for i, n in names.items() if n == MUTEX_NEW}
    file_op_ids = {i: n for i, n in names.items() if n in ALLOWED_FILE_OPS}
    staging_lock_calls = 0

    for i, d in enumerate(fun_decls):
        if not d or not d.get("body"):
            continue
        caller = names[i]

        def visit(kind, unwind):
            nonlocal staging_lock_calls
            c = guards.called(kind)
            if not c:
                return
            fid, tys, _ = c
            if fid in mutex_new_ids:
                if len(tys) != 1:
                    errors.append(f"{caller}: unexpected Mutex::new type arguments {tys}")
                elif is_unit_or_typevar(tys[0], resolve):
                    if caller == STAGING_LOCK:
                        staging_lock_calls += 1
                    else:
                        errors.append(f"{caller}: calls Mutex::new at unit or type-variable payload (only {STAGING_LOCK} may)")
            if fid in file_op_ids:
                op = file_op_ids[fid]
                if caller not in ALLOWED_FILE_OPS[op]:
                    errors.append(f"{caller}: calls file site {op} outside allowed {sorted(ALLOWED_FILE_OPS[op])}")

        guards.walk_terms(d["body"], visit)

    if staging_lock_calls != 1:
        errors.append(f"expected exactly 1 Mutex::new(()) call in {STAGING_LOCK}, found {staging_lock_calls}")

    # 3: Liveness-aware drop order checks on elaborated MIR (normal + unwind paths)
    def check_block_drop_order(fun_name, body, locals_, forbidden_pairs):
        """Track the set of possibly-live locals along every control-flow path. A `Move` of a whole local
        clears its liveness (so a shared outer drop-flag switch on an already-moved local is ignored);
        an `Assign` or `Call` destination marks it live. Whenever a live drop matching `first` precedes
        a live drop matching `second` on any normal or unwind path, report an error."""
        def local_of(place):
            if isinstance(place, dict) and isinstance(place.get("kind"), dict) and "Local" in place["kind"]:
                return place["kind"]["Local"]
            return None

        def drop_classes(vid):
            if vid is None or vid not in locals_:
                return set()
            ty = locals_[vid]
            cls = set()
            if type_owns(ty, {STAGED}):
                cls.add("Staged")
            if type_owns(ty, {BUFWRITER, FILE}):
                cls.add("BufOrFile")
            if type_owns(ty, {GUARD}):
                cls.add("Guard")
            return cls

        def moved_locals(node):
            """Whole locals moved (not projected) by operands inside `node`."""
            moved = set()
            if isinstance(node, dict):
                if "Move" in node:
                    vid = local_of(node["Move"])
                    if vid is not None:
                        moved.add(vid)
                else:
                    for v in node.values():
                        moved |= moved_locals(v)
            elif isinstance(node, list):
                for x in node:
                    moved |= moved_locals(x)
            return moved

        def walk_drops(node, live, seen_before, unwind=False):
            """Returns (live_out, seen_out) after executing `node`."""
            if not node:
                return live, seen_before
            if isinstance(node, list):
                cur_live, cur_seen = set(live), set(seen_before)
                for item in node:
                    cur_live, cur_seen = walk_drops(item, cur_live, cur_seen, unwind)
                return cur_live, cur_seen
            if isinstance(node, dict):
                kind = node.get("kind")
                if isinstance(kind, dict):
                    if "Abort" in kind:
                        return live, seen_before
                    if "Assign" in kind:
                        place, rval = kind["Assign"]
                        cur_live = set(live) - moved_locals(rval)
                        dst = local_of(place)
                        if dst is not None:
                            cur_live.add(dst)
                        return cur_live, seen_before
                    if "StorageDead" in kind:
                        return set(live) - {kind["StorageDead"]}, seen_before
                    if "Call" in kind:
                        call = kind["Call"]["call"]
                        # Arguments are moved before the call executes (and before on_unwind runs).
                        during_live = set(live) - moved_locals(call.get("args", []))
                        on_u = kind["Call"].get("on_unwind")
                        if on_u:
                            walk_drops(on_u, during_live, set(), True)
                        after_live = set(during_live)
                        dst = local_of(kind["Call"].get("dest"))
                        if dst is not None:
                            after_live.add(dst)
                        return after_live, seen_before
                    if "Drop" in kind:
                        dr = kind["Drop"]
                        pl = dr["place"] if isinstance(dr, dict) else dr[0]
                        vid = local_of(pl)
                        if vid is not None and vid in live:
                            cls = drop_classes(vid)
                            for first, second in forbidden_pairs:
                                if first in seen_before and second in cls:
                                    errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): drops {first} before {second}")
                            new_live = set(live) - {vid}
                            new_seen = set(seen_before) | cls
                            if isinstance(dr, dict) and dr.get("on_unwind"):
                                walk_drops(dr["on_unwind"], new_live, cls, True)
                            return new_live, new_seen
                        return live, seen_before
                    if "Switch" in kind:
                        out_live, out_seen = set(), set()
                        for b in kind["Switch"].get("branches", []):
                            bl, bs = walk_drops(b, live, seen_before, unwind)
                            out_live |= bl
                            out_seen |= bs
                        return out_live, out_seen
                    if "Loop" in kind:
                        return walk_drops(kind["Loop"], live, seen_before, unwind)
                if "statements" in node:
                    return walk_drops(node["statements"], live, seen_before, unwind)
            return live, seen_before

        # Function parameters (indices 1..arg_count) start live.
        init_live = set(range(1, body_arg_count(locals_) + 1))
        walk_drops(body, init_live, set(), False)

    def body_arg_count(locals_dict):
        return 0  # neither write_staged nor write_bootstrap takes Staged/File/BufWriter/Guard by value

    # Check write_staged: Staged must never drop before BufWriter/File
    ws_ids = [i for i, n in names.items() if n == WRITE_STAGED]
    if len(ws_ids) != 1:
        errors.append(f"expected 1 {WRITE_STAGED}, found {len(ws_ids)}")
    else:
        d = fun_decls[ws_ids[0]]
        locals_ = {l["index"]: l["ty"] for l in d["body"]["Structured"]["locals"]["locals"]}
        check_block_drop_order(WRITE_STAGED, d["body"]["Structured"]["body"], locals_, [("Staged", "BufOrFile")])

    # Check write_bootstrap: Guard must never drop before Staged/BufOrFile, and write_staged/rename lie strictly inside lock..unlock
    wb_ids = [i for i, n in names.items() if n == WRITE_BOOTSTRAP]
    if len(wb_ids) != 1:
        errors.append(f"expected 1 {WRITE_BOOTSTRAP}, found {len(wb_ids)}")
    else:
        d = fun_decls[wb_ids[0]]
        locals_ = {l["index"]: l["ty"] for l in d["body"]["Structured"]["locals"]["locals"]}
        check_block_drop_order(WRITE_BOOTSTRAP, d["body"]["Structured"]["body"], locals_,
                               [("Guard", "Staged"), ("Guard", "BufOrFile")])
        # Verify every returning normal control-flow path through write_bootstrap:
        # early-error paths make no lock/staging calls; paths entering the lock follow
        # [lock, write_staged, rename, unlock] or [lock, write_staged, unlock].
        WATCH = {MUTEX_LOCK, WRITE_STAGED, "leap_kernel::snapshot::{impl}::rename", UNLOCK}

        def normal_paths(node):
            """Returns list of (call_trace, returned_bool) pairs for non-aborting paths."""
            if not node:
                return [([], False)]
            if isinstance(node, list):
                paths = [([], False)]
                for item in node:
                    next_paths = []
                    for p, ret in paths:
                        if ret:
                            next_paths.append((p, True))
                        else:
                            for s, r2 in normal_paths(item):
                                next_paths.append((p + s, r2))
                    paths = next_paths
                return paths
            if isinstance(node, dict):
                kind = node.get("kind")
                if kind == "Return":
                    return [([], True)]
                if kind in ("UndefinedBehavior", "UnwindResume", "UnwindTerminate"):
                    return []
                if isinstance(kind, dict):
                    if "Abort" in kind:
                        return []
                    c = guards.called(kind)
                    if c:
                        nm = names.get(c[0], "")
                        return [([nm], False)] if nm in WATCH else [([], False)]
                    if "Switch" in kind:
                        out = []
                        for b in kind["Switch"].get("branches", []):
                            out += normal_paths(b)
                        return out
                    if "Loop" in kind:
                        return normal_paths(kind["Loop"])
                if "statements" in node:
                    return normal_paths(node["statements"])
            return [([], False)]

        paths = [p for p, ret in normal_paths(d["body"]["Structured"]["body"]) if ret]
        allowed_paths = {
            (),
            (MUTEX_LOCK, WRITE_STAGED, "leap_kernel::snapshot::{impl}::rename", UNLOCK),
            (MUTEX_LOCK, WRITE_STAGED, UNLOCK),
        }
        bad_paths = [p for p in paths if tuple(p) not in allowed_paths]
        if bad_paths or (MUTEX_LOCK, WRITE_STAGED, "leap_kernel::snapshot::{impl}::rename", UNLOCK) not in {tuple(p) for p in paths}:
            errors.append(f"{WRITE_BOOTSTRAP}: unexpected normal control-flow call paths {paths}")

    # 4: Lexeme pinning
    files = {f["id"]: f for f in translated["files"]}
    for kind, target, expected in PINNED:
        decls = global_decls if kind == "global" else fun_decls
        matched = [d for d in decls if d and guards.path(d["item_meta"]) == target]
        if len(matched) != 1:
            errors.append(f"expected 1 {kind} {target} for lexeme pin, found {len(matched)}")
            continue
        _, text = sources.span_text(files, matched[0], target)
        actual = " ".join(sources.lexemes(text, target))
        if actual != expected:
            errors.append(f"{target} source lexemes are not the reviewed ones:\n  got:      {actual}\n  expected: {expected}")

    if errors:
        raise SystemExit("\n".join(errors))
    print(f"check-staging-lock: OK (unique Mutex<()>, confined file ops, verified unwind drop order, {len(PINNED)} pinned lexemes)")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-staging-lock.py ELABORATED.llbc")
    main(sys.argv[1])
