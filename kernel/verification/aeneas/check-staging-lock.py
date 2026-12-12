#!/usr/bin/env python3
"""Fail-closed LLBC audit for the staging lock, std::fs confinement, and normal/unwind cleanup order.

Usage: check-staging-lock.py ELABORATED.llbc

Property exported to the fine-host unwinding amendment:
  `STAGING_LOCK` is the unique `Mutex<()>` in `leap_kernel` (justifying the single static `.staging` cell 0), every
  `std::fs::*` operation in `leap_kernel` occurs inside the audited allow-table under `STAGING_LOCK` (or read-only CLI
  metadata in `main`), and on every normal or unwinding path in `write_staged` and `write_bootstrap` any
  `BufWriter<File>` (including inside `IntoInnerError`) is dropped or consumed before `Staged` is dropped or consumed (`discard`/`rename`/`drop`),
  and `Staged` is dropped or consumed before the `STAGING_LOCK` `MutexGuard<()>` is dropped or released (`unlock`).

Checks on the drop-elaborated MIR (`--mir elaborated`):
1. Type-level `Mutex<()>` uniqueness: no global other than `STAGING_LOCK`, no declared type field, and no `leap_kernel`
   function other than `STAGING_LOCK` and `write_bootstrap` (nor any call type argument outside `STAGING_LOCK` /
   `write_bootstrap`) owns `Mutex<()>` or `Mutex<TypeVar>`.
2. Whole `std::fs::*` prefix allow-table: every call in `leap_kernel` to any `std::fs::*` function is refused unless
   listed in `ALLOWED_STD_FS`.
3. Fail-closed normal and unwind cleanup-order analysis on `write_staged` and `write_bootstrap`:
   * Every Charon statement kind is handled explicitly; an unknown kind fails closed.
   * Every `on_unwind` block (`Call`, `Drop`, `Assert`, `Panic`, `Abort`) is walked with the path's accumulated `seen`
     set (never reset).
   * Liveness is a sound may-be-live over-approximation initialized from the body's `arg_count`, merged by union across
     branches, and iterated to fixed point on loops; drops on projected places are always treated as live and classified
     by `place["ty"]`; compound tuple/struct drops also check internal field drop order.
   * Moving a value into a consuming call (whose return does not own that class, e.g. `unlock`, `discard`, `rename`,
     `into_error`, `drop`) counts as a cleanup/release event in the same order check.
4. Lexeme pinning: `STAGING_LOCK` and `write_bootstrap` match the exact reviewed source lexemes.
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
MUTEX = "std::sync::poison::mutex::Mutex"
MUTEX_LOCK = "std::sync::poison::mutex::{impl}::lock"
UNLOCK = "leap_kernel::storage::page_cache::unlock"
STAGED = "leap_kernel::snapshot::Staged"
FILE = "std::fs::File"
BUFWRITER = "alloc::io::buffered::bufwriter::BufWriter"
GUARD = "std::sync::poison::mutex::MutexGuard"

ALLOWED_STD_FS = {
    "std::fs::{impl}::new": {"leap_kernel::snapshot::{impl}::create"},
    "std::fs::{impl}::write": {"leap_kernel::snapshot::{impl}::create"},
    "std::fs::{impl}::create_new": {"leap_kernel::snapshot::{impl}::create"},
    "std::fs::{impl}::open": {"leap_kernel::snapshot::{impl}::create"},
    "std::fs::{impl}::sync_all": {"leap_kernel::snapshot::write_staged"},
    "std::fs::rename": {"leap_kernel::snapshot::{impl}::rename"},
    "std::fs::remove_file": {
        "leap_kernel::snapshot::{impl}::discard",
        "leap_kernel::snapshot::{impl}::drop",
    },
    # Read-only CLI stdin metadata in standalone main (outside the library API).
    "std::fs::metadata": {"leap_kernel::main::{impl}::call_once"},
    "std::fs::{impl}::is_file": {"leap_kernel::main::{impl}::{impl}::call_once"},
    "std::fs::{impl}::len": {"leap_kernel::main::{impl}::{impl}::call_once"},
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

# Known Charon structured-LLBC statement kinds (both string and single-key dict forms).
STRING_STMT_KINDS = {"Return", "Nop", "UndefinedBehavior", "UnwindResume", "UnwindTerminate"}
DICT_STMT_KINDS = {
    "Assign", "SetDiscriminant", "CopyNonOverlapping", "StorageLive", "StorageDead",
    "Deinit", "Drop", "Call", "Assert", "Switch", "Loop", "Break", "Continue",
    "Panic", "Abort", "Error",
}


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

    def adt_id(adt):
        tid = adt["id"]
        if isinstance(tid, int):
            return tid
        if isinstance(tid, dict) and "Adt" in tid:
            return tid["Adt"]
        return None

    def struct_field_types(tid):
        decl = type_decls[tid]
        if not decl or not isinstance(decl.get("kind"), dict):
            return []
        if "Struct" in decl["kind"]:
            return [f["ty"] for f in decl["kind"]["Struct"]]
        if "Enum" in decl["kind"]:
            return [f["ty"] for v in decl["kind"]["Enum"] for f in v["fields"]]
        return []

    def type_owns(ty, target_names, seen=frozenset()):
        ty = resolve(ty)
        head = guards.type_head(ty)
        if head == "Adt":
            adt = ty["Adt"]
            tid = adt_id(adt)
            if tid is not None and t_names.get(tid) in target_names:
                return True
            for arg in adt["generics"]["types"]:
                if type_owns(arg, target_names, seen):
                    return True
            if tid is not None and tid not in seen:
                for fty in struct_field_types(tid):
                    if type_owns(fty, target_names, seen | {tid}):
                        return True
        elif head in ("Array", "Slice"):
            elem = ty[head][0] if isinstance(ty[head], list) else ty[head]["ty"]
            return type_owns(elem, target_names, seen)
        return False

    def type_mentions_unit_mutex(ty, seen=frozenset()):
        """True if `ty` contains (by value or reference/pointer) a `Mutex<()>` or `Mutex<TypeVar>`."""
        ty = resolve(ty)
        head = guards.type_head(ty)
        if head == "Adt":
            adt = ty["Adt"]
            tid = adt_id(adt)
            if tid is not None and t_names.get(tid) == MUTEX:
                args = adt["generics"]["types"]
                if len(args) == 1 and is_unit_or_typevar(args[0], resolve):
                    return True
            for arg in adt["generics"]["types"]:
                if type_mentions_unit_mutex(arg, seen):
                    return True
            if tid is not None and tid not in seen:
                for fty in struct_field_types(tid):
                    if type_mentions_unit_mutex(fty, seen | {tid}):
                        return True
        elif head == "Ref":
            return type_mentions_unit_mutex(ty["Ref"][1], seen)
        elif head == "RawPtr":
            return type_mentions_unit_mutex(ty["RawPtr"][0], seen)
        elif head in ("Array", "Slice"):
            elem = ty[head][0] if isinstance(ty[head], list) else ty[head]["ty"]
            return type_mentions_unit_mutex(elem, seen)
        return False

    errors = []

    # 1. Type-level Mutex<()> uniqueness across globals, types, and leap_kernel functions.
    staging_globals = []
    for g in global_decls:
        if not g:
            continue
        gname = guards.path(g["item_meta"])
        if type_mentions_unit_mutex(g["ty"]):
            if gname == STAGING_LOCK:
                staging_globals.append(gname)
            else:
                errors.append(f"global {gname} holds Mutex<()> or Mutex<TypeVar> (only {STAGING_LOCK} may)")
    if len(staging_globals) != 1:
        errors.append(f"expected exactly 1 global {STAGING_LOCK} of type Mutex<()>, found {len(staging_globals)}")

    for tid, decl in enumerate(type_decls):
        if not decl:
            continue
        tname = t_names[tid]
        if tname == MUTEX or not tname.startswith("leap_kernel::"):
            continue
        for fty in struct_field_types(tid):
            if type_mentions_unit_mutex(fty):
                errors.append(f"type {tname} has a field owning/referencing Mutex<()> or Mutex<TypeVar>")
                break

    UNIT_MUTEX_ALLOWED_FUNS = {STAGING_LOCK, WRITE_BOOTSTRAP}
    for i, d in enumerate(fun_decls):
        if not d:
            continue
        caller = names[i]
        if not caller.startswith("leap_kernel::"):
            continue
        if caller not in UNIT_MUTEX_ALLOWED_FUNS:
            # Check signature inputs/output
            sig = d.get("signature", {})
            for ty in sig.get("inputs", []) + ([sig["output"]] if "output" in sig else []):
                if type_mentions_unit_mutex(ty):
                    errors.append(f"{caller}: signature mentions Mutex<()> or Mutex<TypeVar> (only {STAGING_LOCK} and {WRITE_BOOTSTRAP} may)")
                    break
            # Check body locals & call generic type arguments
            body = d.get("body")
            if body and "Structured" in body:
                for l in body["Structured"]["locals"]["locals"]:
                    if type_mentions_unit_mutex(l["ty"]):
                        errors.append(f"{caller}: local _{l['index']} mentions Mutex<()> or Mutex<TypeVar> (only {STAGING_LOCK} and {WRITE_BOOTSTRAP} may)")
                        break

                def check_call_generics(kind, unwind):
                    c = guards.called(kind)
                    if not c:
                        return
                    fid, tys, _ = c
                    for ty in tys:
                        if type_mentions_unit_mutex(ty):
                            errors.append(f"{caller}: call type arg mentions Mutex<()> or Mutex<TypeVar>")
                    # Also forbid calling any std::sync::poison::mutex::* constructor/impl at () or TypeVar
                    if fid is not None and names.get(fid, "").startswith("std::sync::poison::mutex::"):
                        if any(is_unit_or_typevar(ty, resolve) for ty in tys):
                            errors.append(f"{caller}: calls {names[fid]} at unit or type-variable payload")

                guards.walk_terms(body, check_call_generics)

    # 2. Whole std::fs::* prefix allow-table across all leap_kernel::* functions.
    for i, d in enumerate(fun_decls):
        if not d or not d.get("body"):
            continue
        caller = names[i]
        if not caller.startswith("leap_kernel::"):
            continue

        def check_fs(kind, unwind):
            c = guards.called(kind)
            if not c or c[0] is None:
                return
            callee = names.get(c[0], "")
            if callee.startswith("std::fs::"):
                allowed = ALLOWED_STD_FS.get(callee)
                if not allowed or caller not in allowed:
                    errors.append(f"{caller}: calls {callee} outside ALLOWED_STD_FS")

        guards.walk_terms(d["body"], check_fs)

    # 3. Fail-closed normal + unwind cleanup-order analysis on write_staged and write_bootstrap.
    def classes_of_ty(ty):
        cls = set()
        if type_owns(ty, {STAGED}):
            cls.add("Staged")
        if type_owns(ty, {BUFWRITER}):
            cls.add("BufWriter")
        if type_owns(ty, {FILE}):
            cls.add("File")
        if type_owns(ty, {GUARD}):
            cls.add("Guard")
        return cls

    def check_compound_drop_order(fun_name, ty, forbidden_pairs, unwind, seen_types=frozenset()):
        """Rust drops tuple and struct fields in declaration order. Refuse a single compound Drop whose
        earlier field owns `first` and a later field owns `second`."""
        ty = resolve(ty)
        if guards.type_head(ty) != "Adt":
            return
        adt = ty["Adt"]
        tid = adt_id(adt)
        if adt.get("builtin") == "Tuple":
            field_tys = adt["generics"]["types"]
        elif tid is not None and tid not in seen_types:
            decl = type_decls[tid]
            if decl and isinstance(decl.get("kind"), dict) and "Struct" in decl["kind"]:
                field_tys = [f["ty"] for f in decl["kind"]["Struct"]]
            else:
                return
        else:
            return
        seen_in_compound = set()
        for fty in field_tys:
            check_compound_drop_order(fun_name, fty, forbidden_pairs, unwind, seen_types | ({tid} if tid is not None else set()))
            fcls = classes_of_ty(fty)
            for first, second in forbidden_pairs:
                if first in seen_in_compound and second in fcls:
                    errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): compound drop drops {first} before {second}")
            seen_in_compound |= fcls

    def check_block_drop_order(fun_name, structured_body, forbidden_pairs):
        locals_list = structured_body["locals"]["locals"]
        locals_ = {l["index"]: l["ty"] for l in locals_list}
        arg_count = structured_body["locals"]["arg_count"]

        def whole_local(place):
            if isinstance(place, dict) and isinstance(place.get("kind"), dict) and "Local" in place["kind"]:
                return place["kind"]["Local"]
            return None

        def base_local(place):
            while isinstance(place, dict) and isinstance(place.get("kind"), dict):
                k = place["kind"]
                if "Local" in k:
                    return k["Local"]
                if "Projection" in k:
                    place = k["Projection"][0]
                else:
                    return None
            return None

        def whole_moved_locals(node):
            """Whole locals (not projections) moved inside `node`."""
            moved = set()
            if isinstance(node, dict):
                if "Move" in node:
                    vid = whole_local(node["Move"])
                    if vid is not None:
                        moved.add(vid)
                else:
                    for v in node.values():
                        moved |= whole_moved_locals(v)
            elif isinstance(node, list):
                for x in node:
                    moved |= whole_moved_locals(x)
            return moved

        def moved_arg_classes(args):
            cls = set()
            for op in args:
                if isinstance(op, dict) and "Move" in op:
                    cls |= classes_of_ty(op["Move"]["ty"])
            return cls

        def walk_block(block, live, seen, unwind=False):
            if not isinstance(block, dict) or "statements" not in block:
                raise SystemExit(f"{fun_name}: expected block with 'statements', got {str(block)[:120]}")
            cur_live, cur_seen = set(live), set(seen)
            for stmt in block["statements"]:
                cur_live, cur_seen = walk_stmt(stmt, cur_live, cur_seen, unwind)
            return cur_live, cur_seen

        def walk_stmt(stmt, live, seen, unwind):
            kind = stmt.get("kind")
            if isinstance(kind, str):
                if kind not in STRING_STMT_KINDS:
                    raise SystemExit(f"{fun_name}: unhandled string statement kind '{kind}'")
                return live, seen
            if not isinstance(kind, dict) or len(kind) != 1:
                raise SystemExit(f"{fun_name}: unhandled statement kind shape {str(kind)[:120]}")
            [tag] = kind.keys()
            if tag not in DICT_STMT_KINDS:
                raise SystemExit(f"{fun_name}: unhandled dict statement kind '{tag}'")
            payload = kind[tag]

            if tag == "Assign":
                place, rval = payload
                cur_live = set(live) - whole_moved_locals(rval)
                # Over-approximate: writing to a local or any projection marks its base local live.
                b = base_local(place)
                if b is not None:
                    cur_live.add(b)
                return cur_live, seen

            if tag in ("SetDiscriminant", "CopyNonOverlapping", "StorageLive", "Break", "Continue", "Error"):
                if tag == "SetDiscriminant":
                    b = base_local(payload[0]) if isinstance(payload, list) else base_local(payload.get("place"))
                    if b is not None:
                        return set(live) | {b}, seen
                return live, seen

            if tag in ("StorageDead", "Deinit"):
                vid = payload if isinstance(payload, int) else whole_local(payload)
                return (set(live) - {vid}) if vid is not None else live, seen

            if tag in ("Assert", "Panic", "Abort"):
                if isinstance(payload, dict) and payload.get("on_unwind"):
                    walk_block(payload["on_unwind"], live, seen, True)
                return live, seen

            if tag == "Call":
                call = payload["call"]
                args = call.get("args", [])
                dest = payload.get("dest")
                dest_ty = dest["ty"] if isinstance(dest, dict) and "ty" in dest else None
                dest_cls = classes_of_ty(dest_ty) if dest_ty is not None else set()
                # Arguments moved into a call whose return does NOT own that class are consumed by the call
                # (e.g. unlock(guard), staged.discard(..), staged.rename(..), error.into_error(), mem::drop).
                consumed_cls = moved_arg_classes(args) - dest_cls
                for first, second in forbidden_pairs:
                    if first in seen and second in consumed_cls:
                        errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): releases/drops {first} before consuming {second}")
                during_live = set(live) - whole_moved_locals(args)
                during_seen = set(seen) | consumed_cls
                if payload.get("on_unwind"):
                    # Note: if the call itself unwinds after consuming an arg (e.g., into_error), propagate `during_seen`
                    # and also check with pre-call `seen`? `during_seen` is a superset of `seen` (only larger),
                    # EXCEPT when a single call consumes `second` AFTER `first` was already in `seen` (checked above!).
                    walk_block(payload["on_unwind"], during_live, during_seen, True)
                after_live = set(during_live)
                b = base_local(dest)
                if b is not None:
                    after_live.add(b)
                return after_live, during_seen

            if tag == "Drop":
                pl = payload["place"] if isinstance(payload, dict) else payload[0]
                vid = whole_local(pl)
                # Sound over-approximation: a projected-place drop is NEVER skipped; a whole-local drop is
                # skipped only if statically proved not live (already moved out by a whole-local Move).
                if vid is None or vid in live:
                    ty = pl["ty"]
                    check_compound_drop_order(fun_name, ty, forbidden_pairs, unwind)
                    cls = classes_of_ty(ty)
                    for first, second in forbidden_pairs:
                        if first in seen and second in cls:
                            errors.append(f"{fun_name} ({'unwind' if unwind else 'normal'}): drops {first} before {second}")
                    new_live = (set(live) - {vid}) if vid is not None else set(live)
                    new_seen = set(seen) | cls
                    if isinstance(payload, dict) and payload.get("on_unwind"):
                        walk_block(payload["on_unwind"], new_live, new_seen, True)
                    return new_live, new_seen
                return live, seen

            if tag == "Switch":
                out_live, out_seen = set(), set()
                for b in payload.get("branches", []):
                    bl, bs = walk_block(b, live, seen, unwind)
                    out_live |= bl
                    out_seen |= bs
                return out_live, out_seen

            if tag == "Loop":
                # Fixed-point iteration over (live, seen) so cross-iteration violations are caught.
                cur_live, cur_seen = set(live), set(seen)
                while True:
                    next_live, next_seen = walk_block(payload, cur_live, cur_seen, unwind)
                    merged_live = cur_live | next_live
                    merged_seen = cur_seen | next_seen
                    if merged_live == cur_live and merged_seen == cur_seen:
                        return merged_live, merged_seen
                    cur_live, cur_seen = merged_live, merged_seen

            raise SystemExit(f"{fun_name}: unreachable tag '{tag}'")

        init_live = set(range(1, arg_count + 1))
        walk_block(structured_body["body"], init_live, set(), False)

    # Check write_staged: Staged must never drop/be consumed before BufWriter/File
    ws_ids = [i for i, n in names.items() if n == WRITE_STAGED]
    if len(ws_ids) != 1:
        errors.append(f"expected 1 {WRITE_STAGED}, found {len(ws_ids)}")
    else:
        check_block_drop_order(WRITE_STAGED, fun_decls[ws_ids[0]]["body"]["Structured"], [("Staged", "BufWriter")])

    # Check write_bootstrap: Guard must never drop/unlock before Staged or BufOrFile, and normal paths match
    wb_ids = [i for i, n in names.items() if n == WRITE_BOOTSTRAP]
    if len(wb_ids) != 1:
        errors.append(f"expected 1 {WRITE_BOOTSTRAP}, found {len(wb_ids)}")
    else:
        d = fun_decls[wb_ids[0]]
        check_block_drop_order(WRITE_BOOTSTRAP, d["body"]["Structured"], [("Guard", "Staged"), ("Guard", "BufWriter"), ("Guard", "File")])
        WATCH = {MUTEX_LOCK, WRITE_STAGED, "leap_kernel::snapshot::{impl}::rename", UNLOCK}

        def normal_paths(node):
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
                    if "Abort" in kind or "Panic" in kind:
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

    # 4. Lexeme pinning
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
    print(f"check-staging-lock: OK (unique Mutex<()>, whole std::fs allow-table, fail-closed normal/unwind drop order, {len(PINNED)} pinned lexemes)")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-staging-lock.py ELABORATED.llbc")
    main(sys.argv[1])
