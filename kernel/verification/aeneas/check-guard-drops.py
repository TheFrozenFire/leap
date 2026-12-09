#!/usr/bin/env python3
"""Refuse a kernel whose returning paths drop a MutexGuard outside storage::page_cache::unlock.

Usage: check-guard-drops.py ELABORATED.llbc TRANSLATE.sh

ELABORATED.llbc is Charon's image of the kernel at the drop-elaborated MIR stage (`--mir elaborated`): a guard moved into
a call leaves no drop behind, and every remaining drop is one rustc executes. A Mutex's host cell learns its protected
value when the guard drops (host-interface.md, the `unlock` row), and the generator wires calls to `page_cache::unlock`
to that row. So on every returning path a guard reaches `unlock`: a drop of a `MutexGuard` place, or a call of
`core::mem::drop` at that type, outside an unwind block is refused in every function but `unlock` and the worker code
translate.sh keeps opaque (its `leap_kernel::parse::checkers` entry). An unwind block runs only on a panic, which
returns nothing.
"""
import json
import re
import sys

UNLOCK = "leap_kernel::storage::page_cache::unlock"
WORKERS = "leap_kernel::parse::checkers"
GUARD = "std::sync::poison::mutex::MutexGuard"
DROP = "core::mem::drop"


def path(meta):
    return "::".join(e["Ident"][0] if "Ident" in e else "{impl}" for e in meta["name"])


def main(llbc, translate):
    if not re.search(rf"^\s+{re.escape(WORKERS)}$", open(translate).read(), re.M):
        raise SystemExit(f"translate.sh no longer keeps {WORKERS} opaque")
    translated = json.load(open(llbc))["translated"]
    shared = {}

    def collect(node):
        # Charon shares repeated values: `{"Value": [id, value]}` defines `id`, `{"Deduplicated": id}` refers to it.
        if isinstance(node, dict):
            value = node.get("Value")
            if isinstance(value, list) and len(value) == 2 and isinstance(value[0], int):
                shared[value[0]] = value[1]
            for child in node.values():
                collect(child)
        elif isinstance(node, list):
            for child in node:
                collect(child)

    collect(translated)

    def resolve(ty):
        while isinstance(ty, dict) and ("Deduplicated" in ty or "Value" in ty):
            ty = shared[ty["Deduplicated"]] if "Deduplicated" in ty else ty["Value"][1]
        return ty

    guards = {i for i, decl in enumerate(translated["type_decls"]) if decl and path(decl["item_meta"]) == GUARD}
    drops = {i for i, decl in enumerate(translated["fun_decls"]) if decl and path(decl["item_meta"]) == DROP}
    if len(guards) != 1:
        raise SystemExit(f"expected one {GUARD} declaration, found {len(guards)}")

    def is_guard(ty):
        ty = resolve(ty)
        return isinstance(ty, dict) and "Adt" in ty and ty["Adt"].get("id") in guards

    violations = []

    def walk(node, owner, unwind):
        if isinstance(node, dict):
            kind = node.get("kind")
            if isinstance(kind, dict) and not unwind:
                if "Drop" in kind and is_guard(kind["Drop"]["place"]["ty"]):
                    violations.append((owner, "drop of a MutexGuard place"))
                if "Call" in kind:
                    func = kind["Call"]["call"]["func"]
                    regular = func.get("Regular", {}) if isinstance(func, dict) else {}
                    target = regular.get("kind", {}).get("Fun") if isinstance(regular.get("kind"), dict) else None
                    if target in drops and any(is_guard(t) for t in regular["generics"]["types"]):
                        violations.append((owner, "core::mem::drop of a MutexGuard"))
            for key, child in node.items():
                walk(child, owner, unwind or key == "on_unwind")
        elif isinstance(node, list):
            for child in node:
                walk(child, owner, unwind)

    checked = 0
    for decl in translated["fun_decls"]:
        if not decl or not decl.get("body"):
            continue
        owner = path(decl["item_meta"])
        if owner == UNLOCK or owner.startswith(WORKERS + "::"):
            continue
        checked += 1
        walk(decl["body"], owner, False)
    if violations:
        for owner, what in violations:
            print(f"{owner}: {what}", file=sys.stderr)
        raise SystemExit(f"{len(violations)} MutexGuard drops on returning paths outside {UNLOCK}")
    print(f"check-guard-drops: {checked} function bodies drop no MutexGuard on a returning path outside {UNLOCK}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: check-guard-drops.py ELABORATED.llbc TRANSLATE.sh")
    main(sys.argv[1], sys.argv[2])
