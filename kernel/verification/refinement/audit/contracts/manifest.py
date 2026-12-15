"""Summarize the elaborated type and definition graph, retaining individual certificate fields."""

import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

# Compiler-generated auxiliary declarations whose names, numbering, or cross-declaration cache
# reuse are elaborator-internal. Each is hashed by its semantic content (levels, shape, types,
# and bodies for definitions) and folded into every referencing declaration instead of being
# pinned by name.
AUX_THEOREM_RE = re.compile(r"^(?:_proof|_simp)_\d+(?:_\d+)*$")
AUX_DEF_RE = re.compile(r"^(?:match|_sparseCasesOn)_\d+(?:_\d+)*$")


def digest(value):
    data = json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def arguments(pair, count):
    values = []
    for _ in range(count - 1):
        first, pair = pair
        values.append(first)
    return [*values, pair]


def category_of(shape):
    return shape if isinstance(shape, str) else shape[0]


def is_generated_aux(name, category, roots):
    if name in roots:
        return False
    leaf = name.rsplit(".", 1)[-1]
    if category == "theorem":
        return bool(AUX_THEOREM_RE.match(leaf))
    if category == "definition":
        return bool(AUX_DEF_RE.match(leaf))
    return False


def summarize(source, destination):
    lines = []
    modules = defaultdict(list)
    decls = {}
    with source.open() as stream:
        registry = json.loads(next(stream))
        roots = {name for name, _ in registry}
        if not roots or len(roots) != len(registry):
            raise ValueError("the export registry is empty or contains duplicates")
        for root, conditional in registry:
            lines.append(f"{'conditional' if conditional else 'claim'}\t{root}")
        for line in stream:
            decl = arguments(json.loads(line), 6)
            name = decl[1]
            if name in decls:
                raise ValueError(f"duplicate declaration in contract export: {name}")
            decls[name] = decl

    aux_category = {}
    primary_names = []
    for name, (_, _, _, shape, _, _) in decls.items():
        cat = category_of(shape)
        if is_generated_aux(name, cat, roots):
            aux_category[name] = cat
        else:
            primary_names.append(name)

    aux_fp = {}
    aux_state = {}

    def hash_nodes(decl_name, nodes):
        # Replace local node numbers with content hashes. Two elaborators can share
        # identical subterms differently without changing the declaration.
        hashes = []
        for op, payload in nodes:
            if op == "app":
                expr = [op, *(hashes[i] for i in payload)]
            elif op in ("pi", "lam"):
                binder, convention, dom, body = arguments(payload, 4)
                expr = [op, binder, convention, hashes[dom], hashes[body]]
            elif op == "let":
                binder, ty, val, body = arguments(payload, 4)
                expr = [op, binder, hashes[ty], hashes[val], hashes[body]]
            elif op == "proj":
                struct, field, body = arguments(payload, 3)
                expr = [op, struct, field, hashes[body]]
            elif op == "const":
                const_name, const_levels = arguments(payload, 2)
                if const_name in aux_category:
                    expr = ["aux", aux_category[const_name], compute_aux(const_name), const_levels]
                else:
                    expr = [op, payload]
            elif op in ("var", "sort", "literal"):
                expr = [op, payload]
            else:
                raise ValueError(f"{decl_name}: unknown expression {op}")
            hashes.append(digest(expr))
        return hashes

    def compute_aux(name):
        st = aux_state.get(name, 0)
        if st == 2:
            return aux_fp[name]
        if st == 1:
            raise ValueError(f"cyclic generated auxiliary declaration: {name}")
        aux_state[name] = 1
        _, _, levels, shape, roots_of_terms, nodes = decls[name]
        hashes = hash_nodes(name, nodes)
        fp = digest([levels, shape, [hashes[i] for i in roots_of_terms]])
        aux_fp[name] = fp
        aux_state[name] = 2
        return fp

    for name in primary_names:
        module, _, levels, shape, roots_of_terms, nodes = decls[name]
        hashes = hash_nodes(name, nodes)
        category = category_of(shape)
        fingerprint = digest([levels, shape, [hashes[i] for i in roots_of_terms]])
        # Keep mathematical predicates, traces and their constructor fields individually
        # reviewable. The exact reached implementation in other modules is grouped by module.
        package = module.split(".", 1)[0]
        local = package in ("LeapRefinement", "Layered", "Metalean", "SessionTheory", "AuditFixture")
        individual = local and not name.startswith("_private.")
        if individual:
            lines.append(f"{category}\t{name}\t{fingerprint}")
            if name in roots or category == "constructor":
                i = roots_of_terms[0]
                pos = 0
                while nodes[i][0] == "pi":
                    binder, mode, dom, i = arguments(nodes[i][1], 4)
                    lines.append(f"binder\t{name}\t{pos:03d}\t{binder}\t{mode.rsplit('.', 1)[-1]}\t{hashes[dom]}")
                    pos += 1
        if package == "SessionTheory" or not individual:
            modules[module].append((name, fingerprint))

    unreferenced = sorted(set(aux_category) - set(aux_fp))
    if unreferenced:
        raise ValueError(f"unreferenced generated auxiliary declarations: {unreferenced[:5]}")

    lines.extend(f"module\t{mod}\t{len(rows)}\t{digest(sorted(rows))}" for mod, rows in modules.items())
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text("".join(f"{line}\n" for line in sorted(lines)))


if __name__ == "__main__":
    summarize(Path(sys.argv[1]), Path(sys.argv[2]))
