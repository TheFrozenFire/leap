#!/usr/bin/env python3
"""Generate the stamped external-closure inventory for M1 / M1+callbacks / M1-M3.

Usage:
  generate_inventory.py <dump_m1_deps_output.txt>

Reads:
  - generated/Kernel/{Types,Funs}External_Template.lean
  - generated/Kernel/{Types,Funs}External.lean
  - generated/Kernel/Monotonicity.lean
  - generated/Kernel/Generated.stamp
  - models/KernelModel/*.lean
  - the output of `lake env lean scripts/dump_m1_deps.lean`

Writes:
  - inventory/m1-closure.tsv      (per-symbol closure, dispositions, M1 & M1-M3 parents)
  - inventory/m1-callsites.tsv    (per-call-site `(target, caller)` edges in M1-M3 closure)
  - inventory/m1-closure.stamp    (counts, legend, and SHA-256 digests)

Exits non-zero if any template type/function, closure_mono axiom, or reachable
non-logical axiom / opaque constant is missing or unclassified.
"""
import hashlib
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import check_external_templates as cet

GEN = ROOT / "generated" / "Kernel"
MODELS = ROOT / "models" / "KernelModel"
INV = ROOT / "inventory"


def sha256(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def parse_dump(
    path: pathlib.Path,
) -> tuple[dict[str, dict[str, tuple[str, str, str]]], list[tuple[str, str]]]:
    """Return (section -> {const_name -> (tag AX|OP|KM, module, witness_parent)},
    and per-call-site `(target, caller)` list from `USE` lines)."""
    secs: dict[str, dict[str, tuple[str, str, str]]] = {}
    uses: list[tuple[str, str]] = []
    cur: str | None = None
    for raw in path.read_text().splitlines():
        if raw.startswith("=== "):
            cur = raw.split(":")[0][4:]
            secs[cur] = {}
        elif cur and (
            raw.startswith("AX\t") or raw.startswith("OP\t") or raw.startswith("KM\t")
        ):
            tag, name, mod, via = raw.split("\t", 3)
            secs[cur][name] = (tag, mod, via)
        elif raw.startswith("USE\t"):
            _, target, caller = raw.split("\t", 2)
            uses.append((target, caller))
    for req in ("M1_PUBLIC", "M1_CALLBACKS", "M1_M3_CALLBACKS"):
        if req not in secs:
            raise SystemExit(f"Missing section {req} in {path}")
    return secs, uses


def parse_model_internal_axioms_and_opaques() -> list[tuple[str, str, str]]:
    """Find axioms and `opaque` constants declared inside models/KernelModel/*.lean
    excluding HashExternal (whose axioms are template functions)."""
    out: list[tuple[str, str, str]] = []
    for p in sorted(MODELS.glob("*.lean")):
        if p.name == "HashExternal.lean":
            continue
        rel = str(p.relative_to(ROOT))
        src = cet.strip_lean_comments(p.read_text())
        ns: list[str] = []
        for line in src.splitlines():
            m = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
            if m:
                ns.append(m.group(1))
                continue
            m = re.match(r"^end\s+([A-Za-z0-9_.]+)", line)
            if m and ns:
                ns.pop()
                continue
            m = re.match(
                r"^(?:(?:private|protected|noncomputable)\s+)*(axiom|opaque)\s+([A-Za-z0-9_.\u00ab\u00bb']+)",
                line,
            )
            if m:
                kw, name = m.group(1), m.group(2)
                if name == "core.mem.size_of":
                    continue  # template fun, tracked under fun_tmpl
                qname = ".".join(ns + [name]) if ns else name
                out.append(("model_axiom" if kw == "axiom" else "model_opaque", qname, rel))
    return out


def classify_axiom(kind: str, name: str, defined_in: str, reachable_m3: bool) -> tuple[str, str]:
    """Return (disposition, category) for any remaining axiom or opaque constant.
    Dispositions:
      D  = linked transparent KernelModel / external definition
      H  = host/stdlib effect, runtime, ABI, or opaque host choice (uninterpreted until law/contract)
      I  = in-house kernel slice boundary (opaque module/item on this pin)
      U  = mechanically unreachable from M1-M3 roots (not in elaborated constant closure)
      U? = reachable in constant closure behind an unproved dead-branch / dead-slot guard
           (not yet proved dead in Lean; must not be claimed `U`)
    """
    if not reachable_m3:
        return ("U", "unreachable-from-roots")

    if kind in ("model_axiom", "model_opaque"):
        if name.startswith("KernelModel."):
            return ("H", "model-collection-order-cap")
        if name.startswith("num_bigint.Model."):
            return ("H", "model-bigint-fmt")
        raise ValueError(f"Unclassified model axiom/opaque: {name}")

    if kind == "lib_opaque":
        if name == "System.Platform.numBits":
            return ("H", "lean-platform-usize-width")
        if name.startswith("Aeneas.Std.core.fmt."):
            return ("H", "host-fmt-diagnostic")
        if name.startswith("Aeneas.Std.core.str."):
            return ("H", "aeneas-lib-opaque-str")
        if name.startswith("Aeneas.Std.core.slice."):
            return ("U?", "unproved-dead-trait-slot")
        return ("H", "lib-opaque")

    if kind == "closure_mono":
        return ("H", "host-closure-mono")

    # Dead trait-dictionary slots never invoked by safe Rust (not yet proved dead in Lean).
    if name.endswith(".get_unchecked") or name.endswith(".get_unchecked_mut"):
        return ("U?", "unproved-dead-trait-slot")

    # M4 flat-image / packed-artifact branches (behind `flat = some _`; not yet proved dead end-to-end).
    if name.startswith("flat.") or name.startswith("storage.packed."):
        return ("U?", "unproved-flat-m4-only")

    # In-house kernel slice boundaries (opaque modules / items on the current pin).
    if name.startswith("limits."):
        return ("I", "in-house-limits")
    if name.startswith("synthetic."):
        return ("I", "in-house-synthetic-tls")
    if name.startswith("parse.checkers."):
        return ("I", "in-house-checkers")
    if name in ("parse.claim_range", "parse.catch_worker"):
        return ("I", "in-house-worker-boundary")
    if name == "declaration.Input.mutual_definition_block":
        return ("I", "in-house-mutual-def")
    if name == "inductive.add_typed":
        return ("I", "in-house-inductive")
    if name == "quotient.declare":
        return ("I", "in-house-quotient")

    # Host / Rust stdlib effectful & runtime boundaries.
    if defined_in == "models/KernelModel/HashExternal.lean":
        return ("H", "host-hash-primitive")
    if (
        name.endswith(".fmt")
        or name == "alloc.fmt.format"
        or name == "alloc.string.ToString.Blanket.to_string"
    ):
        return ("H", "host-fmt-diagnostic")
    if name.startswith("alloc.sync.Arc."):
        return ("H", "host-arc-aliasing")
    if name.startswith("core.sync.atomic."):
        return ("H", "host-atomic")
    if name.startswith("std.sync.poison.mutex."):
        return ("H", "host-mutex")
    if name.startswith("std.sync.once_lock."):
        return ("H", "host-oncelock")
    if name.startswith("std.panic.catch_unwind"):
        return ("H", "host-catch-unwind")
    if name == "core.any.TypeId":
        return ("H", "host-any-typeid")
    if name in ("std.env.var_os", "std.io.stdio._eprint"):
        return ("H", "host-env-stderr")
    if name in ("alloc.vec.Vec.capacity", "core.mem.size_of"):
        return ("H", "host-abi-capacity")

    raise ValueError(f"Unclassified reachable axiom: ({kind}) {name} in {defined_in}")


def main() -> int:
    if len(sys.argv) != 2:
        print(f"Usage: {sys.argv[0]} <dump_m1_deps_output.txt>", file=sys.stderr)
        return 2
    dump_path = pathlib.Path(sys.argv[1])
    secs, uses = parse_dump(dump_path)

    type_tmpl = cet.parse_template_axioms(GEN / "TypesExternal_Template.lean")
    fun_tmpl = cet.parse_template_axioms(GEN / "FunsExternal_Template.lean")
    fun_monos = cet.parse_template_closure_monos(GEN / "FunsExternal_Template.lean")
    type_impl = cet.parse_defined_names(
        [
            MODELS / "BigUintTypes.lean",
            MODELS / "StdTypes.lean",
            MODELS / "CollectionsTypes.lean",
            GEN / "TypesExternal.lean",
        ]
    )
    fun_impl = cet.parse_defined_names(
        [
            MODELS / "FxHash.lean",
            MODELS / "BigUint.lean",
            MODELS / "Std.lean",
            MODELS / "Collections.lean",
            MODELS / "HashExternal.lean",
            MODELS / "StdExtra.lean",
            GEN / "FunsExternal.lean",
        ]
    )
    model_internals = parse_model_internal_axioms_and_opaques()

    # Columns: kind, name, disposition, category, in_m1_pub, in_m1_cb, in_m1_m3,
    #          defined_in, m1_witness_parent, m1_m3_witness_parent, callsite_count
    use_counts: dict[str, int] = {}
    for target, _caller in uses:
        use_counts[target] = use_counts.get(target, 0) + 1

    rows: list[tuple[str, str, str, str, int, int, int, str, str, str, int]] = []
    seen_names: set[str] = set()

    def add_item(kind: str, name: str, is_def: bool, defined_in: str) -> None:
        in_pub = 1 if name in secs["M1_PUBLIC"] else 0
        in_cb = 1 if name in secs["M1_CALLBACKS"] else 0
        in_m3 = 1 if name in secs["M1_M3_CALLBACKS"] else 0
        via_m1 = (
            secs["M1_PUBLIC"][name][2]
            if in_pub
            else (secs["M1_CALLBACKS"][name][2] if in_cb else "-")
        )
        via_m3 = secs["M1_M3_CALLBACKS"][name][2] if in_m3 else "-"
        if is_def:
            disp = "D" if in_m3 else "U"
            cat = "linked-model-def" if in_m3 else "unreachable-from-roots"
        else:
            disp, cat = classify_axiom(kind, name, defined_in, bool(in_m3))
        rows.append(
            (
                kind,
                name,
                disp,
                cat,
                in_pub,
                in_cb,
                in_m3,
                defined_in,
                via_m1,
                via_m3,
                use_counts.get(name, 0),
            )
        )
        seen_names.add(name)

    for t in type_tmpl:
        if t not in type_impl:
            raise SystemExit(f"Missing template type: {t}")
        decl_kind, rel = type_impl[t]
        add_item("type", t, decl_kind != "axiom", rel)

    for f in fun_tmpl:
        if f not in fun_impl:
            raise SystemExit(f"Missing template fun: {f}")
        decl_kind, rel = fun_impl[f]
        add_item("fun", f, decl_kind != "axiom", rel)

    for m in fun_monos:
        add_item("closure_mono", f"{m}.closure_mono", False, "generated/Kernel/FunsExternal.lean")

    for kind, a, rel in model_internals:
        add_item(kind, a, False, rel)

    # Add every reachable library/Lean opaque constant not already in seen_names.
    for name, (tag, mod, _via) in sorted(secs["M1_M3_CALLBACKS"].items()):
        if tag == "OP" and name not in seen_names:
            add_item("lib_opaque", name, False, f"<module:{mod}>")

    # Verify that EVERY non-logical axiom reported by Lean in M1_M3_CALLBACKS is in our table!
    missing_from_table = []
    for name, (tag, mod, via) in secs["M1_M3_CALLBACKS"].items():
        if tag == "AX" and name not in seen_names:
            missing_from_table.append((name, mod, via))
    if missing_from_table:
        raise SystemExit(f"Elaborated axioms missing from inventory table: {missing_from_table}")

    INV.mkdir(parents=True, exist_ok=True)
    tsv_path = INV / "m1-closure.tsv"
    with tsv_path.open("w") as fp:
        fp.write(
            "kind\tname\tdisposition\tcategory\tin_m1_public\tin_m1_callbacks\tin_m1_m3_callbacks\t"
            "defined_in\tm1_witness_parent\tm1_m3_witness_parent\tm1_m3_callsites\n"
        )
        for r in rows:
            fp.write("\t".join(str(x) for x in r) + "\n")

    callsites_path = INV / "m1-callsites.tsv"
    # Deduplicate (target, caller) pairs while keeping sorted order.
    dedup_uses = list(dict.fromkeys(uses))
    with callsites_path.open("w") as fp:
        fp.write("target\tcaller\n")
        for target, caller in dedup_uses:
            fp.write(f"{target}\t{caller}\n")

    # Compute summary counts
    all_kinds = ("type", "fun", "closure_mono", "model_axiom", "model_opaque", "lib_opaque")
    all_disps = ("D", "H", "I", "U?", "U")

    def summarize(col_idx: int, label: str) -> list[str]:
        lines = [f"closure.{label}:"]
        for k in all_kinds:
            sub = [r for r in rows if r[0] == k and r[col_idx] == 1]
            if not sub and k in ("closure_mono", "model_opaque"):
                continue
            by_d = {d: sum(1 for r in sub if r[2] == d) for d in all_disps}
            lines.append(
                f"  {k:13s} reachable={len(sub):3d}  "
                f"D={by_d['D']:3d}  H={by_d['H']:3d}  I={by_d['I']:3d}  "
                f"U?={by_d['U?']:3d}  U={by_d['U']:3d}"
            )
        return lines

    stamp_lines: list[str] = []
    stamp_lines.append("# Generated by scripts/generate_inventory.py (elaborated Lean closure)")
    stamp_lines.append(
        "# Dispositions: D=linked transparent def, H=host/runtime/opaque axiom or choice, "
        "I=in-house slice boundary, U?=reachable behind unproved dead guard, "
        "U=mechanically unreachable from M1-M3 roots"
    )
    stamp_lines.append("")
    stamp_lines.append("[generated_stamp]")
    stamp_lines.extend((GEN / "Generated.stamp").read_text().splitlines())
    stamp_lines.append("")
    stamp_lines.append("[counts]")
    n_mod_ax = sum(1 for k, _, _ in model_internals if k == "model_axiom")
    n_mod_op = sum(1 for k, _, _ in model_internals if k == "model_opaque")
    stamp_lines.append(
        f"template.types={len(type_tmpl)}  template.funs={len(fun_tmpl)}  "
        f"template.closure_mono={len(fun_monos)}  "
        f"model.internal_axioms={n_mod_ax}  model.internal_opaques={n_mod_op}  "
        f"m1_m3.callsites={len(dedup_uses)}  unclassified=0"
    )
    stamp_lines.extend(summarize(4, "m1_public"))
    stamp_lines.extend(summarize(5, "m1_callbacks"))
    stamp_lines.extend(summarize(6, "m1_m3_callbacks"))
    stamp_lines.append("")
    stamp_lines.append("[sha256]")
    digest_files = sorted(
        [
            GEN / "Generated.stamp",
            GEN / "Types.lean",
            GEN / "Funs.lean",
            GEN / "Monotonicity.lean",
            GEN / "TypesExternal_Template.lean",
            GEN / "FunsExternal_Template.lean",
            GEN / "TypesExternal.lean",
            GEN / "FunsExternal.lean",
            ROOT / "models" / "KernelModel.lean",
            tsv_path,
            callsites_path,
        ]
        + list(MODELS.glob("*.lean"))
    )
    for p in digest_files:
        stamp_lines.append(f"{sha256(p)}  {p.relative_to(ROOT)}")

    stamp_path = INV / "m1-closure.stamp"
    stamp_path.write_text("\n".join(stamp_lines) + "\n")
    print(stamp_path.read_text())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
