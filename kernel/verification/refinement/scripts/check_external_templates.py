#!/usr/bin/env python3
"""Verify that every external type and function in the raw Aeneas templates
(`TypesExternal_Template.lean`, `FunsExternal_Template.lean`) is linked with the
same fully qualified name in `KernelModel.*` or `Kernel.{TypesExternal,FunsExternal}.lean`,
and print SHA-256 digests for all generated cores, raw templates, and reviewed models."""
import hashlib
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
GEN = ROOT / "generated" / "Kernel"
MODELS = ROOT / "models" / "KernelModel"


def sha256(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def parse_template_axioms(path: pathlib.Path) -> list[str]:
    src = path.read_text()
    pat = re.compile(r"^axiom\s+(?:\n\s*)?([A-Za-z0-9_.\u00ab\u00bb']+)", re.M)
    return list(dict.fromkeys(pat.findall(src)))


def parse_defined_names(paths: list[pathlib.Path]) -> dict[str, tuple[str, str]]:
    """Returns map: qualified_name -> (kind, file_relpath)."""
    out: dict[str, tuple[str, str]] = {}
    for p in paths:
        rel = str(p.relative_to(ROOT))
        src = p.read_text()
        ns: list[str] = []
        lines = src.splitlines()
        i = 0
        while i < len(lines):
            line = lines[i]
            m = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
            if m:
                ns.append(m.group(1))
                i += 1
                continue
            m = re.match(r"^end\s+([A-Za-z0-9_.]+)", line)
            if m and ns:
                ns.pop()
                i += 1
                continue
            m = re.match(
                r"^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
                r"(axiom|def|abbrev|structure|inductive)\s*$",
                line,
            )
            if m and i + 1 < len(lines):
                m2 = re.match(r"^\s*([A-Za-z0-9_.\u00ab\u00bb']+)", lines[i + 1])
                if m2:
                    kind, name = m.group(1), m2.group(1)
                    qname = ".".join(ns + [name]) if ns else name
                    out[qname] = (kind, rel)
                    out[name] = (kind, rel)
                    i += 2
                    continue
            m = re.match(
                r"^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
                r"(axiom|def|abbrev|structure|inductive)\s+([A-Za-z0-9_.\u00ab\u00bb']+)",
                line,
            )
            if m:
                kind, name = m.group(1), m.group(2)
                qname = ".".join(ns + [name]) if ns else name
                out[qname] = (kind, rel)
                out[name] = (kind, rel)
            i += 1
    return out


def main() -> int:
    type_tmpl = parse_template_axioms(GEN / "TypesExternal_Template.lean")
    fun_tmpl = parse_template_axioms(GEN / "FunsExternal_Template.lean")

    type_impl = parse_defined_names(
        [
            MODELS / "BigUintTypes.lean",
            MODELS / "StdTypes.lean",
            MODELS / "CollectionsTypes.lean",
            GEN / "TypesExternal.lean",
        ]
    )
    fun_impl = parse_defined_names(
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

    missing_types = [t for t in type_tmpl if t not in type_impl]
    missing_funs = [f for f in fun_tmpl if f not in fun_impl]

    def_types = [t for t in type_tmpl if t in type_impl and type_impl[t][0] != "axiom"]
    ax_types = [t for t in type_tmpl if t in type_impl and type_impl[t][0] == "axiom"]

    def_funs = [f for f in fun_tmpl if f in fun_impl and fun_impl[f][0] != "axiom"]
    ax_funs = [f for f in fun_tmpl if f in fun_impl and fun_impl[f][0] == "axiom"]

    print(
        f"Types template: {len(type_tmpl)} total | {len(def_types)} defined in KernelModel | "
        f"{len(ax_types)} opaque axioms | {len(missing_types)} missing"
    )
    print(
        f"Funs  template: {len(fun_tmpl)} total | {len(def_funs)} defined in KernelModel | "
        f"{len(ax_funs)} remaining axioms (9 HashExternal + {len(ax_funs)-9} FunsExternal) | "
        f"{len(missing_funs)} missing"
    )
    if missing_types:
        print("MISSING TYPES:", missing_types, file=sys.stderr)
    if missing_funs:
        print("MISSING FUNS:", missing_funs, file=sys.stderr)

    print("\n--- Digests ---")
    for p in sorted(
        [
            GEN / "Types.lean",
            GEN / "Funs.lean",
            GEN / "TypesExternal_Template.lean",
            GEN / "FunsExternal_Template.lean",
            GEN / "TypesExternal.lean",
            GEN / "FunsExternal.lean",
            GEN / "Generated.stamp",
        ]
        + list(MODELS.glob("*.lean"))
    ):
        print(f"  {sha256(p)[:16]}  {p.relative_to(ROOT)}")

    return 1 if (missing_types or missing_funs) else 0


if __name__ == "__main__":
    raise SystemExit(main())
