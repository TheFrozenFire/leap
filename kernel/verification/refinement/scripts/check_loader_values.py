#!/usr/bin/env python3
"""Check the loader ABI, rejection errors, cast sites and cast results against the stamped Rust kernel."""
import csv
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_external_templates import GEN, MODELS, ROOT, parse_defined_names

LOADER = Path(__file__).parent / "loader"
CASTS = {
    ("U32", "U8"): "u32ToBytes",
    ("U64", "U8"): "u64ToBytes",
    ("U8", "U32"): "bytesToU32",
    ("U8", "U64"): "bytesToU64",
}


def container_term(container, words, scalar):
    values = ", ".join(f"{n}#{scalar.lower()}" for n in words)
    return f"({container}.from [{values}] (by scalar_tac))"


def compare_cast(src, dst, words, result):
    lemma = CASTS[src, dst]
    source = container_term("Slice", words, src)
    target = "fail Error.panic" if result is None else f"ok {container_term("Slice", result, dst)}"
    call = (f"bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket {src}.Insts.BytemuckPodPod) "
            f"(bytemuck.anybitpattern.AnyBitPattern.Blanket {dst}.Insts.BytemuckPodPod) {source}")
    lines = [f"example : {call} = {target} := by", "  unfold bytemuck.cast_slice", f"  rw [{lemma}]"]
    if result is None:
        lines.append("  rfl")
    else:
        codec = "decode, List.range_succ, List.mapM, List.mapM.loop" if src == "U8" else f"encode, core.num.{src}.to_le_bytes, BitVec.toLEBytes"
        lines.extend([f"  simp [{codec}, bounded, show {len(result)} ≤ Usize.max by scalar_tac]", "  all_goals rfl"])
    return "\n".join(lines)


def compare_library(fields):
    if fields[0] == "slice-array":
        _, left, right, eq, ne = fields
        source = container_term("Slice", json.loads(left), "U8")
        array_values = json.loads(right)
        array = container_term("Array", array_values, "U8")
        count = len(array_values)
        return [
            f"#guard match (Slice.Insts.CoreCmpPartialEqArray.{name} (N := {count}#usize) "
            f"core.cmp.PartialEqU8 {source} {array}).match with | .ok b => b == {expected} | _ => false"
            for name, expected in (("eq", eq), ("ne", ne))
        ]
    _, start, end, new_start, new_end = fields
    return [f"#guard match (core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneU32 "
            f"⟨{int(start)}#u32, {int(end)}#u32⟩).match with "
            f"| .ok r => r.start == {int(new_start)}#u32 && r.end == {int(new_end)}#u32 | _ => false"]


def add_checked_case(equations, counts, name, command):
    index = sum(counts.values())
    label = f"LoaderValueCase.c{index}"
    if command.startswith("#guard "):
        equations.extend([command, f"noncomputable def {label} : Bool := {command.removeprefix('#guard ')}"])
    elif command.startswith("example "):
        equations.append(f"theorem {label} {command.removeprefix('example ')}")
    else:
        raise ValueError(f"unrecognized loader comparison: {command}")
    equations.append(f"#check_case_reference {label} {name}")
    counts[name] = counts.get(name, 0) + 1


def write_coverage(counts):
    path = ROOT / ".lake/build/loader-value-coverage.tsv"
    with path.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("name", "comparison", "cases", "host_refinement_row", "scope"))
        for name, count in sorted(counts.items()):
            scope = ""
            if name.startswith("Slice.Insts.CoreCmpPartialEqArray."):
                scope = "primitive u8 equality"
            elif name == "core.ops.range.Range.Insts.CoreCloneClone.clone":
                scope = "primitive u32 clone"
            writer.writerow((name, "direct on listed cases", count, name, scope))
        for name, (kind, _) in sorted(parse_defined_names([MODELS / "FlatCast.lean"]).items()):
            if kind == "def":
                writer.writerow((name, "cast model helper", "", "bytemuck.cast_slice",
                                 "separate coverage requires comparison through every caller"))
        for name in ("flat.Mapped.Insts.CoreCloneClone.clone", "flat.mapped_bytes", "flat.Image.load"):
            writer.writerow((name, "conditional on backing interpretation", "", name, ""))
        for name in ("flat.bad", "flat.Rejection.into_io"):
            writer.writerow((name, "opaque error constructor interpretation", "", name, ""))
    print(f"Loader coverage and host-refinement rows: {path}")


def main():
    stamp = dict(line.split(" ", 1) for line in (GEN / "Generated.stamp").read_text().splitlines())
    if stamp["patches"] != "none" or stamp["mode"] != "whole":
        raise ValueError("the loader contract requires an unpatched whole extraction")
    subprocess.run(["lake", "build", "Kernel.Loader"], cwd=ROOT, check=True)
    for check in ("CastUses.lean", "UnusedExternals.lean"):
        subprocess.run(["lake", "env", "lean", str(LOADER / check)], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as workspace:
        temp = Path(workspace)
        archive = temp / "kernel.tar"
        with archive.open("wb") as stream:
            subprocess.run(["git", "archive", stamp["commit"], "kernel"], cwd=ROOT.parents[2], stdout=stream, check=True)
        subprocess.run(["tar", "-xf", str(archive)], cwd=temp, check=True)
        kernel = temp / "kernel"
        (kernel / "examples").mkdir(exist_ok=True)
        example = kernel / "examples/loader_values"
        shutil.copytree(kernel / "src", example)
        shutil.copyfile(LOADER / "values.rs", example / "main.rs")
        for module in ("library.rs", "decoder.rs"):
            shutil.copyfile(LOADER / module, example / module)
        with (example / "flat.rs").open("a") as source:
            source.write("\n" + (LOADER / "rejections.rs").read_text())
        # Cargo executes the stamped build.rs over the original src tree; the probe lives in examples.
        cargo_env = {**os.environ, "CARGO_TARGET_DIR": str(temp / "target"),
                     "CARGO_ENCODED_RUSTFLAGS": "-Cdebug-assertions=no\x1f-Coverflow-checks=no"}
        proc = subprocess.run(["rustup", "run", "nightly-2026-09-17", "cargo", "run", "--locked",
                               "--release", "--quiet", "--example", "loader_values"], cwd=kernel, text=True,
                              stdout=subprocess.PIPE, env=cargo_env, check=True)
        abi_line, *rows = proc.stdout.splitlines()
        match = re.fullmatch(r"KERNEL_BASE_ABI\t([0-9a-f]{16})", abi_line)
        if not match:
            raise ValueError(f"invalid build-script fingerprint: {abi_line}")
        fingerprint = 0xcbf29ce484222325
        inputs = sorted((p for p in (kernel / "src").rglob("*") if p.suffix in {".rs", ".ndjson"}),
                        key=lambda p: p.parts)
        for source in inputs:
            for byte in source.read_bytes():
                fingerprint = ((fingerprint ^ byte) * 0x100000001b3) & 0xffffffffffffffff
        if not inputs or f"{fingerprint:016x}" != match[1]:
            raise ValueError(f"{len(inputs)} ABI inputs give {fingerprint:016x}, but Cargo supplied {match[1]}")
        references = (LOADER.parent / "external_values/CaseReferences.lean").read_text()
        counts = {}
        equations = ["import Kernel.Loader", "import Lean", references,
                     "open Aeneas Aeneas.Std Result Kernel KernelModel.FlatCast"]
        add_checked_case(equations, counts, "flat.fingerprint",
                         f"example : flat.fingerprint = ok 0x{match[1]}#u64 := by rfl")
        equations.append((LOADER / "DecoderPrelude.lean").read_text())
        seen = []
        rejections = set()
        library_cases = {"slice-array": 0, "range-clone": 0}
        for row in rows:
            if row.startswith("rejection\t"):
                _, variant, kind, message = row.split("\t")
                if not re.fullmatch(r"[A-Z][a-zA-Z0-9]*", variant) or variant in rejections:
                    raise ValueError(f"invalid or repeated rejection: {variant}")
                if (variant, kind) == ("Eof", "UnexpectedEof"):
                    error = "flat.unexpectedEofError"
                elif variant != "Eof" and kind == "InvalidData":
                    error = f"(flat.invalidDataError (toStr {json.dumps(message, ensure_ascii=False)}))"
                else:
                    raise ValueError(f"unexpected rejection kind: {row}")
                equations.append(f"example : flat.Rejection.into_io .{variant} = ok {error} := by rfl")
                rejections.add(variant)
                continue
            fields = row.split("\t")
            if fields[0] == "decoder":
                _, symbol, command = fields
                add_checked_case(equations, counts, symbol, command)
                continue
            if fields[0] in library_cases:
                names = (["Slice.Insts.CoreCmpPartialEqArray.eq", "Slice.Insts.CoreCmpPartialEqArray.ne"]
                         if fields[0] == "slice-array" else ["core.ops.range.Range.Insts.CoreCloneClone.clone"])
                for name, command in zip(names, compare_library(fields), strict=True):
                    add_checked_case(equations, counts, name, command)
                library_cases[fields[0]] += 1
                continue
            src, dst, raw, observed = fields
            words, result = json.loads(raw), json.loads(observed)
            seen.append((src, dst, result is None))
            add_checked_case(equations, counts, "bytemuck.cast_slice", compare_cast(src, dst, words, result))
        for name in ("alloc.string.String.from_utf8", "num_bigint.biguint.BigUint.from_bytes_le",
                     "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold"):
            if name not in counts:
                raise ValueError(f"missing decoder comparison for {name}")
        if not all(library_cases.values()):
            raise ValueError(f"missing library cases: {library_cases}")
        if "Eof" not in rejections:
            raise ValueError("missing EOF rejection")
        expected = [(a, b, False) for a, b in CASTS] + [("U8", "U32", True), ("U8", "U64", True)]
        if sorted(seen) != sorted(expected):
            raise ValueError(f"unexpected cast outcomes: {seen}")
        file = temp / "LoaderValues.lean"
        file.write_text("\n\n".join(equations) + "\n")
        subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT, check=True)
        write_coverage(counts)
        for row in rows:
            print(f"checked\t{row}")
        print(f"Checked fingerprint {match[1]}, {len(rejections)} rejections, {len(seen)} casts, "
              f"{2 * library_cases['slice-array']} slice/array comparisons and {library_cases['range-clone']} "
              f"range clones at {stamp['commit']}.")


if __name__ == "__main__":
    main()
