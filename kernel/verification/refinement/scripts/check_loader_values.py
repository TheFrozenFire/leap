#!/usr/bin/env python3
"""Check the loader ABI, rejection errors, cast sites and cast results against the stamped Rust kernel."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_external_templates import GEN, ROOT

LOADER = Path(__file__).parent / "loader"
CASTS = {
    ("U32", "U8"): "u32ToBytes",
    ("U64", "U8"): "u64ToBytes",
    ("U8", "U32"): "bytesToU32",
    ("U8", "U64"): "bytesToU64",
}


def slice_term(words, scalar):
    values = ", ".join(f"{n}#{scalar.lower()}" for n in words)
    return f"(Slice.from [{values}] (by scalar_tac))"


def compare_cast(src, dst, words, result):
    lemma = CASTS[src, dst]
    source = slice_term(words, src)
    target = "fail Error.panic" if result is None else f"ok {slice_term(result, dst)}"
    call = (f"bytemuck.cast_slice (bytemuck.no_uninit.NoUninit.Blanket {src}.Insts.BytemuckPodPod) "
            f"(bytemuck.anybitpattern.AnyBitPattern.Blanket {dst}.Insts.BytemuckPodPod) {source}")
    lines = [f"example : {call} = {target} := by", "  unfold bytemuck.cast_slice", f"  rw [{lemma}]"]
    if result is None:
        lines.append("  rfl")
    else:
        codec = "decode, List.range_succ, List.mapM, List.mapM.loop" if src == "U8" else f"encode, core.num.{src}.to_le_bytes, BitVec.toLEBytes"
        lines.extend([f"  simp [{codec}, bounded, show {len(result)} ≤ Usize.max by scalar_tac]", "  all_goals rfl"])
    return "\n".join(lines)


def main():
    stamp = dict(line.split(" ", 1) for line in (GEN / "Generated.stamp").read_text().splitlines())
    if stamp["patches"] != "none" or stamp["mode"] != "whole":
        raise ValueError("the loader contract requires an unpatched whole extraction")
    subprocess.run(["lake", "build", "Kernel.Loader"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", str(LOADER / "CastUses.lean")], cwd=ROOT, check=True)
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
        equations = ["import Kernel.Loader", "open Aeneas Aeneas.Std Result Kernel KernelModel.FlatCast",
                     f"example : flat.fingerprint = ok 0x{match[1]}#u64 := by rfl"]
        seen = []
        rejections = set()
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
            src, dst, raw, observed = row.split("\t")
            words, result = json.loads(raw), json.loads(observed)
            seen.append((src, dst, result is None))
            equations.append(compare_cast(src, dst, words, result))
        if "Eof" not in rejections:
            raise ValueError("missing EOF rejection")
        expected = [(a, b, False) for a, b in CASTS] + [("U8", "U32", True), ("U8", "U64", True)]
        if sorted(seen) != sorted(expected):
            raise ValueError(f"unexpected cast outcomes: {seen}")
        file = temp / "LoaderValues.lean"
        file.write_text("\n\n".join(equations) + "\n")
        subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT, check=True)
        for row in rows:
            print(f"checked\t{row}")
        print(f"Checked loader fingerprint {match[1]} and {len(rejections)} rejection and {len(seen)} cast outcomes at {stamp['commit']}.")


if __name__ == "__main__":
    main()
