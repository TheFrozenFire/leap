#!/usr/bin/env python3
"""Refuse a generated image whose `flat.fingerprint` is not the stamped kernel's build ABI.

Usage: check-fingerprint.py KERNEL_DIR FUNS_EXTERNAL.lean

`flat::fingerprint` is opaque (check-opaque-sources.py pins its text): it parses `env!("KERNEL_BASE_ABI")`, which
`kernel/build.rs` sets to an FNV-1a hash over the bytes of every `.rs` and `.ndjson` file under `src`, each directory's
entries visited in sorted path order. FunsExternal.lean models it as that constant, which must be this kernel's.
"""
import pathlib
import re
import sys


def build_abi(src):
    """KERNEL_BASE_ABI as kernel/build.rs computes it."""
    h = 0xcbf29ce484222325

    def walk(path):
        nonlocal h
        for entry in sorted(path.iterdir(), key=lambda p: p.parts):
            if entry.is_dir():
                walk(entry)
            elif entry.suffix in (".rs", ".ndjson"):
                for b in entry.read_bytes():
                    h = ((h ^ b) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF

    walk(src)
    return h


def main(kernel, funs_external):
    [constant] = re.findall(r"^def flat\.fingerprint : Result Std\.U64 := ok (0x[0-9a-f]+)#u64$",
                            open(funs_external).read(), re.M) or [None]
    if constant is None:
        raise SystemExit(f"{funs_external} has no `def flat.fingerprint : Result Std.U64 := ok 0x…#u64`")
    abi = build_abi(pathlib.Path(kernel) / "src")
    if int(constant, 16) != abi:
        raise SystemExit(f"flat.fingerprint is {constant}, but the kernel's KERNEL_BASE_ABI is 0x{abi:016x}")
    print(f"check-fingerprint: flat.fingerprint is the kernel's KERNEL_BASE_ABI 0x{abi:016x}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: check-fingerprint.py KERNEL_DIR FUNS_EXTERNAL.lean")
    main(sys.argv[1], sys.argv[2])
