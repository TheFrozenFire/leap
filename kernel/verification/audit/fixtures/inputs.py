#!/usr/bin/env python3
"""The image, closure stamp and host graph controls read only paths covered by inputs.txt.

inputs.txt keys the cached audit (bench/remote/kernel-audit.sh), so a checked input outside it could change without
invalidating a cached verdict.
"""
from pathlib import Path
import posixpath
import runpy
import subprocess

audit = Path(__file__).resolve().parents[1]
image = runpy.run_path(str(audit / "check-image.py"))
stamp = runpy.run_path(str(audit / "check-closure-stamp.py"))
entries = [line for line in (audit / "inputs.txt").read_text().splitlines() if line and not line.startswith("#")]
refinement = stamp["REFINEMENT"]


def ls(directory):
    out = subprocess.check_output(["git", "ls-tree", "-r", "-z", "--full-tree", "--name-only", "HEAD", "--",
                                   posixpath.normpath(f"{refinement}/{directory}") + "/"])
    return [posixpath.relpath(p, refinement) for p in out.decode().split("\0") if p]


models = [p for p in ls("models/KernelModel") if posixpath.dirname(p) == "models/KernelModel" and p.endswith(".lean")]
patches = [p for p in ls("../aeneas/patches") if posixpath.dirname(p) == "../aeneas/patches"]
paths = [image["STAMP"], image["TRANSLATE"], image["CALLS"], *image["KERNEL_PATHS"],
         image["ROOT"] + "/generated/Kernel/Types.lean", image["ROOT"] + "/generated/Kernel/Funs.lean",
         image["ROOT"] + "/generated/Kernel/FunsExternal.lean", posixpath.normpath(f"{refinement}/{stamp['STAMP']}"),
         *(posixpath.normpath(f"{refinement}/{name}") for name in stamp["closure_digest_names"](models, patches))]
paths.extend([
    "kernel/verification/audit/fixtures/host-graph.py",
    "kernel/verification/aeneas/gen-host-graph.py",
    "kernel/verification/aeneas/unused-opaque.tsv",
    f"{refinement}/scripts/check_external_templates.py",
])
outside = [p for p in paths if not any(p == e or p.startswith(e + "/") for e in entries)]
if outside:
    raise SystemExit("checked inputs outside inputs.txt: " + ", ".join(outside))
print(f"{len(paths)} checked inputs, all under inputs.txt")
