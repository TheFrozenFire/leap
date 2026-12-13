#!/usr/bin/env python3
"""Every file check-image.py, check-closure-stamp.py and the gate's binder lists read lies under an entry of inputs.txt.

inputs.txt keys the cached audit (bench/remote/kernel-audit.sh), so a checked input outside it could change without
invalidating a cached verdict. An edit to required-binders.tsv changes that key: the tree entries of inputs.txt's paths.
"""
from pathlib import Path
import posixpath
import os
import runpy
import subprocess
import tempfile

audit = Path(__file__).resolve().parents[1]
top = subprocess.check_output(["git", "-C", str(audit), "rev-parse", "--show-toplevel"], text=True).strip()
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
         *(posixpath.normpath(f"{refinement}/{name}") for name in stamp["closure_digest_names"](models, patches)),
         "kernel/verification/audit/required-binders.tsv", "kernel/verification/audit/premise-families.txt"]
outside = [p for p in paths if not any(p == e or p.startswith(e + "/") for e in entries)]
if outside:
    raise SystemExit("checked inputs outside inputs.txt: " + ", ".join(outside))
print(f"{len(paths)} checked inputs, all under inputs.txt")


def key(tree):
    """What kernel-audit.sh's fingerprint hashes besides inputs.txt itself."""
    return subprocess.check_output(["git", "-C", top, "ls-tree", "-r", tree, "--", *entries])


with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, GIT_INDEX_FILE=f"{tmp}/index")
    subprocess.run(["git", "-C", top, "read-tree", "HEAD"], env=env, check=True)
    blob = subprocess.check_output(["git", "-C", top, "hash-object", "--stdin"],
                                   input=b"file\tdeclaration\tvariable\tcount\n")
    subprocess.run(["git", "-C", top, "update-index", "--add", "--cacheinfo", f"100644,{blob.decode().strip()},"
                    "kernel/verification/audit/required-binders.tsv"], env=env, check=True)
    edited = subprocess.check_output(["git", "-C", top, "write-tree", "--missing-ok"], env=env, text=True).strip()
if key(edited) == key("HEAD"):
    raise SystemExit("an edit to required-binders.tsv leaves the audit inputs key unchanged")
print("an edit to required-binders.tsv changes the audit inputs key")
