#!/usr/bin/env python3
"""Every file check-image.py, check-closure-stamp.py, the host graph controls and the gate's binder lists read lies under
an entry of inputs.txt.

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


# kernel-audit.sh's fingerprint hashes inputs.txt and the `ls-tree -r` of its entries. The edited tree's objects go to a
# temporary object directory, with the repository's as an alternate, so the edit is a complete tree that leaves the
# repository untouched.
objects = subprocess.check_output(["git", "-C", top, "rev-parse", "--path-format=absolute", "--git-path", "objects"],
                                  text=True).strip()
with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, GIT_INDEX_FILE=f"{tmp}/index", GIT_OBJECT_DIRECTORY=f"{tmp}/objects",
               GIT_ALTERNATE_OBJECT_DIRECTORIES=objects)
    os.mkdir(f"{tmp}/objects")
    git = lambda *args, **kw: subprocess.check_output(["git", "-C", top, *args], env=env, **kw)
    git("read-tree", "HEAD")
    blob = git("hash-object", "-w", "--stdin", input=b"file\tdeclaration\tvariable\tcount\n").decode().strip()
    git("update-index", "--add", "--cacheinfo", f"100644,{blob},kernel/verification/audit/required-binders.tsv")
    edited = git("write-tree").decode().strip()
    # Every object the edited tree reaches exists (`fsck --full` would check the whole shared repository).
    if subprocess.run(["git", "-C", top, "rev-list", "--objects", "--missing=error", edited], env=env,
                      capture_output=True).returncode != 0:
        raise SystemExit("the edited tree reaches a missing object")
    changed = git("ls-tree", "-r", edited, "--", *entries) != git("ls-tree", "-r", "HEAD", "--", *entries)
if not changed:
    raise SystemExit("an edit to required-binders.tsv leaves the audit inputs key unchanged")
print("an edit to required-binders.tsv changes the audit inputs key")
