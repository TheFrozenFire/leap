"""Materialize the pinned Rust source in a private directory."""
from contextlib import contextmanager
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
STAMP = ROOT / "generated/Kernel/Generated.stamp"


def build_stamp():
    stamp = dict(line.split(" ", 1) for line in STAMP.read_text().splitlines())
    if not re.fullmatch(r"[a-f0-9]{40}", stamp["commit"]):
        raise ValueError(f"{STAMP} must identify the full Rust commit")
    if stamp["patches"] != "none":
        raise ValueError(f"{STAMP} records Rust patches; the extraction takes the stated commit unchanged")
    return stamp


@contextmanager
def stamped_kernel():
    stamp = build_stamp()
    with tempfile.TemporaryDirectory(prefix="kernel-linked-values-") as work:
        work = Path(work)
        archive = work / "kernel.tar"
        subprocess.run(["git", "archive", "-o", str(archive), stamp["commit"],
                        "kernel/src", "kernel/Cargo.lock", "kernel/Cargo.toml", "kernel/build.rs"],
                       cwd=ROOT.parents[2], check=True)
        subprocess.run(["tar", "-xf", str(archive), "-C", str(work)], check=True)
        kernel = work / "kernel"
        (kernel / "examples").mkdir()
        yield kernel
