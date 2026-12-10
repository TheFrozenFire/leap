#!/usr/bin/env python3
"""The controls of check-opaque-sources.py: on a copy of the stamped kernel's sources, a change inside each pinned item,
a change inside a string literal of one (an added space, a `//`, a brace), a second item under a pinned header and a
block comment must each be refused, naming the item or the file.

Usage: check-opaque-sources-control.py KERNEL_DIR
"""
import importlib.util
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("sources", here / "check-opaque-sources.py")
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)


def refused(kernel, reason):
    run = subprocess.run([sys.executable, str(here / "check-opaque-sources.py"), str(kernel)], capture_output=True,
                         text=True)
    if run.returncode == 0 or reason not in run.stdout + run.stderr:
        raise SystemExit(f"check-opaque-sources did not refuse with '{reason}':\n{run.stdout}{run.stderr}")


def main(kernel):
    run = subprocess.run([sys.executable, str(here / "check-opaque-sources.py"), kernel], capture_output=True, text=True)
    if run.returncode != 0:
        raise SystemExit(f"check-opaque-sources refused the unchanged kernel:\n{run.stdout}{run.stderr}")
    with tempfile.TemporaryDirectory() as work:
        copy = pathlib.Path(work) / "kernel"
        shutil.copytree(pathlib.Path(kernel) / "src", copy / "src")

        def mutated(path, change, reason):
            file = copy / "src" / path
            original = file.read_text()
            file.write_text(change(original))
            refused(copy, reason)
            file.write_text(original)

        for name, path, header, _ in sources.ITEMS:
            # The header as it is written in the file: its lexemes with any whitespace between them.
            written = re.compile(r"\s*".join(map(re.escape, header.split(" "))))

            def inside(text):
                found = list(written.finditer(text))
                if len(found) != 1:
                    raise SystemExit(f"{name}: its header is not written once in {path}")
                return text[:found[0].end()] + " 0" + text[found[0].end():]

            mutated(path, inside, f"{name} differs from its reviewed source")
        fingerprint = "leap_kernel::flat::fingerprint"
        for literal in ('"kernel  ABI fingerprint"', '"kernel // ABI fingerprint"', '"kernel { ABI fingerprint"'):
            mutated("flat.rs", lambda text: text.replace('"kernel ABI fingerprint"', literal),
                    f"{fingerprint} differs from its reviewed source")
        name, path, header, expected = sources.ITEMS[0]
        mutated(path, lambda text: text + "\n" + expected + "\n", f"{name}: its header `{header}` occurs 2 times")
        mutated(path, lambda text: text + "\n/* a block comment */\n", f"{path} has a block comment")
    print(f"check-opaque-sources-control: a change inside each of the {len(sources.ITEMS)} items, three changes inside a "
          f"string literal, a second item and a block comment are refused")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-opaque-sources-control.py KERNEL_DIR")
    main(sys.argv[1])
