#!/usr/bin/env python3
"""replay.lean replays exactly the named module with stock replayFromImports: it accepts a module with a theorem
(behind comment lines that look like a block comment), a module of imports alone and a valid module importing an
unchecked one (only a module's own declarations are rechecked), and rejects a module that does not exist, a module
holding a declaration the kernel never checked, and a run that imports a `LeanChecker` other than the toolchain's.

Run under `lake env` in the refinement workspace: the modules are compiled and replayed with the pinned toolchain's
`lean` (`LEAN`), the modules from a temporary directory on LEAN_PATH.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

audit = Path(__file__).resolve().parents[1]
LEAN = os.environ["LEAN"]
MODULES = {
    "Mixed": "import Init\n-- /-\ntheorem exampleName : True := by trivial\n-- -/\n",
    "Empty": "import Init\n",
    "Bad": ("import Lean\nopen Lean\nset_option debug.skipKernelTC true\n"
            "def badDecl : Declaration := .defnDecl {\n"
            "  name := `Bad.bad, levelParams := [], type := mkConst `Nat, value := mkConst `Bool.true,\n"
            "  hints := .opaque, safety := .safe }\n"
            "run_meta addDecl badDecl\n"),
    "ImportsBad": "import Bad\ntheorem importsBad : True := trivial\n",
}
# A LeanChecker whose replayFromImports checks nothing, found before the toolchain's on LEAN_PATH.
SHADOW = "import Lean\nopen Lean\nunsafe def replayFromImports (_ : Name) : IO Unit := pure ()\n"

with tempfile.TemporaryDirectory() as tmp:
    for name, text in MODULES.items():
        (Path(tmp) / f"{name}.lean").write_text(text)
        subprocess.run([LEAN, "--root=.", "-o", f"{name}.olean", f"{name}.lean"], check=True, cwd=tmp,
                       env=dict(os.environ, LEAN_PATH=tmp))

    shadow = Path(tmp) / "shadow"
    shadow.mkdir()
    (shadow / "LeanChecker.lean").write_text(SHADOW)
    subprocess.run([LEAN, "--root=.", "-o", "LeanChecker.olean", "LeanChecker.lean"], check=True, cwd=shadow,
                   env=dict(os.environ, LEAN_PATH=str(shadow)))

    def replay(module, path=tmp):
        result = subprocess.run([LEAN, str(audit / "replay.lean")], capture_output=True, text=True,
                                env=dict(os.environ, LEAN_PATH=path, REPLAY_MODULE=module))
        return result.returncode, result.stdout + result.stderr

    # A positive case exits 0 and ends with the marker; a negative one exits 1 (an error, not a crash), has no marker
    # and reports why.
    cases = (("Mixed", tmp, None), ("Empty", tmp, None), ("ImportsBad", tmp, None),
             ("Missing", tmp, "unknown module prefix 'Missing'"),
             ("Bad", tmp, "(kernel) declaration type mismatch, 'Bad.bad' has type"),
             ("Mixed", f"{shadow}:{tmp}", "resolved to"))
    for module, path, reason in cases:
        code, out = replay(module, path)
        marker = f"replayed {module}"
        lines = out.splitlines()
        if reason is None:
            ok = code == 0 and lines.count(marker) == 1 and lines[-1] == marker and \
                any(l.startswith("leanchecker-olean ") for l in lines)
        else:
            ok = code == 1 and marker not in lines and reason in out
        print(f"{module}{' (shadow LeanChecker)' if path != tmp else ''}: exit {code}, "
              f"{'as expected' if ok else 'UNEXPECTED'}")
        if not ok:
            sys.exit(f"{module}:\n{out}")
