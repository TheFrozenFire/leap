#!/usr/bin/env python3
"""unused-premises.lean reports exactly the unused propositional leading binders of a fixture module's theorems.

It reports a named binder, `_x`, each discarded form (`have _ := h`, `have _ : T := h`, `let _ := h`,
`let _ : T := h`, in a term and in a tactic proof, and the beta redex `(fun _ => e) h`) and an anonymous arrow premise
introduced as `_`, marks a sorried theorem open, and leaves alone a used `_x`, a binder used in the body of a dead
`let`, a binder a later binder's type or only the conclusion mentions, a binder nested in the conclusion and a binder
that is not a proposition.

Run under `lake env` in the refinement workspace: the module is compiled with the pinned toolchain's `lean` (`LEAN`)
into a temporary directory on LEAN_PATH, under a project library's name.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

audit = Path(__file__).resolve().parents[1]
LEAN = os.environ["LEAN"]
MODULE = "Layered.ScanFixture"
SOURCE = """import Init
namespace ScanFixture
theorem named (h : 1 = 1) : True := trivial
theorem underscored (_h : 1 = 1) : True := trivial
theorem haveTerm (h : 1 = 1) : True := have _ := h; trivial
theorem haveTyped (h : 1 = 1) : True := have _ : 1 = 1 := h; trivial
theorem letTerm (h : 1 = 1) : True := let _ := h; trivial
theorem letTyped (h : 1 = 1) : True := let _ : 1 = 1 := h; trivial
theorem haveTactic (h : 1 = 1) : True := by
  have _ := h
  trivial
theorem betaDiscard (h : 1 = 1) : True := (fun _ => trivial) h
theorem underDeadLet (h : 1 = 1) (k : 2 = 2) : 1 = 1 := let _ := k; h
theorem inConclusion (h : 1 = 1) : (fun _ : 1 = 1 => True) h := trivial
theorem arrow : 1 = 1 → True := fun _ => trivial
theorem arrowTactic : 1 = 1 → True := by
  intro _
  trivial
theorem secondOfTwo (n : Nat) (h : n = n) (k : 2 = 2) : n = n := h
theorem opened (h : 1 = 1) : 2 = 3 := sorry
theorem usedUnderscore (_h : 1 = 1) : 1 = 1 := _h
theorem dependent (h : 1 = 1) (k : h = h) : True := trivial
theorem nested : True ∧ ∀ (h : 1 = 1), True := ⟨trivial, fun _ => trivial⟩
theorem notProp (n : Nat) : True := trivial
end ScanFixture
"""
# (declaration, binder position, open)
EXPECTED = {("named", 0, "proved"), ("underscored", 0, "proved"), ("haveTerm", 0, "proved"),
            ("haveTyped", 0, "proved"), ("letTerm", 0, "proved"), ("letTyped", 0, "proved"),
            ("haveTactic", 0, "proved"), ("betaDiscard", 0, "proved"), ("underDeadLet", 1, "proved"),
            ("arrow", 0, "proved"), ("arrowTactic", 0, "proved"),
            ("secondOfTwo", 2, "proved"), ("opened", 0, "open"), ("dependent", 1, "proved")}

with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "Layered" / "ScanFixture.lean"
    path.parent.mkdir()
    path.write_text(SOURCE)
    subprocess.run([LEAN, "--root=.", "-o", "Layered/ScanFixture.olean", "Layered/ScanFixture.lean"], check=True,
                   cwd=tmp, env=dict(os.environ, LEAN_PATH=tmp), stdout=subprocess.DEVNULL)
    result = subprocess.run([LEAN, str(audit / "unused-premises.lean")], capture_output=True, text=True,
                            env=dict(os.environ, LEAN_PATH=tmp, SCAN_MODULES=MODULE))
rows = [l.split("\t") for l in result.stdout.splitlines()]
found = {(r[2].removeprefix("ScanFixture."), int(r[3]), r[6]) for r in rows if r[0] == "UNUSED"}
generated = [r for r in rows if r[0] == "UNUSED" and r[7] != "source"]
scanned = [r for r in rows if r[0] == "SCANNED"]
for name in sorted({n for n, _, _ in EXPECTED | found}):
    want = sorted((p, o) for n, p, o in EXPECTED if n == name)
    got = sorted((p, o) for n, p, o in found if n == name)
    print(f"{name}: {got or 'none'}{'' if got == want else f', expected {want or None}'}")
if result.returncode != 0 or found != EXPECTED or generated or len(scanned) != 1 or \
        scanned[0][2:] != [str(len(EXPECTED)), "0"]:
    sys.exit(f"unexpected scan (exit {result.returncode}):\n{result.stdout}{result.stderr}")
print("as expected; not reported: usedUnderscore, underDeadLet's h, inConclusion, dependent's h, nested, notProp, "
      "secondOfTwo's n and h")
