"""Run each mutation in isolation against the same audited interface baseline."""

import subprocess
import sys
import tempfile
from pathlib import Path

fixtures = Path(__file__).resolve().parent
logs = Path(sys.argv[1])


def check(name, file, expected=()):
    result = subprocess.run(
        ["lean", f"--root={file.parent}", file],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    (logs / f"{name}.log").write_text(result.stdout)
    errors = [line for line in result.stdout.splitlines() if ": error:" in line]
    if (result.returncode != 0) != bool(expected) or len(errors) != len(expected):
        raise SystemExit(f"{name}: unexpected exit {result.returncode} or errors {errors}")
    for message in expected:
        if not any(message in line for line in errors):
            raise SystemExit(f"{name}: missing expected diagnostic '{message}'")


logs.mkdir(parents=True, exist_ok=True)
original = (fixtures / "AuditFixture.lean").read_text()
manifest_error = "contract manifest changed"
mutations = [
    ("conditional-registry", "#audit_conditional conditionalResult", "#audit_export conditionalResult", manifest_error),
    ("nested-field", "(hRead : Required p)", "(hRead : Required p) (hNatStep : True)", manifest_error),
    ("higher-order-field", "(hChecked : p)", "(hChecked : p) (hExtra : True)", manifest_error),
    ("new-constructor", ": Receipt\n\nstructure", ": Receipt\n  | other (hExtra : True) : Receipt\n\nstructure", manifest_error),
    ("premise-body", "Prop := p", "Prop := p ∧ True", manifest_error),
    ("conclusion-body", ": Prop := True", ": Prop := True ∨ False", manifest_error),
    ("binder-name", "∀ (trace : Nested), Outcome trace", "∀ (tr : Nested), Outcome tr", "binder names"),
    ("binder-mode", "∀ (trace : Nested), Outcome trace", "∀ {trace : Nested}, Outcome trace", "binder names"),
    ("conclusion-type", "∀ (trace : Nested), Outcome trace", "∀ (_trace : Nested), False", "release type changed"),
]
with tempfile.TemporaryDirectory() as work:
    file = Path(work) / "AuditFixture.lean"
    file.write_text(original)
    check("positive", file)
    for name, old, new, diagnostic in mutations:
        if original.count(old) != 1:
            raise SystemExit(f"{name}: expected one mutation site")
        source = original.replace(old, new)
        if diagnostic != manifest_error:
            # Exercise the signature check in isolation.
            source = "\n".join(line for line in source.splitlines() if not line.startswith("#audit_contracts"))
        file.write_text(source)
        check(name, file, [diagnostic])
check("axioms", fixtures / "Axioms.lean", [
    "propositional axiom in the foreign boundary: AuditFixture.unreviewed",
    "AuditFixture.viaForeign uses an unlisted axiom: AuditFixture.unreviewed",
    "AuditFixture.viaHole uses an unlisted axiom: sorryAx",
])
