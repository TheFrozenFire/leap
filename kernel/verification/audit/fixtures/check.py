"""Run each mutation in isolation against the same audited interface baseline."""

import os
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


# The statement-file check reads an imported module's declarations from the built environment, so each arm
# compiles its own copy of the fixture module before elaborating the check against the base table.
STATEMENT_DEFS = """namespace StatementFixture

def size : Nat := 1

private def secret : Nat := 2

structure Pair where
  left : Nat
  right : Nat

theorem assembled : True := trivial

theorem other : True := trivial

theorem sound : True := assembled

end StatementFixture
"""

STATEMENT_CHECK = """import ReleaseAudit.StatementCheck
import StatementFixture.Defs

#audit_statement_files "decls.tsv" StatementFixture.sound := StatementFixture.assembled StatementFixture.Defs
"""

statement_error = "statement declarations changed"


def statement_arm(name, defs, check_text, table, expected=()):
    """Elaborate the check over `defs` against `table`; return the table the check wrote."""
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "StatementFixture").mkdir()
        (root / "StatementFixture/Defs.lean").write_text(defs)
        env = dict(os.environ, LEAN_PATH=os.environ.get("LEAN_PATH", "") + os.pathsep + work)
        built = subprocess.run(
            ["lean", f"--root={root}", "-o", root / "StatementFixture/Defs.olean", root / "StatementFixture/Defs.lean"],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
        if built.returncode != 0:
            raise SystemExit(f"statement-{name}: fixture module does not build: {built.stdout}")
        (root / "decls.tsv").write_text(table)
        (root / "Check.lean").write_text(check_text)
        result = subprocess.run(["lean", "-DmaxHeartbeats=20000", f"--root={root}", root / "Check.lean"], cwd=root, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (logs / f"statement-{name}.log").write_text(result.stdout)
        errors = [line for line in result.stdout.splitlines() if ": error:" in line]
        if (result.returncode != 0) != bool(expected) or len(errors) != len(expected):
            raise SystemExit(f"statement-{name}: unexpected exit {result.returncode} or errors {errors}")
        for message in expected:
            if not any(message in line for line in errors):
                raise SystemExit(f"statement-{name}: missing expected diagnostic '{message}'")
        written = root / ".lake/build/release-audit/decls.tsv"
        return written.read_text() if written.exists() else ""


# The base table is what the check writes for the unchanged fixture; it must list the reviewed rows.
base = statement_arm("table", STATEMENT_DEFS, STATEMENT_CHECK, "", [statement_error])
for row in ["StatementFixture.Defs\tdef\tStatementFixture.size\tpublic",
            "StatementFixture.Defs\tdef\tStatementFixture.secret\tprivate",
            "StatementFixture.Defs\tfield\tStatementFixture.Pair.left\tpublic",
            "StatementFixture.Defs\ttheorem\tStatementFixture.sound\tpublic"]:
    if row not in base.splitlines():
        raise SystemExit(f"statement-table: missing row {row!r} in {base!r}")
statement_arm("positive", STATEMENT_DEFS, STATEMENT_CHECK, base)
statement_mutations = [
    ("other-proof", "theorem sound : True := assembled", "theorem sound : True := other", "not the forwarding proof"),
    ("renamed", "def size : Nat := 1", "def size' : Nat := 1", statement_error),
    ("unlisted", "def size : Nat := 1", "def size : Nat := 1\n\ndef extra : Nat := 3", statement_error),
    ("internal-name", "def size : Nat := 1", "def size : Nat := 1\n\ntheorem size.proof_1 : True := trivial",
     statement_error),
    ("attribute-kind", "def size : Nat := 1", "@[reducible] def size : Nat := 1", statement_error),
    ("extra-import", "namespace StatementFixture", "import Init.Data.List.Basic\n\nnamespace StatementFixture",
     statement_error),
    ("made-public", "private def secret", "def secret", statement_error),
]
for name, old, new, diagnostic in statement_mutations:
    if STATEMENT_DEFS.count(old) != 1:
        raise SystemExit(f"statement-{name}: expected one mutation site")
    statement_arm(name, STATEMENT_DEFS.replace(old, new), STATEMENT_CHECK, base, [diagnostic])

# Exercise `#audit_reached_declarations`: declarations in listed `mods` plus every reached
# project-root declaration outside `mods` (such as a theorem and predicate in a proof module).
REACHED_HELPER = """import StatementFixture.Defs

namespace Layered.ReachedFixture

def predicate (p : StatementFixture.Pair) : Prop := p.left = p.right

theorem exportThm (p : StatementFixture.Pair) : predicate p ∨ ¬ predicate p :=
  Classical.em _

end Layered.ReachedFixture
"""

REACHED_CHECK = """import ReleaseAudit.StatementCheck
import StatementFixture.Defs
import Layered.ReachedFixture

#audit_reached_declarations "reached.tsv" Layered.ReachedFixture.exportThm StatementFixture.Defs
"""


def reached_arm(name, defs, helper, check_text, table, expected=()):
    """Elaborate `#audit_reached_declarations` over two fixture modules against `table`."""
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "StatementFixture").mkdir()
        (root / "Layered").mkdir()
        (root / "StatementFixture/Defs.lean").write_text(defs)
        (root / "Layered/ReachedFixture.lean").write_text(helper)
        env = dict(os.environ, LEAN_PATH=work + os.pathsep + os.environ.get("LEAN_PATH", ""))
        for mod_path in ("StatementFixture/Defs", "Layered/ReachedFixture"):
            built = subprocess.run(
                ["lean", f"--root={root}", "-o", root / f"{mod_path}.olean", root / f"{mod_path}.lean"],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
            if built.returncode != 0:
                raise SystemExit(f"reached-{name}: fixture {mod_path} does not build: {built.stdout}")
        (root / "reached.tsv").write_text(table)
        (root / "Check.lean").write_text(check_text)
        result = subprocess.run(["lean", "-DmaxHeartbeats=20000", f"--root={root}", root / "Check.lean"], cwd=root, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (logs / f"reached-{name}.log").write_text(result.stdout)
        errors = [line for line in result.stdout.splitlines() if ": error:" in line]
        if (result.returncode != 0) != bool(expected) or len(errors) != len(expected):
            raise SystemExit(f"reached-{name}: unexpected exit {result.returncode} or errors {errors}")
        for message in expected:
            if not any(message in line for line in errors):
                raise SystemExit(f"reached-{name}: missing expected diagnostic '{message}'")
        written = root / ".lake/build/release-audit/reached.tsv"
        return written.read_text() if written.exists() else ""


reached_base = reached_arm("table", STATEMENT_DEFS, REACHED_HELPER, REACHED_CHECK, "", [statement_error])
for row in ["StatementFixture.Defs\tfield\tStatementFixture.Pair.left\tpublic",
            "Layered.ReachedFixture\tdef\tLayered.ReachedFixture.predicate\tpublic",
            "Layered.ReachedFixture\ttheorem\tLayered.ReachedFixture.exportThm\tpublic"]:
    if row not in reached_base.splitlines():
        raise SystemExit(f"reached-table: missing row {row!r} in {reached_base!r}")
reached_arm("positive", STATEMENT_DEFS, REACHED_HELPER, REACHED_CHECK, reached_base)
# Negative control 1: declaration removed from the reviewed table must fail.
removed_table = "\n".join(
    line for line in reached_base.splitlines() if "Layered.ReachedFixture.predicate" not in line
) + "\n"
reached_arm("removed-row", STATEMENT_DEFS, REACHED_HELPER, REACHED_CHECK, removed_table, [statement_error])
# Negative control 2: reached declaration changed (kind/visibility/name) must fail.
reached_arm(
    "changed-kind",
    STATEMENT_DEFS,
    REACHED_HELPER.replace("def predicate", "@[reducible] def predicate"),
    REACHED_CHECK,
    reached_base,
    [statement_error],
)
reached_arm(
    "changed-visibility",
    STATEMENT_DEFS,
    REACHED_HELPER.replace("def predicate", "private def predicate"),
    REACHED_CHECK,
    reached_base,
    [statement_error],
)
# Negative control 3: non-theorem root must fail.
reached_arm(
    "non-theorem-root",
    STATEMENT_DEFS,
    REACHED_HELPER,
    REACHED_CHECK.replace("Layered.ReachedFixture.exportThm", "Layered.ReachedFixture.predicate"),
    reached_base,
    ["expected a theorem"],
)
# Negative control 4: reached declaration in an unclassified library root must fail closed.
with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    (root / "StatementFixture").mkdir()
    (root / "UnknownRoot").mkdir()
    (root / "Layered").mkdir()
    (root / "StatementFixture/Defs.lean").write_text(STATEMENT_DEFS)
    (root / "UnknownRoot/Extra.lean").write_text("namespace UnknownRoot\ndef hidden : Nat := 1\nend UnknownRoot\n")
    (root / "Layered/ReachedUnknown.lean").write_text(
        "import StatementFixture.Defs\nimport UnknownRoot.Extra\n"
        "namespace Layered.ReachedUnknown\n"
        "theorem exportThm : UnknownRoot.hidden = 1 := rfl\n"
        "end Layered.ReachedUnknown\n"
    )
    env = dict(os.environ, LEAN_PATH=work + os.pathsep + os.environ.get("LEAN_PATH", ""))
    for mod_path in ("StatementFixture/Defs", "UnknownRoot/Extra", "Layered/ReachedUnknown"):
        built = subprocess.run(
            ["lean", f"--root={root}", "-o", root / f"{mod_path}.olean", root / f"{mod_path}.lean"],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
        if built.returncode != 0:
            raise SystemExit(f"reached-unknown-root: fixture {mod_path} does not build: {built.stdout}")
    (root / "reached.tsv").write_text(reached_base)
    (root / "Check.lean").write_text(
        "import ReleaseAudit.StatementCheck\nimport StatementFixture.Defs\nimport Layered.ReachedUnknown\n"
        '#audit_reached_declarations "reached.tsv" Layered.ReachedUnknown.exportThm StatementFixture.Defs\n'
    )
    res = subprocess.run(["lean", "-DmaxHeartbeats=20000", f"--root={root}", root / "Check.lean"], cwd=root, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (logs / "reached-unknown-root.log").write_text(res.stdout)
    errors = [line for line in res.stdout.splitlines() if ": error:" in line]
    if res.returncode == 0 or not any("unclassified library root UnknownRoot" in line for line in errors):
        raise SystemExit(f"reached-unknown-root: expected unclassified root error, got {res.returncode}, {errors}")

# Negative control 5: reached constant in the current (unimported) module has no module index and must fail closed.
with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    (root / "StatementFixture").mkdir()
    (root / "StatementFixture/Defs.lean").write_text(STATEMENT_DEFS)
    env = dict(os.environ, LEAN_PATH=work + os.pathsep + os.environ.get("LEAN_PATH", ""))
    built = subprocess.run(
        ["lean", f"--root={root}", "-o", root / "StatementFixture/Defs.olean", root / "StatementFixture/Defs.lean"],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
    if built.returncode != 0:
        raise SystemExit(f"reached-local-mod: fixture does not build: {built.stdout}")
    (root / "reached.tsv").write_text(reached_base)
    (root / "Check.lean").write_text(
        "import ReleaseAudit.StatementCheck\nimport StatementFixture.Defs\n"
        "theorem localThm : True := trivial\n"
        '#audit_reached_declarations "reached.tsv" localThm StatementFixture.Defs\n'
    )
    res = subprocess.run(["lean", "-DmaxHeartbeats=20000", f"--root={root}", root / "Check.lean"], cwd=root, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (logs / "reached-local-mod.log").write_text(res.stdout)
    errors = [line for line in res.stdout.splitlines() if ": error:" in line]
    if res.returncode == 0 or not any("no imported module index" in line for line in errors):
        raise SystemExit(f"reached-local-mod: expected missing module index error, got {res.returncode}, {errors}")

# Negative control 6: non-internal, non-derived project declaration synthesized WITHOUT declaration ranges
# must still be emitted (never silently skipped), and omitting it from the table must fail.
REACHED_RANGELESS = """import Lean
import StatementFixture.Defs

open Lean Elab Command in
run_cmd do
  let decl := Declaration.defnDecl {
    name := `Layered.ReachedFixture.synthNoRange
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 7
    hints := .opaque
    safety := .safe
  }
  liftCoreM (addDecl decl)

namespace Layered.ReachedFixture
theorem exportThm : synthNoRange = 7 := rfl
end Layered.ReachedFixture
"""
rangeless_table = reached_arm("rangeless-table", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_CHECK, "", [statement_error])
if "Layered.ReachedFixture\tdef\tLayered.ReachedFixture.synthNoRange\tpublic" not in rangeless_table.splitlines():
    raise SystemExit(f"reached-rangeless: synthNoRange was silently omitted from {rangeless_table!r}")
reached_arm("rangeless-positive", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_CHECK, rangeless_table)
rangeless_omitted = "\n".join(
    line for line in rangeless_table.splitlines() if "synthNoRange" not in line
) + "\n"
reached_arm("rangeless-omitted", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_CHECK, rangeless_omitted, [statement_error])
# Negative control 6b: rangeless declaration inside an explicitly listed module must also be emitted.
REACHED_CHECK_LISTED = REACHED_CHECK.replace(
    "exportThm StatementFixture.Defs\n", "exportThm StatementFixture.Defs Layered.ReachedFixture\n"
)
rangeless_listed_table = reached_arm(
    "rangeless-listed-table", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_CHECK_LISTED, "", [statement_error]
)
if "Layered.ReachedFixture\tdef\tLayered.ReachedFixture.synthNoRange\tpublic" not in rangeless_listed_table.splitlines():
    raise SystemExit(f"reached-rangeless-listed: synthNoRange was silently omitted from {rangeless_listed_table!r}")
reached_arm("rangeless-listed-positive", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_CHECK_LISTED, rangeless_listed_table)
rangeless_listed_omitted = "\n".join(
    line for line in rangeless_listed_table.splitlines() if "synthNoRange" not in line
) + "\n"
reached_arm(
    "rangeless-listed-omitted", STATEMENT_DEFS, REACHED_RANGELESS, REACHED_CHECK_LISTED,
    rangeless_listed_omitted, [statement_error],
)

