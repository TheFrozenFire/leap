#!/usr/bin/env python3
"""Check a gated round's import-coverage, transfer-inventory and binder-site results against PREV.

Usage: gate-reports.py imports|inventory|unused-variables|discarded-bindings|premises OUT PREV. gate.sh runs imports
and inventory after their step and again at the verdict; the recorded exit is the single `imports-exit=` or
`inventory-exit=` line of OUT/status. Exits 1 with the reasons when the result is not a recognised outcome.

imports: `check-imports.py --oleans` with no open theorem must exit 0 with no problem row. With open theorems
TransferImports fails, so exit 1 is recognised when the problem rows are exactly its two missing outputs and PREV's
log had the same two.

inventory: `transfer_inventory.py --check` exits 1 exactly when a transfer instantiation is missing, a proof is
unreached or a borrow record is invalid (transfer_inventory.py's `main`). The report needs numeric SUMMARY rows, and
an invalid borrow record (a BORROW_RECORD whose status is not `recorded`) fails in any case.

unused-variables, discarded-bindings, premises: the list LIST.txt (binder-sites.py's output, through
gate-baseline.sh) of OUT and of PREV must each start with its round's HEAD. Sites are counted by file, declaration and
name, and premises also by family; each count above PREV's is a new site, written to LIST-new.txt. A new unused variable or discarded binding
fails; new premises are listed for review. The unused variables of required-binders.tsv are the binder names a
release-audit command (`#audit_export` or `#audit_conditional`) checks: a site matches a row only as an outer binder of
the command's statement (part `outer`), each row must be matched exactly its listed count of times, they are written to
binders-required.txt, and they are outside the comparison with PREV. A nested site with a required binder's name is an
ordinary site.
"""
import collections
from pathlib import Path
import re
import sys

BASELINE = ["missing build output: ReleaseAudit", "missing build output: ReleaseAudit.TransferImports"]
SUMMARY_LINE = re.compile(r"[0-9]+ project modules, [0-9]+ reached from Lake's default targets, [0-9]+ exclusions")


def recorded(out, step):
    lines = [l for l in (out / "status").read_text().splitlines() if l.startswith(f"{step}-exit=")]
    if len(lines) != 1:
        return None
    value = lines[0].split("=", 1)[1]
    return int(value) if value.isdigit() else None


def open_count(out):
    lines = [l for l in (out / "status").read_text().splitlines() if l.startswith("open-count=")]
    return int(lines[0].split("=", 1)[1]) if len(lines) == 1 and lines[0].split("=", 1)[1].isdigit() else None


def imports(out, prev):
    errors = []
    status, count = recorded(out, "imports"), open_count(out)
    log = (out / "imports.log").read_text().splitlines() if (out / "imports.log").exists() else []
    summaries = [l for l in log if SUMMARY_LINE.fullmatch(l)]
    problems = [l for l in log if not SUMMARY_LINE.fullmatch(l) and l != "Proof import coverage failed"]
    prev_missing = [l for l in (prev / "imports.log").read_text().splitlines() if l.startswith("missing build output")]
    if len(summaries) != 1:
        errors.append("no single import-coverage summary")
    if count is None:
        errors.append("no single open count")
    elif status == 0 and not problems:
        pass
    elif status == 1 and count > 0 and problems == BASELINE and prev_missing == BASELINE:
        pass
    else:
        errors.append(f"exit {status} with open count {count} and problem rows {problems}")
    return errors


def inventory(out, prev):
    errors = []
    status = recorded(out, "inventory")
    rows = [l.split("\t") for l in (out / "inventory.tsv").read_text().splitlines()] \
        if (out / "inventory.tsv").exists() else []
    summary = {}
    for row in rows:
        if row[0] == "SUMMARY":
            if len(row) < 3 or not all(v.isdigit() for v in row[2:]) or row[1] in summary:
                errors.append(f"malformed SUMMARY row {row}")
            else:
                summary[row[1]] = [int(v) for v in row[2:]]
    # transfer_sources is proved / required; each missing row is one count.
    needed = {"transfer_sources": 2, "missing_recursive_instantiations": 1, "missing_nonrecursive_instantiations": 1}
    for name, arity in needed.items():
        if len(summary.get(name, [])) != arity:
            errors.append(f"SUMMARY {name} is not {arity} numbers")
    if len(summary.get("transfer_sources", [])) == 2 and summary["transfer_sources"][0] > summary["transfer_sources"][1]:
        errors.append("SUMMARY transfer_sources proves more sources than it requires")
    invalid = [r for r in rows if r[0] == "BORROW_RECORD" and (len(r) < 3 or r[2] != "recorded")]
    for row in invalid:
        errors.append(f"invalid borrow record {row[1] if len(row) > 1 else row}")
    unreached = [r for r in rows if r[0] == "UNREACHED_PROOF"]
    missing = sum(summary.get(n, [0])[0] for n in list(needed)[1:])
    expected = int(bool(missing or unreached or invalid))
    if status != expected:
        errors.append(f"exit {status}, but the report gives {expected}")
    if (out / "inventory.err").exists() and (out / "inventory.err").read_text():
        errors.append("stderr is not empty")
    old = {tuple(l.split("\t")) for l in (prev / "inventory.tsv").read_text().splitlines()
           if l.startswith("UNREACHED_PROOF\t")}
    (out / "unreached-proofs-new.txt").write_text("".join("\t".join(r) + "\n" for r in unreached if tuple(r) not in old))
    return errors


def head(directory):
    lines = [l for l in (directory / "status").read_text().splitlines() if l.startswith("HEAD ")]
    return lines[0] if len(lines) == 1 else None


def site_rows(directory, name, errors):
    """The rows of a round's site list, or none with an error when it is missing or not headed by the round's HEAD."""
    path = directory / f"{name}.txt"
    lines = path.read_text().splitlines() if path.exists() else []
    if not lines or head(directory) is None or lines[0] != head(directory):
        errors.append(f"{path} is missing or not headed by its round's HEAD")
        return []
    rows = [l.split("\t") for l in lines[1:]]
    for row in rows:
        if len(row) != 4:
            errors.append(f"malformed row in {path}: {row}")
    return [r for r in rows if len(r) == 4]


def outer(row):
    """Whether an unused-variable row is an outer binder of a release-audit command's statement."""
    return row[3] in ("#audit_export:outer", "#audit_conditional:outer")


def sites(name, out, prev):
    errors = []
    # A row's key: file, declaration and name, and a premise's family.
    key = (lambda r: (*r[:3], r[3].split(":")[0])) if name == "premises" else (lambda r: tuple(r[:3]))
    new_rows, old_rows = site_rows(out, name, errors), site_rows(prev, name, errors)
    required = {}
    if name == "unused-variables":
        table = [l.split("\t") for l in (Path(__file__).resolve().parent / "required-binders.tsv")
                 .read_text().splitlines()[1:]]
        required = {tuple(r[:3]): int(r[3]) for r in table}
        found = collections.Counter(tuple(r[:3]) for r in new_rows if outer(r))
        (out / "binders-required.txt").write_text(
            "".join("\t".join([*site, str(found[site])]) + "\n" for site in sorted(required)))
        for site, count in sorted(required.items()):
            if found[site] != count:
                errors.append(f"required binder {' '.join(site)} occurs {found[site]} times, not {count}")
    new = [r for r in new_rows if not (tuple(r[:3]) in required and outer(r))]
    old = collections.Counter(key(r) for r in old_rows if not (tuple(r[:3]) in required and outer(r)))
    added = []
    for row in new:
        if old[key(row)]:
            old[key(row)] -= 1
        else:
            added.append(row)
    (out / f"{name}-new.txt").write_text("".join("\t".join(r) + "\n" for r in added))
    if added and name != "premises":
        errors.append(f"{len(added)} new {name} sites (see {name}-new.txt)")
    return errors


if __name__ == "__main__":
    kind, out, prev = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    checks = {"imports": imports, "inventory": inventory}
    checks.update({n: lambda o, p, n=n: sites(n, o, p) for n in ("unused-variables", "discarded-bindings", "premises")})
    errors = checks[kind](out, prev)
    if errors:
        print("\n".join(errors))
        sys.exit(1)
