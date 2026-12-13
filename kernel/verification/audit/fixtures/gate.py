#!/usr/bin/env python3
"""gate.sh passes a complete round and fails each planted defect of a build, report, replay, tree or baseline.

Each case runs gate.sh in a temporary worktree of HEAD. Lake, the Aeneas setup and the report scripts are replaced by
stand-ins that print the case's output; prebuild.sh's checks run for real.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

audit = Path(__file__).resolve().parents[1]
top = subprocess.check_output(["git", "-C", str(audit), "rev-parse", "--show-toplevel"], text=True).strip()
PYTHON = shutil.which("python3")
BASH = shutil.which("bash")
OPEN = ["A.first", "A.second"]
AT = "audit/ReleaseAudit/TransferImports.lean:8:0"


def build_log(open_names=OPEN, axioms="propext,\n Classical.choice, sorryAx", extra=""):
    lines = [f"info: {AT}: Checked 9 refinement theorems against the library axiom boundary.",
             "info: audit/ReleaseAudit/Statement.lean:22:0: Checked the semantic contracts of 1 registered exports.",
             "info: audit/ReleaseAudit/DagStatement.lean:20:0: Checked the semantic contracts of 1 registered exports.",
             "info: audit/ReleaseAudit/Claims.lean:94:0: Checked the semantic contracts of 5 registered exports.",
             *(f"info: {AT}: {n} reaches sorryAx" for n in open_names),
             f"info: x.lean:1:0: 'A.first' depends on axioms: [{axioms}]",
             "warning: layered/L.lean:3:2: declaration uses `sorry`", extra]
    if open_names:
        lines += [f"error: {AT}: {len(open_names)} refinement theorems reach sorryAx.", "error: build failed"]
    else:
        lines += [f"info: {AT}: 0 refinement theorems reach sorryAx."]
    return "\n".join(l for l in lines if l) + "\n"


BUILD = build_log()


def inventory(missing=3, unreached=0, borrow="recorded", sources="1\t2"):
    return (f"SUMMARY\ttransfer_sources\t{sources}\nSUMMARY\tmissing_recursive_instantiations\t{missing}\n"
            "SUMMARY\tmissing_nonrecursive_instantiations\t0\n" + f"BORROW_RECORD\tx\t{borrow}\t4\n"
            + "".join(f"UNREACHED_PROOF\tp{i}\n" for i in range(unreached)))


INVENTORY = inventory()
IMPORTS = ("missing build output: ReleaseAudit\nmissing build output: ReleaseAudit.TransferImports\n"
           "10 project modules, 10 reached from Lake's default targets, 0 exclusions\nProof import coverage failed\n")
BASELINE = {
    "default": (1, BUILD), "extra": (1, BUILD), "endwalk": (0, "UNREACHED_SORRIES\t1\n", ""),
    "othersite": (0, "HEAD\tx\nSUMMARY\tstatements_by_source\t1\n", ""), "inventory": (1, INVENTORY, ""),
    "obligations": (0, "HEAD\tx\nSUMMARY\tsources_with_unresolved_shapes\t0\n", ""), "imports": (1, IMPORTS), "fixtures": (0, "ok\n"), "replaycontrol": (0, "ok\n"), "leanchecker": [],
}

STANDIN = """#!{python}
import json, os, sys
s = json.loads(os.environ["GATE_CASE"])
args = sys.argv[1:]
def emit(key):
    v = s[key]
    sys.stdout.write(v[1])
    if len(v) > 2: sys.stderr.write(v[2])
    sys.exit(v[0])
name = os.path.basename(sys.argv[0])
if name == "lake":
    if args[:1] == ["build"]: emit("default" if len(args) == 1 else "extra")
    if args[:3] == ["env", "lean", "--version"]: print("Lean (version 4.36.0)"); sys.exit(0)
    if args[:3] == ["env", "lean", "scripts/end_walk.lean"]: emit("endwalk")
    if args[:3] == ["env", "lean", "../audit/replay.lean"]:
        module = os.environ["REPLAY_MODULE"]
        if "tamper" in s:
            path, text = s["tamper"]
            target = os.path.join(os.environ["GATE_OUT"], path)
            open(target, "a").write(text) if text else os.remove(target)
        if module in s["leanchecker"]: sys.exit(1)
        print("leanchecker-olean /toolchain/lib/lean/LeanChecker.olean")
        if module in s.get("nomarker", []): sys.exit(0)
        print("replayed " + module)
        if module in s.get("notlast", []): print("trailing output")
        sys.exit(0)
    if args[:2] == ["env", "python3"] and "fixtures/replay.py" in " ".join(args): emit("replaycontrol")
    if args[:2] == ["env", "python3"]: emit("fixtures")
if name == "python3":
    joined = " ".join(args)
    for key, script in (("othersite", "other_site_contracts.py"), ("inventory", "transfer_inventory.py"),
                        ("obligations", "transfer_obligations.py")):
        if script in joined: emit(key)
    if "check-imports.py" in joined and "--oleans" in args: emit("imports")
    os.execv({real_python!r}, [{real_python!r}, *args])
if name == "bash":
    if args and args[0].endswith("extract-refinement.sh"): sys.exit(0)
    os.execv({real_bash!r}, [{real_bash!r}, *args])
sys.exit("unexpected stand-in call: " + name + " " + " ".join(args))
"""


def run(name, changes, expect, tree=None):
    case = dict(BASELINE, **changes)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        work = tmp / "work"
        subprocess.run(["git", "-C", top, "worktree", "add", "-q", "--detach", str(work), "HEAD"], check=True)
        try:
            if tree:
                tree(work)
            bin_ = tmp / "bin"
            bin_.mkdir()
            text = STANDIN.format(python=PYTHON, real_python=PYTHON, real_bash=BASH)
            for tool in ("lake", "python3", "bash"):
                (bin_ / tool).write_text(text)
                (bin_ / tool).chmod(0o755)
            prev = tmp / "prev"
            prev.mkdir()
            base = subprocess.check_output(["git", "-C", str(work), "rev-parse", "HEAD~1"], text=True).strip()
            (prev / "status").write_text(f"HEAD {base}\nopen-count={len(OPEN)}\n")
            (prev / "open-names.txt").write_text("".join(n + "\n" for n in OPEN))
            (prev / "axioms.txt").write_text("Classical.choice\npropext\nsorryAx\n")
            (prev / "warnings.txt").write_text("layered/L.lean: declaration uses `sorry`\n")
            (prev / "sorry.txt").write_text("layered/L.lean:3\n")
            (prev / "imports.log").write_text(case.pop("prev_imports", IMPORTS))
            (prev / "inventory.tsv").write_text(INVENTORY)
            env = dict(os.environ, PATH=f"{bin_}:{os.environ['PATH']}", GATE_CASE=json.dumps(case),
                       GATE_OUT=str(tmp / "out"))
            result = subprocess.run([BASH, str(work / "kernel/verification/audit/gate.sh"), str(tmp / "out"),
                                     str(prev)], env=env, capture_output=True, text=True,
                                    cwd=work / "kernel/verification/refinement")
            verdict_file = tmp / "out" / "verdict"
            verdict = verdict_file.read_text().strip() if verdict_file.exists() else ""
        finally:
            subprocess.run(["git", "-C", top, "worktree", "remove", "--force", str(work)], check=True)
    checks = verdict.split(": ", 1)[1].split() if ": " in verdict else []
    ok = (result.returncode == 0 and verdict.startswith("PASS") if expect is None else
          result.returncode == 1 and verdict.startswith("FAIL") and all(c in checks for c in expect))
    print(f"{name}: exit {result.returncode}, {verdict.split(' ')[0]} {' '.join(checks)}")
    if not ok:
        sys.exit(f"{name}: expected {'PASS' if expect is None else expect}\n{result.stdout}\n{result.stderr}")


def stale_stamp(work):
    stamp = work / "kernel/verification/refinement/inventory/m1-closure.stamp"
    lines = stamp.read_text().split("\n")
    i = next(k for k, l in enumerate(lines) if l.endswith("  generated/Kernel/Funs.lean"))
    lines[i] = ("0" if lines[i][0] != "0" else "1") + lines[i][1:]
    stamp.write_text("\n".join(lines))
    subprocess.run(["git", "-C", str(work), "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qam", "stale"],
                   check=True)


def touch(path):
    def edit(work):
        f = work / "kernel/verification/refinement" / path
        f.write_text(f.read_text() + "\n-- touched\n")
        subprocess.run(["git", "-C", str(work), "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qam", "t"],
                       check=True)
    return edit


def dirty(work):
    (work / "kernel/verification/refinement/lakefile.toml").write_text(
        (work / "kernel/verification/refinement/lakefile.toml").read_text() + "\n")


run("complete round", {}, None)
COMPLETE = "10 project modules, 10 reached from Lake's default targets, 0 exclusions\n"
run("zero open theorems", {"default": (0, build_log([])), "extra": (0, build_log([])), "imports": (0, COMPLETE)}, None)
run("zero open theorems, outputs missing", {"default": (0, build_log([])), "extra": (0, build_log([]))}, ["imports"])
run("killed build and failing reports", {
    "default": (137, "killed\n"), "endwalk": (2, "", "fixture failure\n"), "othersite": (2, "", "fixture failure\n"),
    "inventory": (2, "", "fixture failure\n"), "obligations": (2, "", "fixture failure\n"),
    "imports": (2, "", "fixture failure\n")},
    ["default-count", "endwalk", "othersite", "inventory", "obligations", "imports"])
run("truncated build log", {"extra": (1, BUILD.split("error:")[0])}, ["extra-count"])
run("other build error", {"extra": (1, BUILD + "error: x.lean:1:0: unknown identifier\n")}, ["extra-errors"])
run("count differs from names", {"default": (1, BUILD.replace("2 refinement theorems reach", "3 refinement theorems reach")),
                                 "extra": (1, BUILD.replace("2 refinement theorems reach", "3 refinement theorems reach"))},
    ["open-names"])
run("counts differ between builds", {"extra": (1, BUILD.replace("2 refinement theorems reach", "1 refinement theorems reach"))},
    ["open-names"])
run("new axiom on a continuation line", {"default": (1, build_log(axioms="propext,\n Classical.choice,\n Foo.ax"))},
    ["axioms-new"])
run("missing boundary line", {"extra": (1, BUILD.replace("against the library axiom boundary", "against"))},
    ["extra-audit-lines"])
run("missing DAG export check", {"default": (1, "\n".join(l for l in BUILD.split("\n") if "DagStatement" not in l))},
    ["default-exports:DagStatement"])
run("claims count changed", {"extra": (1, BUILD.replace("of 5 registered", "of 4 registered"))}, ["extra-exports:Claims"])
run("DAG export check twice", {"extra": (1, BUILD + [l for l in BUILD.split("\n") if "DagStatement" in l][0] + "\n")},
    ["extra-exports:DagStatement"])
run("DAG replay failure", {"leanchecker": ["ReleaseAudit.DagStatement"]}, ["replay:ReleaseAudit.DagStatement"])
run("new audit warning", {"default": (1, build_log(extra="warning: audit/R.lean:1:0: something new"))}, ["warnings"])
run("unused variable", {"default": (1, build_log(extra="warning: layered/M.lean:1:0: unused variable `h`"))},
    ["warnings"])
run("empty report", {"othersite": (0, "", "")}, ["othersite"])
run("report without its marker", {"endwalk": (0, "HEAD\tx\n", "")}, ["endwalk"])
run("contract failure row", {"othersite": (0, "SUMMARY\tstatements_by_source\t1\nBAD\tx\n", "")}, ["contracts"])
run("obligations header only", {"obligations": (0, "HEAD\tx\n", "")}, ["obligations"])
run("unreached module after the build", {"imports": (1, "unreached without exclusion: Layered.X\n" + IMPORTS)},
    ["imports"])
run("fixture failure", {"fixtures": (1, "boom\n")}, ["fixtures"])
run("replay failure", {"leanchecker": ["ReleaseAudit.Claims"]}, ["replay:ReleaseAudit.Claims"])
run("stale stamp", {}, ["prebuild", "stamp"], tree=stale_stamp)
run("positive count after a clean round", {"prev_imports": COMPLETE}, ["imports"])
run("inventory exit 1 with nothing open", {"inventory": (1, inventory(missing=0), "")}, ["inventory"])
run("inventory exit 0 with an unreached proof", {"inventory": (0, inventory(missing=0, unreached=1), "")},
    ["inventory"])
run("inventory unreached proof only", {"inventory": (1, inventory(missing=0, unreached=1), "")}, None)
run("invalid borrow record", {"inventory": (1, inventory(borrow="invalid-boundary"), "")}, ["inventory"])
run("non-numeric inventory summary", {"inventory": (1, inventory(sources="X\t2"), "")}, ["inventory"])
run("one-number transfer_sources", {"inventory": (1, inventory(sources="1"), "")}, ["inventory"])
run("transfer_sources proves more than required", {"inventory": (1, inventory(sources="3\t2"), "")}, ["inventory"])
run("imports log extended after its check", {"tamper": ["imports.log", "missing build output: Layered.X\n"]},
    ["verdict:imports"])
run("imports log removed after its check", {"tamper": ["imports.log", ""]}, ["verdict:imports"])
run("imports exit rewritten after its check", {"tamper": ["status", "imports-exit=0\n"]},
    ["verdict:imports", "status:imports"])
run("changed import-only root replays", {}, None, tree=touch("layered/Layered.lean"))
run("import-only root replay failure", {"leanchecker": ["Layered"]}, ["replay:Layered"],
    tree=touch("layered/Layered.lean"))
run("replay exits 0 without its marker", {"nomarker": ["ReleaseAudit.Claims"]}, ["replay:ReleaseAudit.Claims"])
run("replay marker not last", {"notlast": ["ReleaseAudit.Statement"]}, ["replay:ReleaseAudit.Statement"])
run("replay control failure", {"replaycontrol": (1, "Bad: exit 0, UNEXPECTED\n")}, ["replay-control"])
run("changed module replay failure", {"leanchecker": ["Layered.Check.NdjsonTables"]},
    ["replay:Layered.Check.NdjsonTables"], tree=touch("layered/Layered/Check/NdjsonTables.lean"))
run("dirty tree", {}, ["dirty-tree-before", "dirty-tree-after"], tree=dirty)
