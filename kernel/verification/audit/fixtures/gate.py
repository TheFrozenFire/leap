#!/usr/bin/env python3
"""gate.sh passes a complete round and fails each planted defect of a build, report, replay, tree or baseline.

Each case runs gate.sh in a temporary worktree of HEAD, on a commit with the case's sources over a base commit with
the previous round's. Lake, the Aeneas setup and the report scripts are replaced by stand-ins that print the case's
output; prebuild.sh's checks run for real, and gate-baseline.sh derives the previous round's baseline from its logs
and the base commit. The unused-variable warnings are lines of round 22b's build log (built at d2a011119a) with the
path of a fixture file holding that file's source at d2a011119a.
"""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import time

audit = Path(__file__).resolve().parents[1]
top = subprocess.check_output(["git", "-C", str(audit), "rev-parse", "--show-toplevel"], text=True).strip()
PYTHON = shutil.which("python3")
BASH = shutil.which("bash")
OPEN = ["A.first", "A.second"]
AT = "audit/ReleaseAudit/TransferImports.lean:8:0"
REFINEMENT = "kernel/verification/refinement"
SOURCES = "d2a011119a"
UNUSED = "warning: {}:{}:{}: Variable name `{}` is not explicitly referenced."


def show(revision, path):
    return subprocess.check_output(["git", "-C", top, "show", f"{revision}:{REFINEMENT}/{path}"], text=True)


def written(command, line):
    """Whether a source line starts the release-audit command of a required-binders.tsv row, whose name a command in a
    namespace writes without its namespace."""
    keyword, name = command.split(" ")
    words = line.split(" ")
    return words[0] == keyword and len(words) > 1 and (words[1] == name or name.endswith("." + words[1]))


def required_warnings():
    """The unused-variable warnings of the required binders, at their positions in HEAD's sources."""
    lines = []
    for row in (audit / "required-binders.tsv").read_text().splitlines()[1:]:
        path, command, variable, count = row.split("\t")
        assert count == "1"
        source = show("HEAD", path).split("\n")
        start = next(i for i, l in enumerate(source) if written(command, l))
        line = next(i for i in range(start, len(source)) if f"({variable} :" in source[i])
        lines.append(UNUSED.format(path, line + 1, source[line].index(f"({variable} :") + 1, variable))
    return lines


REQUIRED = required_warnings()
# Round 22b's warnings for two files, as `GateSchema.lean` and `GateConcurrent.lean` (their sources at SOURCES).
SCHEMA = [l.replace("layered/Layered/Check/StringSchema.lean", "GateSchema.lean") for l in [
    "warning: layered/Layered/Check/StringSchema.lean:87:27: Variable name `hwf` is not explicitly referenced.",
    "warning: layered/Layered/Check/StringSchema.lean:94:49: Variable name `hwf` is not explicitly referenced.",
    "warning: layered/Layered/Check/StringSchema.lean:116:49: Variable name `hwf` is not explicitly referenced.",
    "warning: layered/Layered/Check/StringSchema.lean:137:19: Variable name `hwf` is not explicitly referenced.",
    "warning: layered/Layered/Check/StringSchema.lean:199:5: Variable name `hwf` is not explicitly referenced.",
    "warning: layered/Layered/Check/StringSchema.lean:701:35: Variable name `hn` is not explicitly referenced."]]
CONCURRENT = [l.replace("src/LeapRefinement/Host/Concurrent.lean", "GateConcurrent.lean") for l in [
    "warning: src/LeapRefinement/Host/Concurrent.lean:242:11: Variable name `args` is not explicitly referenced.",
    "warning: src/LeapRefinement/Host/Concurrent.lean:243:9: Variable name `call` is not explicitly referenced.",
    "warning: src/LeapRefinement/Host/Concurrent.lean:243:14: Variable name `args` is not explicitly referenced.",
    "warning: src/LeapRefinement/Host/Concurrent.lean:243:19: Variable name `ret` is not explicitly referenced.",
    "warning: src/LeapRefinement/Host/Concurrent.lean:243:23: Variable name `outputs` is not explicitly referenced.",
    "warning: src/LeapRefinement/Host/Concurrent.lean:244:9: Variable name `call` is not explicitly referenced.",
    "warning: src/LeapRefinement/Host/Concurrent.lean:244:14: Variable name `args` is not explicitly referenced.",
    "warning: src/LeapRefinement/Host/Concurrent.lean:245:9: Variable name `x` is not explicitly referenced."]]
BINDERS = SCHEMA + CONCURRENT


def build_log(open_names=OPEN, axioms="propext,\n Classical.choice, sorryAx", extra="", warnings=REQUIRED):
    lines = [f"info: {AT}: Checked 9 refinement theorems against the library axiom boundary.",
             "info: audit/ReleaseAudit/Statement.lean:22:0: Checked the semantic contracts of 1 registered exports.",
             "info: audit/ReleaseAudit/DagStatement.lean:20:0: Checked the semantic contracts of 1 registered exports.",
             "info: audit/ReleaseAudit/Claims.lean:94:0: Checked the semantic contracts of 5 registered exports.",
             "info: audit/ReleaseAudit/Statement.lean:22:0: axioms Leap.Statement.kernel_sound: [propext]",
             "info: audit/ReleaseAudit/DagStatement.lean:20:0: axioms Layered.Stateful.kernel_sound_dag: [propext]",
             *(f"info: audit/ReleaseAudit/Claims.lean:{17 + i}:0: axioms Layered.Check.claim{i}: [propext]"
               for i in range(5)),
             *(f"info: {AT}: {n} reaches sorryAx" for n in open_names),
             f"info: x.lean:1:0: 'A.first' depends on axioms: [{axioms}]",
             "warning: layered/L.lean:3:2: declaration uses `sorry`", *warnings, extra]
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


def commit(work, message):
    subprocess.run(["git", "-C", str(work), "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q",
                    "--allow-empty", "-m", message], check=True)


def run(name, changes, expect, tree=None, prev_tree=None, prev=BUILD, listed=()):
    """Run a case. expect is None for a pass, the checks a fail must name, or "setup" for gate.sh's exit 2."""
    case = dict(BASELINE, **changes)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        work = tmp / "work"
        subprocess.run(["git", "-C", top, "worktree", "add", "-q", "--detach", str(work), "HEAD"], check=True)
        try:
            if prev_tree:
                prev_tree(work)
            commit(work, "previous round")
            base = subprocess.check_output(["git", "-C", str(work), "rev-parse", "HEAD"], text=True).strip()
            if tree:
                tree(work)
            commit(work, "round")
            bin_ = tmp / "bin"
            bin_.mkdir()
            text = STANDIN.format(python=PYTHON, real_python=PYTHON, real_bash=BASH)
            for tool in ("lake", "python3", "bash"):
                (bin_ / tool).write_text(text)
                (bin_ / tool).chmod(0o755)
            previous = tmp / "prev"
            previous.mkdir()
            (previous / "status").write_text(f"HEAD {base}\nopen-count={len(OPEN)}\n")
            (previous / "default.log").write_text(prev)
            (previous / "extra.log").write_text(prev)
            subprocess.run([BASH, str(work / "kernel/verification/audit/gate-baseline.sh"), str(previous)], check=True)
            (previous / "imports.log").write_text(case.pop("prev_imports", IMPORTS))
            (previous / "inventory.tsv").write_text(INVENTORY)
            for path, text in case.pop("prev_files", {}).items():
                (previous / path).write_text(text) if text is not None else (previous / path).unlink()
            env = dict(os.environ, PATH=f"{bin_}:{os.environ['PATH']}", GATE_CASE=json.dumps(case),
                       GATE_OUT=str(tmp / "out"))
            result = subprocess.run([BASH, str(work / "kernel/verification/audit/gate.sh"), str(tmp / "out"),
                                     str(previous)], env=env, capture_output=True, text=True,
                                    cwd=work / "kernel/verification/refinement")
            verdict_file = tmp / "out" / "verdict"
            verdict = verdict_file.read_text().strip() if verdict_file.exists() else ""
            missing = [(f, t) for f, t in listed
                       if not (tmp / "out" / f).exists() or t not in (tmp / "out" / f).read_text()]
        finally:
            subprocess.run(["git", "-C", top, "worktree", "remove", "--force", str(work)], check=True)
    checks = verdict.split(": ", 1)[1].split() if ": " in verdict else []
    ok = (result.returncode == 2 and not verdict if expect == "setup" else
          result.returncode == 0 and verdict.startswith("PASS") if expect is None else
          result.returncode == 1 and verdict.startswith("FAIL") and all(c in checks for c in expect)) and not missing
    print(f"{name}: exit {result.returncode}, {verdict.split(' ')[0]} {' '.join(checks)}")
    if not ok:
        sys.exit(f"{name}: expected {'PASS' if expect is None else expect}, listed {missing}\n{result.stdout}\n"
                 f"{result.stderr}")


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


def write(files):
    """Commit files of the refinement project: a path and its text, or a function of the text at HEAD."""
    def edit(work):
        for path, text in files.items():
            f = work / REFINEMENT / path
            f.write_text(text(f.read_text()) if callable(text) else text)
            subprocess.run(["git", "-C", str(work), "add", str(f)], check=True)
        commit(work, "sources")
    return edit


# The fixture files outside every Lake library, with their sources at SOURCES.
GATE_FILES = {"GateSchema.lean": show(SOURCES, "layered/Layered/Check/StringSchema.lean"),
              "GateConcurrent.lean": show(SOURCES, "src/LeapRefinement/Host/Concurrent.lean")}
SHIFT = 3


def shifted(line):
    kind, path, row, rest = line.split(":", 3)
    return f"{kind}:{path}:{int(row) + SHIFT}:{rest}"


def log(binders, extra=""):
    return build_log(warnings=REQUIRED + binders, extra=extra)


def statement(old, new, append=""):
    return write({"audit/ReleaseAudit/Statement.lean": lambda text: text.replace(old, new) + append})


def warning_at(path, text, needle, variable):
    """The unused-variable warning of `variable` at the first line of `text` containing `needle`."""
    lines = text.split("\n")
    row = next(i for i, l in enumerate(lines) if needle in l)
    return UNUSED.format(path, row + 1, lines[row].index(needle) + needle.index(variable), variable)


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
run("new axiom only in an export's axiom report", {"default": (1, BUILD.replace(
    "axioms Leap.Statement.kernel_sound: [propext]", "axioms Leap.Statement.kernel_sound: [propext,\n Foo.ext]"))},
    ["axioms-new"])
run("export axiom report missing", {"default": (1, "\n".join(
    l for l in BUILD.split("\n") if "axioms Layered.Stateful.kernel_sound_dag" not in l) + "\n")},
    ["default-export-axioms:DagStatement"])
run("export axiom report twice", {"extra": (1, BUILD.replace(
    "axioms Layered.Check.claim0: [propext]",
    "axioms Layered.Check.claim0: [propext]\ninfo: audit/ReleaseAudit/Claims.lean:16:0: axioms Layered.Check.claim5: [propext]"))},
    ["extra-export-axioms:Claims"])
run("export axiom report under a repeated name", {"default": (1, BUILD.replace(
    "axioms Layered.Check.claim4: [propext]", "axioms Layered.Check.claim3: [propext]"))},
    ["default-export-axioms:Claims"])
run("missing boundary line", {"extra": (1, BUILD.replace("against the library axiom boundary", "against"))},
    ["extra-audit-lines"])
run("missing DAG export check", {"default": (1, "\n".join(l for l in BUILD.split("\n") if "DagStatement" not in l))},
    ["default-exports:DagStatement"])
run("claims count changed", {"extra": (1, BUILD.replace("of 5 registered", "of 4 registered"))}, ["extra-exports:Claims"])
run("DAG export check twice", {"extra": (1, BUILD + [l for l in BUILD.split("\n") if "DagStatement" in l][0] + "\n")},
    ["extra-exports:DagStatement"])
run("DAG replay failure", {"leanchecker": ["ReleaseAudit.DagStatement"]}, ["replay:ReleaseAudit.DagStatement"])
run("new audit warning", {"default": (1, build_log(extra="warning: audit/R.lean:1:0: something new"))}, ["warnings"])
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
def touch_both(work):
    touch("audit/ReleaseAudit.lean")(work)
    touch("audit/ReleaseAudit/TransferImports.lean")(work)


run("changed release-audit roots skipped while TransferImports rejects",
    {"leanchecker": ["ReleaseAudit", "ReleaseAudit.TransferImports"]}, None, tree=touch_both,
    listed=[("status", "replay-skipped ReleaseAudit: TransferImports rejects\n"),
            ("status", "replay-skipped ReleaseAudit.TransferImports: TransferImports rejects\n")])
run("changed release-audit roots replayed once TransferImports accepts with zero", {"default": (0, build_log([])),
    "extra": (0, build_log([])), "imports": (0, COMPLETE),
    "leanchecker": ["ReleaseAudit", "ReleaseAudit.TransferImports"]},
    ["replay:ReleaseAudit", "replay:ReleaseAudit.TransferImports"], tree=touch_both)
run("rejection does not exempt a release-audit root with build output",
    {"imports": (1, IMPORTS.replace("missing build output: ReleaseAudit\n", "")),
     "leanchecker": ["ReleaseAudit", "ReleaseAudit.TransferImports"]}, ["replay:ReleaseAudit"], tree=touch_both,
    listed=[("status", "replay-skipped ReleaseAudit.TransferImports: TransferImports rejects\n")])
run("rejection does not exempt the other release-audit roots", {"leanchecker": ["ReleaseAudit.Claims"]},
    ["replay:ReleaseAudit.Claims"], tree=touch_both)
run("replay exits 0 without its marker", {"nomarker": ["ReleaseAudit.Claims"]}, ["replay:ReleaseAudit.Claims"])
run("replay marker not last", {"notlast": ["ReleaseAudit.Statement"]}, ["replay:ReleaseAudit.Statement"])
run("replay control failure", {"replaycontrol": (1, "Bad: exit 0, UNEXPECTED\n")}, ["replay-control"])
run("changed module replay failure", {"leanchecker": ["Layered.Check.NdjsonTables"]},
    ["replay:Layered.Check.NdjsonTables"], tree=touch("layered/Layered/Check/NdjsonTables.lean"))
run("dirty tree", {}, ["dirty-tree-before", "dirty-tree-after"], tree=dirty)

# Unused variables and discarded bindings, by file, declaration and name.
run("required binders listed", {}, None, listed=[("binders-required.txt", "\thost\t1\n")])
run("unchanged binder list", {"default": (1, log(BINDERS)), "extra": (1, log(BINDERS))}, None,
    prev_tree=write(GATE_FILES), prev=log(BINDERS))
run("shrunk binder list", {"default": (1, log(BINDERS[1:])), "extra": (1, log(BINDERS[2:]))}, None,
    prev_tree=write(GATE_FILES), prev=log(BINDERS))
run("binder list across a line shift", {"default": (1, log([shifted(l) for l in BINDERS])),
                                         "extra": (1, log([shifted(l) for l in BINDERS]))}, None,
    prev_tree=write(GATE_FILES), tree=write({p: lambda t: "\n" * SHIFT + t for p in GATE_FILES}), prev=log(BINDERS))
SCHEMA_NODE = warning_at("GateSchema.lean", GATE_FILES["GateSchema.lean"], "theorem syn_node (hwf", "hwf")
run("same name unused in another declaration", {"default": (1, log(BINDERS + [SCHEMA_NODE]))}, ["unused-variables"],
    prev_tree=write(GATE_FILES), prev=log(BINDERS), listed=[("unused-variables-new.txt", "syn_node\thwf")])
run("higher multiplicity in one declaration", {"default": (1, log(BINDERS))}, ["unused-variables"],
    prev_tree=write(GATE_FILES), prev=log([l for l in BINDERS if l != CONCURRENT[2]]),
    listed=[("unused-variables-new.txt", "ocStep\targs")])
EXAMPLE = "\nexample (hx : True) : True := trivial\n"
run("unused variable outside a named declaration", {
    "default": (1, log(BINDERS + [warning_at("GateSchema.lean", GATE_FILES["GateSchema.lean"] + EXAMPLE,
                                             "example (hx", "hx")]))},
    ["status:baseline", "unused-variables"], prev_tree=write(GATE_FILES),
    tree=write({"GateSchema.lean": lambda t: t + EXAMPLE}), prev=log(BINDERS))
run("absent binder baseline", {"prev_files": {"unused-variables.txt": None}}, "setup")
run("empty discard baseline", {"prev_files": {"discarded-bindings.txt": ""}}, "setup")
for form in ("have _ := h", "have _ : True := h", "let _ := h"):
    run(f"new discarded binding `{form}`", {}, ["discarded-bindings"],
        tree=write({"GateDiscard.lean": f"theorem gateDiscard (h : True) : True :=\n  {form}\n  trivial\n"}),
        listed=[("discarded-bindings-new.txt", "GateDiscard.lean\tgateDiscard\th\t")])
# A named `have` under long indentation is no discard, and the discard prefilter passes over it in linear time.
NAMED_HAVE = "theorem gateHave : True := by\n  have\n" + " " * 64 + "h : True := trivial\n  trivial\n"
start = time.monotonic()
runpy.run_path(str(audit / "binder-sites.py"))["DISCARD"].search(NAMED_HAVE * 100)
elapsed = time.monotonic() - start
print(f"discard prefilter over 100 named haves under 64 spaces: {elapsed:.4f} s")
if elapsed > 0.5:
    sys.exit("the discard prefilter is slow on long indentation")
run("named `have` under long indentation", {}, None, tree=write({"GateHave.lean": NAMED_HAVE}))
for form in ("let /- c -/ _ := h", "have /- c -/ _ := h"):
    run(f"new discarded binding `{form}` in a clean file", {}, ["discarded-bindings"],
        tree=write({"GateDiscard.lean": f"theorem gateDiscard (h : True) : True :=\n  {form}\n  trivial\n"}),
        listed=[("discarded-bindings-new.txt", "GateDiscard.lean\tgateDiscard\th\t")])
PREMISE = "theorem gatePremise (arc : ArcGetMutLaw) : True := trivial\n"
run("new direct-rule premise is listed", {}, None, tree=write({"GatePremise.lean": PREMISE}),
    listed=[("premises-new.txt", "GatePremise.lean\tgatePremise\tarc\tArcGetMutLaw:signature")])
run("premise of another family under the same name is listed", {}, None, prev_tree=write({"GatePremise.lean": PREMISE}),
    tree=write({"GatePremise.lean": PREMISE.replace("ArcGetMutLaw", "MapErrOkLaw")}),
    listed=[("premises-new.txt", "GatePremise.lean\tgatePremise\tarc\tMapErrOkLaw:signature")])
for binder, family in (("(h : WorkerExceptionReadback o rows)", "WorkerExceptionReadback"),
                       ("(h : WorkerTelescope (f x) y)", "WorkerTelescope")):
    run(f"applied premise `{binder}` is listed", {}, None,
        tree=write({"GatePremise.lean": f"theorem gatePremise {binder} : True := trivial\n"}),
        listed=[("premises-new.txt", f"GatePremise.lean\tgatePremise\th\t{family}:signature")])
# The required binders: each must occur once, and any other site in their files is new.
STATEMENT = show("HEAD", "audit/ReleaseAudit/Statement.lean")
HOST = "(host : ExtractionAndHostPremises b)"
run("required binder twice in its command", {"default": (1, log([warning_at(
    "audit/ReleaseAudit/Statement.lean", STATEMENT.replace(HOST, HOST + " (host : True)"), "(host : True)", "host")]))},
    ["unused-variables"], tree=statement(HOST, HOST + " (host : True)"))
run("other variable in a required binder's command", {"default": (1, log([warning_at(
    "audit/ReleaseAudit/Statement.lean", STATEMENT.replace(HOST, HOST + " (hx : True)"), "(hx : True)", "hx")]))},
    ["unused-variables", "warnings"], tree=statement(HOST, HOST + " (hx : True)"))
OTHER = "\ntheorem gateHost (host : True) : True := trivial\n"
run("required binder's name in another declaration", {"default": (1, log([warning_at(
    "audit/ReleaseAudit/Statement.lean", STATEMENT + OTHER, "(host : True)", "host")]))},
    ["unused-variables"], tree=statement(HOST, HOST, OTHER), listed=[("unused-variables-new.txt", "gateHost\thost")])
run("required binder missing", {"default": (1, build_log(warnings=REQUIRED[:1])),
                                "extra": (1, build_log(warnings=REQUIRED[:1]))}, ["unused-variables"])
# The required binders of Claims.lean: each outer site must occur once, under its own command and at the outer `∀`.
CLAIMS_PATH = "audit/ReleaseAudit/Claims.lean"
CLAIMS = show("HEAD", CLAIMS_PATH)
HNEW = "(hnew : parse.Input.new threads = Result.ok i0)"
HNEW_WARNING = next(w for w in REQUIRED if "`hnew`" in w)
WITHOUT_HNEW = [w for w in REQUIRED if w != HNEW_WARNING]
HKN = "(hkn : nbe.Known.new i1.env synthetic.Context.LIVE = Result.ok kn)"
JOBS = "      i7.jobs.val = []"
GATE_CLAIMS = "\ntheorem gateClaims (hnew : True) : True := trivial\n"


def claims(edit):
    return write({CLAIMS_PATH: edit})


run("Claims outer binders listed", {}, None, listed=[
    ("binders-required.txt", "Claims.lean\t#audit_export Layered.Check.nested_transaction_trace\thnew\t1\n"),
    ("binders-required.txt", "Claims.lean\t#audit_export Layered.Check.footprint_relative_soundness_and_consistency\tm₀\t1\n"),
    ("binders-required.txt", "Claims.lean\t#audit_conditional Leap.EndStatement.kernel_sound_of_obligations\tobl\t1\n"),
    ("binders-required.txt",
     "Claims.lean\t#audit_conditional Leap.EndStatement.positional_sound_of_obligations\tobl\t1\n")])
run("Claims outer binder missing", {"default": (1, build_log(warnings=WITHOUT_HNEW)),
                                    "extra": (1, build_log(warnings=WITHOUT_HNEW))}, ["unused-variables"])
DUPLICATE = CLAIMS.replace(HKN + ",", HKN + " (hnew : True),")
run("Claims outer binder twice in its command", {"default": (1, log([warning_at(
    CLAIMS_PATH, DUPLICATE, "(hnew : True)", "hnew")]))}, ["unused-variables"],
    tree=claims(lambda t: t.replace(HKN + ",", HKN + " (hnew : True),")))
# The outer binder is renamed (same width, so the other sites keep their positions) and its name moves.
RENAMED = CLAIMS.replace(HNEW, HNEW.replace("hnew", "hnwx"))
run("Claims outer binder moved to another declaration", {
    "default": (1, build_log(warnings=WITHOUT_HNEW + [warning_at(CLAIMS_PATH, RENAMED + GATE_CLAIMS,
                                                                  "(hnew : True)", "hnew")])),
    "extra": (1, build_log(warnings=WITHOUT_HNEW))}, ["unused-variables"],
    tree=claims(lambda t: t.replace(HNEW, HNEW.replace("hnew", "hnwx")) + GATE_CLAIMS),
    listed=[("unused-variables-new.txt", "gateClaims\thnew")])
NESTED = RENAMED.replace(JOBS + "\n", JOBS + " ∧ ∀ (hnew : True), True\n", 1)
run("Claims outer binder replaced by a nested one", {
    "default": (1, build_log(warnings=WITHOUT_HNEW + [warning_at(CLAIMS_PATH, NESTED, "∀ (hnew : True)", "hnew")])),
    "extra": (1, build_log(warnings=WITHOUT_HNEW))}, ["unused-variables"],
    tree=claims(lambda t: t.replace(HNEW, HNEW.replace("hnew", "hnwx")).replace(JOBS + "\n",
                                                                                JOBS + " ∧ ∀ (hnew : True), True\n", 1)),
    listed=[("unused-variables-new.txt", "nested_transaction_trace\thnew\t#audit_export:nested")])
