#!/usr/bin/env python3
"""Regression run over the Arena's small tests and the external fixture oracle.

Arena tests take their expected outcome from their YAML files. `tests/oracle.tsv`
lists external fixtures by source prefix:

- `conleche/`: con-leche's `tests/e2e` fixtures (github.com/leanprover/con-leche),
- `catalog/`: langbench-eval's `soundness-bugs/witnesses`,
- `official-findings/`: inputs the official kernel wrongly accepts.

Source roots come from the environment (CONLECHE_E2E, CATALOG_WITNESSES,
OFFICIAL_FINDINGS, ARENA_TESTS); the defaults are this machine's paths. Oracle lines may carry
a third column explaining a deliberate deviation from the official verdict. Prints
every mismatch and exits 1 if there is any.
"""
import concurrent.futures
import os
from pathlib import Path
import subprocess
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
HOME = Path.home()
BINARY = Path(os.environ.get("CHECKER", ROOT / "target/release/independent-kernel"))
ARENA = Path(os.environ.get("ARENA_TESTS", HOME / "bench/arena"))
SOURCES = {
    "conleche": Path(os.environ.get("CONLECHE_E2E", "/tmp/lka-src/con-leche/tests/e2e")),
    "catalog": Path(os.environ.get("CATALOG_WITNESSES", HOME / "code/langbench-eval/soundness-bugs/witnesses")),
    "official-findings": Path(os.environ.get("OFFICIAL_FINDINGS", HOME / "bench/official-kernel-findings")),
}
TIMEOUT = int(os.environ.get("REGRESS_TIMEOUT", "30"))


def arena_cases():
    exports = ARENA / "_build/tests"
    for folder in ["tutorial", "bugs", "other", "corner-cases", "perf"]:
        for path in sorted((exports / folder).rglob("*.ndjson")):
            expected, timeout = "1" if "bad" in path.parts else "0", TIMEOUT
            config = ARENA / "tests" / path.relative_to(exports).with_suffix(".yaml")
            if path.parent.name not in ("good", "bad") and config.exists():
                config = yaml.safe_load(config.read_text())
                expected = {"accept": "0", "reject": "1", "either": "either"}[config["outcome"]]
                timeout = max(timeout, config.get("timeout", 0))
            yield expected, f"arena/{path.relative_to(exports)}", path, timeout


def oracle_cases():
    for line in (ROOT / "tests/oracle.tsv").read_text().splitlines():
        if line.startswith("#"):
            continue
        expected, name = line.split("\t")[:2]
        source, rest = name.split("/", 1)
        yield expected, name, SOURCES[source] / rest, TIMEOUT


def run(case):
    expected, name, path, timeout = case
    try:
        with path.open("rb") as source:
            process = subprocess.run(
                [str(BINARY)], stdin=source, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                timeout=timeout, env={**os.environ, "KERNEL_THREADS": "2"},
            )
        actual, detail = str(process.returncode), process.stderr.decode(errors="replace").strip()
    except subprocess.TimeoutExpired:
        actual, detail = "timeout", ""
    ok = actual == expected or (expected == "either" and actual in ("0", "1"))
    return ok, expected, actual, name, detail.splitlines()[-1][:200] if detail else ""


def main():
    cases = list(arena_cases()) + list(oracle_cases())
    if len(sys.argv) > 1:
        cases = [c for c in cases if any(f in c[1] for f in sys.argv[1:])]
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("REGRESS_JOBS", "6"))) as pool:
        results = list(pool.map(run, cases))
    failures = [r for r in results if not r[0]]
    for _, expected, actual, name, detail in failures:
        print(f"FAIL {name}: expected {expected}, got {actual}  {detail}")
    print(f"{len(results) - len(failures)}/{len(results)} as expected")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
