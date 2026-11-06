#!/usr/bin/env python3
"""Check that the regression inputs (see regress.py) get the same verdict and output from one
checking thread as from several.

Each input runs with KERNEL_THREADS=1 and with each count in THREADS. The exit codes must agree,
and so must standard error, but for the thread count the summary line reports and for the error
of a rejected input: when a batch holds several bad declarations, the error reported is the one
of the first worker, in the order they were started, that failed (Kernel/Shell.lean leaves it
unspecified), so it can depend on the thread count and on scheduling. Such inputs are listed as
reporting another error. The regression inputs each fit in one batch of jobs; Init's export,
which spans several, is checked too. An input that runs out of time or memory in any run gives
no verdict to compare and is listed as skipped. Takes the same environment and arguments as
regress.py. Prints every disagreement and exits 1 if there is any.
"""
import concurrent.futures
import os
import re
import sys

import regress

THREADS = [3, 16]
NO_VERDICT = {"timeout", "out-of-memory"}
INIT = (None, "arena/init.ndjson", regress.ARENA / "_build/tests/init.ndjson", 300)


def normalized(detail):
    return re.sub(r" \(\d+ threads configured\)$", "", detail, flags=re.MULTILINE)


def run(case):
    _expected, name, path, timeout = case
    runs = {threads: regress.check(path, timeout, threads) for threads in [1, *THREADS]}
    outcomes = {t: (actual, normalized(detail)) for t, (actual, detail) in runs.items()}
    if any(actual in NO_VERDICT for actual, _ in outcomes.values()):
        kind = "skip"
    elif any(actual != outcomes[1][0] for actual, _ in outcomes.values()):
        kind = "differ"
    elif any(outcome != outcomes[1] for outcome in outcomes.values()):
        kind = "differ" if outcomes[1][0] == "0" else "other error"
    else:
        kind = "same"
    return kind, name, outcomes


def main():
    selected = [c for c in [*regress.cases(), INIT] if len(sys.argv) == 1 or any(f in c[1] for f in sys.argv[1:])]
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("REGRESS_JOBS", "4"))) as pool:
        results = list(pool.map(run, selected))
    for kind, name, outcomes in results:
        if kind != "same":
            print(f"{kind.upper()} {name}:")
            for threads, (actual, detail) in outcomes.items():
                print(f"  {threads} threads: {actual}: {detail.splitlines()[-1][:200] if detail else ''}")
    counts = {kind: sum(k == kind for k, _, _ in results) for kind in ["same", "other error", "skip", "differ"]}
    print(f"{counts['same']}/{len(results)} agree, {counts['other error']} report another error, "
          f"{counts['skip']} skipped, {counts['differ']} differ")
    sys.exit(1 if counts["differ"] else 0)


if __name__ == "__main__":
    main()
