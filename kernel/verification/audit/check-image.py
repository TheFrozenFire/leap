#!/usr/bin/env python3
"""Compare the end statement's kernel identity with the extraction at one Git revision."""
import json
import re
import subprocess
import sys

ROOT = "kernel/verification/refinement"
STAMP = ROOT + "/generated/Kernel/Generated.stamp"
CALLS = ROOT + "/src/LeapRefinement/EndStatement/Calls.lean"
FIELDS = {"commit": "commit", "sourceDigest": "sources", "generatedDigest": "generated",
          "charon": "charon", "aeneas": "aeneas", "lean": "lean"}
HEADER = "def extractedImage : KernelImage where"


def check(stamp, source):
    entries = [line.split(" ", 1) for line in stamp.splitlines()]
    values = dict(entries)
    if len(values) != len(entries):
        raise ValueError("duplicate key in Generated.stamp")
    # Match the entire declaration so a field from a later declaration cannot count.
    headers = list(re.finditer(r"^def extractedImage\b.*$", source, re.M))
    if len(headers) != 1 or headers[0][0] != HEADER:
        raise ValueError("expected one literal definition of extractedImage")
    body = source[headers[0].end():].split("\n\n", 1)[0].splitlines()[1:]
    expected = [f"  {field} := {json.dumps(values[key])}" for field, key in FIELDS.items()]
    expected.append("  overflowChecks := false")
    for line in expected:
        if line not in body:
            raise ValueError(f"extractedImage mismatch: expected {line.strip()}")
    if len(body) != len(expected):
        raise ValueError("unexpected extractedImage body")



if __name__ == "__main__":
    revision, = sys.argv[1:]
    def read(path):
        return subprocess.check_output(["git", "show", f"{revision}:{path}"], text=True)
    try:
        check(read(STAMP), read(CALLS))
    except (KeyError, ValueError) as error:
        sys.exit(str(error))
    print("End-statement kernel identity matches Generated.stamp")
