#!/usr/bin/env python3
"""Print the union of the axioms in the given Lean build logs, one per line.

Two report forms are read: `#print axioms`' `'NAME' depends on axioms: [...]` and a release-audit export's
`axioms NAME: [...]`. A report's list may wrap over several lines. Exits 1 when a list is unterminated.
"""
import re
import sys

names = set()
for path in sys.argv[1:]:
    text = open(path, encoding="utf-8").read()
    for start in re.finditer(r"(?:depends on axioms: |: axioms [^\s:\[\]]+: )\[", text):
        end = text.find("]", start.end())
        if end < 0:
            sys.exit(f"{path}: unterminated axiom list")
        names.update(n.strip() for n in text[start.end():end].split(",") if n.strip())
print("\n".join(sorted(names)))
