#!/usr/bin/env python3
"""Each identity field must agree independently with the committed stamp."""
from pathlib import Path
import runpy

audit = Path(__file__).resolve().parents[1]
checker = runpy.run_path(str(audit / "check-image.py"))
refinement = audit.parent / "refinement"
stamp = (refinement / "generated/Kernel/Generated.stamp").read_text()
calls = (refinement / "src/LeapRefinement/EndStatement/Calls.lean").read_text()
check = checker["check"]
check(stamp, calls)
for field, key in checker["FIELDS"].items():
    lines = [line + "x" if line.startswith(key + " ") else line for line in stamp.splitlines()]
    try:
        check("\n".join(lines), calls)
    except ValueError as error:
        if f"expected {field} :=" not in str(error):
            raise
        print(f"rejected changed {key} at {field}")
    else:
        raise SystemExit(f"accepted a changed {key}")
