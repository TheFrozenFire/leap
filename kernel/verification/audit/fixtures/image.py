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
repo = audit.parents[2]
digest = checker["generated_digest"](lambda path: (repo / path).read_bytes())
check(stamp, calls, digest)


def reject(stamp_text, generated, reason):
    try:
        check(stamp_text, calls, generated)
    except ValueError as error:
        if reason not in str(error):
            raise
        print(error)
    else:
        raise SystemExit(f"missing rejection: {reason}")


for field, key in checker["FIELDS"].items():
    lines = [line + "x" if line.startswith(key + " ") else line for line in stamp.splitlines()]
    reject("\n".join(lines), digest, f"expected {field} :=")
reject(stamp.replace("patches none", "patches patch:123"), digest, "expected patches none")
reject(stamp.replace("mode whole", "mode slice"), digest, "expected mode whole")
for name in ("Types.lean", "Funs.lean"):
    def changed(path):
        content = (repo / path).read_bytes()
        return content + b"\n" if path.endswith("/" + name) else content

    reject(stamp, checker["generated_digest"](changed), "differs from the committed")
