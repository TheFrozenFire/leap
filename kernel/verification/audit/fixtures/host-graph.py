#!/usr/bin/env python3
"""Check that the host graph finds external calls within their declaring body."""
from pathlib import Path
import runpy

aeneas = Path(__file__).resolve().parents[2] / "aeneas"
external_models = runpy.run_path(str(aeneas / "gen-host-graph.py"))["external_models"]

models = external_models("""\
/-- The modeled I/O error constructor. -/
axiom snapshot.thaw.otherError : Str → core.io.error.Error

noncomputable def snapshot.thaw.refused (message : Str) : Result core.io.error.Error :=
  ok (snapshot.thaw.otherError message)

axiom alloc.sync.Arc.ptr_eq {T A : Type} : alloc.sync.Arc T → alloc.sync.Arc T → Result Bool

def plain : Bool := true

noncomputable def compareImages (a b : alloc.sync.Arc flat.Image) : Result Bool :=
  alloc.sync.Arc.ptr_eq alloc.alloc.Global a b
""")
if set(models) != {"compareImages"}:
    raise SystemExit(f"expected only the definition that calls the host operation, found {sorted(models)}")
print("external model edges stay within their declarations")
