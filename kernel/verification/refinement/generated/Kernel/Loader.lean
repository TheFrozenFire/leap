module
public import Kernel.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-- Moving the Arc into the loader's backing wrapper preserves its identity without reading it. -/
axiom flat.packBacking (backing : alloc.sync.Arc (Dyn (fun t => core.convert.AsRef t (Slice U8)))) :
    flat.Mapped

noncomputable def flat.Image.load
    (backing : alloc.sync.Arc (Dyn (fun t => core.convert.AsRef t (Slice U8))))
    (source : U64 × U64) : Result (core.result.Result (alloc.sync.Arc Kernel.flat.Image) core.io.error.Error) :=
  Kernel.flat.Image.from_mapped (flat.packBacking backing) source
