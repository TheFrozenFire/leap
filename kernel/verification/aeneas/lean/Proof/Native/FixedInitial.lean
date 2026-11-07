import Proof.Native.FixedComputation

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedData

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 1000000

checked_result threads := core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN
checked_result input := parse.Input.new threads
checked_result declarations :=
  std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    U32 env.Decl rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
checked_result groups :=
  std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    U32 (alloc.vec.Vec U32) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
checked_result document := json.Document.Insts.CoreDefaultDefault.default

/-- The generated native loader's exact initial state, with empty private
declaration and group maps and the generated reader's initialized arenas. -/
def initial : native.Reference := ⟨input, declarations, groups⟩

/-- Loading any fixed source starts from this checked common state. -/
theorem load_initial (text : Str) : native.Reference.load text = (do
    let bytes ← core.str.Str.as_bytes text
    native.Reference.load_loop text initial document bytes 0#usize) := by
  simp only [native.Reference.load, threads_eq, input_eq, declarations_eq, groups_eq,
    document_eq, bind_ok, initial]

end

end Kernel.Proof.Native.FixedData
