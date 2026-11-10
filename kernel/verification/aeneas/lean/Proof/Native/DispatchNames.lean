import Proof.Native.ConLeche

namespace Kernel.Proof.Native

open Aeneas.Std Nbe

/-- Native dispatch identifies the operation's structural name. This belongs
to the engine's `StructuralWorldMatches` invariant and is established by the engine and
reader proof packages from the rendering of names. `NamesCoherent` relates
`name_map` to the display arena and `name_intern` to structural keys, but does
not assert that a display string renders the corresponding structural name. -/
def NativeDispatchNames {V : Type v} (W : World) (R : Reading V) : Prop :=
  ∀ n op, W.natOp n = some op → Spec.CNameReads R.env n (operationName op)

end Kernel.Proof.Native
