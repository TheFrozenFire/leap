import Proof.Nbe.StringTypeFootprintBT
import Proof.Nbe.InferLeafFootprintBT
import Proof.Nbe.InferConstFootprintBT
import Proof.Nbe.InferCachedPrefixBT
import Proof.Nbe.PrefixAdapters

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Inference bounds local creation in each leaf, memo replay and guarded compound branch. -/
theorem infer_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (memos : ∀ G Δ en, Inv W G Δ names en → MemoPrefixes W (Rd.ofEngine names en))
    (named : NamedEmptyBT W names) (key : KeyEnvBT W names)
    (keyPrefix : NeedsBE.KeyEnvPrefixSpec W names)
    (value : ValFootprintContract W names (Proof.Core.value_type fs))
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (string : StringTypeFootprintContractBT W names (Proof.Core.string_type fs))
    (closure : InferFootprintContract W names (fun self check env e =>
      Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs (check, env, e) self)) :
    InferFootprintContract W names (Proof.Core.infer (Proof.Core.body fs)) := by
  intro check self env e out call G Δ σ inv read below usable terms n prefixes term within
  dsimp only [Proof.Core.infer, Proof.Core.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨node, nodeRead, call⟩ := bind_eq_ok call
  have worldNode := inv.world.terms view e node viewed nodeRead
  have cached : inferCachedBranchBT fs self check env e view = ok out → PrefixPost W names n self out := by
    intro call
    exact (inferCached_prefix ih key keyPrefix (inferPrefix_of_footprint memos ih.infer_closure_call_once closure)
      (NeedsBE.termIndexBelowMax_of_inv inv e _ worldNode) call inv read below usable terms
      (memos G Δ self inv) prefixes term within).1
  cases node with
  | Bound i => exact inferBound_footprint ih value checked (e := e) call inv viewed read below usable prefixes within
  | Free i => exact inferFree_footprint ih value (check := check) (env := env) call inv worldNode prefixes term
  | «Sort» l => exact inferSort_footprint (fs := fs) (e := e) call inv read
  | Const nm levels => exact inferConst_footprint ih call inv worldNode read
  | Nat b => exact inferNat_footprint (fs := fs) (check := check) (env := env) named call inv viewed worldNode
  | Str s => exact inferStr_footprint (check := check) (env := env) string call inv worldNode
  | App f a | Lam dom body | Pi dom body | Let ty value body | Proj nm field subject => exact cached call

end Kernel.Proof.Nbe
