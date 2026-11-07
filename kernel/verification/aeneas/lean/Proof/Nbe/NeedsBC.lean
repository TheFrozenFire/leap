import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe.NeedsBC

/-- A nonsaturated term mask certifies every variable it omits. -/
def MaskSound (W : World) (self : nbe.Engine) : Prop :=
  ∀ view e mask, nbe.Engine.view self = ok view → (W.node e).isSome →
    nbe.View.mask view e = ok mask → mask ≠ scope_backend.ALL_VARIABLES →
    ∀ i, mask.val.testBit i = false → Avoids W e i

/-- Spine metadata agrees with the elimination sequence read from its links. -/
def SpineMetadata (R : Rd) : Prop :=
  ∀ sp es, Reads R .spine sp es → ∃ node,
    R.s.spines.val[sp.val]? = some node ∧ node.len.val = es.length ∧
      (node.projections = 0#u32 ↔ NoProj es)

/-- The absent-argument scanner certifies every bit it returns. -/
def AbsentArgumentsSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n mask self', nbe.Engine.absent_arguments self n = ok (mask, self') →
    ∀ G Δ, Inv W G Δ names self →
      EnginePost W names G Δ self (.Ok mask, self') (fun _ _ _ result =>
        ∀ i, i < 64 → result.val.testBit i = true → AbsentArg W n i)

/-- The evaluator invariant is independent of the engine's metadata slice. -/
theorem inv_withMeta {W G Δ names} {self : nbe.Engine} (h : Inv W G Δ names self)
    (metas : Slice scope_backend.Meta) : Inv W G Δ names { self with «meta» := metas } := by
  refine ⟨⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context,
    h.frame.locals, h.frame.created⟩, h.current, h.scope,
    ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls,
      h.world.installer, h.world.known, h.world.natOp, h.world.authorized⟩,
    h.store, h.cache, h.handles⟩
  intro view e n hv hn
  cases Result.ok_injective hv
  exact h.world.terms _ e n rfl hn

/-- An engine invariant with a bound variable admits a metadata slice whose
 zero mask fails to certify absence of that variable. -/
theorem maskSound_not_forced {W G Δ names} {self : nbe.Engine}
    (h : Inv W G Δ names self) (hn : W.node 0#u32 = some (.Bound 0#u32)) :
    ∃ self', Inv W G Δ names self' ∧ ¬ MaskSound W self' := by
  let metas : Slice scope_backend.Meta :=
    Slice.from [⟨0#u64, 0#u64, 0#u32, false⟩] (by scalar_tac)
  let self' := { self with «meta» := metas }
  refine ⟨self', inv_withMeta h metas, ?_⟩
  intro hm
  have hz : nbe.View.mask
      ⟨self.t, self.s, self.nodes, metas, self.env, alloc.vec.Vec.deref self.locals, self.known⟩
      0#u32 = ok 0#u64 := by
    simp [nbe.View.mask, nbe.View.impl.meta, lift, core.slice.Slice.get, metas]
  have ha := hm _ 0#u32 0#u64 rfl (by simp [hn]) hz (by simp [scope_backend.ALL_VARIABLES, core.num.U64.MAX, U64.rMax]) 0 rfl
  cases ha <;> simp_all

end Kernel.Proof.Nbe.NeedsBC
