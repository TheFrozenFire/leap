import Proof.Nbe.Use

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- The expression handles directly stored in a value slot. -/
def SlotTermRoots (W : World) : nbe.Val → Prop
  | .Lam d _ b | .Pi d _ b => (W.node d).isSome ∧ (W.node b).isSome
  | .LamType _ _ b | .Str b => (W.node b).isSome
  | _ => True

/-- Store and frame expression references occupy source-world nodes. -/
structure TermRoots (W : World) (R : Rd) (Δ : Ctx) : Prop where
  slots : ∀ (v : nbe.V) (val : nbe.Val), R.slotVal v = some val → SlotTermRoots W val
  locals : ∀ (i : Nat) (info : nbe.LocalInfo), R.s.locals.val[i]? = some info →
    ∀ e, info.value = some e → (W.node e).isSome
  declarations : ∀ (i : Nat) (ty : U32) (value : Option U32), Δ.termLocals[i]? = some (ty, value) →
    (W.node ty).isSome ∧ ∀ e, value = some e → (W.node e).isSome

/-- Store mutations preserve root occupancy when retained slots keep their value and every new reference has occupied syntax. -/
theorem TermRoots.transfer {W : World} {R R' : Rd} {Δ Δ' : Ctx} (roots : TermRoots W R Δ)
    (slots : ∀ (v : nbe.V) (val : nbe.Val), R'.slotVal v = some val → R.slotVal v = some val ∨ SlotTermRoots W val)
    (locals : ∀ (i : Nat) (info : nbe.LocalInfo), R'.s.locals.val[i]? = some info →
      (∃ j : Nat, R.s.locals.val[j]? = some info) ∨ ∀ e, info.value = some e → (W.node e).isSome)
    (declarations : ∀ (i : Nat) (ty : U32) (value : Option U32), Δ'.termLocals[i]? = some (ty, value) →
      (∃ j : Nat, Δ.termLocals[j]? = some (ty, value)) ∨
      (W.node ty).isSome ∧ ∀ e, value = some e → (W.node e).isSome) : TermRoots W R' Δ' := by
  refine ⟨?_, ?_, ?_⟩
  · intro v val raw
    rcases slots v val raw with old | fresh
    · exact roots.slots v val old
    · exact fresh
  · intro i info raw e value
    rcases locals i info raw with ⟨j, old⟩ | fresh
    · exact roots.locals j info old e value
    · exact fresh e value
  · intro i ty value raw
    rcases declarations i ty value raw with ⟨j, old⟩ | fresh
    · exact roots.declarations j ty value old
    · exact fresh

/-- Root occupancy depends only on stored values, local metadata, term declarations and world nodes. -/
theorem TermRoots.congr {W W' R R' Δ Δ'} (roots : TermRoots W R Δ)
    (nodes : W'.node = W.node) (slots : R'.slotVal = R.slotVal)
    (locals : R'.s.locals.val = R.s.locals.val)
    (declarations : Δ'.termLocals = Δ.termLocals) : TermRoots W' R' Δ' := by
  refine ⟨?_, ?_, ?_⟩
  · intro v val raw
    rw [slots] at raw
    have h := roots.slots v val raw
    cases val <;> simpa only [SlotTermRoots, nodes] using h
  · intro i info raw e he
    rw [locals] at raw
    simpa only [nodes] using roots.locals i info raw e he
  · intro i ty value raw
    rw [declarations] at raw
    simpa only [nodes] using roots.declarations i ty value raw

end Kernel.Proof.Nbe
