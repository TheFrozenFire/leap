import Proof.Nbe.Use

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A term contains the indicated term-level local, including below binders. -/
inductive FreeIn (W : World) : U32 → U32 → Prop where
  | here {e i} : W.node e = some (.Free i) → FreeIn W e i
  | sub {e node child i} : W.node e = some node → child ∈ nodeChildren node →
      FreeIn W child i → FreeIn W e i

/-- Every term-level local mentioned by a term belongs to the local declaration prefix. -/
def TermScoped (W : World) (count : Nat) (e : U32) : Prop :=
  ∀ i, FreeIn W e i → i.val < count

/-- A subterm inherits the enclosing term's term-level local bound. -/
theorem TermScoped.sub {W count e node child} (h : TermScoped W count e)
    (hn : W.node e = some node) (hc : child ∈ nodeChildren node) : TermScoped W count child :=
  fun i hi => h i (.sub hn hc hi)

/-- A larger local declaration prefix preserves term scoping. -/
theorem TermScoped.mono {W count count' e} (h : TermScoped W count e) (hle : count ≤ count') :
    TermScoped W count' e := fun i hi => Nat.lt_of_lt_of_le (h i hi) hle

/-- Constructing a node preserves the common local declaration bound of its parts. -/
theorem TermScoped.node {W count e node} (hn : W.node e = some node)
    (hfree : ∀ i, node = .Free i → i.val < count)
    (hchildren : ∀ child ∈ nodeChildren node, TermScoped W count child) : TermScoped W count e := by
  intro i hi
  cases hi with
  | here hi => rw [hn] at hi; exact hfree i (Option.some.inj hi)
  | sub hn' hc hi => rw [hn] at hn'; cases hn'; exact hchildren _ hc i hi

/-- A local-free term is scoped in every local declaration prefix. -/
theorem TermScoped.of_no_free {W e count} (h : ¬ HasFree W e) : TermScoped W count e := by
  intro i hi
  have hf : HasFree W e := by
    clear h
    induction hi with
    | here hn => exact .free hn
    | sub hn hc _ ih => exact .sub hn hc ih
  exact (h hf).elim

/-- A scoped term can mention a local only when its declaration prefix is nonempty. -/
theorem TermScoped.has_free {W count e} (h : TermScoped W count e) (hf : HasFree W e) : 0 < count := by
  have hex : ∃ i, FreeIn W e i := by
    clear h
    induction hf with
    | free hn => exact ⟨_, .here hn⟩
    | sub hn hc _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .sub hn hc hi⟩
  obtain ⟨i, hi⟩ := hex
  exact Nat.zero_lt_of_lt (h i hi)

/-- Captured terms of a slot are scoped to the frame's term-level local declarations. -/
def SlotTermScoped (W : World) (count : Nat) : nbe.Val → Prop
  | .Lam d _ b | .Pi d _ b => TermScoped W count d ∧ TermScoped W count b
  | .LamType _ _ b => TermScoped W count b
  | _ => True

/-- The frame's raw declarations are ordered, and usable closures capture scoped terms. -/
structure FrameTermScopes (W : World) (G : Ghost) (Δ : Ctx) (R : Rd) : Prop where
  declarations : ∀ (i : Nat) ty value, Δ.termLocals[i]? = some (ty, value) →
    TermScoped W i ty ∧ ∀ e, value = some e → TermScoped W i e
  closures : ∀ v val, R.slotVal v = some val → G.UsableVal Δ v →
    SlotTermScoped W Δ.termLocals.length val
  localHeads : ∀ v lid sp, R.slotVal v = some (.Neutral (.Local lid) sp) → G.UsableVal Δ v →
    ∃ info, R.s.locals.val[lid.val]? = some info ∧ info.index.val < Δ.termLocals.length

end Kernel.Proof.Nbe
