import Proof.Nbe.Cache
import Proof.CoreBlock

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## Reading the generated view -/

theorem view_val_of_slot (view : nbe.View) (p : nbe.V) (slot : nbe.Slot)
    (h : view.s.vals.val[p.val]? = some slot) : nbe.View.val view p = ok slot.val := by
  have hc : (UScalar.cast UScalarTy.Usize p).val = p.val := U32.cast_Usize_val_eq p
  unfold nbe.View.val
  simp [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hc, h]

/-- The engine's view of a value is its slot's value. -/
theorem engine_view_val {names} {self : nbe.Engine} {p : nbe.V} {x : nbe.Val}
    (h : Rd.slotVal ⟨names, self.s, self.env⟩ p = some x) :
    ∃ view, nbe.Engine.view self = ok view ∧ nbe.View.val view p = ok x := by
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, rfl, view_val_of_slot _ p slot hs⟩

/-! ## Callee contracts -/

/-- The reading of an engine's store. -/
abbrev Rd.ofEngine (names : verified_arena.Arena env.NameKey) (self : nbe.Engine) : Rd :=
  ⟨names, self.s, self.env⟩

/-- Every entry of the environment-extension table is the extension it is keyed by. -/
def ExtendedOK (R : Rd) : Prop :=
  ∀ k e, TableHas R.s.extended k e → ∃ (parent : nbe.EnvId) (value : nbe.V) (node pnode : Rd.EnvCore),
    k.val = parent.val * 2 ^ 32 + value.val ∧ R.envAt e = some node ∧
    R.envAt parent = some pnode ∧ node.parent = parent ∧ node.value = value ∧
    node.frame = nbe.NONE ∧ node.len.val = pnode.len.val + 1 ∧ node.subst = pnode.subst

/-- The contract of the generated `extend`: it returns an environment reading as
the captured environment pushed with the value's code, changing only the
environment storage and the extension table, growing the store append-only and
keeping the extension table's invariant and the frame. Existing environment
nodes are kept exactly; a new node is the returned extension, at the end; the
extension table gains at most the returned entry, and the returned environment
is new or the table's existing entry for its key. -/
def ExtendSpec (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ (self : nbe.Engine) env a env' self' σ ca,
    ExtendedOK (Rd.ofEngine names self) →
    nbe.Engine.extend self env a = ok (env', self') →
    EnvRep (Rd.ofEngine names self) env σ → ReadsVal (Rd.ofEngine names self) a ca →
    StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names self') ∧
      ExtendedOK (Rd.ofEngine names self') ∧ EnvRep (Rd.ofEngine names self') env' (σ.push ca) ∧
      self'.d = self.d ∧ self'.scope = self.scope ∧
      ∃ envs ext, self' = { self with s := { self.s with envs := envs, extended := ext } } ∧
        (∀ (i : Nat) x, self.s.envs.val[i]? = some x → envs.val[i]? = some x) ∧
        (∀ (i : Nat) x, envs.val[i]? = some x → self.s.envs.val.length ≤ i →
          i = self.s.envs.val.length ∧ i < U32.max - 1 ∧ env'.val = i ∧ x.parent = env ∧ x.value = a ∧
          x.frame = nbe.NONE ∧ x.pruned = nbe.ROOT ∧ x.len ≠ 0#u32) ∧
        (∀ k e', TableHas ext k e' → TableHas self.s.extended k e' ∨
          (k.val = env.val * 2 ^ 32 + a.val ∧ e' = env')) ∧
        ((∃ k, k.val = env.val * 2 ^ 32 + a.val ∧ TableHas self.s.extended k env') ∨
          env'.val = self.s.envs.val.length)

/-! ## Memo fields -/

/-- Setting a slot's memo fields keeps every reading. -/
theorem StoreExtends.memo (R : Rd) (i : Std.Usize) (slot : nbe.Slot)
    (h : R.s.vals.val[i.val]? = some slot) (dom : Std.U32) :
    StoreExtends R ⟨R.names, { R.s with vals := R.s.vals.set i { slot with dom := dom } }, R.environment⟩ := by
  refine ⟨Spec.ArenaExtends.refl _, Spec.ArenaExtends.refl _, ?_, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, .refl _⟩
  intro w x hw
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq] at hw ⊢
  by_cases hi : w.val = i.val
  · rw [hi] at hw ⊢
    rw [h] at hw
    have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.getElem?_set_self hb, Option.map_some] at hw ⊢
    exact hw
  · rw [List.getElem?_set_ne (Ne.symm hi)]
    exact hw

end Kernel.Proof.Nbe
