import Proof.Inductive.CloseLocals

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- A successful local-id lookup agrees with the local's mathematical binder reading. -/
theorem BinderReading.free {checker locals context handle binder out}
    (storage : ArenaWF checker.en.t.scope.nodes)
    (reading : BinderReading checker.en.t checker.en.env locals context handle binder)
    (h : check.Checker.free checker handle = ok out) : out.val = binder.id := by
  obtain ⟨var, ty, val, id, node, _, _, _⟩ := reading
  unfold check.Checker.free at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨stored, hs, h⟩ := bind_eq_ok h
  have slot : (arenaData checker.en.t.scope.nodes)[handle.val]? = some stored := by
    simpa using Terms.node_index hs storage
  have he : stored = .Free var := Option.some.inj (slot.symm.trans node)
  subst stored
  cases Result.ok_injective h
  exact id.symm

/-- Binder readings hold at corresponding list positions. -/
theorem binderReading_at {terms environment locals context handles binders}
    (readings : List.Forall₂ (BinderReading terms environment locals context) handles binders)
    (index : Nat) (hi : index < handles.length) :
    BinderReading terms environment locals context handles[index]
      (binders[index]'(by rw [← readings.length_eq]; exact hi)) :=
  (List.forall₂_iff_get.mp readings).2 index hi (by rw [← readings.length_eq]; exact hi)

private theorem slice_index {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

/-- Positive consecutive-local checking establishes the successor equation at each remaining adjacent pair. -/
theorem checker_consecutive_loop_spec (self : check.Checker) (vars : Slice U32)
    (terms : term.Terms) (store : nbe.Store) (params : alloc.vec.Vec U32)
    (context : alloc.vec.Vec (U32 × Option U32)) (scope : U32) (known : nbe.Known)
    (eager : Bool) (d depth : U32) (probe : Option U32) (exhausted aborted : Bool)
    (locals : U32 → Option ConLeche.Expr) (binders : List Local)
    (readings : List.Forall₂ (BinderReading terms self.en.env locals context) vars.val binders)
    (storage : ArenaWF terms.scope.nodes) :
    ∀ counter,
      1 ≤ counter.val →
      check.Checker.consecutive_loop self vars terms store params context scope known eager d depth
        probe exhausted aborted counter = ok true →
      ∀ index (hi : index < binders.length), counter.val ≤ index →
        binders[index].id = (binders[index - 1]'(by omega)).id + 1 := by
  partial_induct check.Checker.consecutive_loop
  intro rec ih counter hpositive h index hi hindex
  dsimp only at h
  split at h
  · next hbound =>
    obtain ⟨currentHandle, hc, h⟩ := bind_eq_ok h
    have hc' := slice_index hc
    obtain ⟨hcurrBound, hcurrHandle⟩ := List.getElem?_eq_some_iff.mp hc'
    subst currentHandle
    obtain ⟨current, hcurr, h⟩ := bind_eq_ok h
    obtain ⟨previousIndex, hpred, h⟩ := bind_eq_ok h
    obtain ⟨previousHandle, hp, h⟩ := bind_eq_ok h
    have hp' := slice_index hp
    obtain ⟨hprevBound, hprevHandle⟩ := List.getElem?_eq_some_iff.mp hp'
    subst previousHandle
    obtain ⟨previous, hprev, h⟩ := bind_eq_ok h
    obtain ⟨successor, hadd, h⟩ := bind_eq_ok h
    have pred := UScalar.sub_equiv counter 1#usize
    rw [hpred] at pred
    simp only [Result.match.ok] at pred
    have add := UScalar.add_equiv previous 1#u32
    rw [hadd] at add
    simp only [Result.match.ok] at add
    split at h
    · simp at h
    · next hequal =>
      have hcRead := binderReading_at readings counter.val (by scalar_tac)
      have hpRead := binderReading_at readings previousIndex.val (by scalar_tac)
      have currId := hcRead.free storage hcurr
      have prevId := hpRead.free storage hprev
      obtain ⟨next, hn, h⟩ := bind_eq_ok h
      have nextCount := UScalar.add_equiv counter 1#usize
      rw [hn] at nextCount
      simp only [Result.match.ok] at nextCount
      by_cases same : index = counter.val
      · subst index
        have previousEq : previousIndex.val = counter.val - 1 := by scalar_tac
        simp only [previousEq] at prevId
        have equal : current.val = successor.val := by simpa using hequal
        have number : current.val = previous.val + 1 := equal.trans add.2.1
        omega
      · exact ih next (by scalar_tac) h index hi (by scalar_tac)
  · next hbound =>
    have lengths := readings.length_eq
    scalar_tac

/-- A positive consecutive-local test identifies the complete binder-id interval. -/
theorem checker_consecutive_spec {checker vars locals binders}
    (readings : List.Forall₂
      (BinderReading checker.en.t checker.en.env locals checker.en.locals) vars.val binders)
    (storage : ArenaWF checker.en.t.scope.nodes)
    (nonempty : 0 < binders.length)
    (h : check.Checker.consecutive checker vars = ok true) :
    ∀ index (hi : index < binders.length),
      binders[index].id = (binders[0]'nonempty).id + index := by
  have adjacent := checker_consecutive_loop_spec checker vars checker.en.t checker.en.s
    checker.en.params checker.en.locals checker.en.scope checker.en.known checker.en.eager
    checker.en.d checker.en.depth checker.en.probe checker.en.exhausted checker.en.aborted
    locals binders readings storage 1#usize (by decide) h
  intro index hi
  induction index with
  | zero => simp
  | succ index ih =>
    have hp : index < binders.length := by omega
    have next := adjacent (index + 1) hi (by simp)
    simp only [Nat.add_sub_cancel] at next
    rw [next, ih hp]
    omega

end Kernel.Proof.Inductive
