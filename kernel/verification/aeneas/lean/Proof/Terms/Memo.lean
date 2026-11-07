import Proof.Terms.Invariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Every stored memo binding satisfies its semantic relation. -/
def MemoWF {K V S A : Type} (P : K → V → Prop)
    (memo : std.collections.hash.map.HashMap K V S A) : Prop :=
  ∀ k v, (k, v) ∈ memo.contents.entries → P k v

/-- A lawful borrowed map lookup retrieves exactly a stored binding. -/
theorem map_get_entry {K V S A H : Type} {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {build : core.hash.BuildHasher S H} (heq : Model.EqSpec eqK)
    {memo : std.collections.hash.map.HashMap K V S A} {key value}
    (h : std.collections.hash.map.HashMap.get eqK hashK build
      (core.borrow.Borrow.Blanket K) hashK eqK memo key = ok (some value)) :
    (key, value) ∈ memo.contents.entries := by
  classical
  unfold std.collections.hash.map.HashMap.get at h
  rw [show core.borrow.Borrow.Blanket K = ⟨fun k => ok k⟩ from rfl,
    Model.search_identity eqK heq] at h
  obtain ⟨entry, hentry, hv⟩ : ∃ entry,
      memo.contents.entries.find? (fun p => decide (p.1 = key)) = some entry ∧ entry.2 = value := by
    cases hf : memo.contents.entries.find? (fun p => decide (p.1 = key)) with
    | none => simp [hf] at h
    | some p => exact ⟨p, rfl, by simpa only [hf, bind_ok, Option.map_some, Option.some.injEq, Result.ok.injEq] using h⟩
  have hk := Model.find_key _ _ _ hentry
  have hm := List.mem_of_find?_eq_some hentry
  simpa only [← hk, ← hv, Prod.mk.eta] using hm

private theorem with_contents {K V S A : Type} {m : std.collections.hash.map.HashMap K V S A}
    {c : Model.FiniteMap K V} {m'} (h : Model.withContents m c = ok m') : m'.contents = c := by
  classical
  unfold Model.withContents at h
  split at h
  · cases Result.ok_injective h; rfl
  · split at h
    · cases Result.ok_injective h; rfl
    · simp at h

/-- Successful insertion has the finite-map update contract without an allocation-size precondition. -/
theorem map_insert_contents {K V S A H : Type} {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {build : core.hash.BuildHasher S H} (heq : Model.EqSpec eqK)
    {memo : std.collections.hash.map.HashMap K V S A} {key value old memo'}
    (h : std.collections.hash.map.HashMap.insert eqK hashK build memo key value = ok (old, memo')) :
    memo'.contents = memo.contents.put key value := by
  classical
  unfold std.collections.hash.map.HashMap.insert at h
  rw [Model.search_identity eqK heq] at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hc := with_contents hm
  cases found with
  | none => exact hc
  | some entry =>
    have hk := Model.find_key _ _ _ (Result.ok_injective hf)
    simpa only [hk] using hc

/-- Inserting a justified binding preserves a memo invariant. -/
theorem MemoWF.insert {K V S A H : Type} {P : K → V → Prop}
    {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K} {build : core.hash.BuildHasher S H}
    (heq : Model.EqSpec eqK) {memo : std.collections.hash.map.HashMap K V S A}
    {key value old memo'} (hw : MemoWF P memo) (hp : P key value)
    (h : std.collections.hash.map.HashMap.insert eqK hashK build memo key value = ok (old, memo')) :
    MemoWF P memo' := by
  classical
  intro k v hv
  rw [map_insert_contents heq h] at hv
  simp only [Model.FiniteMap.put, Model.FiniteMap.erase, List.mem_cons, List.mem_filter] at hv
  rcases hv with hv | ⟨hv, _⟩
  · cases Prod.mk.inj hv |>.1
    cases Prod.mk.inj hv |>.2
    exact hp
  · exact hw k v hv

/-- Clearing a memo establishes every memo invariant. -/
theorem memo_clear_wf {K V S A : Type} {P : K → V → Prop}
    {memo memo' : std.collections.hash.map.HashMap K V S A}
    (h : std.collections.hash.map.HashMap.clear memo = ok memo') : MemoWF P memo' := by
  classical
  cases Result.ok_injective h
  intro k v hv
  simp [Model.FiniteMap.empty] at hv

/-- Primitive expression handles have lawful map equality. -/
theorem u32_eq_spec : Model.EqSpec core.cmp.EqU32 := by
  classical
  intro a b
  simp [core.cmp.EqU32, core.cmp.PartialEqU32, UScalar.eq_equiv]

/-- Lawful map lookup is the finite-map lookup, independently of allocation layout. -/
theorem map_get_lookup {K V S A H : Type} {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {build : core.hash.BuildHasher S H} (heq : Model.EqSpec eqK)
    (memo : std.collections.hash.map.HashMap K V S A) (key : K) :
    std.collections.hash.map.HashMap.get eqK hashK build
      (core.borrow.Borrow.Blanket K) hashK eqK memo key = ok (memo.contents.lookup key) := by
  classical
  unfold std.collections.hash.map.HashMap.get
  rw [show core.borrow.Borrow.Blanket K = ⟨fun k => ok k⟩ from rfl,
    Model.search_identity eqK heq]
  simp [Model.FiniteMap.lookup]

end Kernel.Proof.Terms
