import Proof.Nbe.NeedsBE
import Proof.Inductive.WorldClosure

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- An occupied source node has the identical node in the evaluator world. -/
theorem Inv.worldNode {W G Δ names en e node} (hi : Inv W G Δ names en)
    (hn : (Spec.arenaData en.t.scope.nodes)[e.val]? = some node) : W.node e = some node := by
  obtain ⟨n, hW⟩ := Option.isSome_iff_exists.mp (Inductive.stored_node_in_world hi.world hi.termStore.choose_spec.1.nodes hn)
  have ht := hi.termStore.choose_spec.2.2.2.1 e n hW
  rw [hn] at ht
  cases ht
  exact hW

/-- Free-local occurrence is determined by the current node and its children. -/
theorem HasFree.node_iff {W e node} (hn : W.node e = some node) :
    HasFree W e ↔ (∃ i, node = .Free i) ∨ ∃ c ∈ nodeChildren node, HasFree W c := by
  constructor
  · intro h
    cases h with
    | free hf => rw [hn] at hf; exact .inl ⟨_, Option.some.inj hf⟩
    | sub hs hc hf => rw [hn] at hs; cases hs; exact .inr ⟨_, hc, hf⟩
  · rintro (⟨i, rfl⟩ | ⟨c, hc, hf⟩)
    · exact .free hn
    · exact .sub hn hc hf

/-- A source expression's local range detects precisely the world's free nodes. -/
theorem Inv.hasFree_range {W G Δ names en locals e x} (hi : Inv W G Δ names en)
    (hr : Spec.ExprReads en.t en.env locals e x) :
    HasFree W e ↔ 0 < x.fvarRange := by
  induction hr <;> simp_all [HasFree.node_iff (hi.worldNode ‹_›), nodeChildren,
    ConLeche.Expr.fvarRange, lt_max_iff, or_and_right, exists_or]


/-- Metadata reads from the frozen prefix or the mutable arena denote the same stored record. -/
theorem view_meta_stored {view : nbe.View} {e m}
    (storage : Spec.ArenaWF view.t.scope.meta)
    (storedPrefix : view.meta.val <+: Spec.arenaData view.t.scope.meta)
    (read : nbe.View.impl.meta view e = ok m) :
    (Spec.arenaData view.t.scope.meta)[e.val]? = some m := by
  unfold nbe.View.impl.meta at read
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq] at read
  cases hm : view.meta.val[e.val]? with
  | some n =>
    simp only [hm] at read
    cases Result.ok_injective read
    obtain ⟨tail, eq⟩ := storedPrefix
    rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).1]
    exact hm
  | none =>
    simp only [hm, bind_ok, term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at read
    simpa only [U32.cast_Usize_val_eq] using Terms.node_index read storage

/-- The term-store invariant supplies the exact free-local metadata used by evaluation. -/
theorem NeedsBE.freeMetadata_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBE.FreeMetadataSpec W names := by
  intro G Δ self view e count hi hv hc
  cases Result.ok_injective hv
  unfold nbe.View.free at hc
  obtain ⟨m, hm, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  obtain ⟨locals, wf, nodes, metas, source, _⟩ := hi.termStore
  have hmeta := view_meta_stored wf.metas metas hm
  have he : e.val < (Spec.arenaData self.t.scope.nodes).length := by
    rw [wf.lengths]
    exact (List.getElem?_eq_some_iff.mp hmeta).1
  obtain ⟨x, hx⟩ := wf.reads e _ (List.getElem?_eq_getElem he)
  rw [(wf.metadata e x m hx hmeta).free]
  exact (hi.hasFree_range hx).symm

/-- Syntax read without local assignments contains no term-level locals. -/
theorem noLocals_range {t env e x} (read : Spec.ExprReads t env Spec.noLocals e x) :
    x.fvarRange = 0 := by
  induction read <;> simp_all [Spec.noLocals, ConLeche.Expr.fvarRange]

/-- Installed syntax without local assignments has no free node in the evaluator world. -/
theorem Inv.noFree_of_noLocals {W G Δ names en e x} (hi : Inv W G Δ names en)
    (read : Spec.ExprReads en.t en.env Spec.noLocals e x) : ¬ HasFree W e := by
  intro free
  have positive := (hi.hasFree_range read).mp free
  rw [noLocals_range read] at positive
  omega

end Kernel.Proof.Nbe
