import Layered.Check.QuoteInv
import Layered.Check.QuoteMotive

/-!
# Read-Back Soundness (`nbe.rs`: `quote`, `quote_body`)

`Engine::quote` (`nbe.rs:5442-5509`) on a value that reads in the current frame returns a term that
reads back as the value: the read-back motive of `QuoteMotive.lean`, proved over the same mutual contract
as `QuoteSpec` (`ideas/quote-soundness.md`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Metalean Metalean.Checker.Value Layered.Nbe.Sound

namespace Layered.Check

/-! ### Constant levels -/

theorem vec_index_mut_set {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (x, back)) :
    ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact fun z => alloc.vec.Vec.set_val_eq v i z

/-- The level loop of `quote` on a constant head exports every level of the head with its value. -/
theorem quote_loop0_eval (v : nbe.V) (h : nbe.Head) (sp n : U32) (l : nbe.List) (c : nbe.Class)
    (sp1 n1 : U32) (l1 : nbe.List) (e : env.Environment) (c1 : synthetic.Context) (us : List Lvl) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0
        iter v en h sp n l c sp1 n1 l1 levels e c1 = Result.ok out →
      LevelArenaWF en.t.u.levels → InMemoryArenaWF en.s.u.levels →
      levels.val.length = us.length → iter.«end».val = us.length →
      (∀ i (hi : i < levels.val.length) (hu : i < us.length),
        (i < iter.start.val → LvlEval (arenaCell en.t.u.levels) levels.val[i] us[i]) ∧
        (iter.start.val ≤ i → LvlEval (arenaCell en.s.u.levels) levels.val[i] us[i])) →
      List.Forall₂ (fun l u => LvlEval (arenaCell out.1.t.u.levels) l u) out.2.val us := by
  partial_induct
    nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0
  intro loop ih iter en levels out hl hw hsw hlen hend hpt
  obtain ⟨⟨o, iter1⟩, hnext, hl⟩ := bind_eq_ok hl
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · cases Result.ok_injective hl
    refine List.forall₂_iff_get.mpr ⟨hlen, fun i h1 h2 => (hpt i h1 h2).1 (by omega)⟩
  · obtain ⟨i1, hi1, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨i2, en1⟩, hex, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨_, back⟩, hbk, hl⟩ := bind_eq_ok hl
    have hstart : iter.start.val < levels.val.length := by omega
    have hi1' : levels.val[iter.start.val] = i1 := by
      have := vec_index hi1; rw [List.getElem?_eq_getElem hstart] at this; exact Option.some.inj this
    obtain ⟨hen1, hw1, hx1, hev1⟩ := export_level_eval _ _ _ hex (us[iter.start.val]'(by omega)) hw hsw
      (by rw [← hi1']; exact (hpt _ hstart (by omega)).2 (Nat.le_refl _))
    simp only at hen1 hw1 hx1 hev1
    have hset := vec_index_mut_set hbk i2
    refine ih _ _ _ _ hl hw1 (by rw [hen1]; exact hsw) (by rw [hset]; simp [hlen]) (by rw [he1]; exact hend) ?_
    intro j hj hu
    have hj0 : j < levels.val.length := by rw [hset] at hj; simpa using hj
    rw [List.getElem_of_eq hset hj, List.getElem_set]
    refine ⟨fun hj' => ?_, fun hj' => ?_⟩
    · split
      · rename_i heq; subst heq; exact hev1
      · exact LvlEval.mono hx1 ((hpt j hj0 hu).1 (by omega))
    · split
      · omega
      · rw [hen1]
        exact (hpt j hj0 hu).2 (by omega)


end Layered.Check
