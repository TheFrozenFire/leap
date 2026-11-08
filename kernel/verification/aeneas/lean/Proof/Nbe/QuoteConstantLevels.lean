import Proof.Nbe.QuoteExportLevel
import Proof.Nbe.EtaFields

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A universe handle in the term arena reads at the indicated evaluator universe value. -/
def ExportedLevel (en : nbe.Engine) (l : U32) (u : Lvl) : Prop :=
  ∃ level, LevelReads en.env.name_keys en.t.u.levels l level ∧
    ∀ φ, ConLeche.Level.eval φ level = u φ

/-- A constant's universe vector contains exported entries before the cursor and evaluator entries after it. -/
def QuoteLevels (names : verified_arena.Arena env.NameKey) (en : nbe.Engine)
    (cursor : Nat) (levels : alloc.vec.Vec U32) (us : List Lvl) : Prop :=
  levels.val.length = us.length ∧ ∀ i (_hi : i < us.length),
    if i < cursor then ExportedLevel en levels.val[i]! us[i]!
    else (Rd.ofEngine names en).LvlReads levels.val[i]! us[i]!

/-- The constant-level loop exports the remaining universe vector and preserves the read-back invariant. -/
theorem quote_constant_levels (names : verified_arena.Arena env.NameKey)
    (gate : Inductive.Needs.NativeTermsFrame)
    (v : nbe.V) (h : nbe.Head) (sp n : U32) (l : nbe.List) (c : nbe.Class)
    (sp1 n1 : U32) (l1 : nbe.List) (environment : env.Environment) :
    ∀ iter en levels out,
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0
        iter v en h sp n l c sp1 n1 l1 levels environment = ok out →
      ∀ W G Δ us, Inv W G Δ names en → iter.end.val = us.length →
        QuoteLevels names en iter.start.val levels us →
      QuotePost W names G Δ en (.Ok out.2, out.1) (fun _ _ _ _ result =>
        List.Forall₂ (ExportedLevel out.1) result.val us) := by
  partial_induct nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0
  intro rec ih iter en levels out call W G Δ us inv hend valid
  obtain ⟨⟨next, iter'⟩, advanced, call⟩ := bind_eq_ok call
  have step := range_usize_next advanced
  have lengthEq := valid.1
  cases next with
  | none =>
    cases Result.ok_injective call
    refine ⟨W, .refl W en.t en.env, ⟨rfl, List.prefix_rfl, List.prefix_rfl, rfl⟩,
      fun _ _ h => h, fun _ _ h => h, G, Δ, .refl _ _, .refl _, inv, .refl _, ?_⟩
    intro result returned
    cases returned
    apply List.forall₂_of_length_eq_of_get valid.1
    intro i ha hb
    have := valid.2 i hb
    simpa only [ite_eq_left (show i < iter.start.val by omega), _root_.getElem!_pos levels.val i ha, _root_.getElem!_pos us i hb, List.get_eq_getElem] using this
  | some i =>
    obtain ⟨rfl, beforeEnd, start, finish⟩ := step
    have before : iter.start.val < us.length := by omega
    obtain ⟨raw, indexed, call⟩ := bind_eq_ok call
    have entry := vec_index indexed
    have rawEq : raw = levels.val[iter.start.val]! := by
      exact (List.getElem!_of_getElem? entry).symm
    have read := valid.2 iter.start.val before
    simp only [Nat.lt_irrefl, ite_false] at read
    rw [← rawEq] at read
    obtain ⟨⟨exported, en1⟩, invoked, call⟩ := bind_eq_ok call
    obtain ⟨W1, wx, st, wf, si, G1, Δ1, hg, hf, hi, hs, result⟩ :=
      export_level_quote gate inv read invoked
    have exportedRead : ExportedLevel en1 exported us[iter.start.val]! := result exported rfl
    obtain ⟨⟨old, back⟩, written, call⟩ := bind_eq_ok call
    have backEq : back = levels.set iter.start := by
      have spec := alloc.vec.Vec.index_mut_usize_spec levels iter.start (by simpa only [alloc.vec.Vec.length] using (show iter.start.val < levels.val.length by omega))
      rw [alloc.vec.Vec.index_mut_slice_index] at written
      rw [written, WP.spec_ok] at spec
      exact spec.2
    subst back
    have nextValid : QuoteLevels names en1 iter'.start.val (levels.set iter.start exported) us := by
      refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using valid.1, ?_⟩
      intro j hj
      simp only [alloc.vec.Vec.set_val_eq]
      have jbound : j < levels.val.length := by omega
      rw [_root_.getElem!_pos (levels.val.set iter.start.val exported) j (show j < (levels.val.set iter.start.val exported).length by simpa only [List.length_set] using jbound)]
      by_cases eq : iter.start.val = j
      · subst j
        simp only [List.getElem_set_self, ite_eq_left (show iter.start.val < iter'.start.val by omega)]
        simpa only [_root_.getElem!_pos levels.val iter.start.val (show iter.start.val < levels.val.length by omega)] using exportedRead
      · rw [List.getElem_set_of_ne eq]
        have prior := valid.2 j hj
        rw [_root_.getElem!_pos levels.val j jbound] at prior
        by_cases earlier : j < iter.start.val
        · rw [ite_eq_left earlier] at prior
          rw [ite_eq_left (show j < iter'.start.val by omega)]
          obtain ⟨level, reading, value⟩ := prior
          exact ⟨level, reading.mono st.reading.names st.reading.levels, value⟩
        · rw [ite_eq_right earlier] at prior
          rw [ite_eq_right (show ¬ j < iter'.start.val by omega)]
          exact hs.lvl prior
    apply QuotePost.trans wx st wf si hg hf hs
    exact ih iter' en1 _ out call W1 G1 Δ1 us hi
      (by rw [finish]; exact hend) nextValid


end Kernel.Proof.Nbe
