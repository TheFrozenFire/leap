import Proof.Inductive.Needs
import Proof.Terms.StoreInvariant
import Proof.Levels.Constructors

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem term_level {before after environment locals node level result}
    (hw : Terms.StoreInvariant before environment locals)
    (hr : Levels.NodeReads environment.name_keys before.u.levels node level)
    (h : term.Terms.level before node = ok (result, after)) :
    Terms.StoreInvariant after environment locals ∧
    ReadingExtends before after environment environment ∧
    LevelReads environment.name_keys after.u.levels result level := by
  unfold term.Terms.level at h
  obtain ⟨⟨index, universes⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨growth, read⟩ := Levels.level_spec hw.terms.levels.storage hr hu
  exact ⟨hw.levels (Levels.level_wf hw.terms.levels hr hu) growth,
    ⟨.refl _, growth, .refl _⟩, read⟩

private theorem export_level_refines
    (Invariant : term.Terms → env.Environment → Prop)
    (construct : ∀ {before after environment node level result},
      Invariant before environment →
      Levels.NodeReads environment.name_keys before.u.levels node level →
      term.Terms.level before node = ok (result, after) →
      Invariant after environment ∧ ReadingExtends before after environment environment ∧
        LevelReads environment.name_keys after.u.levels result level) :
    ∀ (before : nbe.Engine) level result (after : nbe.Engine) value,
      Invariant before.t before.env →
      ArenaWF before.s.u.levels →
      LevelReads before.env.name_keys before.s.u.levels level value →
      nbe.Engine.export_level before level = ok (result, after) →
      after = {before with t := after.t} ∧
      Invariant after.t before.env ∧
      ReadingExtends before.t after.t before.env before.env ∧
      LevelReads before.env.name_keys after.t.u.levels result value := by
  partial_induct nbe.Engine.export_level
  intro rec ih before level result after value hw storage hr h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have indexed : (arenaData before.s.u.levels)[level.val]? = some node := by
    simpa using Terms.node_index hn storage
  cases hr with
  | zero stored =>
    have eq := Option.some.inj (indexed.symm.trans stored)
    subst node
    obtain ⟨⟨index, terms⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, construct hw .zero hl⟩
  | param stored structuralName =>
    have eq := Option.some.inj (indexed.symm.trans stored)
    subst node
    obtain ⟨⟨index, terms⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, construct hw (.param structuralName) hl⟩
  | succ stored child =>
    have eq := Option.some.inj (indexed.symm.trans stored)
    subst node
    obtain ⟨⟨index, intermediate⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨frame, hw', growth, read⟩ := ih _ _ _ _ _ hw storage child hc
    obtain ⟨⟨out, terms⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨invariant, more, read'⟩ := construct hw' (.succ read) hl
    cases Result.ok_injective h
    refine ⟨?_, invariant, Terms.readingExtends_trans growth more, read'⟩
    rw [frame]
  | max stored left right =>
    have eq := Option.some.inj (indexed.symm.trans stored)
    subst node
    obtain ⟨⟨a, first⟩, ha, h⟩ := bind_eq_ok h
    obtain ⟨frame1, hw1, growth1, read1⟩ := ih _ _ _ _ _ hw storage left ha
    obtain ⟨⟨b, second⟩, hb, h⟩ := bind_eq_ok h
    have environment1 := congrArg nbe.Engine.env frame1
    have storage1 := congrArg nbe.Engine.s frame1
    change first.env = before.env at environment1
    change first.s = before.s at storage1
    have right' := right
    rw [← environment1, ← storage1] at right'
    obtain ⟨frame2, hw2, growth2, read2⟩ := ih _ _ _ _ _
      (by simpa only [environment1] using hw1)
      (by simpa only [storage1] using storage) right' hb
    have growth2' : ReadingExtends first.t second.t before.env before.env := by
      simpa only [environment1] using growth2
    have read2' := read2
    rw [environment1] at read2'
    obtain ⟨⟨out, terms⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨invariant, more, read'⟩ := construct
      (by simpa only [environment1] using hw2) (.max (read1.mono (.refl _) growth2'.levels) read2') hl
    cases Result.ok_injective h
    refine ⟨?_, invariant, Terms.readingExtends_trans (Terms.readingExtends_trans growth1 growth2') more, read'⟩
    rw [frame2, frame1]
  | imax stored left right =>
    have eq := Option.some.inj (indexed.symm.trans stored)
    subst node
    obtain ⟨⟨a, first⟩, ha, h⟩ := bind_eq_ok h
    obtain ⟨frame1, hw1, growth1, read1⟩ := ih _ _ _ _ _ hw storage left ha
    obtain ⟨⟨b, second⟩, hb, h⟩ := bind_eq_ok h
    have environment1 := congrArg nbe.Engine.env frame1
    have storage1 := congrArg nbe.Engine.s frame1
    change first.env = before.env at environment1
    change first.s = before.s at storage1
    have right' := right
    rw [← environment1, ← storage1] at right'
    obtain ⟨frame2, hw2, growth2, read2⟩ := ih _ _ _ _ _
      (by simpa only [environment1] using hw1)
      (by simpa only [storage1] using storage) right' hb
    have growth2' : ReadingExtends first.t second.t before.env before.env := by
      simpa only [environment1] using growth2
    have read2' := read2
    rw [environment1] at read2'
    obtain ⟨⟨out, terms⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨invariant, more, read'⟩ := construct
      (by simpa only [environment1] using hw2) (.imax (read1.mono (.refl _) growth2'.levels) read2') hl
    cases Result.ok_injective h
    refine ⟨?_, invariant, Terms.readingExtends_trans (Terms.readingExtends_trans growth1 growth2') more, read'⟩
    rw [frame2, frame1]


/-- Exporting an evaluator universe preserves its exact structural level reading and all term-store invariants. Only term storage changes; evaluator storage, declarations and checker fields retain their values. -/
theorem export_level_spec (locals : U32 → Option ConLeche.Expr) :
    ∀ before level result after value,
      Terms.StoreInvariant before.t before.env locals →
      ArenaWF before.s.u.levels →
      LevelReads before.env.name_keys before.s.u.levels level value →
      nbe.Engine.export_level before level = ok (result, after) →
      after = {before with t := after.t} ∧
      Terms.StoreInvariant after.t before.env locals ∧
      ReadingExtends before.t after.t before.env before.env ∧
      LevelReads before.env.name_keys after.t.u.levels result value :=
  export_level_refines (fun terms environment => Terms.StoreInvariant terms environment locals)
    (fun hw hr h => term_level hw hr h)

/-- Universe export requires only readable term storage; it preserves `TermsWF` and every existing reading and returns the exact structural universe of its input evaluator level. -/
theorem export_level_terms_spec (locals : U32 → Option ConLeche.Expr) :
    ∀ before level result after value,
      Terms.TermsWF before.t before.env locals →
      ArenaWF before.s.u.levels →
      LevelReads before.env.name_keys before.s.u.levels level value →
      nbe.Engine.export_level before level = ok (result, after) →
      after = {before with t := after.t} ∧
      Terms.TermsWF after.t before.env locals ∧
      ReadingExtends before.t after.t before.env before.env ∧
      LevelReads before.env.name_keys after.t.u.levels result value :=
  export_level_refines (fun terms environment => Terms.TermsWF terms environment locals)
    (fun hw hr h => Terms.terms_level_wf hw hr h)

/-- Universe export appends only term-universe levels: the term nodes and the rest of the storage scope are unchanged. -/
theorem export_level_scope (locals : U32 → Option ConLeche.Expr) :
    ∀ before level result after value,
      Terms.TermsWF before.t before.env locals →
      ArenaWF before.s.u.levels →
      LevelReads before.env.name_keys before.s.u.levels level value →
      nbe.Engine.export_level before level = ok (result, after) →
      after.t.scope = before.t.scope := by
  intro before level result after value hw storage hr h
  refine (export_level_refines
    (fun terms environment => Terms.TermsWF terms environment locals ∧ terms.scope = before.t.scope)
    ?_ before level result after value ⟨hw, rfl⟩ storage hr h).2.1.2
  intro t t' environment node level' result' invariant reading call
  obtain ⟨wf, growth, read⟩ := Terms.terms_level_wf invariant.1 reading call
  refine ⟨⟨wf, ?_⟩, growth, read⟩
  unfold term.Terms.level at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact invariant.2

/-- The named level-export obligation follows from the concrete term-store invariant without an evaluator assumption. -/
theorem export_level_contract (locals : U32 → Option ConLeche.Expr) :
    Needs.ExportLevel (fun before => Terms.StoreInvariant before.t before.env locals ∧ ArenaWF before.s.u.levels) := by
  intro before level result after value ready read execution
  obtain ⟨frame, _, growth, reading⟩ := export_level_spec locals _ _ _ _ _ ready.1 ready.2 read execution
  have environment := congrArg nbe.Engine.env frame
  refine ⟨?_, value, ?_, fun _ => rfl⟩
  · simpa only [environment] using growth
  · simpa only [environment] using reading

end Kernel.Proof.Inductive
