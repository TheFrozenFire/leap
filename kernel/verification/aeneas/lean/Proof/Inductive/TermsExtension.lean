import Proof.Inductive.Needs

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- A world and term storage extend themselves without allocation. -/
theorem _root_.Kernel.Proof.Nbe.TermsWorldExtends.refl (W : World) (terms : term.Terms) (environment : env.Environment) :
    TermsWorldExtends W W terms terms environment where
  node := fun _ _ h => h
  level := fun _ _ h => h
  decl := fun _ _ h => h
  known := rfl
  natOp := fun _ _ => rfl
  authorized := fun _ h => h
  declarations := rfl
  authorization := rfl
  newNodes := fun _ _ h => .inl h
  newLevels := fun _ _ h => .inl h

/-- Consecutive terms-only world extensions compose. Appended syntax remains in the final arenas, and intermediate new identities remain above the original allocation boundary. -/
theorem _root_.Kernel.Proof.Nbe.TermsWorldExtends.trans {W W' W'' source middle target environment}
    (first : TermsWorldExtends W W' source middle environment)
    (second : TermsWorldExtends W' W'' middle target environment)
    (nodes : arenaData source.scope.nodes <+: arenaData middle.scope.nodes)
    (levels : arenaData source.u.levels <+: arenaData middle.u.levels)
    (growth : ReadingExtends middle target environment environment) :
    TermsWorldExtends W W'' source target environment where
  node := fun _ _ h => second.node _ _ (first.node _ _ h)
  level := fun _ _ h => second.level _ _ (first.level _ _ h)
  decl := fun _ _ h => second.decl _ _ (first.decl _ _ h)
  known := second.known.trans first.known
  natOp := fun n h => (second.natOp n (first.toWorldExtends.classIs h)).trans (first.natOp n h)
  authorized := fun _ h => second.authorized _ (first.authorized _ h)
  declarations := second.declarations.trans first.declarations
  authorization := second.authorization.trans first.authorization
  newNodes := by
    intro id node h
    rcases second.newNodes id node h with old | fresh
    · rcases first.newNodes id node old with old | fresh
      · exact .inl old
      · exact .inr ⟨fresh.1, growth.nodes _ _ fresh.2⟩
    · exact .inr ⟨Nat.le_trans nodes.length_le fresh.1, fresh.2⟩
  newLevels := by
    intro id value h
    rcases second.newLevels id value h with old | fresh
    · rcases first.newLevels id value old with old | fresh
      · exact .inl old
      · obtain ⟨bound, level, read, equal⟩ := fresh
        exact .inr ⟨bound, level, read.mono growth.names growth.levels, equal⟩
    · exact .inr ⟨Nat.le_trans levels.length_le fresh.1, fresh.2⟩

/-- A successful entry-point call preserves every existing syntax reading, including local annotations and structural universe levels. -/
theorem Needs.TermsEnginePost.reading {α W names G Δ before out locals Q}
    (post : @Needs.TermsEnginePost α W names G Δ before out locals Q) {v} (success : out.1 = .Ok v) :
    ReadingExtends before.t out.2.t before.env out.2.env := by
  obtain ⟨_, _, environment, _, nodes, levels, _, _⟩ := post v success
  refine ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, ?_⟩
  rw [environment]
  exact .refl _

/-- Two engines satisfying the invariant in one world, in frames related by growth, have the same term storage, environment and term-level locals. -/
theorem inv_same_storage {W G Δ G' Δ' names} {self en : nbe.Engine} (h : Inv W G Δ names self)
    (h' : Inv W G' Δ' names en) (grows : FrameGrows Δ Δ') :
    en.t = self.t ∧ en.env = self.env ∧ en.locals = self.locals :=
  ⟨h'.world.storage.trans h.world.storage.symm, h'.world.environment.trans h.world.environment.symm,
    (alloc.vec.Vec.eq_iff _ _).mpr
      (h'.frame.termLocals.symm.trans (grows.termLocals.trans h.frame.termLocals))⟩

/-- An entry point passing a successful evaluation through keeps the term storage, so the evaluator's postcondition is its post in the same world. -/
theorem Needs.TermsEnginePost.of_verdict {α W names G Δ self en locals Q}
    {r : core.result.Result α nbe.Failure} {out}
    (inv : Inv W G Δ names self) (hw : Terms.TermsWF self.t self.env locals)
    (post : EnginePost W names G Δ self (r, en) Q) (call : nbe.Engine.verdict en r = ok out) :
    Needs.TermsEnginePost W names G Δ self out locals Q := by
  intro v success
  obtain ⟨rfl, hout⟩ := Needs.verdict_ok call success
  obtain ⟨G', Δ', hg, hf, hi, hs, hq⟩ := post
  obtain ⟨ht, he, hl⟩ := inv_same_storage inv hi hf
  rw [hout]
  refine ⟨W, ?_, he, hl, ?_, ?_, Needs.StoreInvariantPreserved.of_storage ht he, ?_, G', Δ', hg, hf, hi, hs, hq v rfl⟩
  · rw [ht]
    exact TermsWorldExtends.refl W self.t self.env
  · rw [ht]
  · rw [ht]
  · rw [ht, he]
    exact hw

/-- A local telescope retains its complete prefix readings under term-arena growth. -/
theorem localContextReads_mono {t t' environment environment' locals context}
    (read : LocalContextReads t environment locals context)
    (growth : ReadingExtends t t' environment environment') :
    LocalContextReads t' environment' locals context := by
  refine ⟨read.1, ?_⟩
  intro i raw decl entry item
  obtain ⟨type, scope, value⟩ := read.2 i raw decl entry item
  refine ⟨type.mono growth, scope, ?_⟩
  cases hr : raw.2 <;> cases hd : decl.value <;> simp only [hr, hd] at value ⊢
  exact ⟨value.1.mono growth, value.2⟩

end Kernel.Proof.Inductive
