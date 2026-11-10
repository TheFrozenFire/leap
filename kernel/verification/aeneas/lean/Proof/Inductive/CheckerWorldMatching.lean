import Proof.Inductive.ScopeSelection
import Proof.Inductive.StoredSyntax
import Proof.Nbe.TermMetadataBE
import Proof.Nbe.NatConstructorNames

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Engine creation records the known-constant lookup performed on its input environment. -/
theorem engine_new_known {terms nodes metadata environment store params unsafe_ partial_ engine}
    (created : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine) :
    nbe.Known.new environment = ok engine.known := by
  unfold nbe.Engine.new at created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, known, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  exact known

/-- Checker creation refreshes known constants from its unchanged environment. -/
theorem checker_new_known {terms environment store params checker}
    (created : check.Checker.new terms environment store params = ok checker) :
    nbe.Known.new environment = ok checker.en.known := by
  unfold check.Checker.new at created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  simp only [lift, bind_ok] at created
  obtain ⟨engine, call, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  exact engine_new_known call

/-- A newly created checker reads the complete source arena, with no frozen-node overlay. -/
theorem checker_new_terms_match {W terms environment store params checker}
    (nodes : W.SyntaxStored) (storage : terms = W.terms)
    (arena : ArenaWF terms.scope.nodes)
    (created : check.Checker.new terms environment store params = ok checker) :
    TermsMatch W checker.en := by
  obtain ⟨termsEq, _⟩ := checker_new_shape created
  have empty := (checker_new_empty_views created).1
  intro view handle node viewed stored
  cases Result.ok_injective viewed
  unfold nbe.View.node at stored
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, empty, List.getElem?_nil,
    term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at stored
  rw [nodes, ← storage, ← termsEq]
  simpa only [U32.cast_Usize_val_eq] using Terms.node_index stored (by simpa only [termsEq] using arena)

/-- Source structural matching and the canonical known lookup establish matching for a fresh checker, independently of its reused store and formal parameters. -/
theorem checker_new_structural_world {W names source terms environment store params checker}
    (matching : StructuralWorldMatches W names source)
    (nodes : W.SyntaxStored)
    (storage : terms = source.t) (environmentEq : environment = source.env)
    (known : nbe.Known.new environment = ok W.known)
    (created : check.Checker.new terms environment store params = ok checker) :
    StructuralWorldMatches W names checker.en := by
  obtain ⟨termsEq, envEq, _⟩ := checker_new_shape created
  have sameTerms : checker.en.t = source.t := termsEq.trans storage
  have sameEnv : checker.en.env = source.env := envEq.trans environmentEq
  refine { matching with
    nameKeys := by simpa only [sameEnv] using matching.nameKeys
    terms := checker_new_terms_match nodes (storage.trans matching.storage)
      (by simpa only [storage] using matching.installer.choose_spec.lookup.nodeStorage) created
    levels := ?_
    decls := ?_
    installer := ?_
    known := ?_
    natOp := ?_
    authorized := ?_
    levelsComplete := ?_
    natConstructors := ?_
    storage := sameTerms.trans matching.storage
    environment := sameEnv.trans matching.environment
    constructorFields := ?_ }
  · simpa only [sameTerms] using matching.levels
  · simpa only [sameEnv] using matching.decls
  · simpa only [sameTerms, sameEnv] using matching.installer
  · exact Result.ok_injective (known.symm.trans (checker_new_known created))
  · simpa only [sameEnv] using matching.natOp
  · simpa only [sameTerms, sameEnv] using matching.authorized
  · simpa only [LevelsComplete, sameTerms, sameEnv] using matching.levelsComplete
  · simpa only [sameEnv] using matching.natConstructors
  · simpa only [sameEnv] using matching.constructorFields

/-- A representative checker creation fixes the world's known constants for every subsequent successful creation on the same source syntax and environment. -/
theorem checker_world_ready_of_creation {W names terms environment store params checker}
    (created : check.Checker.new terms environment store params = ok checker)
    (matching : StructuralWorldMatches W names checker.en) (nodes : W.SyntaxStored) :
    ∀ reused parameters next, check.Checker.new terms environment reused parameters = ok next →
      StructuralWorldMatches W names next.en := by
  intro reused parameters next call
  obtain ⟨termsEq, envEq, _⟩ := checker_new_shape created
  exact checker_new_structural_world matching nodes termsEq.symm envEq.symm
    (matching.known ▸ checker_new_known created) call

/-- Known-name construction is total and reads only the environment's display map. -/
theorem known_new_exists (environment : env.Environment)
    (coherent : Reader.NamesCoherent environment) :
    ∃ known, nbe.Known.new environment = ok known := by
  obtain ⟨value0, lookup0⟩ := coherent.displayValid (toStr "Nat")
  obtain ⟨value1, lookup1⟩ := coherent.displayValid (toStr "Nat.zero")
  obtain ⟨value2, lookup2⟩ := coherent.displayValid (toStr "Nat.succ")
  obtain ⟨value3, lookup3⟩ := coherent.displayValid (toStr "String")
  obtain ⟨value4, lookup4⟩ := coherent.displayValid (toStr "String.ofList")
  obtain ⟨value5, lookup5⟩ := coherent.displayValid (toStr "Char")
  obtain ⟨value6, lookup6⟩ := coherent.displayValid (toStr "Char.ofNat")
  obtain ⟨value7, lookup7⟩ := coherent.displayValid (toStr "List.nil")
  obtain ⟨value8, lookup8⟩ := coherent.displayValid (toStr "List.cons")
  obtain ⟨value9, lookup9⟩ := coherent.displayValid (toStr "Bool.true")
  obtain ⟨value10, lookup10⟩ := coherent.displayValid (toStr "Bool.false")
  obtain ⟨value11, lookup11⟩ := coherent.displayValid (toStr "eagerReduce")
  simp only [nbe.Known.new, known_lookup_display, lookup0, lookup1, lookup2, lookup3, lookup4, lookup5, lookup6, lookup7, lookup8, lookup9, lookup10, lookup11, bind_ok]
  exact ⟨_, rfl⟩

/-- Structural matching and the reader's name invariants establish a syntax-stored checker world for every successful creation on the source snapshot. The world uses the newly read known-name table, independently of any earlier engine's table. -/
theorem checker_world_ready_of_matching {W names source}
    (matching : StructuralWorldMatches W names source) (nodes : W.SyntaxStored)
    (coherent : Reader.NamesCoherent source.env) (rendered : Reader.NamesRendered source.env) :
    ∃ world : World, world.SyntaxStored ∧
      ∀ store params checker, check.Checker.new source.t source.env store params = ok checker →
        StructuralWorldMatches world names checker.en := by
  obtain ⟨known, lookup⟩ := known_new_exists source.env coherent
  let world : World := {W with known := known}
  refine ⟨world, nodes, ?_⟩
  intro store params checker created
  obtain ⟨termsEq, envEq, _⟩ := checker_new_shape created
  refine ⟨?_, checker_new_terms_match nodes matching.storage matching.installer.choose_spec.lookup.nodeStorage created, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    termsEq.trans matching.storage, envEq.trans matching.environment, ?_,
    matching.declarationUniverses.congr rfl rfl rfl⟩
  · simpa only [envEq] using matching.nameKeys
  · simpa only [termsEq] using matching.levels
  · simpa only [envEq] using matching.decls
  · simpa only [termsEq, envEq] using matching.installer
  · exact Result.ok_injective (lookup.symm.trans (checker_new_known created))
  · simpa only [envEq] using matching.natOp
  · simpa only [termsEq, envEq] using matching.authorized
  · simpa only [LevelsComplete, termsEq, envEq] using matching.levelsComplete
  · rw [envEq]
    exact natConstructorCompleteness_of_rendering coherent rendered lookup rfl
  · simpa only [envEq] using matching.constructorFields

/-- Reused-checker initialization derives its target structural match from the source invariant and the actual environment's known lookup. -/
theorem checker_new_reused_world_inv {W G Δ names before params checker parameters}
    (invariant : Inv W G Δ names before)
    (contexts : StoreContextBounds G before.s)
    (catalog : ScopeCatalogBounds G before.s)
    (scopes : StoreScopeBoundsBT before.s)
    (known : nbe.Known.new before.env = ok W.known)
    (universes : List.Forall₂ (CNameReads before.env) params.val parameters)
    (created : check.Checker.new before.t before.env before.s params = ok checker) :
    Inv W (issueCheckerScope G checker.en.scope.val parameters)
      (checkerInitialFrame checker.en parameters) names checker.en :=
  checker_new_reused_issued_inv invariant contexts catalog scopes created
    (checker_new_structural_world invariant.world invariant.syntaxStored rfl rfl known created) universes

end Kernel.Proof.Inductive
