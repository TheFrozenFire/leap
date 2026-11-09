import Proof.Inductive.DeclarationCheckingSequence
import Proof.Inductive.CheckerDefaultInitialization

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Environment creation starts with no installed declarations. -/
theorem environment_new_declarations {environment : env.Environment}
    (created : env.Environment.new = ok environment) :
    ∀ handle, lookupDecl environment handle = ok none := by
  unfold env.Environment.new at created
  obtain ⟨initial, initialCall, created⟩ := bind_eq_ok created
  have empty : initial.decls.contents.entries = [] := by
    unfold env.Environment.Insts.CoreDefaultDefault.default at initialCall
    obtain ⟨decls, defaultDecls, initialCall⟩ := bind_eq_ok initialCall
    obtain ⟨_, _, initialCall⟩ := bind_eq_ok initialCall
    obtain ⟨_, _, initialCall⟩ := bind_eq_ok initialCall
    obtain ⟨_, _, initialCall⟩ := bind_eq_ok initialCall
    obtain ⟨_, _, initialCall⟩ := bind_eq_ok initialCall
    cases Result.ok_injective initialCall
    simp only [alloc.sync.Arc.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok] at defaultDecls
    cases Result.ok_injective defaultDecls
    rfl
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨⟨_, _⟩, _, created⟩ := bind_eq_ok created
  obtain ⟨⟨_, _⟩, _, created⟩ := bind_eq_ok created
  obtain ⟨⟨_, _⟩, _, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  intro handle
  rw [lookupDecl_eq]
  simp [Model.FiniteMap.lookup, empty]

/-- The declaration history of a freshly created environment is empty and complete. -/
theorem ArenaHistorySnapshot.environment_new {environment : env.Environment} (terms : term.Terms)
    (created : env.Environment.new = ok environment) : ArenaHistorySnapshot [] terms environment := by
  refine ⟨.nil, by simp [ArenaDeclarationHistory.declarations], ?_⟩
  intro handle raw present
  rw [environment_new_declarations created] at present
  cases Result.ok_injective present

/-- Structural arena matching at the empty environment supplies full matching without any declaration-checking certificates. -/
theorem worldMatches_environment_new {W names engine}
    (created : env.Environment.new = ok engine.env)
    (representation : StructuralWorldMatches W names engine) (stored : W.SyntaxStored) :
    WorldMatches W names engine := by
  have empty : ∀ handle, W.decl handle = none := by
    intro handle
    rcases representation.decls handle with ⟨raw, declaration, present, _, _⟩ | ⟨_, absent⟩
    · rw [environment_new_declarations created] at present
      cases Result.ok_injective present
    · exact absent
  refine ⟨representation, .empty empty, stored, ?_⟩
  intro handle declaration parent parameters fields present _
  rw [empty] at present
  cases present

/-- Actual default-store checker creation supplies its complete state, issuance bounds and canonical known lookup from arena representation facts. -/
theorem declarationCheckingInitialState {W names terms environment store params checker parameters}
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new terms environment store params = ok checker)
    (representation : StructuralWorldMatches W names checker.en)
    (stored : W.SyntaxStored)
    (ambient : AmbientLocals [])
    (arena : Terms.StoreInvariant terms environment ambient.assignment)
    (bound : (arenaData terms.scope.nodes).length ≤ U32.max)
    (universes : List.Forall₂ (CNameReads environment) params.val parameters) :
    ∃ state : ConstructorState names checker, state.world = W ∧
      CheckerPhaseBounds state.ghost checker.en.s ∧
      nbe.Known.new checker.en.env = ok state.world.known := by
  have invariant := checker_new_default_inv W default created representation stored arena.terms bound universes
  obtain ⟨arena', telescope⟩ := checker_new_ambient ambient arena created
  let state : ConstructorState names checker :=
    ⟨W, checkerInitialGhost checker.en parameters, checkerInitialFrame checker.en parameters,
      [], ambient, invariant, arena', telescope⟩
  refine ⟨state, rfl, checker_new_default_phaseBounds W default created, ?_⟩
  change nbe.Known.new checker.en.env = ok W.known
  rw [(checker_new_shape created).2.1, representation.known]
  exact checker_new_known created

end Kernel.Proof.Inductive
