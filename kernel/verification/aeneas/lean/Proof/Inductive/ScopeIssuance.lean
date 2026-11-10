import Proof.Inductive.ReusedCheckerInitialization

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Extending the issued-scope catalog preserves the evidence at every earlier checking stamp. Local tables and handle origins are fixed. -/
theorem cache_scopes_extend {W G R} (cache : CacheOK W G R) (scopes : Scopes)
    (retained : ∀ stamp parameters, G.scopes stamp = some parameters → scopes stamp = some parameters) :
    CacheOK W {G with scopes := scopes} R := by
  have scopedEvidence : ∀ {origin stamp form}, ScopedEvidence W G origin stamp form →
      ScopedEvidence W {G with scopes := scopes} origin stamp form := by
    intro origin stamp form evidence
    obtain ⟨parameters, issued, derivation⟩ := evidence
    exact ⟨parameters, retained stamp parameters issued, derivation⟩
  have inferred : ∀ {origin stamp captured term type}, InferEvidence W G origin stamp captured term type →
      InferEvidence W {G with scopes := scopes} origin stamp captured term type := by
    intro origin stamp captured term type evidence
    exact ⟨evidence.1, evidence.2.1, fun nonzero ordinary => scopedEvidence (evidence.2.2 nonzero ordinary)⟩
  exact { cache with
    infer := fun key type stamp present => by
      obtain ⟨environment, term, captured, inferredType, packed, environmentRead, typeRead, scope, usable, evidence⟩ :=
        cache.infer key type stamp present
      exact ⟨environment, term, captured, inferredType, packed, environmentRead, typeRead, scope, usable, inferred evidence⟩
    checked := fun key type present => by
      obtain ⟨value, stamp, code, inferredType, packed, valueRead, typeRead, scope, usable, evidence⟩ :=
        cache.checked key type present
      exact ⟨value, stamp, code, inferredType, packed, valueRead, typeRead, scope, usable, by
        obtain ⟨parameters, issued, derivation⟩ := evidence
        exact ⟨parameters, retained stamp.val parameters issued, derivation⟩⟩
    constInfer := fun key type levels stamp present => by
      obtain ⟨substitution, term, constantName, arguments, universeLevels, assignment, inferredType,
        packed, substitutionRead, node, levelsRead, storedLevels, typeRead, closed, independent, head, evidence⟩ :=
        cache.constInfer key type levels stamp present
      exact ⟨substitution, term, constantName, arguments, universeLevels, assignment, inferredType,
        packed, substitutionRead, node, levelsRead, storedLevels, typeRead, closed, independent, head,
        fun captured assignmentEq => inferred (evidence captured assignmentEq)⟩
    stringTypes := fun term stamp type present => by
      obtain ⟨constantName, known, evidence⟩ := cache.stringTypes term stamp type present
      exact ⟨constantName, known, fun type named => scopedEvidence (evidence type named)⟩
    scopes := fun parameters unsafe_ partial_ stamp present => by
      obtain ⟨names, readings, issued⟩ := cache.scopes parameters unsafe_ partial_ stamp present
      exact ⟨names, readings, retained stamp.val names issued⟩ }

/-- Issuing further checking scopes preserves every clause of an existing evaluator invariant. -/
theorem inv_scopes_extend {W G Δ names engine} (invariant : Inv W G Δ names engine)
    (scopes : Scopes)
    (retained : ∀ stamp parameters, G.scopes stamp = some parameters → scopes stamp = some parameters) :
    Inv W {G with scopes := scopes} Δ names engine :=
  { invariant with
    scope := ⟨retained _ _ invariant.scope.1, invariant.scope.2⟩
    cache := cache_scopes_extend invariant.cache scopes retained
    termScopes := ⟨invariant.termScopes.declarations, invariant.termScopes.closures, invariant.termScopes.localHeads⟩ }

/-- The issued checking scope is associated with its formal universe parameters. -/
def issueCheckerScope (G : Ghost) (stamp : Nat) (parameters : List ConLeche.Name) : Ghost :=
  {G with scopes := fun scope => if scope = stamp then some parameters else G.scopes scope}

/-- Reusing an existing scope requires the same parameters; a fresh scope has no earlier assignment. Either case retains all issued scope readings. -/
theorem issueCheckerScope_extends {G stamp parameters}
    (compatible : ∀ previous, G.scopes stamp = some previous → previous = parameters) (R : Rd) :
    GhostExtends G (issueCheckerScope G stamp parameters) R := by
  refine ⟨?_, fun _ _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro scope earlier present
  by_cases same : scope = stamp
  · subst scope
    simp only [issueCheckerScope, ite_true, Option.some.injEq]
    exact (compatible earlier present).symm
  · simpa only [issueCheckerScope, if_neg same] using present

/-- Scope issuance leaves the already issued local contexts and dependent value origins unchanged. -/
theorem StoreContextBounds.issueCheckerScope {G store stamp parameters}
    (bounds : StoreContextBounds G store) : StoreContextBounds (issueCheckerScope G stamp parameters) store :=
  ⟨bounds.locals, bounds.values, bounds.localIds⟩

/-- The source invariant replays under the extended scope catalog before a reused checker starts its fresh local frame. -/
theorem inv_issueCheckerScope {W G Δ names engine stamp parameters}
    (invariant : Inv W G Δ names engine)
    (compatible : ∀ previous, G.scopes stamp = some previous → previous = parameters) :
    Inv W (issueCheckerScope G stamp parameters) Δ names engine :=
  inv_scopes_extend invariant _ (issueCheckerScope_extends compatible (Rd.ofEngine names engine)).scopes

/-- A newly issued scope establishes the selected-scope and scope-cache clauses of reused checker initialization. Old entries retain their original names and the new entry reads the checker's actual formal parameters. -/
theorem checker_new_issued_scope_inv {W G Δ names before params checker parameters}
    (invariant : Inv W G Δ names before)
    (contexts : StoreContextBounds G before.s)
    (scopes : StoreScopeBoundsBT before.s)
    (created : check.Checker.new before.t before.env before.s params = Result.ok checker)
    (matching : StructuralWorldMatches W names checker.en)
    (universes : List.Forall₂ (CNameReads before.env) params.val parameters)
    (compatible : ∀ previous, G.scopes checker.en.scope.val = some previous → previous = parameters)
    (coverage : ∀ ps u p stamp,
      Kernel.Model.FiniteMap.lookup checker.en.s.scopes.contents (ps, u, p) = some stamp →
      Kernel.Model.FiniteMap.lookup before.s.scopes.contents (ps, u, p) = some stamp ∨
        ps = params ∧ stamp = checker.en.scope) :
    Inv W (issueCheckerScope G checker.en.scope.val parameters)
      (checkerInitialFrame checker.en parameters) names checker.en := by
  have old := issueCheckerScope_extends compatible (Rd.ofEngine names before)
  apply checker_new_reused_inv (inv_issueCheckerScope invariant compatible)
    contexts.issueCheckerScope scopes created matching universes
  · simp only [issueCheckerScope, ite_true]
  · intro ps u p stamp present
    rcases coverage ps u p stamp present with earlier | ⟨rfl, rfl⟩
    · obtain ⟨parameters, readings, issued⟩ := invariant.cache.scopes ps u p stamp earlier
      exact ⟨parameters, readings, old.scopes _ _ issued⟩
    · refine ⟨parameters, ?_, ?_⟩
      · have namesEq : names = before.env.name_keys := invariant.world.nameKeys
        exact universes.imp fun _ _ reading => by
          obtain ⟨leanName, reading, rfl⟩ := reading
          exact ⟨leanName, by simpa only [namesEq] using reading, rfl⟩
      · simp only [issueCheckerScope, ite_true]

end Kernel.Proof.Inductive
