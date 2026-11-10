import Proof.Native.BuiltinWorldSignatures
import Proof.Native.BuiltinAllowedAxioms
import Proof.Inductive.ValidationFrame

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Native

/-- Successful queued declaration checking includes the declaration's actual
builtin validation, before its ordinary declaration check. -/
theorem check_job_builtin_validated {before after : term.Terms} {environment store finalStore job}
    (accepted : parse.check_job before environment store job = ok (after, finalStore, .Ok ())) :
    ∃ validated, builtins.validate before environment job.decl = ok (.Ok (), validated) := by
  unfold parse.check_job at accepted
  obtain ⟨⟨verdict, validated⟩, validation, accepted⟩ := bind_eq_ok accepted
  cases verdict with
  | Err error => cases Result.ok_injective accepted
  | Ok returned =>
    cases returned
    exact ⟨validated, validation⟩

/-- Every remaining package member has an actual successful builtin check in
its immutable declaration environment. Term storage is retained separately
for each check, so no temporary expected-type handle is asserted to survive. -/
theorem validate_all_loop_builtin_validated :
    ∀ iter before after,
      inductive.validate_all_loop iter before = ok (.Ok (), after) →
      ∀ handle ∈ iter.remaining, ∃ declaration terms validated,
        env.Environment.get before.env handle = ok (.Ok declaration) ∧
        builtins.validate terms before.env declaration = ok (.Ok (), validated) := by
  partial_induct inductive.validate_all_loop
  intro rec ih iter before after accepted
  dsimp only at accepted
  unfold std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at accepted
  cases remaining : iter.remaining with
  | nil => simp only [remaining, List.not_mem_nil, false_implies, implies_true]
  | cons head tail =>
    simp only [remaining, bind_ok] at accepted
    dsimp! only at accepted
    obtain ⟨found, lookup, accepted⟩ := bind_eq_ok accepted
    cases found with
    | Err error =>
      cases Result.ok_injective accepted
    | Ok declaration =>
      dsimp! only at accepted
      obtain ⟨⟨verdict, validated⟩, validation, accepted⟩ := bind_eq_ok accepted
      cases verdict with
      | Err error => cases Result.ok_injective accepted
      | Ok returned =>
        cases returned
        have tailChecks := ih ⟨tail⟩ {before with t := validated} after accepted
        intro handle member
        rcases List.mem_cons.mp member with same | member
        · subst handle
          exact ⟨declaration, before.t, validated, lookup, validation⟩
        · exact tailChecks handle member

/-- Successful package validation checks every member of the used-name set,
independently of the model's unspecified hash iteration order. Its environment
is the installed environment returned to the caller. -/
theorem validate_all_builtin_validated {before after used}
    (accepted : inductive.validate_all before used = ok (.Ok (), after)) :
    ∀ handle ∈ used.map.contents.entries.map Prod.fst, ∃ declaration terms validated,
      env.Environment.get after.env handle = ok (.Ok declaration) ∧
      builtins.validate terms after.env declaration = ok (.Ok (), validated) := by
  have environment := congrArg parse.Input.env (Inductive.validate_all_frame accepted)
  unfold inductive.validate_all at accepted
  simp only [std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    bind_ok] at accepted
  have checks := validate_all_loop_builtin_validated _ _ _ accepted
  intro handle member
  have ordered : handle ∈ Model.setOrder used := (Model.setOrder_perm used).mem_iff.mpr member
  simpa only [environment] using checks handle ordered

/-- An accepted queued ordinary reserved declaration retains its exact
canonical signature comparison at the validated universe arity. The
nonaxiom gate is precisely the validator's gate. -/
theorem check_job_builtin_signature {before after : term.Terms}
    {environment store finalStore job spelling arity shape}
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize job.decl.name) = ok spelling)
    (gate : job.decl.kind ≠ .Axiom)
    (q : spelling ≠ toStr "Quot") (mk : spelling ≠ toStr "Quot.mk")
    (lift : spelling ≠ toStr "Quot.lift") (ind : spelling ≠ toStr "Quot.ind")
    (reserved : builtins.reserved_shape spelling = ok (some (arity, shape)))
    (accepted : parse.check_job before environment store job = ok (after, finalStore, .Ok ())) :
    job.decl.params.val.length = arity.val ∧ ∃ first last u expected,
      first.en.env = environment ∧
      builtins.expected_type first spelling u = ok (.Ok expected, last) ∧
      term.Terms.same_structure last.en.t job.decl.ty expected = ok true := by
  obtain ⟨validated, validation⟩ := check_job_builtin_validated accepted
  obtain ⟨count, first, last, u, expected, environment, generated, compared, _⟩ :=
    builtin_validated_comparison display gate q mk lift ind reserved validation
  exact ⟨count, first, last, u, expected, environment, generated, compared⟩

/-- The queued successor constructor's actual validation supplies its
committed signature in any current world extending the retained source
syntax. No expected-type node is required to survive scratch rewind. -/
theorem check_job_nat_succ_world_shape
    {W : Nbe.World} {before after : term.Terms}
    {environment store finalStore job locals nat parent params fields expression}
    (invariant : Terms.StoreInvariant before environment locals)
    (sourceNames : Levels.NamesInjective environment.name_keys)
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize job.decl.name) = ok (toStr "Nat.succ"))
    (constructor : job.decl.kind = .Constructor parent params fields)
    (lookup : Reader.displayLookup environment (toStr "Nat") = ok (some nat))
    (named : Spec.CNameReads environment nat (.str .anonymous "Nat"))
    (accepted : parse.check_job before environment store job = ok (after, finalStore, .Ok ()))
    (committed : Spec.ExprReads before environment Spec.noLocals job.decl.ty expression)
    (growth : Spec.ReadingExtends before W.terms environment W.environment)
    (nodes : W.SyntaxStored)
    (names : Levels.NamesInjective W.environment.name_keys)
    (knownNat : W.Known W.known.nat nat) :
    ∃ domain body domainArgs bodyArgs, W.Known W.known.nat nat ∧
      W.node job.decl.ty = some (.Pi domain body) ∧
      W.node domain = some (.Const nat domainArgs) ∧ W.args domainArgs = some [] ∧
      W.node body = some (.Const nat bodyArgs) ∧ W.args bodyArgs = some [] := by
  obtain ⟨validated, validation⟩ := check_job_builtin_validated accepted
  exact builtin_nat_succ_world_shape_of_committed_validation invariant sourceNames display
    constructor lookup named validation committed growth nodes names knownNat

/-- An accepted queued permitted axiom retains its own syntactic comparison;
unchecked axioms with other reserved displays have no signature certificate. -/
theorem check_job_allowed_axiom_signature {before after : term.Terms}
    {environment store finalStore job} (axiomName : ValidatedAxiom)
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize job.decl.name) = ok (toStr axiomName.spelling))
    (kind : job.decl.kind = .Axiom)
    (accepted : parse.check_job before environment store job = ok (after, finalStore, .Ok ())) :
    job.decl.params.val.length = axiomName.arity.val ∧ ∃ first last u expected,
      first.en.env = environment ∧
      builtins.expected_type first (toStr axiomName.spelling) u = ok (.Ok expected, last) ∧
      term.Terms.same_structure last.en.t job.decl.ty expected = ok true := by
  obtain ⟨validated, validation⟩ := check_job_builtin_validated accepted
  obtain ⟨count, first, last, u, expected, environment, generated, compared, _⟩ :=
    builtin_validated_axiom_comparison axiomName display kind validation
  exact ⟨count, first, last, u, expected, environment, generated, compared⟩

end Kernel.Proof.Native
