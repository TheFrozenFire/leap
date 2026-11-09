import Proof.Inductive.CheckingCertificates
import Proof.Inductive.ConstructorTypeChecking
import Proof.Inductive.GeneratedRuleCertificates
import Proof.Inductive.PackageAssembly
import Proof.Inductive.DeclareConstructors
import Proof.Inductive.GenerationDeclarations

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- A stored non-definition's checked type and independently established rule templates certify its exact installed evaluator declaration. Structural universe readings identify the check's formal parameters. -/
theorem installed_certificates_of_checked_type {W names engine raw parameters}
    (matching : StructuralWorldMatches W names engine) (nodes : W.SyntaxStored)
    (installed : lookupDecl engine.env raw.name = ok (some raw))
    (universes : List.Forall₂ (CNameReads W.environment) raw.params.val parameters)
    (checked : CheckedBody W parameters raw.ty)
    (constructorCheck : ∀ parent params fields, raw.kind = .Constructor parent params fields →
      Nonempty (CheckedConstructorType W parameters raw.ty))
    (fieldLevels : ∀ declaration parent params fields, W.decl raw.name = some declaration →
      declaration.kind = .Constructor parent params fields →
      Nonempty (ConstructorFieldLevelCheck W raw.name declaration parent params fields))
    (nonDefinition : ∀ value hints, raw.kind ≠ .Definition value hints)
    (templates : ∀ np ni nm minors rules k parent,
      raw.kind = .Recursor np ni nm minors rules k parent →
      ∀ rule ∈ rules.val, FullCheckTemplate W parameters rule.rhs) :
    InstalledDeclarationCertificates W raw := by
  have info : ∀ declaration, W.decl raw.name = some declaration → DeclInfoReads W.environment raw declaration := by
    intro declaration declared
    obtain ⟨actual, found, reading⟩ := matching.declLookup declared
    have equal := Option.some.inj (Result.ok_injective (found.symm.trans installed))
    subst actual
    simpa only [matching.environment] using reading
  have parameterEq : ∀ declaration, W.decl raw.name = some declaration → declaration.params = parameters := by
    intro declaration declared
    exact forall₂_functional (r := CNameReads W.environment) CNameReads.functional (info declaration declared).params universes
  constructor
  · intro declaration declared
    rw [parameterEq declaration declared, (info declaration declared).ty]
    exact ⟨checked⟩
  · intro declaration value hints declared kind
    exact (nonDefinition value hints ((info declaration declared).kind.symm.trans kind)).elim
  · intro declaration np ni nm minors rules k parent rule declared kind member
    apply checked_rule_of_installed_template matching nodes declared kind member
    rw [parameterEq declaration declared]
    exact templates np ni nm minors rules k parent ((info declaration declared).kind.symm.trans kind) rule member
  · intro declaration parent params fields declared kind
    rw [parameterEq declaration declared, (info declaration declared).ty]
    exact constructorCheck parent params fields ((info declaration declared).kind.symm.trans kind)
  · exact fieldLevels

/-- The executable constructor-type phase supplies checked source bodies for every exact stored signature, while retaining its final evaluator invariant and syntax extension. -/
theorem ctor_types_checkedBodies {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (gate : Needs.NativeTermsFrame) (readback : Needs.Readback names)
    {before after constructors W G Δ context parameters}
    (call : inductive.ctor_types before constructors = ok (.Ok (), after))
    (invariant : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (wellformed : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT (.mk id []))
    (universes : Δ.params = parameters)
    (inputScopes : ∀ ctor ∈ constructors.val, Needs.TermScoping W Δ ctor.d.ty)
    (readings : ∀ ctor ∈ constructors.val, ∃ expression,
      ExprReads before.en.t before.en.env noLocals ctor.d.ty expression) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world _ _ _ _ => ∀ ctor ∈ constructors.val,
        Nonempty (CheckedConstructorType world parameters ctor.d.ty)) := by
  have checks := (ctor_types_spec call).refines core gate readback invariant closed ambient wellformed
    telescope root (by trivial)
    (by intro entry member; obtain ⟨ctor, present, rfl⟩ := List.mem_map.mp member; exact inputScopes ctor present)
  intro result success
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, store, bodies⟩ := checks result success
  refine ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, store, ?_⟩
  rw [List.forall_iff_forall_mem] at bodies
  intro ctor member
  obtain ⟨expression, sourceRead⟩ := readings ctor member
  have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  exact (bodies (.sort, ctor.d.ty) (List.mem_map.mpr ⟨ctor, member, rfl⟩)).checkedConstructorType valid
    (sourceRead.mono growth) (hf.extends_.params.trans universes)

/-- Executable constructor rechecking certifies every installed constructor declaration in its final world. The constructor kind has no executable body or recursor rules. The full signature check combines with its retained earlier field-universe certificate. -/
theorem ctor_types_installed_certificates {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (gate : Needs.NativeTermsFrame) (readback : Needs.Readback names)
    {before after constructors W G Δ context parameters} (np : Usize)
    (call : inductive.ctor_types before constructors = ok (.Ok (), after))
    (invariant : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (wellformed : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT (.mk id []))
    (universes : Δ.params = parameters)
    (inputScopes : ∀ ctor ∈ constructors.val, Needs.TermScoping W Δ ctor.d.ty)
    (readings : ∀ ctor ∈ constructors.val, ∃ expression,
      ExprReads before.en.t before.en.env noLocals ctor.d.ty expression)
    (declared : ∀ ctor ∈ constructors.val,
      lookupDecl before.en.env ctor.d.name = ok (some (constructorDeclaration np ctor)))
    (parameterReadings : ∀ ctor ∈ constructors.val,
      List.Forall₂ (CNameReads before.en.env) ctor.d.params.val parameters)
    (fieldLevels : ConstructorFieldLevels W) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world _ _ _ _ => ∀ ctor ∈ constructors.val,
        InstalledDeclarationCertificates world (constructorDeclaration np ctor)) := by
  intro result success
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, store, bodies⟩ :=
    ctor_types_checkedBodies core gate readback call invariant closed ambient wellformed telescope root
      universes inputScopes readings result success
  refine ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, store, ?_⟩
  intro ctor member
  obtain ⟨checked⟩ := bodies ctor member
  dsimp only at environment valid
  apply installed_certificates_of_checked_type (raw := constructorDeclaration np ctor) valid.world valid.syntaxStored
    (by simpa only [environment, constructorDeclaration] using declared ctor member)
    (by simpa only [← valid.world.environment, environment, constructorDeclaration] using parameterReadings ctor member)
    checked.toCheckedBody
  · intro parent params fields kind
    exact ⟨checked⟩
  · intro declaration parent params fields found kind
    have growth : ReadingExtends W.terms world.terms W.environment world.environment := by
      rw [← invariant.world.storage, ← valid.world.storage, ← invariant.world.environment, ← valid.world.environment, environment]
      exact ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, .refl _⟩
    exact fieldLevels.replay growth extension.declarations _ _ _ _ _ found kind
  · intro value hints impossible
    cases impossible
  · intro np ni nm minors rules k parent impossible
    cases impossible

/-- The actual ordinary-generation installation combines its new declaration certificates with the retained source snapshots to establish final world matching. The package members are the declarations returned by the executable generation effect. -/
theorem generate_worldMatches_of_certificates
    {before after inds ctors recnames declarations recursive reflexive}
    {source target sourceNames targetNames sourceEngine targetEngine G Δ}
    (run : inductive.generate before inds ctors recnames = ok (.Ok (declarations, recursive, reflexive), after))
    (sourceMatching : WorldMatches source sourceNames sourceEngine)
    (targetInvariant : Inv target G Δ targetNames targetEngine)
    (sourceEnvironment : sourceEngine.env = before.env)
    (targetEnvironment : targetEngine.env = after.env)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (worldGrowth : WorldExtends source target)
    (certificates : ∀ first names,
      Slice.index_usize inds 0#usize = ok first → names.val = inds.val.map (·.d.name) →
      ∀ raw ∈ ((inds.val.map (formerDeclaration first.params names recursive) ++
        ctors.val.map (constructorDeclaration first.params)) ++ declarations.val),
        InstalledDeclarationCertificates target raw) : WorldMatches target targetNames targetEngine := by
  obtain ⟨first, names, head, members, effect, _⟩ := generate_declarations run
  have installed : DeclarationAdditions source.environment target.environment
      ((inds.val.map (formerDeclaration first.params names recursive) ++
        ctors.val.map (constructorDeclaration first.params)) ++ declarations.val) := by
    simpa only [← sourceMatching.environment, sourceEnvironment,
      ← targetInvariant.world.environment, targetEnvironment] using effect
  exact installed.worldMatches sourceMatching targetInvariant growth worldGrowth (certificates first names head members)

end Kernel.Proof.Inductive
