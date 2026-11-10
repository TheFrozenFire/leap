import Proof.Inductive.DeclarationWorld
import Proof.Inductive.Metadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false

namespace Needs

/-- A completed installer input has no pending constructor slots in an
installed type former's constructor list. -/
def InstallerEntryConstructorClosure (environment : env.Environment) : Prop :=
  ∀ handle raw np ni ctors recursive reflexive nested all,
    lookupDecl environment handle = ok (some raw) →
    raw.kind = .Inductive np ni ctors recursive reflexive nested all →
    ∀ ctor ∈ ctors.val, ∃ declaration, lookupDecl environment ctor = ok (some declaration)

end Needs

/-- Reciprocal metadata of completed blocks supplies entry constructor closure. -/
theorem metadata_entry_constructor_closure {environment}
    (metadata : MetadataInvariant environment) : Needs.InstallerEntryConstructorClosure environment := by
  intro handle raw np ni ctors recursive reflexive nested all found kind ctor included
  have links := metadata handle raw found
  simp only [MetadataGood, MetadataLinks, kind] at links
  obtain ⟨declaration, _, declared, _⟩ := links ctor included
  exact ⟨declaration, declared⟩

/-- Completed input constructor lists cannot name any freshly inserted
declaration, including a temporary expanded constructor. -/
theorem entry_constructor_closure_fresh_disjoint
    {before after declarations handle raw np ni ctors recursive reflexive nested all ctor declaration}
    (closed : Needs.InstallerEntryConstructorClosure before)
    (trace : Insertions before after declarations)
    (found : lookupDecl before handle = ok (some raw))
    (kind : raw.kind = .Inductive np ni ctors recursive reflexive nested all)
    (included : ctor ∈ ctors.val) (fresh : declaration ∈ declarations) :
    declaration.name ≠ ctor := by
  intro equal
  obtain ⟨original, present⟩ := closed _ _ _ _ _ _ _ _ _ found kind ctor included
  have absent := trace.fresh declaration fresh
  rw [equal, present] at absent
  cases Result.ok_injective absent

/-- Source checks and full world matching can coexist with pending constructor
slots at an executed former-only checkpoint. Entry constructor closure is a
separate completed-block property. -/
theorem Insertions.former_matching_without_entry_closure
    {names before environment declarations}
    (state : ConstructorState names before)
    (initial : WorldMatches state.world names before.en)
    (trace : Insertions before.en.env environment declarations)
    (readings : ∀ raw ∈ declarations, ∃ ci, DeclReads before.en.t before.en.env raw ci)
    (formers : ∀ raw ∈ declarations, ∃ np ni ctors recursive reflexive nested all,
      raw.kind = .Inductive np ni ctors recursive reflexive nested all)
    (pending : ∀ raw ∈ declarations, ∀ np ni ctors recursive reflexive nested all,
      raw.kind = .Inductive np ni ctors recursive reflexive nested all →
      ∀ ctor ∈ ctors.val, lookupDecl environment ctor = ok none)
    (checks : ∀ raw ∈ declarations, ∃ parameters,
      List.Forall₂ (CNameReads before.en.env) raw.params.val parameters ∧
      Nonempty (CheckedBody state.world parameters raw.ty))
    (nonempty : ∃ raw ∈ declarations, ∃ np ni ctors recursive reflexive nested all ctor,
      raw.kind = .Inductive np ni ctors recursive reflexive nested all ∧ ctor ∈ ctors.val)
    (universes : ∀ target : World, target.node = state.world.node → target.level = state.world.level →
      target.decl = environmentDeclarations environment → DeclarationUniverseSupport target) :
    ∃ result : ConstructorState names {en := {before.en with env := environment}},
      WorldExtends state.world result.world ∧
      WorldMatches result.world names {before.en with env := environment} ∧
      ¬ Needs.InstallerEntryConstructorClosure environment := by
  obtain ⟨result, extension, matching⟩ := trace.former_matching state initial readings formers pending checks universes
  refine ⟨result, extension, matching, ?_⟩
  intro closure
  obtain ⟨raw, included, np, ni, ctors, recursive, reflexive, nested, all, ctor, kind, member⟩ := nonempty
  obtain ⟨declaration, present⟩ := closure _ _ _ _ _ _ _ _ _ (trace.present raw included) kind ctor member
  rw [pending raw included _ _ _ _ _ _ _ kind ctor member] at present
  cases Result.ok_injective present

/-- A present constructor selected by a singleton former's projection table
must have that former as parent and the same parameter count. -/
theorem installer_singleton_constructor
    {terms environment image former raw np ni ctors recursive reflexive nested all ctor cd parent params fields}
    (invariant : InstallerInvariant terms environment image)
    (formerFound : lookupDecl environment former = ok (some raw))
    (formerKind : raw.kind = .Inductive np ni ctors recursive reflexive nested all)
    (singleton : ctors.val = [ctor])
    (ctorFound : lookupDecl environment ctor = ok (some cd))
    (ctorKind : cd.kind = .Constructor parent params fields) :
    parent = former ∧ params = np := by
  obtain ⟨ci, read⟩ := environment_read_lookup invariant.reading formerFound
  obtain ⟨ctorCi, ctorRead⟩ := environment_read_lookup invariant.reading ctorFound
  let formerImage := ci
  have completeRead : DeclReads terms environment raw formerImage := read
  cases read with
  | decl signature kindRead =>
    rw [formerKind] at kindRead
    cases kindRead with
    | inductiveK members ctorNames =>
      rw [singleton] at ctorNames
      cases ctorNames with
      | cons named rest =>
        cases rest
        cases ctorRead with
        | decl ctorSignature ctorKindRead =>
          rw [ctorKind] at ctorKindRead
          cases ctorKindRead
          have ctorImage := (invariant.reading.lookup_iff invariant.lookup named).mpr
            ⟨cd, ctorFound, .decl ctorSignature (by rw [ctorKind]; exact .constructorK)⟩
          simp only [ConLeche.Env.find?] at ctorImage
          have tableExists : ∃ table, projectionTable image.consts formerImage = some table := by
            simp only [formerImage, projectionTable, ctorImage]
            exact ⟨_, rfl⟩
          obtain ⟨table, computed⟩ := tableExists
          have included : table ∈ image.tables := by
            have tables : image.tables = projectionTables image.consts := by cases invariant.reading; rfl
            rw [tables]
            exact List.mem_filterMap.mpr ⟨formerImage,
              (invariant.reading.mem_iff formerImage).mpr ⟨former, raw, formerFound, completeRead⟩,
              computed⟩
          obtain ⟨id, d, np', ni', ctors', recursive', reflexive', nested', all', ctor', cd', nf',
            tableName, declared, kind, one, ctorDeclared, ctorKind', _, _⟩ :=
            invariant.projections table included
          rw [projectionTable_name computed] at tableName
          have formerName := signature.nm
          rw [invariant.lookup.keys _ _ formerFound] at formerName
          have sameId : id = former := invariant.lookup.names _ _ _ tableName formerName
          subst id
          have sameRaw := Option.some.inj (Result.ok_injective (declared.symm.trans formerFound))
          subst d
          rw [formerKind] at kind
          cases kind
          have sameCtor : ctor' = ctor := by simpa only [singleton, List.cons.injEq, and_true] using one.symm
          subst ctor'
          have sameCd := Option.some.inj (Result.ok_injective (ctorDeclared.symm.trans ctorFound))
          subst cd'
          rw [ctorKind] at ctorKind'
          cases ctorKind'
          exact ⟨rfl, rfl⟩

/-- Inserting a constructor at an absent slot named by an existing singleton
former requires compatibility with that former, even when the constructor's
own block has a different parent. This is a condition on the provisional
checkpoint, independently of a later nested rollback. -/
theorem constructor_insertion_requires_former_compatibility
    {before after terms image former raw np ni ctors recursive reflexive nested all declaration parent params fields}
    (formerFound : lookupDecl before former = ok (some raw))
    (formerKind : raw.kind = .Inductive np ni ctors recursive reflexive nested all)
    (singleton : ctors.val = [declaration.name])
    (ctorKind : declaration.kind = .Constructor parent params fields)
    (inserted : env.Environment.insert before declaration = ok (.Ok (), after))
    (invariant : InstallerInvariant terms after image) :
    parent = former ∧ params = np := by
  have trace : Insertions before after [declaration] := .cons inserted .nil
  exact installer_singleton_constructor invariant (trace.retains _ _ formerFound)
    formerKind singleton (trace.present declaration (by simp)) ctorKind

/-- A provisional checkpoint with a newly activated incompatible constructor
cannot satisfy the evaluator's structural world invariant. -/
theorem incompatible_constructor_insertion_no_world
    {before after former raw np ni ctors recursive reflexive nested all declaration parent params fields}
    (formerFound : lookupDecl before former = ok (some raw))
    (formerKind : raw.kind = .Inductive np ni ctors recursive reflexive nested all)
    (singleton : ctors.val = [declaration.name])
    (ctorKind : declaration.kind = .Constructor parent params fields)
    (incompatible : parent ≠ former ∨ params ≠ np)
    (inserted : env.Environment.insert before declaration = ok (.Ok (), after)) :
    ∀ world names engine, engine.env = after → ¬ StructuralWorldMatches world names engine := by
  intro world names engine environment matching
  obtain ⟨image, installed⟩ := matching.installer
  rw [environment] at installed
  have agreement := constructor_insertion_requires_former_compatibility
    formerFound formerKind singleton ctorKind inserted installed
  rcases incompatible with parents | parameters
  · exact parents agreement.1
  · exact parameters agreement.2

end Kernel.Proof.Inductive
