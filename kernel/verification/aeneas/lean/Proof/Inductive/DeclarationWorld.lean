import Proof.Inductive.FormerInstallation
import Proof.Inductive.DeclarationEnvironmentInvariant
import Proof.Inductive.CheckedConstructorLists
import Proof.Inductive.DeclareConstructors
import Proof.Inductive.ExecutableCertificates
import Proof.Nbe.CheckedUniverseSupport

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false

private theorem declaration_readable_info {terms environment raw ci}
    (reading : DeclReads terms environment raw ci) :
    ∃ info, DeclInfoReads environment raw info := by
  cases reading with
  | decl cv _ => exact ⟨⟨_, raw.ty, raw.kind, raw.unsafe_, raw.partial⟩, rfl, rfl, rfl, rfl, cv.params⟩

open Classical in
/-- The actual declaration map interpreted at its structurally read formal universes. -/
noncomputable def environmentDeclarations (environment : env.Environment) (handle : U32) : Option DeclInfo :=
  if present : ∃ raw info, lookupDecl environment handle = ok (some raw) ∧ DeclInfoReads environment raw info then
    some present.choose_spec.choose
  else none

private theorem environmentDeclarations_present {environment handle raw info}
    (found : lookupDecl environment handle = ok (some raw))
    (reading : DeclInfoReads environment raw info) :
    environmentDeclarations environment handle = some info := by
  have present : ∃ raw info, lookupDecl environment handle = ok (some raw) ∧ DeclInfoReads environment raw info :=
    ⟨raw, info, found, reading⟩
  simp only [environmentDeclarations, dite_eq_left present]
  obtain ⟨selectedFound, selectedReading⟩ := present.choose_spec.choose_spec
  have same := Option.some.inj (Result.ok_injective (selectedFound.symm.trans found))
  subst_vars
  exact congrArg some (selectedReading.functional reading)

private theorem environmentDeclarations_missing {environment handle}
    (missing : lookupDecl environment handle = ok none) :
    environmentDeclarations environment handle = none := by
  have absent : ¬ ∃ raw info, lookupDecl environment handle = ok (some raw) ∧ DeclInfoReads environment raw info := by
    rintro ⟨raw, _, found, _⟩
    rw [missing] at found
    cases Result.ok_injective found
  simp only [environmentDeclarations, dite_eq_right absent]

private theorem environmentDeclarations_read {environment handle info}
    (found : environmentDeclarations environment handle = some info) :
    ∃ raw, lookupDecl environment handle = ok (some raw) ∧ DeclInfoReads environment raw info := by
  unfold environmentDeclarations at found
  split at found
  · rename_i present
    cases Option.some.inj found
    exact ⟨present.choose, present.choose_spec.choose_spec⟩
  · cases found

/-- Successful insertion preserves the display-name arena. -/
theorem Insertions.displayNames {before after ds} (trace : Insertions before after ds) :
    after.names = before.names := by
  induction trace with
  | nil => rfl
  | cons call _ ih => exact ih.trans (environment_insert_spec call).2.2.2

/-- Declaration insertion leaves the canonical known-name lookup unchanged. -/
theorem environment_insert_known {before after declaration}
    (run : env.Environment.insert before declaration = ok (.Ok (), after)) :
    nbe.Known.new after = nbe.Known.new before := by
  unfold env.Environment.insert at run
  repeat' dependency_step run
  all_goals cases Result.ok_injective run <;> rfl

/-- A declaration-only insertion trace retains the canonical known-name table. -/
theorem Insertions.known {before after declarations} (trace : Insertions before after declarations) :
    nbe.Known.new after = nbe.Known.new before := by
  induction trace with
  | nil => rfl
  | cons call _ ih => exact ih.trans (environment_insert_known call)

/-- **The declarations of an insertion trace keep universe support** at every
world reading the extended environment over the same syntax and levels: retained
declarations keep the source world's support, and each inserted declaration's
type has a full check in the source world and no definition value or rules. -/
theorem Insertions.declarationUniverseSupport
    {W names engine environment declarations}
    (matching : StructuralWorldMatches W names engine) (nodes : W.SyntaxStored)
    (trace : Insertions engine.env environment declarations)
    (fresh : ∀ raw ∈ declarations, ∀ info, DeclInfoReads environment raw info →
      Nonempty (CheckedBody W info.params info.ty) ∧ (∀ value hints, info.kind ≠ .Definition value hints) ∧
      ∀ np ni nm minors rules k parent, info.kind ≠ .Recursor np ni nm minors rules k parent) :
    ∀ target : World, target.node = W.node → target.level = W.level →
      target.decl = environmentDeclarations environment → DeclarationUniverseSupport target := by
  intro target targetNodes targetLevels targetDecl
  have growth := (trace.extension engine.t).toReadingExtends
  have classify : ∀ handle info, target.decl handle = some info →
      W.decl handle = some info ∨ ∃ raw ∈ declarations, DeclInfoReads environment raw info := by
    intro handle info found
    rw [targetDecl] at found
    obtain ⟨raw, lookup, reading⟩ := environmentDeclarations_read found
    rcases trace.coverage handle raw lookup with old | ⟨member, _⟩
    · obtain ⟨original, declared, read⟩ := matching.declaration_of_lookup
        (by simpa only [matching.environment] using old)
      rw [← matching.environment] at read
      have same := (read.mono growth).functional reading
      subst original
      exact .inl declared
    · exact .inr ⟨raw, member, reading⟩
  constructor
  · intro handle info found
    rcases classify handle info found with old | ⟨raw, member, reading⟩
    · exact (matching.declarationUniverses.types handle info old).congr targetNodes targetLevels
    · obtain ⟨⟨certificate⟩, -, -⟩ := fresh raw member info reading
      exact (certificate.universeSupport matching nodes).congr targetNodes targetLevels
  · intro handle info value hints found kind safe
    rcases classify handle info found with old | ⟨raw, member, reading⟩
    · exact (matching.declarationUniverses.definitions handle info value hints old kind safe).congr
        targetNodes targetLevels
    · exact ((fresh raw member info reading).2.1 value hints kind).elim
  · intro handle info np ni nm minors rules k parent rule found kind member'
    rcases classify handle info found with old | ⟨raw, member, reading⟩
    · exact (matching.declarationUniverses.rules handle info np ni nm minors rules k parent rule old kind
        member').congr targetNodes targetLevels
    · exact ((fresh raw member info reading).2.2 np ni nm minors rules k parent kind).elim

/-- An executed insertion trace and its constructed installer image determine
the extended checker world. New constructors provide their checked field bound
and their known-name equalities; all other structural fields are retained. -/
theorem Insertions.declaration_world
    {W names engine environment declarations image}
    (matching : StructuralWorldMatches W names engine)
    (trace : Insertions engine.env environment declarations)
    (installed : InstallerInvariant engine.t environment image)
    (fields : ∀ raw ∈ declarations, ∀ parent params count,
      raw.kind = .Constructor parent params count → count.val ≤ U32.max)
    (natNames : ∀ raw ∈ declarations, ∀ parent params count,
      raw.kind = .Constructor parent params count →
      (CNameReads environment raw.name ConLeche.natZeroName → W.known.nat_zero = some raw.name) ∧
      (CNameReads environment raw.name ConLeche.natSuccName → W.known.nat_succ = some raw.name))
    (universes : ∀ target : World, target.node = W.node → target.level = W.level →
      target.decl = environmentDeclarations environment → DeclarationUniverseSupport target) :
    ∃ target, WorldExtends W target ∧
      target.node = W.node ∧ target.level = W.level ∧ target.terms = W.terms ∧
      StructuralWorldMatches target names {engine with env := environment} := by
  let target : World := {W with
    decl := environmentDeclarations environment
    environment := environment
    authorized := fun handle => W.authorized handle ∨ native.authorized engine.t environment handle = ok true}
  have growth := (trace.extension engine.t).toReadingExtends
  have oldBinding : ∀ handle info, W.decl handle = some info → target.decl handle = some info := by
    intro handle info found
    obtain ⟨raw, lookup, reading⟩ := matching.declLookup found
    exact environmentDeclarations_present (trace.retains _ _ lookup) (reading.mono growth)
  refine ⟨target, ⟨fun _ _ h => h, fun _ _ h => h, oldBinding, rfl, rfl, fun _ h => .inl h⟩,
    rfl, rfl, rfl, ?_⟩
  refine ⟨matching.nameKeys.trans trace.nameKeys.symm, ?_, matching.levels, ?_, ⟨image, installed⟩,
    matching.known, ?_, fun _ h => .inr h, ?_, ?_, matching.storage, rfl, ?_,
    universes target rfl rfl rfl⟩
  · intro view handle node viewed stored
    cases Result.ok_injective viewed
    exact matching.terms _ handle node rfl stored
  · intro handle
    cases present : environment.decls.contents.lookup handle with
    | none =>
      have missing : lookupDecl environment handle = ok none := by rw [lookupDecl_eq, present]
      exact .inr ⟨missing, environmentDeclarations_missing missing⟩
    | some raw =>
      have lookup : lookupDecl environment handle = ok (some raw) := by rw [lookupDecl_eq, present]
      obtain ⟨ci, read⟩ := environment_read_lookup installed.reading lookup
      obtain ⟨info, infoRead⟩ := declaration_readable_info read
      exact .inl ⟨raw, info, lookup, environmentDeclarations_present lookup infoRead, infoRead⟩
  · intro handle text stored
    exact matching.natOp handle text (by simpa only [trace.displayNames] using stored)
  · simpa only [LevelsComplete, trace.nameKeys] using matching.levelsComplete
  · intro handle info parent np nf found kind
    obtain ⟨raw, lookup, reading⟩ := environmentDeclarations_read found
    have rawKind := reading.kind.symm.trans kind
    have available : (target.decl handle).isSome := by simp [found]
    rcases trace.coverage handle raw lookup with old | ⟨member, key⟩
    · obtain ⟨original, declared, read⟩ := matching.declaration_of_lookup
        (by simpa only [matching.environment] using old)
      rw [← matching.environment] at read
      have same := (read.mono growth).functional reading
      subst original
      obtain ⟨zero, succ⟩ := matching.natConstructors _ _ _ _ _ declared kind
      exact ⟨fun named => ⟨(zero (by simpa only [CNameReads, trace.nameKeys] using named)).1, available⟩,
        fun named => ⟨(succ (by simpa only [CNameReads, trace.nameKeys] using named)).1, available⟩⟩
    · obtain ⟨zero, succ⟩ := natNames raw member parent np nf rawKind
      exact ⟨fun named => ⟨by simpa only [key] using zero (by simpa only [key] using named), available⟩,
        fun named => ⟨by simpa only [key] using succ (by simpa only [key] using named), available⟩⟩
  · intro handle raw lookup parent np nf kind
    rcases trace.coverage handle raw lookup with old | ⟨member, _⟩
    · exact matching.constructorFields handle raw old parent np nf kind
    · exact fields raw member parent np nf kind

/-- The new installer image propagates the full checker state and saved local
telescope across an actual declaration-only insertion checkpoint. -/
theorem Insertions.declaration_state
    {names before environment declarations image}
    (state : ConstructorState names before)
    (trace : Insertions before.en.env environment declarations)
    (installed : InstallerInvariant before.en.t environment image)
    (fields : ∀ raw ∈ declarations, ∀ parent params count,
      raw.kind = .Constructor parent params count → count.val ≤ U32.max)
    (natNames : ∀ raw ∈ declarations, ∀ parent params count,
      raw.kind = .Constructor parent params count →
      (CNameReads environment raw.name ConLeche.natZeroName → state.world.known.nat_zero = some raw.name) ∧
      (CNameReads environment raw.name ConLeche.natSuccName → state.world.known.nat_succ = some raw.name))
    (universes : ∀ target : World, target.node = state.world.node → target.level = state.world.level →
      target.decl = environmentDeclarations environment → DeclarationUniverseSupport target) :
    ∃ result : ConstructorState names {en := {before.en with env := environment}},
      WorldExtends state.world result.world ∧ result.world.node = state.world.node ∧
      result.context = state.context ∧ result.ghost = state.ghost ∧ result.frame = state.frame := by
  obtain ⟨world, extension, nodes, _, _, matching⟩ :=
    trace.declaration_world state.invariant.world installed fields natNames universes
  exact ⟨state.withEnvironment extension nodes trace.nameKeys matching,
    extension, nodes, rfl, rfl, rfl⟩

/-- A type-former-only installation constructs its extended logical world and
structural matching, without assuming a matching target world. -/
theorem Insertions.former_world
    {W names engine environment declarations}
    (matching : StructuralWorldMatches W names engine)
    (trace : Insertions engine.env environment declarations)
    (readings : ∀ raw ∈ declarations, ∃ ci, DeclReads engine.t engine.env raw ci)
    (formers : ∀ raw ∈ declarations, ∃ np ni ctors recursive reflexive nested all,
      raw.kind = .Inductive np ni ctors recursive reflexive nested all)
    (pending : ∀ raw ∈ declarations, ∀ np ni ctors recursive reflexive nested all,
      raw.kind = .Inductive np ni ctors recursive reflexive nested all →
      ∀ ctor ∈ ctors.val, lookupDecl environment ctor = ok none)
    (universes : ∀ target : World, target.node = W.node → target.level = W.level →
      target.decl = environmentDeclarations environment → DeclarationUniverseSupport target) :
    ∃ target, WorldExtends W target ∧
      target.node = W.node ∧ target.level = W.level ∧ target.terms = W.terms ∧
      StructuralWorldMatches target names {engine with env := environment} := by
  obtain ⟨sourceImage, installed⟩ := matching.installer
  obtain ⟨image, invariant⟩ := trace.former_installer installed readings formers pending
  refine trace.declaration_world matching invariant ?_ ?_ universes
  · intro raw member parent params count kind
    obtain ⟨_, _, _, _, _, former⟩ := formers raw member
    rw [former] at kind
    cases kind
  · intro raw member parent params count kind
    obtain ⟨_, _, _, _, _, former⟩ := formers raw member
    rw [former] at kind
    cases kind

/-- Executed type-former insertion propagates the complete checker invariant
and readable saved telescope into its constructed declaration world. -/
theorem Insertions.former_state
    {names before environment declarations}
    (state : ConstructorState names before)
    (trace : Insertions before.en.env environment declarations)
    (readings : ∀ raw ∈ declarations, ∃ ci, DeclReads before.en.t before.en.env raw ci)
    (formers : ∀ raw ∈ declarations, ∃ np ni ctors recursive reflexive nested all,
      raw.kind = .Inductive np ni ctors recursive reflexive nested all)
    (pending : ∀ raw ∈ declarations, ∀ np ni ctors recursive reflexive nested all,
      raw.kind = .Inductive np ni ctors recursive reflexive nested all →
      ∀ ctor ∈ ctors.val, lookupDecl environment ctor = ok none)
    (universes : ∀ target : World, target.node = state.world.node → target.level = state.world.level →
      target.decl = environmentDeclarations environment → DeclarationUniverseSupport target) :
    ∃ result : ConstructorState names {en := {before.en with env := environment}},
      WorldExtends state.world result.world ∧ result.world.node = state.world.node ∧
      result.context = state.context ∧ result.ghost = state.ghost ∧ result.frame = state.frame := by
  obtain ⟨world, extension, nodes, _, _, matching⟩ :=
    trace.former_world state.invariant.world readings formers pending universes
  exact ⟨state.withEnvironment extension nodes trace.nameKeys matching,
    extension, nodes, rfl, rfl, rfl⟩

/-- Full source type checks and executed type-former insertion establish full
world matching at a checkpoint whose constructors are still pending. -/
theorem Insertions.former_matching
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
    (universes : ∀ target : World, target.node = state.world.node → target.level = state.world.level →
      target.decl = environmentDeclarations environment → DeclarationUniverseSupport target) :
    ∃ result : ConstructorState names {en := {before.en with env := environment}},
      WorldExtends state.world result.world ∧ WorldMatches result.world names
        {before.en with env := environment} := by
  obtain ⟨result, extension, nodes, context, ghost, frame⟩ :=
    trace.former_state state readings formers pending universes
  have sourceEnvironment := state.invariant.world.environment
  have targetEnvironment := result.invariant.world.environment
  have terms : result.world.terms = state.world.terms :=
    result.invariant.world.storage.symm.trans state.invariant.world.storage
  have growth : ReadingExtends state.world.terms result.world.terms
      state.world.environment result.world.environment := by
    refine ⟨by rw [terms]; exact .refl _, by rw [terms]; exact .refl _, ?_⟩
    rw [← sourceEnvironment, ← targetEnvironment]
    rw [trace.nameKeys]
    exact .refl _
  have effect : DeclarationAdditions state.world.environment result.world.environment declarations := by
    simpa only [← sourceEnvironment, ← targetEnvironment] using trace.effect
  have certificates : ∀ raw ∈ declarations, InstalledDeclarationCertificates result.world raw := by
    intro raw member
    obtain ⟨np, ni, ctors, recursive, reflexive, nested, all, kind⟩ := formers raw member
    obtain ⟨parameters, parametersRead, ⟨checked⟩⟩ := checks raw member
    have targetParameters : List.Forall₂ (CNameReads result.world.environment) raw.params.val parameters := by
      rw [← targetEnvironment]
      exact parametersRead.imp (fun _ _ reading => reading.mono (trace.extension before.en.t).toReadingExtends)
    apply installed_certificates_of_checked_type result.invariant.world result.invariant.syntaxStored
      (trace.present raw member) targetParameters (checked.mono growth)
    · intro parent params fields impossible
      rw [kind] at impossible
      cases impossible
    · intro declaration parent params fields found impossible
      obtain ⟨actual, lookup, read⟩ := result.invariant.world.declLookup found
      have same := Option.some.inj (Result.ok_injective (lookup.symm.trans (trace.present raw member)))
      subst actual
      rw [read.kind, kind] at impossible
      cases impossible
    · intro value hints impossible
      rw [kind] at impossible
      cases impossible
    · intro np' ni' nm minors rules k parent impossible rule included
      rw [kind] at impossible
      cases impossible
  exact ⟨result, extension, effect.worldMatches initial result.invariant growth extension certificates⟩

/-- The actual checked-former installation constructs its provisional state.
Successful later constructor insertion proves that the listed constructor
slots are absent at this checkpoint. -/
theorem declare_checked_inductives_state
    {names before input after inds ctors first blockNames recursive ctorInput ctorOutput}
    (state : ConstructorState names before)
    (snapshot : before.en.t = input.t ∧ before.en.env = input.env)
    (head : Slice.index_usize inds 0#usize = ok first)
    (readings : ∀ former ∈ inds.val, ∃ ci,
      DeclReads input.t input.env (formerDeclaration first.params ⟨blockNames⟩ recursive former) ci)
    (installed : inductive.declare_checked_inductives input inds ctors blockNames recursive = ok (.Ok (), after))
    (constructorEnvironment : ctorInput.env = after.env)
    (constructors : inductive.declare_constructors ctorInput ctors first.params = ok (.Ok (), ctorOutput))
    (universes : ∀ target : World, target.node = state.world.node → target.level = state.world.level →
      target.decl = environmentDeclarations after.env → DeclarationUniverseSupport target) :
    ∃ result : ConstructorState names {en := {before.en with env := after.env}},
      WorldExtends state.world result.world ∧ result.world.node = state.world.node ∧
      result.context = state.context ∧ result.ghost = state.ghost ∧ result.frame = state.frame := by
  obtain ⟨environment, frame, trace⟩ := declare_checked_inductives_spec head installed
  have trace' : Insertions before.en.env after.env
      (inds.val.map (formerDeclaration first.params ⟨blockNames⟩ recursive)) := by
    simpa only [snapshot.2, frame] using trace
  obtain ⟨ctorEnvironment, ctorFrame, ctorTrace⟩ := declare_constructors_spec constructors
  have lists := checked_constructor_lists installed
  apply trace'.former_state state
  · intro raw member
    obtain ⟨former, included, rfl⟩ := List.mem_map.mp member
    simpa only [snapshot.1, snapshot.2] using readings former included
  · intro raw member
    obtain ⟨former, _, rfl⟩ := List.mem_map.mp member
    exact ⟨_, _, _, _, _, rfl⟩
  · intro raw member np ni declaredCtors recursive' all kind ctor included
    obtain ⟨former, present, rfl⟩ := List.mem_map.mp member
    simp only [formerDeclaration] at kind
    cases kind
    rw [lists former present] at included
    obtain ⟨sourceCtor, inFilter, equal⟩ := List.mem_map.mp included
    have missing := ctorTrace.fresh (constructorDeclaration first.params sourceCtor)
      (List.mem_map.mpr ⟨sourceCtor, (List.mem_filter.mp inFilter).1, rfl⟩)
    simpa only [constructorDeclaration, constructorEnvironment, equal] using missing
  · exact universes

end Kernel.Proof.Inductive
