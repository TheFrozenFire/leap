import Proof.Spec.CheckedPrefix
import Proof.Native.DeclarationReading

open Aeneas Aeneas.Std Result
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

/-- Universe normalization preserves all constant occurrences, including
annotations, projection names and recursive literal expansion. -/
theorem syntaxAgrees_uses {a b : Expr} (same : Spec.SyntaxAgrees a b) (n : Name) :
    Spec.ExprUses a n ↔ Spec.ExprUses b n := by
  induction same with
  | bvar => constructor <;> intro h <;> cases h
  | sort => constructor <;> intro h <;> cases h
  | const => constructor <;> intro h <;> cases h <;> exact .const
  | lit => rfl
  | app _ _ ihf iha =>
    constructor
    · intro h; cases h with
      | appLeft h => exact .appLeft (ihf.mp h)
      | appRight h => exact .appRight (iha.mp h)
    · intro h; cases h with
      | appLeft h => exact .appLeft (ihf.mpr h)
      | appRight h => exact .appRight (iha.mpr h)
  | lam _ _ iha ihb =>
    constructor
    · intro h; cases h with
      | lamType h => exact .lamType (iha.mp h)
      | lamBody h => exact .lamBody (ihb.mp h)
    · intro h; cases h with
      | lamType h => exact .lamType (iha.mpr h)
      | lamBody h => exact .lamBody (ihb.mpr h)
  | pi _ _ iha ihb =>
    constructor
    · intro h; cases h with
      | piType h => exact .piType (iha.mp h)
      | piBody h => exact .piBody (ihb.mp h)
    · intro h; cases h with
      | piType h => exact .piType (iha.mpr h)
      | piBody h => exact .piBody (ihb.mpr h)
  | letE _ _ _ iha ihv ihb =>
    constructor
    · intro h; cases h with
      | letType h => exact .letType (iha.mp h)
      | letValue h => exact .letValue (ihv.mp h)
      | letBody h => exact .letBody (ihb.mp h)
    · intro h; cases h with
      | letType h => exact .letType (iha.mpr h)
      | letValue h => exact .letValue (ihv.mpr h)
      | letBody h => exact .letBody (ihb.mpr h)
  | proj _ ih =>
    constructor
    · intro h; cases h with
      | projName => exact .projName
      | projArg h => exact .projArg (ih.mp h)
    · intro h; cases h with
      | projName => exact .projName
      | projArg h => exact .projArg (ih.mpr h)

/-- Normalization of universes preserves closedness of stored syntax. -/
theorem syntaxAgrees_bvarBound {a b : Expr} (same : Spec.SyntaxAgrees a b) :
    a.bvarBound = b.bvarBound := by
  induction same <;> simp_all [Expr.bvarBound]

/-- A declaration's arena type is exactly its recorded denotation image's
type, even when the original source uses a different universe normal form. -/
theorem declarationMatches_type {terms environment raw installed E}
    (association : Spec.DeclarationMatches terms environment raw installed)
    (reading : Spec.ExprReads terms environment Spec.noLocals raw.ty E) :
    E = installed.image.toConstantVal.type := by
  cases association.1 with
  | decl signature kind =>
    rw [Native.kindReads_signature kind]
    exact reading.functional signature.type

/-- Looking up a signature in the actual checking snapshot contributes
the recorded declaration's dependency, rather than a dependency guessed
from its eventual interpretation. -/
theorem snapshot_signature_dependency {history snapshot terms environment handle raw E n}
    (state : Spec.HistorySnapshot snapshot terms environment)
    (included : ∀ d ∈ snapshot.installed, d ∈ history.installed)
    (lookup : Spec.lookupDecl environment handle = ok (some raw))
    (reading : Spec.ExprReads terms environment Spec.noLocals raw.ty E)
    (use : Spec.ExprUses E n) :
    ∃ installed ∈ history.installed,
      Spec.CNameReads environment handle installed.declaration.name ∧
      Spec.DependsOn history installed.declaration.name n := by
  obtain ⟨key, installed, member, association⟩ := state.2 handle raw lookup
  have inHistory := included installed member
  have original : Spec.ExprUses installed.declaration.type n :=
    (syntaxAgrees_uses association.2.2.2.2.1 n).mpr
      ((declarationMatches_type association reading) ▸ use)
  exact ⟨installed, inHistory, key ▸ association.2.1,
    installed_dependency inHistory rfl (.inl original)⟩

/-- Signature expansion stays in the dependency cone of the declaration
whose check requested the lookup. This is the transitive step at `constType`. -/
theorem snapshot_signature_closure {history snapshot terms environment handle raw E n root owner}
    (state : Spec.HistorySnapshot snapshot terms environment)
    (included : ∀ d ∈ snapshot.installed, d ∈ history.installed)
    (lookup : Spec.lookupDecl environment handle = ok (some raw))
    (namedOwner : Spec.CNameReads environment handle owner)
    (path : Spec.DependsOn history root owner)
    (reading : Spec.ExprReads terms environment Spec.noLocals raw.ty E)
    (use : Spec.ExprUses E n) : Spec.DependsOn history root n := by
  obtain ⟨installed, _, named, dependency⟩ :=
    snapshot_signature_dependency state included lookup reading use
  have same := namedOwner.functional named
  exact path.trans (same ▸ dependency)

/-- Unfolded definition syntax is the same body recorded in the snapshot,
up to universe normalization. -/
theorem declarationMatches_definition {terms environment raw installed value hints E}
    (association : Spec.DeclarationMatches terms environment raw installed)
    (kind : raw.kind = .Definition value hints)
    (reading : Spec.ExprReads terms environment Spec.noLocals value E) :
    ∃ body, installed.declaration.value = some body ∧ Spec.SyntaxAgrees body E := by
  have body := association.2.2.2.2.2.2.1
  rw [kind] at body
  obtain ⟨original, normalized, present, stored, same⟩ := body
  exact ⟨original, present, stored.functional reading ▸ same⟩

/-- Every executable kind dependency is recorded by the matching history
entry, including the constructors and right-hand sides of recursor rules. -/
theorem declarationMatches_kind_dependency {terms environment raw installed n}
    (association : Spec.DeclarationMatches terms environment raw installed)
    (use : Spec.KindUses terms environment raw.kind n) :
    Spec.SourceDeclUses installed.declaration n := by
  have kind := association.2.2.2.2.2.1
  generalize hs : installed.declaration.kind = source at kind
  simp only [Spec.SourceDeclUses, hs]
  generalize hk : raw.kind = k at kind use
  cases use with
  | definition reading use =>
    obtain ⟨body, present, same⟩ := declarationMatches_definition association hk reading
    exact .inr (.inl ⟨body, present, (syntaxAgrees_uses same n).mpr use⟩)
  | inductiveMember member named =>
    cases kind with
    | inductiveK all ctors =>
      rcases List.mem_append.mp member with member | member
      · have members := association.2.2.2.2.2.2.2.2.1
        rw [hk] at members
        obtain ⟨source, member, reading⟩ := Spec.forall₂_mem_left members member
        refine .inr (.inr (.inl ?_))
        simpa only [Spec.SourceGroupUses, hs] using
          (show n ∈ installed.declaration.all from named.functional reading ▸ member)
      · obtain ⟨source, member, reading⟩ := Spec.forall₂_mem_left ctors member
        exact .inr (.inr (.inr (named.functional reading ▸ member)))
  | constructorParent named =>
    cases kind with
    | constructorK reading =>
      exact .inr (.inr (.inr (named.functional reading)))
  | recursorParent named =>
    cases kind with
    | recursorK reading rules =>
      exact .inr (.inr (.inr (.inl (congrArg some (reading.functional named)))))
  | recursorCtor member named =>
    cases kind with
    | recursorK _ rules =>
      obtain ⟨source, member, reading⟩ := Spec.forall₂_mem_left rules member
      exact .inr (.inr (.inr (.inr ⟨source, member, .inl (named.functional reading.1)⟩)))
  | recursorRhs member reading use =>
    cases kind with
    | recursorK _ rules =>
      obtain ⟨source, member, _, _, expr, stored, same⟩ := Spec.forall₂_mem_left rules member
      have equal := reading.functional stored
      exact .inr (.inr (.inr (.inr ⟨source, member,
        .inr ((syntaxAgrees_uses same n).mpr (equal ▸ use))⟩)))
  | quotientEq => cases kind; exact .inr (.inr (.inr (.inl rfl)))
  | quotientRule which => cases kind; exact .inr (.inr (.inr (.inr ⟨which, rfl⟩)))

/-- Delta and iota expose only dependencies of the declaration recorded at
that lookup in the actual checking snapshot. -/
theorem snapshot_kind_dependency {history snapshot terms environment handle raw n}
    (state : Spec.HistorySnapshot snapshot terms environment)
    (included : ∀ d ∈ snapshot.installed, d ∈ history.installed)
    (lookup : Spec.lookupDecl environment handle = ok (some raw))
    (use : Spec.KindUses terms environment raw.kind n) :
    ∃ installed ∈ history.installed,
      Spec.CNameReads environment handle installed.declaration.name ∧
      Spec.DependsOn history installed.declaration.name n := by
  obtain ⟨key, installed, member, association⟩ := state.2 handle raw lookup
  exact ⟨installed, included installed member, key ▸ association.2.1,
    installed_dependency (included installed member) rfl
      (declarationMatches_kind_dependency association use)⟩

/-- The root dependency cone is closed under each executable kind expansion. -/
theorem snapshot_kind_closure {history snapshot terms environment handle raw n root owner}
    (state : Spec.HistorySnapshot snapshot terms environment)
    (included : ∀ d ∈ snapshot.installed, d ∈ history.installed)
    (lookup : Spec.lookupDecl environment handle = ok (some raw))
    (namedOwner : Spec.CNameReads environment handle owner)
    (path : Spec.DependsOn history root owner)
    (use : Spec.KindUses terms environment raw.kind n) : Spec.DependsOn history root n := by
  obtain ⟨installed, _, named, dependency⟩ := snapshot_kind_dependency state included lookup use
  have same := namedOwner.functional named
  exact path.trans (same ▸ dependency)

end Kernel.Proof.ModelConstruction
