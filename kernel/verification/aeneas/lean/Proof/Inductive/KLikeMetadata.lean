import Proof.Inductive.SuppliedInstallation
import Proof.Inductive.SuppliedCheckingFrame
import Proof.Inductive.RecursorDeclarationMetadata
import Proof.Nbe.RecursorOwners

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- A K-like recursor has exactly one computation rule and that rule has no constructor fields. The property depends only on declaration metadata. -/
def KLikeGood (declaration : env.Decl) : Prop :=
  ∀ np ni nm minors rules parent,
    declaration.kind = .Recursor np ni nm minors rules true parent →
    ∃ rule, rules.val = [rule] ∧ rule.nfields.val = 0

/-- Every installed K-like recursor has its singleton, field-free rule certificate. -/
def KLikeInvariant (environment : env.Environment) : Prop :=
  ∀ handle declaration, lookupDecl environment handle = ok (some declaration) → KLikeGood declaration

/-- The generated declaration builder's exact ordered metadata certifies its singleton, field-free rule when the block has one constructor of the selected parent and its opened field vector is empty. -/
theorem RecursorDeclarationMetadata.kLike {inds parents ctors arguments minors k declaration ctor opened}
    (metadata : RecursorDeclarationMetadata inds parents ctors arguments minors k declaration)
    (oneConstructor : ctors.val = [ctor]) (oneArguments : arguments.val = [opened])
    (owner : ∀ parent ∈ parents, ctor.induct = parent.d.name)
    (fields : opened.1.val.length = 0) : KLikeGood declaration := by
  obtain ⟨first, parent, rules, head, member, kind, safe, partial_, order⟩ := metadata
  intro np ni nm nmin rules' parent' recursor
  rw [kind] at recursor
  cases recursor
  have singleton : rules.val.map (fun rule => (rule.ctor, rule.nfields.val)) = [(ctor.d.name, 0)] := by
    simpa only [oneConstructor, oneArguments, List.zip_cons_cons, List.zip_nil_left,
      owner parent member, beq_self_eq_true, List.filter_cons_of_pos, List.filter_nil,
      List.map_cons, List.map_nil, fields] using order
  have count : rules.val.length = 1 := by
    have length := congrArg List.length singleton
    simpa only [List.length_map, List.length_cons, List.length_nil] using length
  obtain ⟨rule, single⟩ := List.length_eq_one_iff.mp count
  refine ⟨rule, single, ?_⟩
  rw [single] at singleton
  have equal : (rule.ctor, rule.nfields.val) = (ctor.d.name, 0) :=
    (List.cons.inj singleton).1
  exact congrArg Prod.snd equal

/-- Fresh insertion retains the old K-like certificates and installs the package's own certificates. -/
theorem insertions_kLike {before after declarations}
    (old : KLikeInvariant before) (trace : Insertions before after declarations)
    (package : ∀ declaration ∈ declarations, KLikeGood declaration) : KLikeInvariant after := by
  intro handle declaration present
  rcases trace.coverage handle declaration present with previous | ⟨member, _⟩
  · exact old handle declaration previous
  · exact package declaration member

/-- Declaration replacement retains certificates for unchanged bindings and uses the exact replacement's metadata for occupied names. -/
theorem overrides_kLike {before after declarations}
    (old : KLikeInvariant before) (trace : Overrides before after declarations)
    (package : ∀ declaration ∈ declarations, KLikeGood declaration) : KLikeInvariant after := by
  intro handle declaration present
  rcases trace.coverage present with previous | ⟨member, _⟩
  · exact old handle declaration previous
  · exact package declaration member

/-- The actual supplied metadata comparisons preserve the K-like singleton and zero-field certificate, including the parent's replacement by the generated parent. -/
theorem SuppliedMetadataAgrees.kLike {actual expected names}
    (agreement : SuppliedMetadataAgrees actual expected names)
    (generated : KLikeGood expected) : KLikeGood (suppliedDeclaration actual.d expected) := by
  obtain ⟨_, _, _, _, np, ni, nm, minors, ar, er, k, parent, expectedParent,
    actualKind, expectedKind, rules⟩ := agreement
  intro np' ni' nm' minors' rules' parent' kind
  simp only [suppliedDeclaration, actualKind, expectedKind] at kind
  cases kind
  obtain ⟨rule, single, zero⟩ := generated _ _ _ _ _ _ expectedKind
  rw [single] at rules
  have count : ar.val.length = 1 := by simpa using rules.length_eq
  obtain ⟨actualRule, actualSingle⟩ := List.length_eq_one_iff.mp count
  rw [actualSingle] at rules
  cases rules with
  | cons matched tail =>
    cases tail
    exact ⟨actualRule, actualSingle, by rw [matched.2]; exact zero⟩

/-- Every source declaration selected for replacement inherits its generated recursor's K-like certificate from the accepted metadata comparison. -/
theorem supplied_declarations_kLike {generated actuals declarations names}
    (old : ∀ declaration ∈ generated, KLikeGood declaration)
    (checked : ∀ actual ∈ actuals, ∃ expected ∈ generated,
      generated.find? (fun d => decide (d.name = actual.d.name)) = some expected ∧
      SuppliedMetadataAgrees actual expected names)
    (selected : suppliedDeclarations generated actuals = some declarations) :
    ∀ declaration ∈ declarations, KLikeGood declaration := by
  induction actuals generalizing declarations with
  | nil =>
    simp only [suppliedDeclarations, Option.some.injEq] at selected
    subst declarations
    simp
  | cons actual rest ih =>
    obtain ⟨expected, member, found, agreement⟩ := checked actual (by simp)
    cases tail : suppliedDeclarations generated rest with
    | none => simp [suppliedDeclarations, found, tail] at selected
    | some remaining =>
      simp only [suppliedDeclarations, found, tail] at selected
      have equal : suppliedDeclaration actual.d expected :: remaining = declarations := Option.some.inj selected
      subst declarations
      intro declaration member'
      rcases List.mem_cons.mp member' with rfl | member'
      · exact agreement.kLike (old expected member)
      · exact ih (fun source hs => checked source (by simp [hs])) tail declaration member'

/-- Public supplied verification preserves the K-like invariant through all checks and the actual final overwrite trace. -/
theorem verify_recs_kLike {before after recs generated names}
    (old : KLikeInvariant before.env)
    (present : ∀ declaration ∈ generated.val,
      lookupDecl before.env declaration.name = ok (some declaration))
    (accepted : inductive.verify_recs before recs generated names = ok (.Ok (), after)) :
    KLikeInvariant after.env := by
  obtain ⟨checked, declarations, environment, verification, selected, frame, trace⟩ := verify_recs_spec accepted
  obtain ⟨declarations', selected', replacements⟩ := verify_recs_installation accepted
  have same : declarations = declarations' := Option.some.inj (selected.symm.trans selected')
  subst declarations'
  have fresh := supplied_declarations_kLike
    (fun declaration member => old _ _ (present declaration member)) verification.metadata
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using selected)
  intro handle declaration found
  rcases replacements.coverage found with prior | ⟨member, key⟩
  · exact old _ _ prior
  · exact fresh declaration member


end Kernel.Proof.Inductive

namespace Kernel.Proof.Nbe

/-- The installer's K-like declaration certificates discharge the corresponding semantic reduction-world clause for the exact structurally matching world. -/
theorem StructuralWorldMatches.kLike {W names engine}
    (world : StructuralWorldMatches W names engine)
    (installed : Inductive.KLikeInvariant engine.env) :
    ∀ handle declaration np ni nm minors rules parent, W.decl handle = some declaration →
      declaration.kind = .Recursor np ni nm minors rules true parent →
      ∃ rule, rules.val = [rule] ∧ rule.nfields.val = 0 := by
  intro handle declaration np ni nm minors rules parent present kind
  obtain ⟨raw, found, reading⟩ := world.declLookup present
  exact installed handle raw found np ni nm minors rules parent (reading.kind.symm.trans kind)

end Kernel.Proof.Nbe
