import Proof.Inductive.GenerationRecursorMetadata
import Proof.Inductive.KLikeMetadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- The exact generation flag and source-parent metadata establish K-like rule shape when the opened field counts agree with the checked declarations. The count premise concerns the actual constructor/minor zip. -/
theorem generated_recursors_kLike {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {arguments : alloc.vec.Vec ConstructorArguments} {minors : Usize} {k : Bool}
    {declarations : List env.Decl}
    (guard : k = true → inds.val.length = 1 ∧ ctors.val.length = 1 ∧
      ∀ ctor ∈ ctors.val, ctor.fields = 0#usize)
    (parents : ∀ ctor ∈ ctors.val, ∃ parent ∈ inds.val, parent.d.name = ctor.induct)
    (count : arguments.val.length = ctors.val.length)
    (fields : ∀ entry ∈ ctors.val.zip arguments.val, entry.2.1.val.length = entry.1.fields.val)
    (metadata : ∀ declaration ∈ declarations,
      RecursorDeclarationMetadata inds inds.val ctors arguments.deref minors k declaration) :
    ∀ declaration ∈ declarations, KLikeGood declaration := by
  intro declaration member
  have actual := metadata declaration member
  cases flag : k with
  | false =>
    obtain ⟨first, parent, rules, head, belongs, kind, _⟩ := actual
    rw [flag] at kind
    intro np ni nm nmin rules' parent' recursor
    rw [kind] at recursor
    cases recursor
  | true =>
    obtain ⟨oneInd, oneCtor, zero⟩ := guard flag
    obtain ⟨parent, singleParent⟩ := List.length_eq_one_iff.mp oneInd
    obtain ⟨ctor, singleCtor⟩ := List.length_eq_one_iff.mp oneCtor
    have argumentCount : arguments.val.length = 1 := count.trans oneCtor
    obtain ⟨opened, singleArgument⟩ := List.length_eq_one_iff.mp argumentCount
    have owner : ctor.induct = parent.d.name := by
      obtain ⟨found, belongs, nameEq⟩ := parents ctor (by simp [singleCtor])
      rw [singleParent] at belongs
      obtain rfl := List.mem_singleton.mp belongs
      exact nameEq.symm
    apply actual.kLike singleCtor (by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using singleArgument)
    · intro found belongs
      rw [singleParent] at belongs
      obtain rfl := List.mem_singleton.mp belongs
      exact owner
    · have matched := fields (ctor, opened) (by simp [singleCtor, singleArgument])
      simpa [zero ctor (by simp [singleCtor])] using matched

/-- Ordinary generation retains its actual extraction witnesses and establishes every generated K-like certificate once their field counts agree with the source declarations, independently of supplied-recursion verification. -/
theorem generate_kLike_of_field_counts {before after inds ctors recnames decls recursive reflexive}
    (run : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ∃ (params : Slice U32) (arguments : alloc.vec.Vec ConstructorArguments),
      List.Forall₂ (ConstructorFieldsExtracted params) ctors.val arguments.val ∧
      ((∀ entry ∈ ctors.val.zip arguments.val, entry.2.1.val.length = entry.1.fields.val) →
        ∀ declaration ∈ decls.val, KLikeGood declaration) := by
  obtain ⟨k, params, arguments, guard, count, extracted, metadata⟩ := generate_recursor_arguments run
  exact ⟨params, arguments, extracted, fun fields =>
    generated_recursors_kLike guard (generate_constructor_links run).2 count fields metadata⟩

/-- Fresh ordinary installation preserves every earlier K-like certificate and adds the generated package's certificates once its actual opened-field counts are established. Formers and constructors introduce no K-like rules. -/
theorem generate_installed_kLike_of_field_counts {before after inds ctors recnames decls recursive reflexive}
    (old : KLikeInvariant before.env)
    (run : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ∃ (params : Slice U32) (arguments : alloc.vec.Vec ConstructorArguments),
      List.Forall₂ (ConstructorFieldsExtracted params) ctors.val arguments.val ∧
      ((∀ entry ∈ ctors.val.zip arguments.val, entry.2.1.val.length = entry.1.fields.val) →
        KLikeInvariant after.env) := by
  obtain ⟨params, arguments, extracted, certificates⟩ := generate_kLike_of_field_counts run
  obtain ⟨first, names, head, order, additions, _⟩ := generate_declarations run
  refine ⟨params, arguments, extracted, ?_⟩
  intro fields handle declaration present
  rcases additions.coverage handle declaration present with previous | ⟨member, _⟩
  · exact old handle declaration previous
  · rcases List.mem_append.mp member with base | generated
    · rcases List.mem_append.mp base with former | constructor
      · obtain ⟨source, _, rfl⟩ := List.mem_map.mp former
        intro np ni nm minors rules parent kind
        cases kind
      · obtain ⟨source, _, rfl⟩ := List.mem_map.mp constructor
        intro np ni nm minors rules parent kind
        cases kind
    · exact certificates fields declaration generated

/-- The generated package supplies the semantic reduction world's K-like clause in any structurally matching checking engine over its installed environment, once its actual opened-field counts agree with the source declarations. -/
theorem generate_world_kLike_of_field_counts {before after inds ctors recnames decls recursive reflexive}
    {W names engine}
    (old : KLikeInvariant before.env)
    (run : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after))
    (world : Nbe.StructuralWorldMatches W names engine)
    (environment : engine.env = after.env) :
    ∃ (params : Slice U32) (arguments : alloc.vec.Vec ConstructorArguments),
      List.Forall₂ (ConstructorFieldsExtracted params) ctors.val arguments.val ∧
      ((∀ entry ∈ ctors.val.zip arguments.val, entry.2.1.val.length = entry.1.fields.val) →
        ∀ handle declaration np ni nm minors rules parent, W.decl handle = some declaration →
          declaration.kind = .Recursor np ni nm minors rules true parent →
          ∃ rule, rules.val = [rule] ∧ rule.nfields.val = 0) := by
  obtain ⟨params, arguments, extracted, installed⟩ := generate_installed_kLike_of_field_counts old run
  refine ⟨params, arguments, extracted, fun fields => world.kLike ?_⟩
  rw [environment]
  exact installed fields

end Kernel.Proof.Inductive
