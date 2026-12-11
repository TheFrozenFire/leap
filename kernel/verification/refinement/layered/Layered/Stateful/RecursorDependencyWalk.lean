import Layered.Stateful.Rep

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Layered.Terms Layered.Check Layered.Sim
open Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Stateful

private def recursorNativeDependencies (known : nbe.Known) : List (Option U32) :=
  [known.nat, known.nat_zero, known.nat_succ, known.bool_true, known.bool_false]

private def recursorStringDependencies (known : nbe.Known) : List (Option U32) :=
  [known.string_of_list, known.list_nil, known.char_]

private def recursorCharacterDependencies (known : nbe.Known) : List (Option U32) :=
  [known.list_cons, known.char_of_nat]

/-- A name emitted by the expression worklist, including the names added for string nodes. -/
private def DependencyTermName (t : term.Terms) (known : nbe.Known) (root target : U32) : Prop :=
  MentionsName t root target ∨
    ∃ node lit, NodeBelow (termCell t.scope) root node ∧
      termCell t.scope node.val = some (.Str lit) ∧
      (some target ∈ recursorStringDependencies known ∨
        (some target ∈ recursorCharacterDependencies known ∧
          ∃ text, scope_backend.Storage.str_literal t.scope node = .ok text ∧
            core.str.Str.is_empty text = .ok false))

/-- A name that can be emitted while expanding a dequeued declaration. -/
private def DependencyRowName (s : parse.Input) (known : nbe.Known)
    (raw : env.Decl) (target : U32) : Prop :=
  (∃ e ∈ declRoots raw, DependencyTermName s.t known e target) ∨
    target ∈ declMeta raw ∨
    ∃ q, raw.kind = .Quot q ∧
      (quotient.prerequisite_of s (toStr "Eq") = .ok (some target) ∨
        ((q = "lift" ∨ q = "ind") ∧
          quotient.prerequisite_of s (toStr "Quot.mk") = .ok (some target)))

/-- The names directly resolved before the traversal starts. -/
private def DirectNativeOrRec (known : nbe.Known) (recs : Slice env.Decl) (n : U32) : Prop :=
  some n ∈ recursorNativeDependencies known ∨ n ∈ recs.val.map (·.name)

/-- The dependency check can resolve a generated name only from a listed target or by expanding
a row dequeued from the formers' and constructors' worklist. -/
private def RecursorDependencyWalkSound : Prop :=
  ∀ {s : parse.Input} {rows : U32 → Option env.Decl} {known : nbe.Known}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : Slice env.Decl}
    {P : U32 → Prop},
    RepPhysFailed s rows →
    (∀ i ∈ inds.val, P i.d.name) →
    (∀ c ∈ ctors.val, P c.d.name) →
    (∀ n raw m, P n → rows n = some raw → DependencyRowName s known raw m → P m) →
    inductive.dependencies.check s known inds ctors recs = .ok (.Ok ()) →
    ∀ d ∈ recs.val, ∀ e ∈ d.ty :: (match d.kind with
      | .Recursor _ _ _ _ rules _ _ => rules.val.map (·.rhs)
      | _ => []), ∀ n, DependencyTermName s.t known e n → DirectNativeOrRec known recs n ∨ P n

end Layered.Stateful

namespace Layered.Stateful

theorem recursor_dependency_walk_sound : RecursorDependencyWalkSound := by
  sorry

end Layered.Stateful
