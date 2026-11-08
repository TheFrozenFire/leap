import Proof.Nbe.FullCheckTemplate

open Aeneas Aeneas.Std

namespace Kernel.Proof.Inductive
open Nbe

private theorem sort_whnf_eq {W frame level value}
    (reduced : Derives W frame (.whnf (.sort level) value)) : value = .sort level := by
  cases reduced with
  | whnfRefl => rfl
  | whnfStep step _ => cases step

/-- A constant whose declared type is a sort can only infer a sort, independently of the checking frame and captures. -/
theorem infer_constant_sort {W frame captures term handle levels declaration sortLevel type}
    (node : W.node term = some (.Const handle levels))
    (declared : W.decl handle = some declaration)
    (signature : W.node declaration.ty = some (.Sort sortLevel))
    (checked : Derives W frame (.infer .full captures term type)) :
    ∃ level, type = .sort level := by
  cases checked with
  | inferConst node' _ head =>
    rw [node] at node'
    cases node'
    cases head with
    | headConst found _ _ typing =>
      rw [declared] at found
      cases found
      cases typing with
      | constType found _ evaluated =>
        rw [declared] at found
        cases found
        cases evaluated <;> simp_all
  | _ => simp_all

/-- Applying a type former whose declared type is a sort cannot be fully inferred. This includes the malformed parameter `Bad Bad` when `Bad : Type`. -/
theorem sort_constant_application_untypable {W term function argument handle levels declaration sortLevel}
    (application : W.node term = some (.App function argument))
    (node : W.node function = some (.Const handle levels))
    (declared : W.decl handle = some declaration)
    (signature : W.node declaration.ty = some (.Sort sortLevel)) :
    ∀ frame captures type, ¬ Derives W frame (.infer .full captures term type) := by
  intro frame captures type checked
  cases checked with
  | appFullUses stored inferred reduced pi _ _ _ _ _ _ =>
    rw [application] at stored
    cases stored
    obtain ⟨level, rfl⟩ := infer_constant_sort node declared signature inferred
    have equal := sort_whnf_eq reduced
    subst equal
    exact pi
  | appFullAvoids stored inferred reduced pi _ _ _ _ _ =>
    rw [application] at stored
    cases stored
    obtain ⟨level, rfl⟩ := infer_constant_sort node declared signature inferred
    have equal := sort_whnf_eq reduced
    subst equal
    exact pi
  | _ => simp_all

/-- A syntax occurrence traversed by full inference, including binder domains and both application operands. -/
inductive FullCheckSubterm (W : World) (target : U32) : U32 → Prop
  | refl : FullCheckSubterm W target target
  | appFunction {term function argument} : W.node term = some (.App function argument) →
      FullCheckSubterm W target function → FullCheckSubterm W target term
  | appArgument {term function argument} : W.node term = some (.App function argument) →
      FullCheckSubterm W target argument → FullCheckSubterm W target term
  | lamDomain {term domain body} : W.node term = some (.Lam domain body) →
      FullCheckSubterm W target domain → FullCheckSubterm W target term
  | lamBody {term domain body} : W.node term = some (.Lam domain body) →
      FullCheckSubterm W target body → FullCheckSubterm W target term
  | piDomain {term domain body} : W.node term = some (.Pi domain body) →
      FullCheckSubterm W target domain → FullCheckSubterm W target term
  | piBody {term domain body} : W.node term = some (.Pi domain body) →
      FullCheckSubterm W target body → FullCheckSubterm W target term

/-- A frame-independent obstruction to checking a required subterm prevents checking the containing application or binder. -/
theorem FullCheckSubterm.untypable {W target term}
    (occurrence : FullCheckSubterm W target term)
    (impossible : ∀ frame captures type, ¬ Derives W frame (.infer .full captures target type)) :
    ∀ frame captures type, ¬ Derives W frame (.infer .full captures term type) := by
  induction occurrence with
  | refl => exact impossible
  | appFunction node _ ih =>
    intro frame captures type checked
    cases checked <;> simp_all
  | appArgument node _ ih =>
    intro frame captures type checked
    cases checked <;> simp_all
  | lamDomain node _ ih =>
    intro frame captures type checked
    cases checked <;> simp_all
  | lamBody node _ ih =>
    intro frame captures type checked
    cases checked <;> simp_all
  | piDomain node _ ih =>
    intro frame captures type checked
    cases checked <;> simp_all
  | piBody node _ ih =>
    intro frame captures type checked
    cases checked <;> simp_all

/-- A rule containing an application of a sort-typed constant in its checked syntax has no full-check template, even if its untyped evaluation can reduce. -/
theorem no_rule_template_of_sort_application
    {W parameters rule term function argument handle levels declaration sortLevel}
    (occurrence : FullCheckSubterm W term rule)
    (application : W.node term = some (.App function argument))
    (node : W.node function = some (.Const handle levels))
    (declared : W.decl handle = some declaration)
    (signature : W.node declaration.ty = some (.Sort sortLevel)) :
    ¬ FullCheckTemplate W parameters rule := by
  rintro ⟨frame, type, _, checked⟩
  exact occurrence.untypable
    (sort_constant_application_untypable application node declared signature) frame _ type checked

end Kernel.Proof.Inductive
