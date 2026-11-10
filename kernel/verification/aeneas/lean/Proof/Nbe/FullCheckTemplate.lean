import Proof.Nbe.Cache

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A declaration's generic source check under the identity root environment, at its own universe parameters. The source frame retains the formal locals of the actual check; binder inference in the derivation uses fresh rigid variables, independently of later runtime captures. -/
def FullCheckTemplate (W : World) (parameters : List ConLeche.Name) (term : U32) : Prop :=
  ∃ frame type, frame.params = parameters ∧
    Derives W frame (.infer .full (.mk id []) term type)

/-- A source full check replays when its world grows. -/
theorem FullCheckTemplate.replay {W W' parameters term}
    (template : FullCheckTemplate W parameters term) (growth : WorldExtends W W') (closed : W.Closed) :
    FullCheckTemplate W' parameters term := by
  obtain ⟨frame, type, params, check⟩ := template
  exact ⟨frame, type, params, growth.derives closed check⟩

/-- A stored application spine, retaining the source handle at its head. -/
inductive AppliedTerms (W : World) (head : U32) : List U32 → U32 → Prop
  | nil : AppliedTerms W head [] head
  | snoc {arguments function argument result} : AppliedTerms W head arguments function →
      W.node result = some (.App function argument) → AppliedTerms W head (arguments ++ [argument]) result

/-- Fully checking an application also fully checks its function, even when the codomain does not use the argument. -/
theorem Derives.infer_full_function {W frame captured term function argument type}
    (node : W.node term = some (.App function argument))
    (checked : Derives W frame (.infer .full captured term type)) :
    ∃ functionType, Derives W frame (.infer .full captured function functionType) := by
  cases checked <;> simp_all
  all_goals exact ⟨_, by assumption⟩

/-- The full inference performed on a computation rule applied to formal parameters and fields contains the full check of the original RHS. The resulting template refers to the stored RHS rather than the temporary application nodes. -/
theorem AppliedTerms.infer_full_head {W head arguments term frame captured type}
    (applied : AppliedTerms W head arguments term)
    (checked : Derives W frame (.infer .full captured term type)) :
    ∃ headType, Derives W frame (.infer .full captured head headType) := by
  induction applied generalizing type with
  | nil => exact ⟨type, checked⟩
  | snoc previous node ih =>
    obtain ⟨functionType, checkFunction⟩ := checked.infer_full_function node
    exact ih checkFunction

/-- Applied rule checking supplies a generic full-check template of the original rule. -/
theorem FullCheckTemplate.of_applied {W head arguments term frame parameters type}
    (applied : AppliedTerms W head arguments term) (params : frame.params = parameters)
    (checked : Derives W frame (.infer .full (.mk id []) term type)) :
    FullCheckTemplate W parameters head := by
  obtain ⟨headType, checkHead⟩ := applied.infer_full_head checked
  exact ⟨frame, headType, params, checkHead⟩

end Kernel.Proof.Nbe
