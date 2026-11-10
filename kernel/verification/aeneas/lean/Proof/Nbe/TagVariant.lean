import Proof.Nbe.Code

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Structural components compared when only constant class tags may vary. -/
inductive TagKind where
  | val | head | spine | env | cells

def TagKind.Code : TagKind → Type
  | .val => CVal
  | .head => CHead
  | .spine => List CElim
  | .env => CEnv
  | .cells => List (Option CVal)

/-- Structural class-tag variation, parameterized by the admissibility predicate so judgments can use their world's `ClassFits`. All non-tag payloads agree exactly, and every constant tag on either side is admissible. Rigid and local head types agree exactly; their recursive premises only certify fitting tags in that fixed type. -/
inductive TagRel (fits : U32 → nbe.Class → Prop) :
    (kind : TagKind) → kind.Code → kind.Code → Prop where
  | neutral {h h' es es'} : TagRel fits .head h h' → TagRel fits .spine es es' →
      TagRel fits .val (.neutral h es) (.neutral h' es')
  | lam {dom body captured captured'} : TagRel fits .env captured captured' →
      TagRel fits .val (.lam dom captured body) (.lam dom captured' body)
  | pi {dom body captured captured'} : TagRel fits .env captured captured' →
      TagRel fits .val (.pi dom captured body) (.pi dom captured' body)
  | lamType {dom dom' captured captured' body} : TagRel fits .val dom dom' →
      TagRel fits .env captured captured' →
      TagRel fits .val (.lamType dom captured body) (.lamType dom' captured' body)
  | sort {level} : TagRel fits .val (.sort level) (.sort level)
  | nat {value} : TagRel fits .val (.nat value) (.nat value)
  | str {term} : TagRel fits .val (.str term) (.str term)
  | unused : TagRel fits .val .unused .unused
  | rigid {level type} : TagRel fits .val type type →
      TagRel fits .head (.rigid level type) (.rigid level type)
  | loc {id index type value} : TagRel fits .val type type →
      TagRel fits .head (.loc id index type value) (.loc id index type value)
  | const {handle levels tag tag'} : fits handle tag → fits handle tag' →
      TagRel fits .head (.const handle levels tag) (.const handle levels tag')
  | nil : TagRel fits .spine [] []
  | app {value value' rest rest'} : TagRel fits .val value value' →
      TagRel fits .spine rest rest' → TagRel fits .spine (.app value :: rest) (.app value' :: rest')
  | proj {handle field rest rest'} : TagRel fits .spine rest rest' →
      TagRel fits .spine (.proj handle field :: rest) (.proj handle field :: rest')
  | env {subst cells cells'} : TagRel fits .cells cells cells' →
      TagRel fits .env (.mk subst cells) (.mk subst cells')
  | cellsNil : TagRel fits .cells [] []
  | none {rest rest'} : TagRel fits .cells rest rest' →
      TagRel fits .cells (none :: rest) (none :: rest')
  | some {value value' rest rest'} : TagRel fits .val value value' →
      TagRel fits .cells rest rest' → TagRel fits .cells (some value :: rest) (some value' :: rest')

/-- Codes equal except for fitting constant-head class tags, including inside captured values and spine arguments. Rigid and local head types stay fixed. -/
abbrev TagVariant (fits : U32 → nbe.Class → Prop) (value value' : CVal) : Prop :=
  TagRel fits .val value value'

abbrev CHead.TagVariant (fits : U32 → nbe.Class → Prop) (head head' : CHead) : Prop :=
  TagRel fits .head head head'

abbrev CElim.TagVariants (fits : U32 → nbe.Class → Prop) (spine spine' : List CElim) : Prop :=
  TagRel fits .spine spine spine'

abbrev CEnv.TagVariant (fits : U32 → nbe.Class → Prop) (captured captured' : CEnv) : Prop :=
  TagRel fits .env captured captured'

/-- Every tag in a code fits the given predicate. Reflexivity is conditional on this admissibility. -/
abbrev TagsFit (fits : U32 → nbe.Class → Prop) (value : CVal) : Prop := TagVariant fits value value

/-- A rigid variable retains the full type code that keys its semantic identity. -/
theorem CHead.TagVariant.rigid_type_eq {fits level type type'}
    (variant : CHead.TagVariant fits (.rigid level type) (.rigid level type')) : type = type' := by
  cases variant
  rfl

/-- A recorded local head retains its exact stored type code. -/
theorem CHead.TagVariant.loc_type_eq {fits id index type type' value}
    (variant : CHead.TagVariant fits (.loc id index type value) (.loc id index type' value)) :
    type = type' := by
  cases variant
  rfl

/-- Structural tag variation is symmetric. -/
theorem TagRel.symm {fits kind left right} (variant : TagRel fits kind left right) :
    TagRel fits kind right left := by
  induction variant <;> constructor <;> assumption

/-- Structural tag variation is transitive without introducing any conversion derivation. -/
theorem TagRel.trans {fits kind left middle right} (first : TagRel fits kind left middle)
    (second : TagRel fits kind middle right) : TagRel fits kind left right := by
  induction first <;> cases second <;> constructor
  all_goals first | assumption | (apply_assumption; assumption)

/-- Each endpoint of a tag variant has fitting tags. -/
theorem TagRel.left {fits kind left right} (variant : TagRel fits kind left right) :
    TagRel fits kind left left := variant.trans variant.symm

theorem TagRel.right {fits kind left right} (variant : TagRel fits kind left right) :
    TagRel fits kind right right := variant.symm.trans variant

/-- Tag variants persist when every admissible class stays admissible. -/
theorem TagRel.mono {fits fits' kind left right}
    (preserved : ∀ handle tag, fits handle tag → fits' handle tag)
    (variant : TagRel fits kind left right) : TagRel fits' kind left right := by
  induction variant <;> constructor
  all_goals first | assumption | (apply preserved; assumption)

/-- Captured universe substitutions agree exactly across tag variation. -/
theorem CEnv.TagVariant.subst_eq {fits captured captured'} (variant : CEnv.TagVariant fits captured captured') :
    captured.subst = captured'.subst := by cases variant; rfl

/-- Extending related captures by related values preserves tag variation. -/
theorem CEnv.TagVariant.push {fits captured captured' value value'}
    (captures : CEnv.TagVariant fits captured captured') (values : Kernel.Proof.Nbe.TagVariant fits value value') :
    CEnv.TagVariant fits (captured.push value) (captured'.push value') := by
  cases captures with
  | env cells => exact .env (.some values cells)

end Kernel.Proof.Nbe
