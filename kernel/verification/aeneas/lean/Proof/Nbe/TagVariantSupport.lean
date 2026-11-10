import Proof.Nbe.TagVariant
import Proof.Nbe.PrefixCodeBE

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Rigid-variable bounds for the components of a tag variant. -/
def TagKind.Below (depth : Nat) : (kind : TagKind) → kind.Code → Prop
  | .val => CVal.Below depth
  | .head => CHead.Below depth
  | .spine => CElim.BelowAll depth
  | .env => CEnv.Below depth
  | .cells => CEnv.BelowCells depth

/-- Rigid-variable freshness for the components of a tag variant. -/
def TagKind.Fresh (level : Nat) : (kind : TagKind) → kind.Code → Prop
  | .val => CVal.Fresh level
  | .head => CHead.Fresh level
  | .spine => CElim.FreshAll level
  | .env => CEnv.Fresh level
  | .cells => CEnv.FreshCells level

/-- Local-declaration support for the components of a tag variant. -/
def TagKind.LocalPrefix (W : World) (count : Nat) : (kind : TagKind) → kind.Code → Prop
  | .val => CVal.LocalPrefix W count
  | .head => CHead.LocalPrefix W count
  | .spine => CElim.LocalPrefixAll W count
  | .env => CEnv.LocalPrefix W count
  | .cells => CEnv.LocalPrefixCells W count

/-- Class variation preserves every rigid-variable bound. -/
theorem TagRel.below_iff {fits kind left right} (variant : TagRel fits kind left right) (depth : Nat) :
    TagKind.Below depth kind left ↔ TagKind.Below depth kind right := by
  induction variant <;> simp_all only [TagKind.Below, CVal.Below, CHead.Below,
    CElim.BelowAll, CEnv.Below, CEnv.BelowCells]

/-- Class variation preserves rigid-variable freshness, including in head types. -/
theorem TagRel.fresh_iff {fits kind left right} (variant : TagRel fits kind left right) (level : Nat) :
    TagKind.Fresh level kind left ↔ TagKind.Fresh level kind right := by
  induction variant <;> simp_all only [TagKind.Fresh, CVal.Fresh, CHead.Fresh,
    CElim.FreshAll, CEnv.Fresh, CEnv.FreshCells]

/-- Class variation preserves local-declaration support, including in stored closures. -/
theorem TagRel.localPrefix_iff {fits kind left right} (variant : TagRel fits kind left right)
    (W : World) (count : Nat) :
    TagKind.LocalPrefix W count kind left ↔ TagKind.LocalPrefix W count kind right := by
  induction variant <;> simp_all only [TagKind.LocalPrefix, CVal.LocalPrefix, CHead.LocalPrefix,
    CElim.LocalPrefixAll, CEnv.LocalPrefix, CEnv.LocalPrefixCells]

/-- World extension preserves every fitting tag in either code. -/
theorem TagRel.replay {W W' kind left right} (growth : WorldExtends W W')
    (variant : TagRel W.ClassFits kind left right) : TagRel W'.ClassFits kind left right :=
  variant.mono (fun _ _ fitting => growth.classFits fitting)

/-- Appending related elimination lists preserves structural tag variation. -/
theorem CElim.TagVariants.append {fits left right tail tail'}
    (initial : CElim.TagVariants fits left right) (suffix : CElim.TagVariants fits tail tail') :
    CElim.TagVariants fits (left ++ tail) (right ++ tail') := by
  induction left generalizing right with
  | nil => cases initial; exact suffix
  | cons elim rest ih =>
    cases initial with
    | app values remaining => exact .app values (ih remaining)
    | proj remaining => exact .proj (ih remaining)

private theorem cells_fitting {fits} : ∀ cells : List (Option CVal),
    (∀ (index : Nat) (value : CVal), cells[index]? = some (some value) → TagsFit fits value) →
    TagRel fits .cells cells cells
  | [], _ => .cellsNil
  | none :: rest, fitting => .none (cells_fitting rest (by
      intro index value present
      exact fitting (index + 1) value (by simpa using present)))
  | some value :: rest, fitting => .some (fitting 0 value rfl) (cells_fitting rest (by
      intro index value present
      exact fitting (index + 1) value (by simpa using present)))

private def HeadTagFits (fits : U32 → nbe.Class → Prop) : CHead → Prop
  | .const handle _ tag => fits handle tag
  | _ => True

private def ReadTagFit (fits : U32 → nbe.Class → Prop) : (kind : RKind) → kind.Code → Prop
  | .val, value => TagsFit fits value
  | .head, head => HeadTagFits fits head → CHead.TagVariant fits head head
  | .elim, elim => CElim.TagVariants fits [elim] [elim]
  | .spine, spine => CElim.TagVariants fits spine spine
  | .env, captured => CEnv.TagVariant fits captured captured

/-- Fitting runtime constant heads certify all tags recursively reachable from a readable value or environment. Bare head readings retain an explicit admissibility premise. -/
private theorem Reads.tag_fitting {R fits kind handle code}
    (classes : ∀ value constant levels tag spine,
      R.slotVal value = some (.Neutral (.Const constant levels tag) spine) → fits constant tag)
    (reading : Reads R kind handle code) : ReadTagFit fits kind code := by
  induction reading with
  | neutral stored head spine ihHead ihSpine =>
    apply TagRel.neutral (ihHead ?_) ihSpine
    cases head <;> first | trivial | exact classes _ _ _ _ _ stored
  | lam _ _ ih => exact .lam ih
  | pi _ _ ih => exact .pi ih
  | lamType _ _ _ ihDom ihEnv => exact .lamType ihDom ihEnv
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | unused => exact .unused
  | rigid _ ih => exact fun _ => .rigid ih
  | loc _ _ ih => exact fun _ => .loc ih
  | const => exact fun fitting => .const fitting fitting
  | app _ ih => exact .app ih .nil
  | proj => exact .proj .nil
  | nil => exact .nil
  | snoc _ _ _ _ ihPrefix ihElim => exact CElim.TagVariants.append ihPrefix ihElim
  | root => exact .env .cellsNil
  | cons _ _ _ _ _ _ ihValue ihParent =>
    cases ihParent with
    | env cells => exact .env (.some ihValue cells)
  | frame _ _ _ _ _ _ _ occupied _ ih =>
    apply TagRel.env
    apply cells_fitting
    intro index value present
    obtain ⟨stored, located⟩ := Option.isSome_iff_exists.mp (occupied index value present)
    exact ih index value present stored located

/-- A readable value with fitting runtime heads has fitting tags at every nested occurrence. -/
theorem ReadsVal.tagsFit {R fits handle code}
    (classes : ∀ value constant levels tag spine,
      R.slotVal value = some (.Neutral (.Const constant levels tag) spine) → fits constant tag)
    (reading : ReadsVal R handle code) : TagsFit fits code := reading.tag_fitting classes

end Kernel.Proof.Nbe
