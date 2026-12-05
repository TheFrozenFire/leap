module

public import SessionTheory.Inductive.Generate

@[expose] public section

/-!
# Source-anchored induction-hypothesis trees

The IH domain and index trees of each generated rule are compared with an independently computed
source presentation: the trees decoded from the rule's cells must agree with the presentation
structurally, with universe trees compared by their evaluation over the rule's ordered universe
parameters.
-/

namespace Leap.SessionTheory

open Leap.EndStatement Metalean

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- The structural trees of a list of handles in the given cells, when every handle decodes. -/
noncomputable def decodePostTrees (c : Cells H) (hs : List H) : Option (List RawExpr) :=
  open Classical in
  if h : ∃ rs, List.Forall₂ (RawExprTreeDenotes index c) hs rs then some h.choose else none

/-- Two universe trees decode over the parameters `ps` to levels with equal evaluations. -/
def UnivAtLevels (ps : List Lean.Name) (u u' : RawUniv) : Prop :=
  ∃ l, rawUnivToLevel ps u = some l ∧ rawUnivToLevel ps u' = some l

/-- Two raw trees agree structurally, with universe trees compared by `UnivAtLevels`. -/
inductive RawExprAtLevels (ps : List Lean.Name) : RawExpr → RawExpr → Prop where
  | bound {i} : RawExprAtLevels ps (.bound i) (.bound i)
  | sort {u u'} : UnivAtLevels ps u u' → RawExprAtLevels ps (.sort u) (.sort u')
  | const {n us us'} : List.Forall₂ (UnivAtLevels ps) us us' → RawExprAtLevels ps (.const n us) (.const n us')
  | app {f a f' a'} : RawExprAtLevels ps f f' → RawExprAtLevels ps a a' →
      RawExprAtLevels ps (.app f a) (.app f' a')
  | lam {t b t' b'} : RawExprAtLevels ps t t' → RawExprAtLevels ps b b' →
      RawExprAtLevels ps (.lam t b) (.lam t' b')
  | pi {t b t' b'} : RawExprAtLevels ps t t' → RawExprAtLevels ps b b' →
      RawExprAtLevels ps (.pi t b) (.pi t' b')
  | letE {t v b t' v' b'} : RawExprAtLevels ps t t' → RawExprAtLevels ps v v' → RawExprAtLevels ps b b' →
      RawExprAtLevels ps (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} : RawExprAtLevels ps s s' → RawExprAtLevels ps (.proj o i s) (.proj o i s')
  | natLit {n} : RawExprAtLevels ps (.natLit n) (.natLit n)
  | strLit {s} : RawExprAtLevels ps (.strLit s) (.strLit s)

/-- The decoding succeeds and agrees with `ys` in length and pointwise up to universe evaluation
over `ps`. -/
def TreesAtLevelsEq (ps : List Lean.Name) (xs : Option (List RawExpr)) (ys : List RawExpr) : Prop :=
  ∃ zs, xs = some zs ∧ List.Forall₂ (RawExprAtLevels ps) zs ys

/-- The expected IH domain and index trees of every selected field, by expanded member, constructor
and induction hypothesis. -/
structure SourcePresentation where
  domains : Nat → Nat → Nat → List RawExpr
  indices : Nat → Nat → Nat → List RawExpr

end Leap.SessionTheory
