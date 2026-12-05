module

public import SessionTheory.RawTrees

@[expose] public section

/-!
# Decoded trees with typed declaration heads

A decoded tree keeps structural universe trees and reads each constant and projection owner through a
head reading supplied by the instance: structural names in the session, occurrence-resolved heads in
the module milestone.
-/

namespace Leap.SessionTheory

open Leap.EndStatement Metalean

set_option autoImplicit false

/-- A closed tree with declaration heads of type `Hd`. -/
inductive DExpr (Hd : Type) where
  | bound (idx : Nat)
  | sort (u : RawUniv)
  | const (hd : Hd) (us : List RawUniv)
  | app (f a : DExpr Hd)
  | lam (ty body : DExpr Hd)
  | pi (ty body : DExpr Hd)
  | letE (ty val body : DExpr Hd)
  | proj (owner : Hd) (idx : Nat) (struct : DExpr Hd)
  | natLit (n : Nat)
  | strLit (s : String)
deriving DecidableEq

namespace DExpr

variable {Hd : Type}

/-- The head and arguments of an application spine. -/
def spine : DExpr Hd → DExpr Hd × List (DExpr Hd)
  | .app f a => let (h, xs) := spine f; (h, xs ++ [a])
  | e => (e, List.nil)

/-- Lift the loose bound indices at or above `cutoff` by `amount`. -/
def lift (amount cutoff : Nat) : DExpr Hd → DExpr Hd
  | .bound i => .bound (if i < cutoff then i else i + amount)
  | .sort u => .sort u
  | .const hd us => .const hd us
  | .app f a => .app (lift amount cutoff f) (lift amount cutoff a)
  | .lam t b => .lam (lift amount cutoff t) (lift amount (cutoff + 1) b)
  | .pi t b => .pi (lift amount cutoff t) (lift amount (cutoff + 1) b)
  | .letE t v b => .letE (lift amount cutoff t) (lift amount cutoff v) (lift amount (cutoff + 1) b)
  | .proj o i s => .proj o i (lift amount cutoff s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

/-- Substitute `v` for the loose bound variable `d`. -/
def instAt (v : DExpr Hd) : Nat → DExpr Hd → DExpr Hd
  | d, .bound i => if i < d then .bound i else if i = d then lift d 0 v else .bound (i - 1)
  | _, .sort u => .sort u
  | _, .const hd us => .const hd us
  | d, .app f a => .app (instAt v d f) (instAt v d a)
  | d, .lam t b => .lam (instAt v d t) (instAt v (d + 1) b)
  | d, .pi t b => .pi (instAt v d t) (instAt v (d + 1) b)
  | d, .letE t w b => .letE (instAt v d t) (instAt v d w) (instAt v (d + 1) b)
  | d, .proj o i s => .proj o i (instAt v d s)
  | _, .natLit n => .natLit n
  | _, .strLit s => .strLit s

/-- Substitute the universe levels `us` for the parameters `ps`. -/
def instLevels (ps : List Lean.Name) (us : List RawUniv) : DExpr Hd → DExpr Hd
  | .bound i => .bound i
  | .sort u => .sort (rawUnivSubst ps us u)
  | .const hd ls => .const hd (ls.map (rawUnivSubst ps us))
  | .app f a => .app (instLevels ps us f) (instLevels ps us a)
  | .lam t b => .lam (instLevels ps us t) (instLevels ps us b)
  | .pi t b => .pi (instLevels ps us t) (instLevels ps us b)
  | .letE t v b => .letE (instLevels ps us t) (instLevels ps us v) (instLevels ps us b)
  | .proj o i s => .proj o i (instLevels ps us s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

/-- Some loose bound variable refers to a context position satisfying `S` (position 0 is the
innermost enclosing binder). -/
def refs (S : Nat → Bool) : Nat → DExpr Hd → Bool
  | d, .bound i => decide (d ≤ i) && S (i - d)
  | d, .app f a => refs S d f || refs S d a
  | d, .lam t b | d, .pi t b => refs S d t || refs S (d + 1) b
  | d, .letE t v b => refs S d t || refs S d v || refs S (d + 1) b
  | d, .proj _ _ s => refs S d s
  | _, _ => false

/-- The literal Π domains of the first `n` binders, each in the context of the earlier ones. -/
def piDomains : Nat → DExpr Hd → Option (List (DExpr Hd))
  | 0, _ => some List.nil
  | n + 1, .pi A B => (piDomains n B).map (A :: ·)
  | _ + 1, _ => none

end DExpr

/-- A structural raw tree as a decoded tree with structural names as heads. -/
def DExpr.ofRaw : RawExpr → DExpr Lean.Name
  | .bound i => .bound i
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (ofRaw f) (ofRaw a)
  | .lam t b => .lam (ofRaw t) (ofRaw b)
  | .pi t b => .pi (ofRaw t) (ofRaw b)
  | .letE t v b => .letE (ofRaw t) (ofRaw v) (ofRaw b)
  | .proj o i s => .proj o i (ofRaw s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

variable {H : Type} (index : H → Nat)

/-- Decoding of a closed node cell, reading constants and projection owners through `head`. -/
inductive DExprDenotes {Hd : Type} (head : H → Hd → Prop) (c : Cells H) : H → DExpr Hd → Prop where
  | bound {e i} : c.node (index e) = some (.bound i) → DExprDenotes head c e (.bound i)
  | sort {e l u} : c.node (index e) = some (.sort l) → RawUnivTreeDenotes index c l u →
      DExprDenotes head c e (.sort u)
  | const {e n us hd rus} : c.node (index e) = some (.const n us) → head n hd →
      List.Forall₂ (RawUnivTreeDenotes index c) us rus → DExprDenotes head c e (.const hd rus)
  | app {e f a df da} : c.node (index e) = some (.app f a) → DExprDenotes head c f df →
      DExprDenotes head c a da → DExprDenotes head c e (.app df da)
  | lam {e t b dt db} : c.node (index e) = some (.lam t b) → DExprDenotes head c t dt →
      DExprDenotes head c b db → DExprDenotes head c e (.lam dt db)
  | pi {e t b dt db} : c.node (index e) = some (.pi t b) → DExprDenotes head c t dt →
      DExprDenotes head c b db → DExprDenotes head c e (.pi dt db)
  | letE {e t v b dt dv db} : c.node (index e) = some (.letE t v b) → DExprDenotes head c t dt →
      DExprDenotes head c v dv → DExprDenotes head c b db → DExprDenotes head c e (.letE dt dv db)
  | proj {e o i s hd ds} : c.node (index e) = some (.proj o i s) → head o hd → DExprDenotes head c s ds →
      DExprDenotes head c e (.proj hd i ds)
  | natLit {e k} : c.node (index e) = some (.natLit k) → DExprDenotes head c e (.natLit k)
  | strLit {e s} : c.node (index e) = some (.strLit s) → DExprDenotes head c e (.strLit s)

/-- The decoded trees of a list of handles, when every handle decodes. -/
noncomputable def decodeTrees {Hd : Type} (head : H → Hd → Prop) (c : Cells H) (hs : List H) :
    Option (List (DExpr Hd)) :=
  open Classical in
  if h : ∃ ds, List.Forall₂ (DExprDenotes index head c) hs ds then some h.choose else none

/-- Two universe trees decode over the parameters `ps` to levels with equal evaluations. -/
def UnivAtLevels (ps : List Lean.Name) (u u' : RawUniv) : Prop :=
  ∃ l, rawUnivToLevel ps u = some l ∧ rawUnivToLevel ps u' = some l

/-- Two decoded trees agree structurally, with universe trees compared by `UnivAtLevels`. -/
inductive DExprAtLevels {Hd : Type} (ps : List Lean.Name) : DExpr Hd → DExpr Hd → Prop where
  | bound {i} : DExprAtLevels ps (.bound i) (.bound i)
  | sort {u u'} : UnivAtLevels ps u u' → DExprAtLevels ps (.sort u) (.sort u')
  | const {hd us us'} : List.Forall₂ (UnivAtLevels ps) us us' → DExprAtLevels ps (.const hd us) (.const hd us')
  | app {f a f' a'} : DExprAtLevels ps f f' → DExprAtLevels ps a a' → DExprAtLevels ps (.app f a) (.app f' a')
  | lam {t b t' b'} : DExprAtLevels ps t t' → DExprAtLevels ps b b' → DExprAtLevels ps (.lam t b) (.lam t' b')
  | pi {t b t' b'} : DExprAtLevels ps t t' → DExprAtLevels ps b b' → DExprAtLevels ps (.pi t b) (.pi t' b')
  | letE {t v b t' v' b'} : DExprAtLevels ps t t' → DExprAtLevels ps v v' → DExprAtLevels ps b b' →
      DExprAtLevels ps (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} : DExprAtLevels ps s s' → DExprAtLevels ps (.proj o i s) (.proj o i s')
  | natLit {n} : DExprAtLevels ps (.natLit n) (.natLit n)
  | strLit {s} : DExprAtLevels ps (.strLit s) (.strLit s)

/-- The decoding succeeds and agrees with `ys` in length and pointwise up to universe evaluation
over `ps`. -/
def TreesAtLevelsEq {Hd : Type} (ps : List Lean.Name) (xs : Option (List (DExpr Hd))) (ys : List (DExpr Hd)) :
    Prop :=
  ∃ zs, xs = some zs ∧ List.Forall₂ (DExprAtLevels ps) zs ys

/-- The expected IH domain and index trees of every selected field, by expanded member, constructor
and induction hypothesis. -/
structure SourcePresentation (Hd : Type) where
  domains : Nat → Nat → Nat → List (DExpr Hd)
  indices : Nat → Nat → Nat → List (DExpr Hd)

/-- The session decoder reads structural names: a structural raw decoding is a decoding with
structural name heads. -/
theorem DExprDenotes.ofRaw {c : Cells H} {e : H} {r : RawExpr} (h : RawExprTreeDenotes index c e r) :
    DExprDenotes index (NameDenotes index c.key) c e (DExpr.ofRaw r) := by
  induction h with
  | bound hn => exact .bound hn
  | sort hn hu => exact .sort hn hu
  | const hn hname hus => exact .const hn hname hus
  | app hn _ _ ih1 ih2 => exact .app hn ih1 ih2
  | lam hn _ _ ih1 ih2 => exact .lam hn ih1 ih2
  | pi hn _ _ ih1 ih2 => exact .pi hn ih1 ih2
  | letE hn _ _ _ ih1 ih2 ih3 => exact .letE hn ih1 ih2 ih3
  | proj hn hname _ ih => exact .proj hn hname ih
  | natLit hn => exact .natLit hn
  | strLit hn => exact .strLit hn

end Leap.SessionTheory
