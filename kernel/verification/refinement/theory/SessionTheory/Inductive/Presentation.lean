module

public import SessionTheory.Inductive.IHWitness

@[expose] public section

/-!
# The session presentation of a block

The source presentation of a submitted block at the session's heads: the head tests read the
predecessor rows by structural name and the private families by their allocation ordinals, and the
presented bodies are the expanded constructor bodies of the block's discovery run.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

/-- Names whose rows support a natural-number literal. -/
def natLiteralNames : List Lean.Name := [`Nat, `Nat.zero, `Nat.succ]

/-- Names whose rows support a string literal. -/
def stringLiteralNames : List Lean.Name :=
  [`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons, `Nat, `Nat.zero, `Nat.succ]

/-- The sort of the block at expanded member `t`: the primary sorts, then the auxiliary sorts. -/
def memberSortAt (ι : IndSig) (t : Nat) : Option ι.SortIdx :=
  if hs : t < ι.nsorts then some (.inl ⟨t, hs⟩)
  else if ha : t - ι.nsorts < ι.nnested then some (.inr ⟨t - ι.nsorts, ha⟩) else none

/-- The index arity of expanded member `t`. -/
def memberArity (ι : IndSig) (t : Nat) : Nat :=
  match memberSortAt ι t with
  | some idx => ι.allNindices idx
  | none => 0

/-- The field count of constructor `c` of expanded member `t`. -/
def memberFields (ι : IndSig) (t c : Nat) : Nat :=
  match memberSortAt ι t with
  | some idx => if hc : c < ι.allNctors idx then ι.allCtorArity idx ⟨c, hc⟩ else 0
  | none => 0

variable {H : Type} (index : H → Nat)

/-- The predecessor row of a structural name. -/
noncomputable def priorRowNamed (h : Cut H) (nm : Lean.Name) : Option (PlacedRow H) :=
  (h.rows index).find? (·.name = nm)

/-- The predecessor row of `nm` is a safe definition with one universe parameter whose value decodes
to `v` at that parameter's name. -/
def CanonicalGadgetRow (h : Cut H) (nm : Lean.Name) (v : Lean.Name → RawExpr) : Prop :=
  ∃ r val hints p pn, priorRowNamed index h nm = some r ∧ r.row.Safe ∧ r.row.params = [p] ∧
    r.row.kind = .definition val hints ∧ NameDenotes index r.cells.key p pn ∧
    RawExprTreeDenotes index r.cells val (v pn)

/-- The session's head tests on the run `w`: a primary family head is its member, a private family of an
allocated ordinal the member after the primaries; δ at the safe definitions of the predecessor rows,
named by the head, with their decoded parameter names and values; the canonical gadgets; and literal
support by the supporting names. -/
def SessionHeadTests (h : Cut H) (w : DiscoveryAt SessionHead) (T : HeadTests SessionHead) : Prop :=
  (∀ n, T.memberOf (.name n) = w.primary.idxOf? (.name n)) ∧
  (∀ a, T.memberOf (.priv a) = if a < w.registry.length then some (w.primary.length + a) else none) ∧
  (∀ n ps body, T.defs (.name n) = some (ps, body) ↔
    ∃ r val hints, priorRowNamed index h n = some r ∧ r.row.Safe ∧ r.row.kind = .definition val hints ∧
      List.Forall₂ (NameDenotes index r.cells.key) r.row.params ps ∧
      DExprDenotes index (sessionHead index r.cells) r.cells val body) ∧
  (∀ a, T.defs (.priv a) = none) ∧
  (∀ n, T.unary (.name n) = true ↔ (n = `outParam ∨ n = `semiOutParam) ∧
    CanonicalGadgetRow index h n fun pn => .lam (.sort (.param pn)) (.bound 0)) ∧
  (∀ n, T.binary (.name n) = true ↔ (n = `optParam ∨ n = `autoParam) ∧
    ∃ A, CanonicalGadgetRow index h n fun pn => .lam (.sort (.param pn)) (.lam A (.bound 1))) ∧
  (∀ a, T.unary (.priv a) = false ∧ T.binary (.priv a) = false) ∧
  T.natSupportActive = natLiteralNames.any (fun n => decide (SessionHead.name n ∈ w.primary)) ∧
  T.strSupportActive = stringLiteralNames.any (fun n => decide (SessionHead.name n ∈ w.primary))

/-- The source presentation of a submitted block with `np` parameters on the run `w`: the decoded
universe names, and the field presentations of every expanded body of `w` at the session's head tests,
with index arities `arity` and field counts `nf`. -/
def SessionPresentation (h : Cut H) (before : Cells H) (np : Nat) (types : List (SubmittedFormer H))
    (w : DiscoveryAt SessionHead) (arity : Nat → Nat) (nf : Nat → Nat → Nat)
    (pres : SourcePresentation SessionHead) : Prop :=
  ∃ (universeNames : List Lean.Name) (T : HeadTests SessionHead),
    (∀ t ∈ types, List.Forall₂ (NameDenotes index before.key) t.sig.params universeNames) ∧
    SessionHeadTests index h w T ∧
    SourceFieldPresentations T np (universeNames.map .param) arity nf w.outss pres

end Leap.SessionTheory
