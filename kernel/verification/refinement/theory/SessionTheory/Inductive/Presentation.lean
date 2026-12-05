module

public import SessionTheory.Inductive.IHWitness

@[expose] public section

/-!
# The session presentation of a block

The source presentation of a submitted block at the session's structural heads: the head tests read
the predecessor rows by structural name, and the presented bodies are the expanded constructor bodies
of the FIFO replacement run over the predecessor container catalogue.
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

/-- The session's head tests over the active expanded member names: membership by position, δ at the
safe definitions of the predecessor rows with their decoded parameter names and values, the canonical
gadgets, and literal support by the supporting names. -/
def SessionHeadTests (h : Cut H) (active : List Lean.Name) (T : HeadTests Lean.Name) : Prop :=
  (∀ nm, T.memberOf nm = active.idxOf? nm) ∧
  (∀ nm ps body, T.defs nm = some (ps, body) ↔
    ∃ r val hints raw, priorRowNamed index h nm = some r ∧ r.row.Safe ∧ r.row.kind = .definition val hints ∧
      List.Forall₂ (NameDenotes index r.cells.key) r.row.params ps ∧
      RawExprTreeDenotes index r.cells val raw ∧ body = DExpr.ofRaw raw) ∧
  (∀ nm, T.unary nm = true ↔ (nm = `outParam ∨ nm = `semiOutParam) ∧
    CanonicalGadgetRow index h nm fun pn => .lam (.sort (.param pn)) (.bound 0)) ∧
  (∀ nm, T.binary nm = true ↔ (nm = `optParam ∨ nm = `autoParam) ∧
    ∃ A, CanonicalGadgetRow index h nm fun pn => .lam (.sort (.param pn)) (.lam A (.bound 1))) ∧
  T.natSupportActive = natLiteralNames.any active.contains ∧
  T.strSupportActive = stringLiteralNames.any active.contains

/-- The source presentation of a submitted block with `np` parameters: the decoded universe and primary
names, the submitted constructor bodies below the parameters, the predecessor container catalogue, the
FIFO replacement run over private names fresh for the predecessor, and the field presentations of every
expanded member at the session's head tests, with index arities `arity` and field counts `nf`. -/
def SessionPresentation {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} (h : Cut H)
    (B₀ : BindingTable H E₀ pre₀) (before : Cells H) (np : Nat) (types : List (SubmittedFormer H))
    (arity : Nat → Nat) (nf : Nat → Nat → Nat) (pres : SourcePresentation Lean.Name) : Prop :=
  ∃ (universeNames primaryNames : List Lean.Name) (seeds : List DiscoverWorkItem)
    (containers : Lean.Name → Option PriorContainerSpec) (registry : List DiscoverAuxEntry)
    (priv : Nat → Lean.Name) (outss : List (List RawExpr)) (T : HeadTests Lean.Name),
    (∀ t ∈ types, List.Forall₂ (NameDenotes index before.key) t.sig.params universeNames) ∧
    List.Forall₂ (NameDenotes index before.key) (types.map (·.sig.name)) primaryNames ∧
    List.Forall₂ (fun (t : SubmittedFormer H) (item : DiscoverWorkItem) =>
      List.Forall₂ (fun (c : SubmittedCtor H) body => ∃ r, RawExprTreeDenotes index before c.sig.ty r ∧
        peelRawPis np r = some body) t.constructors item) types seeds ∧
    PriorContainerCatalogue index h B₀ before containers ∧
    (∀ a b, a < registry.length → b < registry.length → priv a = priv b → a = b) ∧
    (∀ a, a < registry.length →
      priv a ∉ primaryNames ∧ containers (priv a) = none ∧ priorRowNamed index h (priv a) = none) ∧
    ReplaceQueueRun containers primaryNames np priv (universeNames.map .param) List.nil seeds outss registry ∧
    SessionHeadTests index h (primaryNames ++ (List.range registry.length).map priv) T ∧
    SourceFieldPresentations T np (universeNames.map .param) arity nf (outss.map (·.map DExpr.ofRaw)) pres

end Leap.SessionTheory
