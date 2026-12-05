module

public import SessionTheory.Interface
public import SessionTheory.Inductive.SubmittedAt
public import SessionTheory.Inductive.GeneratedAt

@[expose] public section

/-!
# The certified block step

The step of a safe inductive block with its readings given per read site: the role placements, the
predecessor tables of the former and constructor signatures and of discovery with their family tests,
the typed head of discovery and its catalogue rows, the tables of the installed recursor rows and
rules, and the head and recursor readings of each rule. Its stage readings are certified, and every
generated rule is bound to one source presentation of the block. At the session's readings it gives
the signed step.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- The readings of a block step at its read sites. -/
structure BlockReads (H : Type) (W₀ W₁ : TWorld) (Hd : Type) where
  /-- The placement of each role ordinal. -/
  occ : Nat → Placement
  /-- The predecessor table of each former signature. -/
  formerB : Nat → BindingTable H W₀.E W₀.pre
  /-- The predecessor table of each constructor signature, by former and constructor. -/
  ctorB : Nat → Nat → BindingTable H W₀.E W₀.pre
  /-- The family test and family spelling of each constructor signature's site. -/
  ctorFam : Nat → Nat → H → Nat → Prop
  ctorSpell : Nat → Nat → Lean.Name → Nat → Prop
  /-- The predecessor table, family test and family spelling of discovery. -/
  discB : BindingTable H W₀.E W₀.pre
  discFam : H → Nat → Prop
  discSpell : Lean.Name → Nat → Prop
  /-- The typed head of discovery, the private family of each allocation ordinal, and the predecessor
  rows with their head readings. -/
  discHead : H → Hd → Prop
  privAt : Nat → Hd
  rowAt : Placement → Option (PlacedRow H)
  rowHead : PlacedRow H → H → Hd → Prop
  /-- The table of the recursor row of member `m` (`none`) and of its rule `c` (`some c`). -/
  outAt : Nat → Option Nat → BindingTable H W₁.E W₁.pre
  /-- The head reading and the recursor reading of rule `c` of member `m`. -/
  head : Nat → Nat → H → Hd → Prop
  recHead : Nat → Nat → H → Nat → Prop
  /-- The block's source presentations, given index arities and field counts. -/
  presented : (Nat → Nat) → (Nat → Nat → Nat) → SourcePresentation Hd → Prop

/-- The certified step of a safe inductive block record at the readings `R`. -/
noncomputable def StepBlockC (fullInd : Bool) {W₀ W₁ : TWorld} {Hd : Type} (R : BlockReads H W₀ W₁ Hd)
    (before after : Cells H) (installed : List (H × RowView H)) (params : Nat)
    (types : List (SubmittedFormer H)) : Prop :=
  let count (ts : List (SubmittedFormer H)) := ts.foldl (fun k t => k + t.constructors.length) 0
  let m := types.length
  let total := count types
  ∃ (ι : IndSig) (I : Inductive W₀.ζ ι) (hζ : W₁.ζ = W₀.ζ.snoc (.inductive ι))
    (_ : HEq W₁.E (W₀.E.snoc (.inductive I)))
    (decor : IndBlockDecor (W₀.E.snoc (.inductive I)) .here) (ext : W₀.E.as ⟶ W₁.E.as),
    InductiveBlockWF W₀.E I ∧ HEq (Env.Prefix.step (E₁ := W₀.E) (entry := .inductive I) .refl) ext ∧
    let η : Head W₁.ζ (.inductive ι) := hζ ▸ Head.here
    let formers := (List.finRange ι.nsorts).map fun s => (R.occ s.val, RoleCoord.ind η s)
    let ctors := (List.finRange ι.nsorts).flatMap fun s =>
      (List.finRange (ι.nctors s)).map fun c =>
        (R.occ (m + count (types.take s.val) + c.val), RoleCoord.ctor η s c)
    let primary := (List.finRange ι.nsorts).map fun s =>
      (R.occ (m + total + s.val), RoleCoord.recr η (.inl s))
    let aux := (List.finRange ι.nnested).map fun a =>
      (R.occ (m + total + m + a.val), RoleCoord.recr η (.inr a))
    BindingsExtendT W₀ W₁ ext (formers ++ ctors ++ primary ++ aux) ∧
    ∃ Bsite : Nat → Option Nat →
        BindingTable H (W₀.E.snoc (.inductive I)) (Env.Prefix.trans W₀.pre (Env.Prefix.step .refl)),
      (∀ k oc, HEq (R.outAt k oc) (Bsite k oc) ∧ (Bsite k oc).indDecor .here = some decor) ∧
      (if fullInd then
        ∃ pres, R.presented (memberArity ι) (memberFields ι) pres ∧
          SubmittedIndCorrespAt index W₀.E W₀.pre I decor R.occ params types before R.formerB R.ctorB
            R.ctorFam R.ctorSpell R.discB R.discFam R.discSpell R.discHead R.privAt R.rowAt R.rowHead ∧
          GeneratedRecCorrespAt index W₀.E W₀.pre I Bsite decor params types before installed after
            R.head R.recHead pres
       else PositionalIndCorrespAt index W₀.E I Bsite decor params types before installed after)

/-- The session's readings of a block record: one predecessor table at the record's submission cells,
the completed table after it, structural heads, the `_aux_k` private families, and the cut's rows. -/
noncomputable def sessionReads (h : Cut H) (q : RecordView H) (params : Nat) (types : List (SubmittedFormer H))
    (W₀ W₁ : TWorld) : BlockReads H W₀ W₁ Lean.Name where
  occ i := ⟨q.epoch, q.eventIdx, i⟩
  formerB _ := W₀.pub index h q.before
  ctorB _ _ := W₀.pub index h q.before
  ctorFam _ _ := sessionFam index q.before types
  ctorSpell _ _ := sessionSpell index q.before types
  discB := W₀.pub index h q.before
  discFam := sessionFam index q.before types
  discSpell := sessionSpell index q.before types
  discHead := NameDenotes index q.before.key
  privAt := auxSpelling
  rowAt := rowsAt index h
  rowHead r := NameDenotes index r.cells.key
  outAt _ _ := W₁.pub index (h.snoc q) q.after
  head _ _ := NameDenotes index q.after.key
  recHead := sessionRecHead index q.after q.rows types
  presented arity nf pres := SessionPresentation index h (W₀.pub index h q.before) q.before params types arity nf pres

/-- The certified step at the session's readings gives the signed step. -/
theorem StepBlockC.session {fullInd : Bool} {h : Cut H} {q : RecordView H} {params : Nat}
    {types : List (SubmittedFormer H)} {W₀ W₁ : TWorld}
    (hs : StepBlockC index fullInd (sessionReads index h q params types W₀ W₁) q.before q.after q.rows params
      types) :
    StepBlock index fullInd h q params types W₀ W₁ := by
  obtain ⟨ι, I, hζ, hE, decor, ext, hwf, hext, hbind, Bsite, hB, harm⟩ := hs
  have hconst : Bsite = fun _ _ => Bsite 0 none := by
    funext k oc
    exact eq_of_heq ((hB k oc).1.symm.trans (hB 0 none).1)
  rw [hconst] at harm
  refine ⟨ι, I, hζ, hE, decor, ext, hwf, hext, hbind, Bsite 0 none, (hB 0 none).1, (hB 0 none).2, ?_⟩
  cases fullInd with
  | true =>
    obtain ⟨pres, hp, hsub, hgen⟩ := harm
    exact ⟨pres, hp, hsub.session index, hgen.session index⟩
  | false => exact harm.session index

end Leap.SessionTheory
