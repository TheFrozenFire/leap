module

public import Model.Module.Rename

/-!
# Dependency-closed restriction of `RowsOf` and predecessor folding (`stateful-layer-end.md` §2.5)

Specializes M6a's `rowsOf_rename` at `φ = Renaming.id` to obtain `rowsOf_restrict`, defines
`DepClosedSublist` for dependency-closed entry sublists of a checked history `es`, and folds
`extendPred` over any `DepClosedSublist` using `Inv.checks` directly at `ν = Renaming.id`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value Leap.EndStatement

/-- Proof idea: `Renaming.id.f` is the identity, so every `RecStable` equation holds by `rfl`. -/
theorem recStable_id (rs : List Row) : RecStable Renaming.id rs := by
  sorry

/-! ### `rowsOf_restrict` (`φ = Renaming.id` specialization of `rowsOf_rename`) -/

/-- `RowsOf` restricts from `before` to any `before'` whose `logical` rows contain
`cone sp before d rs`, keeping `rs` fresh and avoiding duplicate non-type quotient rows.
Proof idea: apply `rowsOf_rename` at `φ = Renaming.id` and simplify with `Decl.rename_id`,
`Row.rename_id`, and `recStable_id`. -/
theorem rowsOf_restrict {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs)
    (hcone : ∀ r ∈ cone sp before d rs, r ∈ logical before')
    (hnd : (rs.map (·.name)).Nodup)
    (hfresh : ∀ r ∈ rs, FreshName before' r.name)
    (hSafeRes : ∀ r ∈ allRows before, r.name ∈ reservedPrereqNames →
      r.unsafeFlag = false ∧ r.partialFlag = false)
    (hquot : ∀ r ∈ rs, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
      ¬ ∃ r' ∈ logical before', ∃ eq', r'.kind = .quotient qk fam eq') :
    RowsOf before' d rs := by
  sorry

/-- `Checks` transfers across any `before'` whose cone contains `cone sp before d rs`.
Proof idea: weaken `Hosts P ν (cone sp before' d rs)` to `Hosts P ν (cone sp before d rs)`. -/
theorem checks_restrict {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row}
    (hchk : Checks sp before d rs)
    (hsub : ∀ r ∈ cone sp before d rs, r ∈ cone sp before' d rs) :
    Checks sp before' d rs := by
  sorry

/-! ### Dependency-closed entry sublists -/

/-- `es'` is a dependency-closed sublist of `es`, witnessed by a strictly increasing index
embedding `idx : Fin es'.length → Fin es.length` whose every entry `es'[r] = es[idx r]` has its
entire `cone` in `es.take (idx r)` already present in `logical (es'.take r)`. -/
structure DepClosedSublist (es es' : List Entry) : Type where
  idx : Fin es'.length → Fin es.length
  strictMono : StrictMono idx
  entryEq : ∀ r : Fin es'.length, es'[r] = es[idx r]
  coneIn : ∀ r : Fin es'.length,
    let e := es'[r]
    ∀ row ∈ cone e.spelled (es.take (idx r).val) e.decl e.rows, row ∈ logical (es'.take r.val)

/-- Every row of `allRows (es'.take r)` belongs to `allRows (es.take (hsub.idx r))`.
Proof idea: for any `j < r`, `hsub.strictMono` gives `hsub.idx j < hsub.idx r` and `hsub.entryEq`
equates `es'[j] = es[hsub.idx j]`. -/
theorem DepClosedSublist.allRows_take_subset {es es' : List Entry}
    (hsub : DepClosedSublist es es') (r : Fin es'.length) :
    ∀ row ∈ allRows (es'.take r.val), row ∈ allRows (es.take (hsub.idx r).val) := by
  sorry

/-- Every row of `logical (es'.take r)` belongs to `logical (es.take (hsub.idx r))`.
Proof idea: same as `allRows_take_subset`, filtering safe rows. -/
theorem DepClosedSublist.logical_take_subset {es es' : List Entry}
    (hsub : DepClosedSublist es es') (r : Fin es'.length) :
    ∀ row ∈ logical (es'.take r.val), row ∈ logical (es.take (hsub.idx r).val) := by
  sorry

/-- `RowsOf` holds at every position `r` of a dependency-closed sublist `es'` of an invariant
state `⟨es, [], false⟩`.
Proof idea: apply `rowsOf_restrict` to `h.rows (hsub.idx r)`: `hcone` is `hsub.coneIn r`,
`hfresh` and `hquot` weaken along `allRows_take_subset`/`logical_take_subset`, `hnd` comes from
`RowsOf`, and `hSafeRes` comes from `inv_safe_reserved_prereqs`. -/
theorem rowsOf_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (r : Fin es'.length) :
    RowsOf (es'.take r.val) (es'[r]).decl (es'[r]).rows := by
  sorry

/-- `CheckEv` holds at every checked position `r` of a dependency-closed sublist `es'`, for any
predecessor `P` with `P.rows = logical (es'.take r)`.
Proof idea: instantiate `h.checks (hsub.idx r)` at `P` and `ν = Renaming.id`, discharging `Hosts`
from `hP` + `hsub.coneIn r` and `RecStable` from `recStable_id`, then simplify with
`Decl.rename_id` and `Row.rename_id`. -/
theorem checkEv_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (r : Fin es'.length) (hck : (es'[r]).checked = true)
    (P : Pred) (hP : P.rows = logical (es'.take r.val)) :
    Nonempty (CheckEv P (es'[r]).decl (es'[r]).rows) := by
  sorry

/-- Folding `extendPred` over a checked `DepClosedSublist` produces a well-formed `Pred` denoting
`logical es'`.
Proof idea: induction on `j ≤ es'.length` using `Pred.seed`, `rowsOf_of_depClosedSublist`,
`checkEv_of_depClosedSublist`, and `extendPred_rows`. -/
theorem pred_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (hck : ∀ e ∈ es', e.checked = true) :
    ∃ P : Pred, P.rows = logical es' := by
  sorry



/-- For a dependency-closed sublist `es'` of an invariant history `es`, every row in
`cone e.spelled (es.take (hsub.idx r)) e.decl e.rows` also belongs to
`cone e.spelled (es'.take r) e.decl e.rows`.
Proof idea: induction along `cone` in `es.take (hsub.idx r)`; every visited row lies in
`logical (es'.take r)` by `hsub.coneIn r`, and whole-entry inclusion + unique names (`FreshName`)
gives `indBlockSiblings (es.take (hsub.idx r)) row.name ⊆ indBlockSiblings (es'.take r) row.name`. -/
theorem cone_subset_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (r : Fin es'.length) :
    let e := es'[r]
    ∀ row ∈ cone e.spelled (es.take (hsub.idx r).val) e.decl e.rows,
      row ∈ cone e.spelled (es'.take r.val) e.decl e.rows := by
  sorry

/-- A dependency-closed sublist `es'` of an invariant state `⟨es, [], false⟩` itself satisfies
`Model.Inv ⟨es', [], false⟩`.
Proof idea: `rows` from `rowsOf_of_depClosedSublist`, `checks` from `checks_restrict` +
`cone_subset_of_depClosedSublist`, `spelled` inherited from `h.spelled`, `marks` trivial. -/
theorem inv_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es') :
    Inv ⟨es', List.nil, false⟩ := by
  sorry

end Model
