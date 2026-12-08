module

public import Model.Module.Rename

/-!
# Dependency-closed restriction of `RowsOf` and predecessor folding (`stateful-layer-end.md` §2.5)

Specializes M6a's `rowsOf_rename` at `φ = Renaming.id` to obtain `rowsOf_restrict`, defines
`DepClosedSublist` for dependency-closed entry sublists of a checked history `es`, drills
`cone_subset_of_depClosedSublist` via `cone_ind` + `indBlockSiblings_subset_of_depClosedSublist`,
and folds `extendPred` over any `DepClosedSublist` using `Inv.checks` directly at `ν = Renaming.id`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value Leap.EndStatement

/-- Proof idea: `Renaming.id.f` is the identity, so every `RecStable` equation holds by `rfl`. -/
theorem recStable_id (rs : List Row) : RecStable Renaming.id rs := by
  sorry

/-- Every row list installed by `RowsOf` has pairwise distinct row names.
Proof idea: case split on `d`; single-row kinds have length 1, `.mutualDefs` gives
`(defs.map (·.sig.name)).Nodup`, and `.inductive` gives `BlockRows.fresh.1`. -/
theorem rowsOf_rows_nodup {before : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs) : (rs.map (·.name)).Nodup := by
  sorry

/-- Every row name installed by `RowsOf before d rs` is fresh in `allRows before`.
Proof idea: case split on `d`; non-inductive arms give `FreshName before`, and `.inductive` gives
`BlockRows.fresh` (disjoint from `logical before` and `flaggedNames before`, hence `allRows before`). -/
theorem rowsOf_fresh {before : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs) : ∀ r ∈ rs, FreshName before r.name := by
  sorry

/-- Row names across `allRows es` are pairwise distinct in any invariant history `es`.
Proof idea: induction on `es` using `rowsOf_rows_nodup` and `rowsOf_fresh` at each `h.rows i e`. -/
theorem Inv.allRows_names_nodup {es : List Entry} (h : Inv ⟨es, List.nil, false⟩) :
    ((allRows es).map (·.name)).Nodup := by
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
`hfresh` and `hquot` weaken along `allRows_take_subset`/`logical_take_subset` (using `rowsOf_fresh`
and `RowsOfQuot` on `es.take (hsub.idx r)`), `hnd` is `rowsOf_rows_nodup`, and `hSafeRes` comes
from `inv_safe_reserved_prereqs`. -/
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

/-! ### Drilling `cone_subset_of_depClosedSublist` via `cone_ind` -/

/-- In an invariant history `es`, if `row` lies in `logical (es'.take r)` of a `DepClosedSublist`,
then every inductive-block sibling of `row.name` in `es.take (hsub.idx r)` also belongs to
`indBlockSiblings (es'.take r) row.name`.
Proof idea: locate `j < r` with `row ∈ es'[j].rows`; `es'[j] = es[hsub.idx j]` (`hsub.idx j < hsub.idx r`).
By `Inv.allRows_names_nodup h`, `es[hsub.idx j]` is the unique entry in `es.take (hsub.idx r)`
containing a row named `row.name`, so any entry matched by `indBlockSiblings (es.take (hsub.idx r))`
equals `es'[j] ∈ es'.take r`. -/
theorem indBlockSiblings_subset_of_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (r : Fin es'.length) {row : Row} (hrow : row ∈ logical (es'.take r.val)) :
    ∀ n ∈ indBlockSiblings (es.take (hsub.idx r).val) row.name,
      n ∈ indBlockSiblings (es'.take r.val) row.name := by
  sorry

/-- For a dependency-closed sublist `es'` of an invariant history `es`, every row in
`cone e.spelled (es.take (hsub.idx r)) e.decl e.rows` also belongs to
`cone e.spelled (es'.take r) e.decl e.rows`.
Proof idea: apply `cone_ind` on `cone₁ := cone e.spelled (es.take (hsub.idx r)) e.decl e.rows` with
`P n := (∀ r₀ ∈ logical before₁, r₀.name = n → r₀ ∈ cone₁) ∧ (∀ r₀ ∈ logical before₂, r₀.name = n → r₀ ∈ cone₂)`:
- `hbase`: `mem_cone_of_seed` on both sides;
- `hrefs`: `P.1` gives `r₀ ∈ cone₁`, `hsub.coneIn r` gives `r₀ ∈ logical before₂`, `P.2` gives
  `r₀ ∈ cone₂`, and `cone_closed_refs` closes both conjuncts;
- `hsibs`: same, using `indBlockSiblings_subset_of_depClosedSublist` + `cone_closed_indBlockSiblings`.
Finally, for any `row ∈ cone₁`, `cone_ind` gives `P row.name`, `hsub.coneIn r` puts `row ∈ logical before₂`,
and `P.2 row` yields `row ∈ cone₂`. -/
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
