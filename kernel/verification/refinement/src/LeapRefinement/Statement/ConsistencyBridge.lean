module

public import LeapRefinement.Statement.RealizesStep
public import LeapRefinement.Statement.Theorem
public import Model.Consistency

/-!
# Standard-axioms bridge and per-part consistency (`stateful-layer-end.md` §2.5)

Bridges `Leap.Statement.StandardAxioms` on submitted declarations to `Model.StandardAxioms` on a
`Pred`, extracts a safe `Model.DepClosedSublist` from any `Leap.Statement.DepClosed` sublist of a
checked invariant history, and proves clause 4 (`consistent_of_part`) via `Model.K_consistent`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Decl Entry Row Pred K Inv RowsOf BlockDecl BlockRows
  DepClosedSublist logical allRows flaggedNames cone spelledNames
  inv_of_depClosedSublist K_consistent)

/-! ### Bridging `Statement.StandardAxioms` to `Model.StandardAxioms` -/

/-- In an invariant state, any safe `.axiom` row in `logical es` comes from a safe `.axiom`
declaration in `es` with the exact same `name`, `params`, and `type`.
Proof idea: inspect `RowsOf` on the entry owning `r`; only `.axiom sig false` installs a safe
`.axiom` row. -/
theorem safe_axiom_row_of_inv {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {r : Row} (hr : r ∈ logical es) (hk : r.kind = .axiom) :
    ∃ sig, Decl.axiom sig false ∈ es.map (·.decl) ∧
      r.name = sig.name ∧ r.params = sig.params ∧ r.type = sig.type := by
  sorry

/-- `Leap.Statement.StandardAxioms` on `es.map (·.decl)` implies `Model.StandardAxioms P` for any
`P` denoting `logical es`.
Proof idea: use `safe_axiom_row_of_inv` and rewrite `propextType`/`choiceType`/`quotSoundType`
using `propextType_eq_expected`, `choiceType_eq_expected`, and `quotSoundType_eq_expected`. -/
theorem standardAxioms_to_pred {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {P : Pred} (hP : P.rows = logical es) (hax : StandardAxioms (es.map (·.decl))) :
    Model.StandardAxioms P := by
  sorry

/-! ### Extracting a safe `DepClosedSublist` from `DepClosed` -/

/-- Factored 1c obligation for inductive-block row references: for any safe inductive block at
index `i` in `es`, every name referenced by `e.rows` that lies in `logical (es.take i)` is
already in the `cone` generated from `e.spelled` and `e.decl.mentions` (without needing extra
roots from `e.rows.flatMap Row.refs`).
Proof idea: currently `False.elim hrows`; after 1c merge, every head in `BlockLayoutPos` recursor
types/rules arises by checking/unfolding `e.decl` against `e.spelled` and `es.take i`. -/
theorem blockRows_refs_closed {es : List Entry} {i : Nat} {e : Entry}
    {b : BlockDecl} (h : Inv ⟨es, List.nil, false⟩)
    (he : es[i]? = some e) (hd : e.decl = .inductive b.params b.types)
    (hsafe : Decl.safe e.decl = true)
    (hrows : BlockRows (logical (es.take i)) (flaggedNames (es.take i)) b e.rows) :
    ∀ r ∈ e.rows, ∀ n ∈ r.refs,
      n ∈ (allRows (es.take i)).map (·.name) →
      ∃ row ∈ cone e.spelled (es.take i) e.decl List.nil, row.name = n := by
  sorry

/-- Every `DepClosed` sublist `ds'` of `es.map (·.decl)` (in an invariant history `es`) yields a
safe entry sublist `esSafe` that is a `DepClosedSublist` of `es` and whose declarations equal
`ds'.filter Decl.safe`.
Proof idea: pick the matching entry sublist `es'` of `es` with `es'.map (·.decl) = ds'`, filter
to `esSafe := es'.filter (fun e => Decl.safe e.decl)`, and prove `coneIn` by induction on `cone`
using `DepClosed` (spelled names by line 2, safe mentions and recursors by line 1, inductive row
refs by `blockRows_refs_closed`). -/
theorem depClosedSublist_of_depClosed {es : List Entry}
    (h : Inv ⟨es, List.nil, false⟩)
    {ds' : List Decl} (hsub : ds'.Sublist (es.map (·.decl)))
    (hdep : DepClosed (es.map (·.decl)) ds') :
    ∃ (esSafe : List Entry),
      Nonempty (DepClosedSublist es esSafe) ∧
      esSafe.map (·.decl) = ds'.filter Decl.safe ∧
      ((∀ e ∈ es, e.checked = true) → ∀ e' ∈ esSafe, e'.checked = true) := by
  sorry

/-- In an invariant history `es`, no flagged declaration in `es.map (·.decl)` shares a submitted
name with any safe row in `logical es`.
Proof idea: `FreshName` at the later of the two entries rules out duplicate names across `allRows es`. -/
theorem flagged_disjoint_logical {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {d : Decl} (hd : d ∈ es.map (·.decl)) (hflag : Decl.safe d = false) :
    ∀ s ∈ Decl.sigs d, ∀ r ∈ logical es, r.name ≠ s.name := by
  sorry

/-! ### Per-part consistency (`kernel_sound` clause 4) -/

/-- Per-part consistency (`stateful-layer-end.md` §2.5): given a checked invariant history `es` and
any dependency-closed sublist `ds'` of `es.map (·.decl)` satisfying `StandardAxioms ds'`, there
exists a well-formed environment `(E', ρ')` realizing `ds'` that is consistent (`Consistent E'`).
Proof idea: obtain `esSafe` via `depClosedSublist_of_depClosed`; fold `extendPred` + `realizes_step`
via `realizes_fold_depClosedSublist` to get `P'` denoting `logical esSafe` and realizing
`ds'.filter Decl.safe`; lift `Realizes` to `ds'` via `Realizes.of_filter_safe` +
`flagged_disjoint_logical`; obtain `Inv ⟨esSafe, [], false⟩` via `inv_of_depClosedSublist`,
`Model.StandardAxioms P'` via `standardAxioms_to_pred`, and `Consistent P'.E` via
`Model.K_consistent`. -/
theorem consistent_of_part {es : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hck : ∀ e ∈ es, e.checked = true)
    {ds' : List Decl} (hsub : ds'.Sublist (es.map (·.decl)))
    (hdep : DepClosed (es.map (·.decl)) ds') (hax : StandardAxioms ds') :
    ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
      EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E' := by
  sorry

end Leap.Statement
