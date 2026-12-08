module

public import LeapRefinement.Statement.Weakening
public import Model.Restrict

/-!
# Extending `Realizes` along `Model.extendPred` (`stateful-layer-end.md` §2.3)

Establishes `EnvExtends` and `Realizes` preservation for every declaration arm of `Model.extendPred`,
factors the inductive-block arm (`extendBlock_realizes`) to keep `Model/Inductive.lean` untouched,
and folds `extendPred` over any checked invariant entry list or `DepClosedSublist` to produce a
`Pred` satisfying `Realizes`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Model (Name ULevel Term Decl Entry Row Pred K Inv RowsOf CheckEv BlockDecl BlockRows
  BlockCheckEv DepClosedSublist extendPred extendBlock logical allRows flaggedNames FreshName)

/-! ### `EnvExtends` across `extendPred` -/

/-- Factored inductive-block extension step (keeps `Model/Inductive.lean` untouched for 1c merge):
when 1c populates `BlockRows`/`BlockCheckEv`/`extendBlock`, `extendBlock` preserves `EnvExtends`
and extends `Realizes` from `ds` to `ds ++ [.inductive b.params b.types]`.
Proof idea: currently `False.elim hrows`; after 1c merge, `block_wf` yields `RolesExtend` (hence
`EnvExtends`), `BlockOK`, `Declared` for every former and constructor via `denotes.reads`, and
no new axiom via `NoNewAxiom`. -/
theorem extendBlock_realizes (P : Pred) {es : List Entry} (hP : P.rows = logical es)
    {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows (flaggedNames es) b rs) (ev : BlockCheckEv P b rs)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendBlock P hrows ev
    EnvExtends P.E (Roles.ofModel P.ρ) P'.E (Roles.ofModel P'.ρ) ∧
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.inductive b.params b.types]) := by
  sorry

/-- Every `extendPred` step extends `(P.E, P.ρ)` monotonically via `EnvExtends`.
Proof idea: case split on `d`; flagged/mutual arms return `P` (`EnvExtends.refl`), safe constants
use `Roles.snocConst_extends`, quotients use `extendQuot_*`, and inductive blocks use
`extendBlock_realizes`. -/
theorem extendPred_envExtends (P : Pred) {es : List Entry} (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) (ev : CheckEv P d rs) :
    let P' := extendPred P hP hrows ev
    EnvExtends P.E (Roles.ofModel P.ρ) P'.E (Roles.ofModel P'.ρ) := by
  sorry

/-! ### `Realizes` transport helpers -/

/-- Adding a flagged declaration `d` (`Decl.safe d = false`) whose submitted names are unbound in
`ρ.coord` preserves `Realizes E ρ`.
Proof idea: `Decl.addsEntry d = false`, so `count`, `declared`, `kinds`, `position`, `named`, and
`axioms` are unchanged; `outside` uses `hfresh`. -/
theorem Realizes.snoc_flagged {ζ : Sigs} {E : Env ζ} {ρ : Roles E}
    {ds : List Decl} {d : Decl}
    (hreal : Realizes E ρ ds) (hflag : Decl.safe d = false)
    (hfresh : ∀ s ∈ Decl.sigs d, ρ.coord s.name = none) :
    Realizes E ρ (ds ++ [d]) := by
  sorry

/-- Adding a safe constant declaration (`.axiom`, `.definition`, `.theorem`, `.opaque`) via
`extendPred` preserves `Realizes`.
Proof idea: transport earlier clauses via `Declared.map` / `KindOK.map` along `Roles.snocConst_extends`;
verify the new entry at `Head.here` via `extendAxiom_*` / `extendDef_*` / `extendOpaque_*` and
`rowReadsT_new_*`. -/
theorem realizes_step_safe_const (P : Pred) {es : List Entry} (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) (ev : CheckEv P d rs)
    (hconst : (∃ sig, d = .axiom sig false) ∨
              (∃ sig v h, d = .definition sig v h .safe) ∨
              (∃ sig v, d = .theorem sig v) ∨
              (∃ sig v, d = .opaque sig v false))
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendPred P hP hrows ev
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [d]) := by
  sorry

/-- Adding a quotient declaration via `extendPred` preserves `Realizes`.
Proof idea: split on `qk`; `.type` adds `.quot` at `Head.here` (`addsEntry = true`, incrementing
`count` and setting `position`), while `.ctor`/`.lift`/`.ind` add no entry (`P'.E = P.E`,
`addsEntry = false`) and bind `quotRole η qk`. -/
theorem realizes_step_quot (P : Pred) {es : List Entry} (hP : P.rows = logical es)
    {sig : Model.Signature} {qk : Model.QuotKind} {rs : List Row}
    (hrows : RowsOf es (.quotient sig qk) rs) (ev : CheckEv P (.quotient sig qk) rs)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendPred P hP hrows ev
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.quotient sig qk]) := by
  sorry

/-- Single-step `Realizes` extension along `extendPred` (`stateful-layer-end.md` §2.3).
Proof idea: dispatch by `d` to `Realizes.snoc_flagged` (using `FreshName` + `P.denotes.dom`),
`realizes_step_safe_const`, `realizes_step_quot`, and `extendBlock_realizes`. -/
theorem realizes_step (P : Pred) {es : List Entry} (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) (ev : CheckEv P d rs)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendPred P hP hrows ev
    EnvExtends P.E (Roles.ofModel P.ρ) P'.E (Roles.ofModel P'.ρ) ∧
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [d]) := by
  sorry

/-- Re-inserting flagged declarations whose submitted names are absent from `ρ.coord` lifts
`Realizes E ρ (ds.filter Decl.safe)` to `Realizes E ρ ds`.
Proof idea: every `Realizes` clause except `outside` depends only on `ds.filter Decl.safe`
(`addsEntry = true → safe = true`), and `outside` is discharged directly by `hfresh`. -/
theorem Realizes.of_filter_safe {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ds : List Decl}
    (hreal : Realizes E ρ (ds.filter Decl.safe))
    (hfresh : ∀ d ∈ ds, Decl.safe d = false → ∀ s ∈ Decl.sigs d, ρ.coord s.name = none) :
    Realizes E ρ ds := by
  sorry

/-- Folding `extendPred` + `realizes_step` over a checked `DepClosedSublist` produces a `Pred`
that both denotes `logical es'` and realizes `es'.map (·.decl)`.
Proof idea: induction on `j ≤ es'.length` starting from `Pred.seed` (`realizes_seed`), stepping
with `rowsOf_of_depClosedSublist`, `checkEv_of_depClosedSublist`, and `realizes_step`. -/
theorem realizes_fold_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (hck : ∀ e ∈ es', e.checked = true) :
    ∃ P : Pred, P.rows = logical es' ∧
      Realizes P.E (Roles.ofModel P.ρ) (es'.map (·.decl)) := by
  sorry

end Leap.Statement
