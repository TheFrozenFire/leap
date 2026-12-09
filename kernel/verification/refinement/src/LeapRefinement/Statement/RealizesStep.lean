module

public import LeapRefinement.Statement.Weakening
public import Model.Restrict

/-!
# Extending `Realizes` along `Model.extendPred` (`stateful-layer-end.md` §2.3)

Establishes `EnvExtends` and `Realizes` preservation for every declaration arm of `Model.extendPred`:
- `primaryNames_nonempty_of_rowsOf`, `primaryNames_subset_rowsOf`, and `fresh_outside_of_inv`
  (needed to preserve `Realizes.outside` against earlier flagged entries);
- routine `snocConst` and `RowReadsT` helpers (`declared_snocConst`, `realizes_snocConst_common`,
  `declared_of_rowReadsT_no_val`, `realizes_step_quot_type`, `realizes_step_quot_member`);
- factored inductive-block arm (`extendBlock_realizes`);
- folding `extendPred` over any checked `DepClosedSublist` (`realizes_fold_depClosedSublist`).
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Model (Name ULevel Term Signature Decl Entry Row Pred K Inv RowsOf CheckEv ConstCheckEv
  BlockDecl BlockRows BlockCheckEv DepClosedSublist RowReadsT QuotKind
  extendPred extendBlock extendQuot logical allRows flaggedNames FreshName)

/-! ### Primary names vs `RowsOf` and `FreshName` -/

/-- Every entry installed by `RowsOf` has at least one primary name (`Decl.primaryNames d ≠ []`).
Proof idea: case split on `d`; single-row kinds have 1 name, `.mutualDefs` requires `defs ≠ []`,
and `.inductive` (`BlockRows`) has nonempty `types` (via `BlockRows.primary_mem`). -/
theorem primaryNames_nonempty_of_rowsOf {es : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf es d rs) : Decl.primaryNames d ≠ [] := by
  cases d with
  | «inductive» np types =>
    obtain ⟨hne, -⟩ := Model.BlockRows.primary_mem hrows
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    intro h
    have : t.sig.name ∈ Decl.primaryNames (.inductive np types) := by
      simp only [Decl.primaryNames, Decl.sigs, List.map_flatMap, List.mem_flatMap]
      exact ⟨t, ht, by simp⟩
    rw [h] at this; cases this
  | mutualDefs defs sf =>
    obtain ⟨hne, -⟩ := hrows
    simpa [Decl.primaryNames, Decl.sigs] using hne
  | _ => simp [Decl.primaryNames, Decl.sigs]

/-- Every primary name of `d` is installed in `rs` by `RowsOf es d rs`.
Proof idea: case split on `d` and inspect `RowsOfSafeConst` / `RowsOfSingleFlagged` /
`RowsOfMutualFlagged` / `RowsOfQuot` / `BlockRows.primary_mem`. -/
theorem primaryNames_subset_rowsOf {es : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf es d rs) :
    ∀ n ∈ Decl.primaryNames d, n ∈ rs.map (·.name) := by
  intro n hn
  simp only [Decl.primaryNames] at hn
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
    · obtain ⟨_, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
    · obtain ⟨_, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
    · obtain ⟨_, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
    · obtain ⟨_, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | «inductive» np types =>
    obtain ⟨-, hmem⟩ := Model.BlockRows.primary_mem hrows
    simp only [Decl.sigs, List.map_flatMap, List.mem_flatMap, List.map_cons, List.mem_cons,
      List.map_map] at hn
    obtain ⟨t, ht, hn⟩ := hn
    rcases hn with rfl | hn
    · exact (hmem t ht).1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      exact (hmem t ht).2 c hc
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := hrows
    simpa [Decl.sigs, List.map_map, Function.comp_def] using hn

/-- Every submitted signature name of `d` is in `Decl.primaryNames d`.
Proof idea: structural case split on `d`. -/
theorem sigs_names_eq_primaryNames (d : Decl) :
    (Decl.sigs d).map (·.name) = Decl.primaryNames d := rfl

/-- In an invariant history `es`, a name satisfying `FreshName es n` cannot equal any submitted
signature name of any earlier declaration `d ∈ es.map (·.decl)` (flagged or safe).
Proof idea: locate `es[i]? = some e` with `e.decl = d`; `primaryNames_subset_rowsOf (hinv.rows i e)`
+ `sigs_names_eq_primaryNames` puts `s.name ∈ (allRows es).map (·.name)`, contradicting `hfresh`. -/
theorem fresh_outside_of_inv {es : List Entry} (hinv : Inv ⟨es, List.nil, false⟩)
    {n : Name} (hfresh : FreshName es n) :
    ∀ d ∈ es.map (·.decl), ∀ s ∈ Decl.sigs d, s.name ≠ n := by
  intro d hd s hs hsn
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hmem := primaryNames_subset_rowsOf (hinv.rows j _ (List.getElem?_eq_getElem hj)) s.name
    (List.mem_map_of_mem hs)
  obtain ⟨r, hr, hrn⟩ := List.mem_map.mp hmem
  exact hfresh.2.1 (List.mem_map.mpr ⟨r, List.mem_flatMap.mpr ⟨_, he, hr⟩, hrn.trans hsn⟩)

/-! ### `EnvExtends` across `extendPred` -/

/-- Factored inductive-block extension step (keeps `Model/Inductive.lean` untouched for 1c merge):
when 1c populates `BlockRows`/`BlockCheckEv`/`extendBlock`, `extendBlock` preserves `EnvExtends`
and extends `Realizes` from `es.map (·.decl)` to `es.map (·.decl) ++ [.inductive b.params b.types]`.
Proof idea: currently `False.elim hrows`; after 1c merge, `block_wf` yields `RolesExtend` (hence
`EnvExtends`), `BlockOK`, `Declared` for every former and constructor via `denotes.reads`,
`outside` via `fresh_outside_of_inv`, and no new axiom via `NoNewAxiom`. -/
theorem extendBlock_realizes (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows (flaggedNames es) b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendBlock P hrows ev hprov
    EnvExtends P.E (Roles.ofModel P.ρ) P'.E (Roles.ofModel P'.ρ) ∧
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.inductive b.params b.types]) := by
  sorry

/-- Every `extendPred` step extends `(P.E, P.ρ)` monotonically via `EnvExtends`.
Proof idea: case split on `d`; flagged/mutual arms return `P` (`EnvExtends.refl`), safe constants
use `Roles.snocConst_extends`, quotients use `Roles.snocQuotTy_extends` / `Roles.addCoord_extends`,
and inductive blocks use `extendBlock_realizes` (or `False.elim hrows` on trunk). -/
theorem extendPred_envExtends (P : Pred) {es : List Entry} (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance) :
    let P' := extendPred P hP hrows ev hprov
    EnvExtends P.E (Roles.ofModel P.ρ) P'.E (Roles.ofModel P'.ρ) := by
  sorry

/-! ### Routine helpers for safe constant and quotient steps -/

/-- Declared type stored inside a constant `Metalean.Entry`. -/
def constEntryType {ζ : Sigs} {ck : ConstKind} {nl : Nat} :
    Metalean.Entry ζ (.const ck nl) → Expr ζ nl 0
  | .axiom t => t
  | .opaque t => t
  | .def t _ => t

/-- The entry index of a freshly pushed `.const` head `.here` equals the previous signature length.
Proof idea: unfold `RoleCoord.entryIndex` and `Head.position`. -/
theorem roleCoord_entryIndex_const_here {ζ : Sigs} {ck : ConstKind} {nl : Nat} :
    (RoleCoord.const ck nl (Head.here : Head (ζ.snoc (.const ck nl)) (.const ck nl))).entryIndex =
      ζ.length := by
  sorry

/-- The entry index of a freshly pushed `.quotTy` head `.here` equals the previous signature length.
Proof idea: unfold `RoleCoord.entryIndex` and `Head.position`. -/
theorem roleCoord_entryIndex_quotTy_here {ζ : Sigs} :
    (RoleCoord.quotTy (Head.here : Head (ζ.snoc .quot) .quot)).entryIndex = ζ.length := by
  sorry

/-- `ownLevels ℓ` has length `ℓ` and evaluates to `Level.param` at every index.
Proof idea: `List.length_map`, `List.length_finRange`, and `List.getElem_map`. -/
theorem ownLevels_spec (ℓ : Nat) :
    (ownLevels ℓ).length = ℓ ∧
    (fun i : Param ℓ => (ownLevels ℓ)[i.val]'(by simp [ownLevels])) = Level.param := by
  refine ⟨by simp [ownLevels], funext fun i => ?_⟩
  simp [ownLevels]

/-- In `Roles.snocConst`, the freshly bound name denotes `.const .here Level.param` at `ownLevels`.
Proof idea: unfold `Roles.head`, `Roles.ofModel`, `Model.Roles.denote`, and `ownLevels_spec`. -/
theorem snocConst_head_here {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Model.Roles E pre) {ck : ConstKind} {nl : Nat}
    (entry : Metalean.Entry ζ (.const ck nl)) (nm : Name)
    (hfresh : ρ.coord nm = none) :
    (Roles.ofModel (ρ.snocConst entry nm hfresh)).head nm (ownLevels nl) =
      some (.const .here Level.param) := by
  sorry

/-- Typing of `.const .here Level.param` in `E.snoc entry` when `entry` has type `constEntryType entry`.
Proof idea: `Defeq.constDF` at `Level.param` + `Expr.instL_param`. -/
theorem snocConst_hasType_here {ζ : Sigs} {E : Env ζ} {ck : ConstKind} {nl : Nat}
    (entry : Metalean.Entry ζ (.const ck nl))
    (hwf : EnvWF (E.snoc entry)) :
    (E.snoc entry)[.nil] ⊢
      (.const (Head.here : Head (ζ.snoc (.const ck nl)) (.const ck nl)) Level.param) :
        (constEntryType entry).map (.step .refl) := by
  sorry

/-- Unfolding (δ-conversion) of `.const .here Level.param` for a freshly added `.def` entry.
Proof idea: `Defeq.delta` at `Level.param` + `Expr.instL_param`. -/
theorem snocConst_delta_here {ζ : Sigs} {E : Env ζ} {nl : Nat}
    (A v : Expr ζ nl 0) (hwf : EnvWF (E.snoc (.def A v))) :
    (E.snoc (.def A v))[.nil] ⊢
      (.const (Head.here : Head (ζ.snoc (.const .def nl)) (.const .def nl)) Level.param) ≡
        v.map (.step .refl) : A.map (.step .refl) := by
  sorry

/-- `Declared` for a freshly added safe constant entry from `ConstCheckEv`.
Proof idea: transport `ev.tyOk` and `ev.valOk` via `typedReads_iff_model` + `TypedReads.map_nil`;
discharge `ρ'.head` via `snocConst_head_here`, typing via `snocConst_hasType_here`, and unfolding
via `snocConst_delta_here`. -/
theorem declared_snocConst (P : Pred) {ck : ConstKind} {sig : Signature}
    {valTree : Option Term} {unfolds isThm : Bool}
    (entry : Metalean.Entry P.ζ (.const ck sig.params.length))
    (hfresh : P.ρ.coord sig.name = none)
    (ev : ConstCheckEv P sig valTree isThm)
    (hwf : EnvWF (P.E.snoc entry))
    (hty : constEntryType entry = ev.A)
    (hdef : ∀ vTree, valTree = some vTree → unfolds = true →
      ∃ hck : ck = .def, ∃ v,
        TypedReads P.E (Roles.ofModel P.ρ) sig.params .nil vTree v ev.A ∧
        ((P.E.snoc entry)[.nil] ⊢
          (.const (Head.here : Head (P.ζ.snoc (.const ck sig.params.length)) (.const ck sig.params.length))
            Level.param) ≡ v.map (.step .refl) : ev.A.map (.step .refl))) :
    Declared (P.E.snoc entry) (Roles.ofModel (P.ρ.snocConst entry sig.name hfresh)) sig
      (valTree.map (·, unfolds)) isThm := by
  sorry

/-- Common 7-field `Realizes` step for any single safe constant (`axiom`, `definition`, `theorem`,
`opaque`) pushed onto `P` via `Roles.snocConst`.
Proof idea:
- `declared`/`kinds`: earlier entries by `Declared.map`/`KindOK.map` + `hwf`; new entry by `hdecl`/`hkind`.
- `count`: `P.ζ.length + 1 = 1 + (ds.filter addsEntry).length + 1`.
- `position`: earlier entries have `s.name ≠ sig.name` (`hfresh` vs `hreal.declared`) and preserve
  `entryIndex` under `.map (.step .refl)`; new entry has `roleCoord_entryIndex_const_here`.
- `named`: split `n = sig.name` vs `n ≠ sig.name` (`hreal.named`).
- `axioms`: `cases η with | here => hax | there η₀ => hreal.axioms η₀`.
- `outside`: earlier flagged entries have `s.name ≠ sig.name` by `hfreshAll`. -/
theorem realizes_snocConst_common (P : Pred) {ds : List Decl} {d : Decl} {ck : ConstKind}
    {sig : Signature} (entry : Metalean.Entry P.ζ (.const ck sig.params.length))
    (hfresh : P.ρ.coord sig.name = none)
    (hfreshAll : ∀ d₀ ∈ ds, Decl.safe d₀ = false → ∀ s₀ ∈ Decl.sigs d₀, s₀.name ≠ sig.name)
    (hwf : EnvWF (P.E.snoc entry))
    (hsafe : Decl.safe d = true) (hadds : Decl.addsEntry d = true)
    (hsigs : Decl.sigs d = [sig])
    (hreal : Realizes P.E (Roles.ofModel P.ρ) ds)
    (hdecl : Declared (P.E.snoc entry) (Roles.ofModel (P.ρ.snocConst entry sig.name hfresh))
      sig (Decl.value? d) (Decl.isTheorem d))
    (hkind : KindOK (P.E.snoc entry) (Roles.ofModel (P.ρ.snocConst entry sig.name hfresh)) d)
    (hax : ∀ (hck : ck = .axiom), d = .axiom sig false) :
    Realizes (P.E.snoc entry) (Roles.ofModel (P.ρ.snocConst entry sig.name hfresh)) (ds ++ [d]) := by
  sorry

/-- Any safe row `r ∈ P.rows` with `RowReadsT` (and no value requirement) satisfies `Declared`.
Proof idea: unpack `RowReadsT`, upgrade `Reads` + typing to `TypedReads` via `Reads.coherent P.wf`,
and instantiate `hHeadTy` at `ownLevels sig.params.length` (`ownLevels_spec`). -/
theorem declared_of_rowReadsT_no_val (P : Pred) {sig : Signature} {r : Row}
    (hr : RowReadsT P.E P.ρ r)
    (hnm : r.name = sig.name) (hps : r.params = sig.params) (hty : r.type = sig.type) :
    Declared P.E (Roles.ofModel P.ρ) sig none false := by
  sorry

/-! ### Per-kind `Realizes` step theorems -/

/-- Adding a flagged declaration `d` (`Decl.safe d = false`) whose submitted names are unbound in
`ρ.coord` preserves `Realizes E ρ`.
Proof idea: `Decl.addsEntry d = false`, so `count`, `declared`, `kinds`, `position`, `named`, and
`axioms` are unchanged; `outside` uses `hfresh`. -/
theorem Realizes.snoc_flagged {ζ : Sigs} {E : Env ζ} {ρ : Roles E}
    {ds : List Decl} {d : Decl}
    (hreal : Realizes E ρ ds) (hflag : Decl.safe d = false)
    (hfresh : ∀ s ∈ Decl.sigs d, ρ.coord s.name = none) :
    Realizes E ρ (ds ++ [d]) := by
  have hadd : Decl.addsEntry d = false := by
    cases d with
    | quotient sig qk => simp [Decl.safe] at hflag
    | _ => simpa [Decl.addsEntry] using hflag
  have hfilt : (ds ++ [d]).filter Decl.addsEntry = ds.filter Decl.addsEntry := by
    simp [List.filter_append, hadd]
  have hmem : ∀ d', d' ∈ ds ++ [d] → Decl.safe d' = true → d' ∈ ds := by
    intro d' hd' hs
    rcases List.mem_append.mp hd' with h | h
    · exact h
    · simp only [List.mem_singleton] at h; subst h; rw [hflag] at hs; cases hs
  refine ⟨fun d' hd' hs => hreal.declared d' (hmem d' hd' hs) hs,
    fun d' hd' hs => hreal.kinds d' (hmem d' hd' hs) hs, by rw [hfilt]; exact hreal.count,
    fun i hi => by revert hi; rw [hfilt]; exact hreal.position i, fun n rc h => ?_,
    fun η => ?_, fun d' hd' hs => ?_⟩
  · rcases hreal.named n rc h with ⟨d', hd', hs, hn⟩ | h
    · exact Or.inl ⟨d', List.mem_append_left _ hd', hs, hn⟩
    · exact Or.inr h
  · obtain ⟨s, hs, hc⟩ := hreal.axioms η
    exact ⟨s, List.mem_append_left _ hs, hc⟩
  · rcases List.mem_append.mp hd' with h | h
    · exact hreal.outside d' h hs
    · simp only [List.mem_singleton] at h; subst h; exact hfresh

/-- Adding a safe constant declaration (`.axiom`, `.definition`, `.theorem`, `.opaque`) via
`extendPred` preserves `Realizes`.
Proof idea: split `hconst` into its 4 arms and apply `realizes_snocConst_common` with
`declared_snocConst`, `fresh_outside_of_inv`, and `snocConst_delta_here` (for `.definition`). -/
theorem realizes_step_safe_const (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance)
    (hconst : (∃ sig, d = .axiom sig false) ∨
              (∃ sig v h, d = .definition sig v h .safe) ∨
              (∃ sig v, d = .theorem sig v) ∨
              (∃ sig v, d = .opaque sig v false))
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendPred P hP hrows ev hprov
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [d]) := by
  sorry

/-- Adding `.quotient sig .type` via `extendQuot` preserves `Realizes`.
Proof idea: `extendQuot_type_*` + `Roles.snocQuotTy_extends`; `Declared` for `sig` via
`declared_of_rowReadsT_no_val` on `P'.denotes.reads`; `position` via `roleCoord_entryIndex_quotTy_here`;
`axioms` has no `.here` case (head sig is `.quot`); `outside` via `fresh_outside_of_inv`. -/
theorem realizes_step_quot_type (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {sig : Signature} {rs : List Row}
    (hrows : Model.RowsOfQuot es sig .type rs) (ev : ConstCheckEv P sig none false)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendQuot P hP hrows ev
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.quotient sig .type]) := by
  sorry

/-- Adding a non-type quotient member (`.ctor`, `.lift`, `.ind`) via `extendQuot` preserves `Realizes`.
Proof idea: `extendQuot_{ctor,lift,ind}_*` keep `P'.E = P.E` and extend `P.ρ` by `Roles.addCoord`
(`Roles.addCoord_extends`); `Decl.addsEntry = false` so `count`/`position`/`axioms` are unchanged
(earlier safe names differ from `sig.name` by `quotFresh`); `Declared` for `sig` comes from
`declared_of_rowReadsT_no_val`; `outside` uses `fresh_outside_of_inv`. -/
theorem realizes_step_quot_member (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {sig : Signature} {qk : QuotKind} (hne : qk ≠ .type) {rs : List Row}
    (hrows : Model.RowsOfQuot es sig qk rs) (ev : ConstCheckEv P sig none false)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendQuot P hP hrows ev
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.quotient sig qk]) := by
  sorry

/-- Adding any quotient declaration via `extendPred` preserves `Realizes`.
Proof idea: case split on `qk`; dispatch `.type` to `realizes_step_quot_type` and `.ctor`/`.lift`/`.ind`
to `realizes_step_quot_member`. -/
theorem realizes_step_quot (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOf es (.quotient sig qk) rs) (ev : CheckEv P (.quotient sig qk) rs)
    (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendPred P hP hrows ev hprov
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.quotient sig qk]) := by
  sorry

/-- Single-step `Realizes` extension along `extendPred` (`stateful-layer-end.md` §2.3).
Proof idea: dispatch by `d` to `Realizes.snoc_flagged` (using `FreshName` + `P.denotes.dom`),
`realizes_step_safe_const`, `realizes_step_quot`, and `extendBlock_realizes`. -/
theorem realizes_step (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendPred P hP hrows ev hprov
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
  have hsafe : ∀ d, Decl.addsEntry d = true → Decl.safe d = true := by
    intro d h
    cases d with
    | quotient sig qk => rfl
    | _ => simpa [Decl.addsEntry] using h
  have hfilt : (ds.filter Decl.safe).filter Decl.addsEntry = ds.filter Decl.addsEntry := by
    rw [List.filter_filter]
    exact List.filter_congr fun d _ => by
      cases h : Decl.addsEntry d
      · simp
      · simp [hsafe d h]
  refine ⟨fun d hd hs => hreal.declared d (List.mem_filter.mpr ⟨hd, hs⟩) hs,
    fun d hd hs => hreal.kinds d (List.mem_filter.mpr ⟨hd, hs⟩) hs,
    by rw [← hfilt]; exact hreal.count,
    fun i hi => by revert hi; rw [← hfilt]; exact hreal.position i, fun n rc h => ?_,
    fun η => ?_, hfresh⟩
  · rcases hreal.named n rc h with ⟨d, hd, hs, hn⟩ | h
    · exact Or.inl ⟨d, (List.mem_filter.mp hd).1, hs, hn⟩
    · exact Or.inr h
  · obtain ⟨s, hs, hc⟩ := hreal.axioms η
    exact ⟨s, (List.mem_filter.mp hs).1, hc⟩

/-- Folding `extendPred` + `realizes_step` over a checked `DepClosedSublist` produces a `Pred`
that both denotes `logical es'` and realizes `es'.map (·.decl)`.
Proof idea: induction on `j ≤ es'.length` starting from `Pred.seed` (`realizes_seed`), stepping
with `inv_of_depClosedSublist`, `rowsOf_of_depClosedSublist`, `checkEv_of_depClosedSublist`, and
`realizes_step`. -/
theorem realizes_fold_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (hck : ∀ e ∈ es', e.checked = true) :
    ∃ P : Pred, P.rows = logical es' ∧
      Realizes P.E (Roles.ofModel P.ρ) (es'.map (·.decl)) := by
  sorry

end Leap.Statement
