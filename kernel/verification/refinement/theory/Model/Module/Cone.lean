module

public import Model.Module.Step

/-!
# Dependency cones in module closures: Lemma M1 (`cone_in_closure`) and cone transport (milestone 6a §2.2, §2.4)

Basic membership and closure laws for `Model.cone`, **Lemma M1 (`cone_in_closure`)** showing every
row in an entry's cone belongs to its owning module's import closure, and `cone_rename_subset` /
`cone_rename_eq` transferring cones along a `Renaming` for Lemmas M2 and M3.
-/

@[expose] public section

namespace Model

/-! ### Basic membership and closure properties of `cone` -/

/-- `coneIter` is monotone in its initial name list (`cur ⊆ coneIter ... cur`).
Proof idea: `cur ⊆ coneStep ... cur` by `List.mem_append_left`, then induct on `n`. -/
theorem coneIter_subset (before : List Entry) (rows : List Row) (n : Nat) (cur : List Name) :
    ∀ x, x ∈ cur → x ∈ coneIter before rows n cur := by
  sorry

/-- `coneStep` is monotone in `cur`.
Proof idea: unfold `coneStep` and check both sides of `++`. -/
theorem coneStep_mono (before : List Entry) (rows : List Row) {cur₁ cur₂ : List Name}
    (hsub : ∀ x, x ∈ cur₁ → x ∈ cur₂) :
    ∀ x, x ∈ coneStep before rows cur₁ → x ∈ coneStep before rows cur₂ := by
  sorry

/-- Every row in `logical before` whose name lies in the seed belongs to `cone`.
Proof idea: unfold `cone`, use `coneIter_subset` and `List.mem_filter`. -/
theorem mem_cone_of_seed {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r : Row} (hr : r ∈ logical before)
    (hseed : r.name ∈ d.mentions ++ sp ++ rs.flatMap Row.refs) :
    r ∈ cone sp before d rs := by
  sorry

/-- `coneIter` stabilizes on `rows` after `rows.length` steps (same finite-set pigeonhole argument
as `closureReach_closed`).
Proof idea: track the number of elements of `rows.map (·.name)` currently in `cur`. If one
`coneStep` adds no new element of `rows.map (·.name)`, then all remaining steps leave the set of
contained `rows` names unchanged; otherwise the count strictly increases at most `rows.length`
times. -/
theorem cone_closed_refs {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r r' : Row} (hr : r ∈ cone sp before d rs) (href : r'.name ∈ r.refs)
    (hr' : r' ∈ logical before) :
    r' ∈ cone sp before d rs := by
  sorry

/-- `cone` is closed under inductive-block siblings.
Proof idea: same fixpoint property of `coneIter` at `rows.length` steps, using `indBlockSiblings`. -/
theorem cone_closed_indBlockSiblings {sp : List Name} {before : List Entry} {d : Decl}
    {rs : List Row} {r r' : Row} (hr : r ∈ cone sp before d rs)
    (hsib : r'.name ∈ indBlockSiblings before r.name) (hr' : r' ∈ logical before) :
    r' ∈ cone sp before d rs := by
  sorry

/-- Elimination principle for `cone`: any predicate `P : Name → Prop` containing `seed` and closed
under `Row.refs` and `indBlockSiblings` on `logical before` holds on every row in `cone`.
Proof idea: induct on `n` in `coneIter before (logical before) n seed`. -/
theorem cone_ind {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {P : Name → Prop}
    (hbase : ∀ n ∈ d.mentions ++ sp ++ rs.flatMap Row.refs, P n)
    (hrefs : ∀ r ∈ logical before, P r.name → ∀ n ∈ r.refs, P n)
    (hsibs : ∀ r ∈ logical before, P r.name → ∀ n ∈ indBlockSiblings before r.name, P n) :
    ∀ r ∈ cone sp before d rs, P r.name := by
  sorry

/-! ### Prefix stability of `ownerOf` and `VisibleAt` -/

/-- For a row installed in `k.entries.take i`, `ownerOf` in `k` equals its entry's `owner`.
Proof idea: `KM.allRows_names_nodup` ensures `find?` finds the unique entry containing `r.name`. -/
theorem KM.ownerOf_of_mem_entry {k : KM} (h : KM.Inv k) {e : MEntry} (he : e ∈ k.entries)
    {r : Row} (hr : r ∈ e.rows) :
    k.ownerOf r.name = e.owner := by
  sorry

/-- Transitivity of `closureOfAt` in a valid `KM` state: if `ow ∈ closureOfAt k o`, then
`closureOfAt k ow ⊆ closureOfAt k o`.
Proof idea: if `o` is the active view (`h.viewOK`), `v.closure` is closed under `art.direct`, so
`closureReach_ind` yields `closureReach k.artifacts [ow] ⊆ v.closure`; otherwise use
`closureReach_trans`. -/
theorem closureOfAt_trans {k : KM} (h : KM.Inv k) {o ow ow' : ModIdx}
    (h₁ : ow ∈ closureOfAt k o) (h₂ : ow' ∈ closureOfAt k ow) :
    ow' ∈ closureOfAt k o := by
  sorry

/-- Every inductive-block sibling of a row owned by `ow` has the same owner `ow` (both live in the
same `MEntry`!).
Proof idea: `KM.allRows_names_nodup` forces the unique entry matching `r.name` in `indBlockSiblings`
to be the entry owning `r`, so every sibling in `e.rows` shares `e.owner`. -/
theorem ownerOf_indBlockSibling {k : KM} (h : KM.Inv k) {i : Nat} {r : Row} {n : Name}
    (hr : r ∈ logical (k.toK.entries.take i))
    (hsib : n ∈ indBlockSiblings (k.toK.entries.take i) r.name) :
    k.ownerOf n = k.ownerOf r.name := by
  sorry

/-! ### Lemma M1 (`cone_in_closure`, §2.2) -/

/-- **Lemma M1 (`cone_in_closure`).** In a reachable state (`KM.Inv k`), for every entry `e` at
position `i` with `e.owner = some o`, every row in `cone e.spelled (k.toK.entries.take i) e.decl e.rows`
is visible to `o` (owned by a module in `closureOfAt k o`, or unowned).
Proof idea: apply `cone_ind` with `P n := VisibleAt k (some o) n`.
- Base case (`seed`): `h.spelledVisible` and `h.depsVisible` at index `i`.
- `Row.refs` step: for `r ∈ logical (k.toK.entries.take i)` with `VisibleAt k (some o) r.name`,
  find the owning entry `e_r` of `r` via `KM.ownerOf_of_mem_entry`; by `h.depsVisible` at `e_r`,
  every `n ∈ r.refs` has `VisibleAt k e_r.owner n`, and `closureOfAt_trans` pulls it into
  `closureOfAt k o`.
- `indBlockSiblings` step: `ownerOf_indBlockSibling` keeps the exact same owner. -/
theorem cone_in_closure {k : KM} (h : KM.Inv k) {i : Nat} {e : MEntry}
    (he : k.entries[i]? = some e) {o : ModIdx} (ho : e.owner = some o) :
    ∀ r ∈ cone e.spelled (k.toK.entries.take i) e.decl e.rows,
      VisibleAt k (some o) r.name := by
  sorry

/-- Corollary of Lemma M1 when `NoUnowned k` holds (as required by `beginModule` and
`importModule`): every row in `e`'s cone has an explicit owner `ow ∈ closureOfAt k o`.
Proof idea: combine `cone_in_closure` with `NoUnowned k` and `KM.ownerOf_of_mem_entry`. -/
theorem cone_in_closure_owned {k : KM} (h : KM.Inv k) (hno : NoUnowned k) {i : Nat} {e : MEntry}
    (he : k.entries[i]? = some e) {o : ModIdx} (ho : e.owner = some o) :
    ∀ r ∈ cone e.spelled (k.toK.entries.take i) e.decl e.rows,
      ∃ ow, k.ownerOf r.name = some ow ∧ ow ∈ closureOfAt k o := by
  sorry

/-! ### Cone transport under `Renaming` (bridges Lemma D to Lemmas M2 & M3) -/

/-- `Term.mentions` commutes with `Renaming`.
Proof idea: structural induction on `t`. -/
theorem Term.mentions_rename (φ : Renaming) (t : Term) :
    (t.rename φ).mentions = t.mentions.map φ.f := by
  sorry

theorem Decl.mentions_rename (φ : Renaming) (d : Decl) :
    (d.rename φ).mentions = d.mentions.map φ.f := by
  sorry

theorem Kind.refs_rename (φ : Renaming) (kd : Kind) :
    (kd.rename φ).refs = kd.refs.map φ.f := by
  sorry

theorem Row.refs_rename (φ : Renaming) (r : Row) :
    (r.rename φ).refs = r.refs.map φ.f := by
  sorry

/-- Forward cone transport: if every row in `cone sp before d rs` maps via `φ` into `logical before'`
and inductive-block siblings in `before` map into inductive-block siblings in `before'`, then
every row in `cone sp before d rs` has its `φ`-image in `cone sp before' (d.rename φ) (rs.map (·.rename φ))`.
Proof idea: apply `cone_ind` on `cone sp before d rs` with
`P n := ∀ r ∈ logical before, r.name = n → r.rename φ ∈ cone sp before' (d.rename φ) (rs.map (·.rename φ))`,
using `Decl.mentions_rename`, `Row.refs_rename`, `φ.fixed` on `sp ⊆ fixedNames`, `cone_closed_refs`,
and `cone_closed_indBlockSiblings`. -/
theorem cone_rename_subset {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row} {φ : Renaming}
    (hsp : sp ⊆ fixedNames)
    (hrows : ∀ r ∈ cone sp before d rs, r.rename φ ∈ logical before')
    (hsibs : ∀ r ∈ cone sp before d rs, ∀ n ∈ indBlockSiblings before r.name,
      φ.f n ∈ indBlockSiblings before' (φ.f r.name)) :
    ∀ r ∈ cone sp before d rs,
      r.rename φ ∈ cone sp before' (d.rename φ) (rs.map (·.rename φ)) := by
  sorry

/-- Exact cone set-equality under `Renaming` (hypothesis of M2 and M3): assuming additionally that
`logical before'` has unique row names and matches `logical before` via `φ` on the names reachable
from `cone sp before d rs` (no extra inductive siblings in `before'`).
Proof idea: forward direction is `cone_rename_subset`; backward direction applies `cone_ind` on
`cone sp before' (d.rename φ) (rs.map (·.rename φ))` with
`P' n' := ∃ n, n' = φ.f n ∧ (∀ r' ∈ logical before', r'.name = φ.f n → ∃ r ∈ cone sp before d rs, r' = r.rename φ)`. -/
theorem cone_rename_eq {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row} {φ : Renaming}
    (hsp : sp ⊆ fixedNames)
    (hnd : ((logical before').map (·.name)).Nodup)
    (hrows : ∀ r ∈ cone sp before d rs, r.rename φ ∈ logical before')
    (hback : ∀ n, (∃ r ∈ logical before, r.name = n) →
      ∀ r' ∈ logical before', r'.name = φ.f n → ∃ r ∈ logical before, r.name = n ∧ r' = r.rename φ)
    (hseedBack : ∀ n ∈ d.mentions ++ sp ++ rs.flatMap Row.refs,
      ∀ r' ∈ logical before', r'.name = φ.f n → ∃ r ∈ logical before, r.name = n)
    (hrefBack : ∀ r ∈ cone sp before d rs, ∀ n ∈ r.refs,
      ∀ r' ∈ logical before', r'.name = φ.f n → ∃ r₀ ∈ logical before, r₀.name = n)
    (hsibFwd : ∀ r ∈ cone sp before d rs, ∀ n ∈ indBlockSiblings before r.name,
      φ.f n ∈ indBlockSiblings before' (φ.f r.name))
    (hsibBack : ∀ r ∈ cone sp before d rs, ∀ n' ∈ indBlockSiblings before' (φ.f r.name),
      ∃ n ∈ indBlockSiblings before r.name, n' = φ.f n) :
    ∀ r', r' ∈ cone sp before' (d.rename φ) (rs.map (·.rename φ)) ↔
      ∃ r ∈ cone sp before d rs, r' = r.rename φ := by
  sorry

end Model
