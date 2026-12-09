module

public import LeapRefinement.Statement.RealizesStep
public import LeapRefinement.Statement.Theorem
public import Model.Consistency

/-!
# Standard-axioms bridge and per-part consistency (`stateful-layer-end.md` §2.5)

Bridges `Leap.Statement.StandardAxioms` on submitted declarations to `Model.StandardAxioms` on a
`Pred`, extracts a safe `Model.DepClosedSublist` from any `Leap.Statement.DepClosed` sublist of a
checked invariant single-process history (`StandardQuots`), and proves clause 4
(`consistent_of_part`) via `Model.K_consistent`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Decl Entry Row Pred K Inv RowsOf BlockDecl BlockRows
  DepClosedSublist logical allRows flaggedNames cone coneStep coneIter indBlockSiblings
  spelledNames inv_of_depClosedSublist K_consistent)

/-! ### Exact bridge lemmas for `StandardAxioms` -/

/-- Proof idea: unfold `propextType`, `cTerm`, `app2`, `app3`, `propTerm`, `Model.expectedType`; `rfl`. -/
theorem propextType_eq_expected : propextType = Model.expectedType `propext List.nil := by
  rfl

/-- Proof idea: unfold `choiceType`, `cTerm`, `Model.expectedType`; `rfl`. -/
theorem choiceType_eq_expected (u : Name) :
    choiceType u = Model.expectedType `Classical.choice ([u]) := by
  rfl

/-- Proof idea: unfold `quotSoundType`, `cTerm`, `app2`, `app3`, `propTerm`, `Model.expectedType`; `rfl`. -/
theorem quotSoundType_eq_expected (u : Name) :
    quotSoundType u = Model.expectedType `Quot.sound ([u]) := by
  rfl

/-! ### Bridging `Statement.StandardAxioms` to `Model.StandardAxioms` -/

/-- In an invariant state, any safe `.axiom` row in `logical es` comes from a safe `.axiom`
declaration in `es` with the exact same `name`, `params`, and `type`.
Proof idea: locate the owning entry `e = es[i]` and inspect `h.rows i e`; only `.axiom sig false`
installs a safe `.axiom` row (using `BlockRows.not_axiom` on `.inductive`). -/
theorem safe_axiom_row_of_inv {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {r : Row} (hr : r ∈ logical es) (hk : r.kind = .axiom) :
    ∃ sig, Decl.axiom sig false ∈ es.map (·.decl) ∧
      r.name = sig.name ∧ r.params = sig.params ∧ r.type = sig.type := by
  obtain ⟨hra, hsafe⟩ := List.mem_filter.mp hr
  obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hra
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hrows := h.rows i _ (List.getElem?_eq_getElem hi)
  have hdm : (es[i]).decl ∈ es.map (·.decl) := List.mem_map_of_mem he
  generalize (es[i]).decl = d at hrows hdm
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hre; simp only [List.mem_singleton] at hre; subst hre
      exact ⟨sig, hdm, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, _, hrs⟩ := hrows
      rw [hrs] at hre; simp only [List.mem_singleton] at hre; subst hre; simp at hsafe
  | definition sig v hs sf =>
    cases sf <;>
    · first
        | (obtain ⟨_, _, _, hrs⟩ := hrows
           rw [hrs] at hre; simp only [List.mem_singleton] at hre; subst hre; cases hk)
        | (obtain ⟨_, _, _, _, hrs⟩ := hrows
           rw [hrs] at hre; simp only [List.mem_singleton] at hre; subst hre; cases hk)
  | «theorem» sig v =>
    obtain ⟨_, _, _, hrs⟩ := hrows
    rw [hrs] at hre; simp only [List.mem_singleton] at hre; subst hre; cases hk
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hre; simp only [List.mem_singleton] at hre; subst hre; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows
      rw [hrs] at hre; simp only [List.mem_singleton] at hre; subst hre; cases hk
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrows
    rw [hrs] at hre; simp only [List.mem_singleton] at hre; subst hre; cases hk
  | «inductive» np types => exact absurd hk (Model.BlockRows.not_axiom hrows r hre)
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, hrs⟩ := hrows
    rw [hrs] at hre
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hre
    cases hk

/-- `Leap.Statement.StandardAxioms` on `es.map (·.decl)` implies `Model.StandardAxioms P` for any
`P` denoting `logical es`.
Proof idea: use `safe_axiom_row_of_inv` and rewrite `propextType`/`choiceType`/`quotSoundType`
using `propextType_eq_expected`, `choiceType_eq_expected`, and `quotSoundType_eq_expected`. -/
theorem standardAxioms_to_pred {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {P : Pred} (hP : P.rows = logical es) (hax : StandardAxioms (es.map (·.decl))) :
    Model.StandardAxioms P := by
  intro r hr hk
  rw [hP] at hr
  obtain ⟨sig, hsig, hn, hps, hty⟩ := safe_axiom_row_of_inv h hr hk
  rcases hax sig hsig with ⟨h1, h2, h3⟩ | ⟨u, h1, h2, h3⟩ | ⟨u, h1, h2, h3⟩
  · exact Or.inl ⟨hn.trans h1, hps.trans h2, by rw [hty, h3, propextType_eq_expected]⟩
  · exact Or.inr (Or.inl ⟨u, hn.trans h1, hps.trans h2, by rw [hty, h3, choiceType_eq_expected]⟩)
  · exact Or.inr (Or.inr ⟨u, hn.trans h1, hps.trans h2, by rw [hty, h3, quotSoundType_eq_expected]⟩)

/-! ### Single-process quotient naming invariant (`StandardQuots`) -/

/-- Single-process leap only accepts quotient declarations at the four standard names
(`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`), so by `Model.RowsOfQuot` every quotient row in `es`
has `fam = `Quot` and `eqName = `Eq` (both in `spelledNames`). -/
def StandardQuots (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ sig qk, e.decl = .quotient sig qk → sig.name = Model.quotName qk

/-- Under `Inv` and `StandardQuots`, every quotient row in `es` has `fam = `Quot` and `eqName = `Eq`.
Proof idea: locate the owning entry `e = es[i]`, inspect `h.rows i e` (`RowsOfQuot` clause
`(sig.name = `Quot ∨ ...) → fam = `Quot ∧ eqName = `Eq`), and use `BlockRows.not_quotient`. -/
theorem standardQuots_row_refs {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    (hsq : StandardQuots es) {e : Entry} (he : e ∈ es) {r : Row} (hr : r ∈ e.rows)
    {qk : Model.QuotKind} {fam eqName : Name} (hk : r.kind = .quotient qk fam eqName) :
    fam = `Quot ∧ eqName = `Eq := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hrows := h.rows i _ (List.getElem?_eq_getElem hi)
  have hsq' := hsq _ he
  generalize (es[i]).decl = d at hrows hsq'
  cases d with
  | quotient sig qk' =>
    obtain ⟨fam', mk', eq', _, _, _, _, _, hnames, _, _, _, _, hrs⟩ := hrows
    rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr
    simp only [Model.Kind.quotient.injEq] at hk
    obtain ⟨-, hf, he'⟩ := hk
    have hname := hsq' sig qk' rfl
    have hstd : sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨
        sig.name = `Quot.ind := by
      rw [hname]; cases qk' <;> simp [Model.quotName]
    obtain ⟨-, h1, h2⟩ := hnames hstd
    exact ⟨by rw [← hf]; exact h1, by rw [← he']; exact h2⟩
  | «inductive» np types => exact absurd hk (Model.BlockRows.not_quotient hrows r hr qk fam eqName)
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows
      rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | definition sig v hs sf =>
    cases sf <;>
    · first
        | (obtain ⟨_, _, _, hrs⟩ := hrows
           rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr; cases hk)
        | (obtain ⟨_, _, _, _, hrs⟩ := hrows
           rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr; cases hk)
  | «theorem» sig v =>
    obtain ⟨_, _, _, hrs⟩ := hrows
    rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, hrs⟩ := hrows
      rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, hrs⟩ := hrows
    rw [hrs] at hr
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
    cases hk

/-! ### Routine helpers for extracting a safe `DepClosedSublist` from `DepClosed` -/

/-- Row names across `allRows es` are pairwise distinct in any invariant history `es`.
Proof idea: induction on `es` using `RowsOf` freshness (`FreshName` / `BlockRows.fresh`). -/
theorem allRows_names_nodup {es : List Entry} (h : Inv ⟨es, List.nil, false⟩) :
    ((allRows es).map (·.name)).Nodup := by
  exact Model.Inv.allRows_names_nodup h

/-- Two positions of an invariant history whose rows share a name are the same position. -/
theorem entry_eq_of_shared_name {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {p q : Nat} (hp : p < es.length) (hq : q < es.length) {n : Name}
    (hpn : n ∈ (es[p]).rows.map (·.name)) (hqn : n ∈ (es[q]).rows.map (·.name)) : p = q := by
  have hnd := allRows_names_nodup h
  rw [allRows, List.map_flatMap] at hnd
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (List.nodup_flatMap.mp hnd).2.rel_get_of_lt (a := ⟨p, hp⟩) (b := ⟨q, hq⟩) hlt hpn hqn
  · exact (List.nodup_flatMap.mp hnd).2.rel_get_of_lt (a := ⟨q, hq⟩) (b := ⟨p, hp⟩) hlt hqn hpn

/-- Declarations across an invariant history `es` are pairwise distinct (`(es.map (·.decl)).Nodup`).
Proof idea: two entries with the same `decl` share a primary name (`primaryNames_nonempty_of_rowsOf`
+ `primaryNames_subset_rowsOf`), contradicting `allRows_names_nodup`. -/
theorem entries_decl_nodup_of_inv {es : List Entry} (h : Inv ⟨es, List.nil, false⟩) :
    (es.map (·.decl)).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a b hab
  simp only [List.get_eq_getElem, List.getElem_map] at hab
  have hra := h.rows a.val _ (List.getElem?_eq_getElem (by simpa using a.isLt))
  have hrb := h.rows b.val _ (List.getElem?_eq_getElem (by simpa using b.isLt))
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ (primaryNames_nonempty_of_rowsOf hra)
  have hna := primaryNames_subset_rowsOf hra n hn
  have hnb := primaryNames_subset_rowsOf hrb n (by rw [← hab]; exact hn)
  exact Fin.ext (entry_eq_of_shared_name h (by simpa using a.isLt) (by simpa using b.isLt) hna hnb)

/-- Every `Sublist` of `es.map (·.decl)` lifts to a strictly monotone index embedding into `es`
selecting an entry sublist `es'` with `es'.map (·.decl) = ds'`.
Proof idea: induction on `hsub : ds'.Sublist (es.map (·.decl))`. -/
theorem sublist_entry_embed {es : List Entry} {ds' : List Decl}
    (hsub : ds'.Sublist (es.map (·.decl))) :
    ∃ (es' : List Entry) (idx : Fin es'.length → Fin es.length),
      StrictMono idx ∧
      (∀ r : Fin es'.length, es'[r] = es[idx r]) ∧
      es'.map (·.decl) = ds' := by
  obtain ⟨es', hsub', rfl⟩ := List.sublist_map_iff.mp hsub
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub'
  exact ⟨es', f, f.strictMono, fun r => by simpa using hf r, rfl⟩

/-- When `(es.map (·.decl)).Nodup`, any `es[j]` whose declaration lies in `ds'` appears in the
embedded sublist `es'` at some index `r` with `idx r = j`.
Proof idea: `es[j].decl ∈ ds' = es'.map (·.decl)` yields `r` with `es[idx r].decl = es[j].decl`;
`entries_decl_nodup_of_inv` forces `idx r = j`. -/
theorem embed_mem_of_decl_mem {es es' : List Entry} {idx : Fin es'.length → Fin es.length}
    (hnd : (es.map (·.decl)).Nodup) (heq : ∀ r : Fin es'.length, es'[r] = es[idx r])
    {j : Fin es.length} (hmem : (es[j]).decl ∈ es'.map (·.decl)) :
    ∃ r : Fin es'.length, idx r = j := by
  obtain ⟨e, he, hed⟩ := List.mem_map.mp hmem
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
  refine ⟨⟨r, hr⟩, ?_⟩
  have h1 : (es[(idx ⟨r, hr⟩).val]).decl = (es[j.val]).decl := by
    have h0 : es'[r] = es[(idx ⟨r, hr⟩).val] := heq ⟨r, hr⟩
    rw [← h0]; exact hed
  have hlen1 : (idx ⟨r, hr⟩).val < (es.map (·.decl)).length := by simp
  have hlen2 : j.val < (es.map (·.decl)).length := by simp
  have := (List.Nodup.getElem_inj_iff hnd (i := (idx ⟨r, hr⟩).val) (j := j.val)
    (hi := hlen1) (hj := hlen2)).mp (by simpa using h1)
  exact Fin.ext this

/-- If an entry installed by `RowsOf` contains a safe row (`unsafeFlag = false ∧ partialFlag = false`),
then its declaration is safe (`Decl.safe d = true`).
Proof idea: contrapositive via case split on `d` in `RowsOf`, using `BlockRows.flagged_rows` on
`.inductive`. -/
theorem entry_safe_of_safe_row {before : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs) {r : Row} (hr : r ∈ rs)
    (hsafe : r.unsafeFlag = false ∧ r.partialFlag = false) :
    Decl.safe d = true := by
  cases d with
  | «axiom» sig u =>
    cases u
    · rfl
    · obtain ⟨_, _, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp at hsafe
  | definition sig v hs sf =>
    cases sf
    · rfl
    · obtain ⟨_, _, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp at hsafe
    · obtain ⟨_, _, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp at hsafe
  | «theorem» sig v => rfl
  | «opaque» sig v u =>
    cases u
    · rfl
    · obtain ⟨_, _, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp at hsafe
  | quotient sig qk => rfl
  | «inductive» np types =>
    cases hflag : (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag))
    · rcases Model.BlockRows.flagged_rows hrows hflag r hr with h | h <;> simp_all
    · exact hflag
  | mutualDefs defs sf =>
    obtain ⟨_, hsf, _, _, rfl⟩ := hrows
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
    rcases hsf with rfl | rfl <;> simp at hsafe

/-- Every row name installed by `RowsOf before d rs` is either a submitted signature name of `d`
or satisfies `Decl.declaresRec d r.name`.
Proof idea: case split on `d`; non-inductive arms install only `Decl.sigs d` names, and
`.inductive` uses `BlockRows.row_name_shape`. -/
theorem row_name_shape_of_rowsOf {before : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs) {r : Row} (hr : r ∈ rs) :
    r.name ∈ (Decl.sigs d).map (·.name) ∨ Decl.declaresRec d r.name := by
  cases d with
  | «inductive» np types =>
    rcases Model.BlockRows.row_name_shape hrows r hr with ⟨t, ht, hn | ⟨c, hc, hn⟩⟩ | ⟨t, ht, hn⟩ |
        ⟨t₀, k, h₀, hk, hn⟩
    · left
      simp only [Decl.sigs, List.map_flatMap, List.mem_flatMap]
      exact ⟨t, ht, by simp [hn]⟩
    · left
      simp only [Decl.sigs, List.map_flatMap, List.mem_flatMap, List.map_cons, List.mem_cons,
        List.map_map]
      exact ⟨t, ht, Or.inr (List.mem_map.mpr ⟨c, hc, hn.symm⟩)⟩
    · exact Or.inr (Or.inl ⟨t, ht, hn⟩)
    · exact Or.inr (Or.inr ⟨t₀, k, h₀, hk, hn⟩)
  | mutualDefs defs sf =>
    left
    obtain ⟨_, _, _, _, rfl⟩ := hrows
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    simp only [Decl.sigs, List.map_map]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  | «axiom» sig u =>
    left
    cases u
    · obtain ⟨_, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
    · obtain ⟨_, _, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
  | definition sig v hs sf =>
    left
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
    · obtain ⟨_, _, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
    · obtain ⟨_, _, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
  | «theorem» sig v =>
    left
    obtain ⟨_, _, _, rfl⟩ := hrows
    simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
  | «opaque» sig v u =>
    left
    cases u
    · obtain ⟨_, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
    · obtain ⟨_, _, _, _, rfl⟩ := hrows
      simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]
  | quotient sig qk =>
    left
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hrows
    simp only [List.mem_singleton] at hr; subst hr; simp [Decl.sigs]

/-- No name in `Model.spelledNames` is a recursor name (`Decl.declaresRec d n`).
Proof idea: inspect the 25 concrete names in `spelledNames`; none ends in `"rec"` or `"rec_k"`. -/
theorem spelled_not_recursor {d : Decl} {n : Name} (hsp : n ∈ spelledNames) :
    ¬ Decl.declaresRec d n := by
  intro hrec
  cases d with
  | «inductive» np types =>
    rcases hrec with ⟨t, _, rfl⟩ | ⟨t₀, k, _, _, rfl⟩
    · simp [spelledNames] at hsp
    · have h4 : (toString "rec_").toList = ['r', 'e', 'c', '_'] := by decide
      have hlist : (s!"rec_{k}").toList = 'r' :: 'e' :: 'c' :: '_' :: (toString k).toList := by
        rw [String.toList_append, h4]; rfl
      simp only [spelledNames, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h <;>
        first
          | (simp only [Lean.Name.str.injEq] at h; obtain ⟨-, h⟩ := h
             have := congrArg String.toList h; rw [hlist] at this; simp at this)
          | (cases h)
  | _ => exact hrec

/-- In an invariant history `es`, if row `r ∈ es[j].rows` has a recursor name (not a signature name
of `es[j].decl`, satisfying `Decl.declaresRec es[j].decl r.name`), then `es[j]` is the unique entry
in `es` whose `sigs` or `declaresRec` contains `r.name`.
Proof idea: `r.name ∈ sigs es[k].decl` contradicts `allRows_names_nodup` unless `k = j`; and
`Decl.declaresRec es[k].decl r.name` matches the inductive type name `t.sig.name` (`Name.str`
injectivity), whose row lies in both `es[j].rows` and `es[k].rows`, forcing `k = j` by
`allRows_names_nodup`. -/
theorem declaresRec_unique_entry {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {j k : Fin es.length} {r : Row} (hr : r ∈ (es[j]).rows)
    (hnot : r.name ∉ (Decl.sigs (es[j]).decl).map (·.name))
    (hrec : Decl.declaresRec (es[j]).decl r.name)
    (hmatch : r.name ∈ (Decl.sigs (es[k]).decl).map (·.name) ∨ Decl.declaresRec (es[k]).decl r.name) :
    k = j := by
  -- a recursor name `T.rec`/`T.rec_m` determines the submitted type name `T`
  have hbase : ∀ (d : Decl) (n : Name), Decl.declaresRec d n →
      ∃ np types t, d = .inductive np types ∧ t ∈ types ∧ ∃ s, n = .str t.sig.name s := by
    intro d n hd
    cases d with
    | «inductive» np types =>
      rcases hd with ⟨t, ht, rfl⟩ | ⟨t₀, m, h₀, -, rfl⟩
      · exact ⟨np, types, t, rfl, ht, _, rfl⟩
      · exact ⟨np, types, t₀, rfl, List.mem_of_mem_head? h₀, _, rfl⟩
    | _ => exact absurd hd id
  have hjrows := h.rows j _ (List.getElem?_eq_getElem j.isLt)
  have hkrows := h.rows k _ (List.getElem?_eq_getElem k.isLt)
  have hjn : r.name ∈ (es[j.val]).rows.map (·.name) := List.mem_map_of_mem hr
  rcases hmatch with hsig | hreck
  · have hkn := primaryNames_subset_rowsOf hkrows r.name hsig
    exact Fin.ext (entry_eq_of_shared_name h k.isLt j.isLt hkn hjn)
  · obtain ⟨npj, tj, t, hdj, ht, sj, hnj⟩ := hbase _ _ hrec
    obtain ⟨npk, tk, t', hdk, ht', sk, hnk⟩ := hbase _ _ hreck
    have htt : t.sig.name = t'.sig.name := by
      rw [hnj] at hnk; simp only [Lean.Name.str.injEq] at hnk; exact hnk.1
    have hmemT : ∀ (np : Nat) (types : List Model.IndDecl) (t₀ : Model.IndDecl), t₀ ∈ types →
        t₀.sig.name ∈ Decl.primaryNames (.inductive np types) := by
      intro np types t₀ ht₀
      simp only [Decl.primaryNames, Decl.sigs, List.map_flatMap, List.mem_flatMap]
      exact ⟨t₀, ht₀, by simp⟩
    have hdj' : (es[j.val]).decl = Decl.inductive npj tj := hdj
    have hdk' : (es[k.val]).decl = Decl.inductive npk tk := hdk
    have hjt := primaryNames_subset_rowsOf hjrows t.sig.name (by rw [hdj']; exact hmemT _ _ _ ht)
    have hkt := primaryNames_subset_rowsOf hkrows t.sig.name
      (by rw [hdk', htt]; exact hmemT _ _ _ ht')
    exact Fin.ext (entry_eq_of_shared_name h k.isLt j.isLt hkt hjt)

/-- For any safe non-inductive entry `e = es[j]` under `Inv` and `StandardQuots`, every name
referenced by `r ∈ e.rows` is either in `e.decl.mentions` or in `spelledNames`.
Proof idea: case split on `e.decl`; safe constants have `r.refs ⊆ e.decl.mentions`, and safe
quotients have `r.refs = r.type.mentions ++ [fam, eqName]` with `fam = `Quot ∈ spelledNames` and
`eqName = `Eq ∈ spelledNames` by `standardQuots_row_refs`. -/
theorem rowsOf_safe_nonInd_refs {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    (hsq : StandardQuots es) {j : Fin es.length}
    (hsafe : Decl.safe (es[j]).decl = true)
    (hnotInd : ∀ np types, (es[j]).decl ≠ .inductive np types)
    {r : Row} (hr : r ∈ (es[j]).rows) {n : Name} (hn : n ∈ r.refs) :
    n ∈ (es[j]).decl.mentions ∨ n ∈ spelledNames := by
  have hrows := h.rows j _ (List.getElem?_eq_getElem j.isLt)
  replace hr : r ∈ (es[j.val]).rows := hr
  have hquot : ∀ qk fam eqName, r.kind = .quotient qk fam eqName → fam = `Quot ∧ eqName = `Eq :=
    fun qk fam eqName hk => standardQuots_row_refs h hsq (List.getElem_mem j.isLt) hr hk
  generalize (es[j]).decl = d at hrows hsafe hnotInd
  simp only [Model.Row.refs, List.mem_append] at hn
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr
      left; simpa [Model.Decl.mentions, Model.Kind.refs] using hn
    · simp [Decl.safe] at hsafe
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr
      left; simpa [Model.Decl.mentions, Model.Kind.refs] using hn
    · simp [Decl.safe] at hsafe
    · simp [Decl.safe] at hsafe
  | «theorem» sig v =>
    obtain ⟨_, _, _, hrs⟩ := hrows
    rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr
    left; simp only [Model.Kind.refs, List.not_mem_nil, or_false] at hn
    simp [Model.Decl.mentions, hn]
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, hrs⟩ := hrows
      rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr
      left; simp only [Model.Kind.refs, List.not_mem_nil, or_false] at hn
      simp [Model.Decl.mentions, hn]
    · simp [Decl.safe] at hsafe
  | quotient sig qk =>
    obtain ⟨fam, mk, eqName, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrows
    rw [hrs] at hr; simp only [List.mem_singleton] at hr; subst hr
    obtain ⟨hfam, heq⟩ := hquot qk fam eqName rfl
    rcases hn with hn | hn
    · left; simpa [Model.Decl.mentions] using hn
    · right
      simp only [Model.Kind.refs, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · rw [hfam]; simp [spelledNames]
      · rw [heq]; simp [spelledNames]
  | «inductive» np types => exact absurd rfl (hnotInd np types)
  | mutualDefs defs sf => simp [Decl.safe] at hsafe

/-- Safe inductive-block row references lie in the block's own names, `e.decl.mentions`, `e.spelled`,
or `cone e.spelled (es.take i) e.decl List.nil` (projection of `Inv.refsInCone`, co-signed Flag 2a-2). -/
theorem blockRows_refs_closed {es : List Entry} {i : Nat} {e : Entry}
    {b : BlockDecl} (h : Inv ⟨es, List.nil, false⟩)
    (he : es[i]? = some e) (hd : e.decl = .inductive b.params b.types)
    (hsafe : Decl.safe e.decl = true) :
    ∀ r ∈ e.rows, ∀ n ∈ r.refs,
      n ∈ e.rows.map (·.name) ∨
      n ∈ e.decl.mentions ∨
      n ∈ e.spelled ∨
      ∃ row ∈ cone e.spelled (es.take i) e.decl List.nil, row.name = n := by
  have hsafe' : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true := by
    rw [hd] at hsafe; exact hsafe
  exact h.refsInCone i e he b.params b.types hd hsafe'

theorem pred_of_mem_takeWhile {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by cases h
  | a :: t, x, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact pred_of_mem_takeWhile h
    · cases h

theorem takeWhile_eq_self_of_all {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: t, h => by
    rw [List.takeWhile_cons, ite_eq_left_iff.mpr fun hn => absurd (h a (List.mem_cons_self ..)) hn,
      takeWhile_eq_self_of_all fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The owner of a row named by a mention of a safe declaration of `ds'` is in `ds'`. -/
theorem owner_mem_of_mention {es : List Entry} {ds' : List Decl}
    (h : Inv ⟨es, List.nil, false⟩) (hdep : DepClosed (es.map (·.decl)) ds')
    (hsub : ∀ d ∈ ds', d ∈ es.map (·.decl))
    {d : Decl} (hd : d ∈ ds') (hsafe : Decl.safe d = true) {k : Nat} (hk : k < es.length)
    {row : Row} (hrow : row ∈ (es[k]).rows) (hn : row.name ∈ d.mentions) : (es[k]).decl ∈ ds' := by
  obtain ⟨h1, h2⟩ := hdep.1 d hd hsafe row.name hn
  have hkrows := h.rows k _ (List.getElem?_eq_getElem hk)
  by_cases hsig : row.name ∈ (Decl.sigs (es[k]).decl).map (·.name)
  · exact h1 _ (List.mem_map_of_mem (List.getElem_mem hk)) hsig
  · rcases row_name_shape_of_rowsOf hkrows hrow with hs | hrec
    · exact absurd hs hsig
    · have hfind : ∀ d₀ ∈ ds', (row.name ∈ (Decl.sigs d₀).map (·.name) ∨ Decl.declaresRec d₀ row.name) →
          (es[k]).decl ∈ ds' := by
        intro d₀ hd₀ hm
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp (hsub d₀ hd₀)
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem he₀
        have := declaresRec_unique_entry h (j := ⟨k, hk⟩) (k := ⟨k', hk'⟩) hrow hsig hrec hm
        simp only [Fin.mk.injEq] at this
        subst this
        exact hd₀
      rcases h2 with ⟨d₀, hd₀, hn₀⟩ | ⟨d₀, hd₀, hn₀⟩
      · exact hfind d₀ hd₀ (Or.inl hn₀)
      · exact hfind d₀ hd₀ (Or.inr hn₀)

/-- The owner of a row with a spelled name is in `ds'`. -/
theorem owner_mem_of_spelled {es : List Entry} {ds' : List Decl}
    (h : Inv ⟨es, List.nil, false⟩) (hdep : DepClosed (es.map (·.decl)) ds')
    {k : Nat} (hk : k < es.length) {row : Row} (hrow : row ∈ (es[k]).rows)
    (hsp : row.name ∈ spelledNames) : (es[k]).decl ∈ ds' := by
  rcases row_name_shape_of_rowsOf (h.rows k _ (List.getElem?_eq_getElem hk)) hrow with hs | hrec
  · exact hdep.2 _ (List.mem_map_of_mem (List.getElem_mem hk)) ⟨row.name, hs, hsp⟩
  · exact absurd hrec (spelled_not_recursor hsp)

/-- A safe row of an entry of `es` before position `idx r`, whose declaration is in `ds'`, lies in
the logical rows of the safe prefix `esSafe.take r`. -/
theorem mem_logical_safe_of_owner {es esSafe : List Entry} {ds' : List Decl}
    (h : Inv ⟨es, List.nil, false⟩)
    (idx : Fin esSafe.length → Fin es.length) (hmono : StrictMono idx)
    (heq : ∀ r : Fin esSafe.length, esSafe[r] = es[idx r])
    (hmap : esSafe.map (·.decl) = ds'.filter Decl.safe)
    {r : Fin esSafe.length} {k : Nat} (hk : k < es.length) (hkr : k < (idx r).val)
    {row : Row} (hrow : row ∈ (es[k]).rows)
    (hsafe : row.unsafeFlag = false ∧ row.partialFlag = false)
    (hown : (es[k]).decl ∈ ds') : row ∈ logical (esSafe.take r.val) := by
  have hdsafe := entry_safe_of_safe_row (h.rows k _ (List.getElem?_eq_getElem hk)) hrow hsafe
  have hmem : (es[(⟨k, hk⟩ : Fin es.length)]).decl ∈ esSafe.map (·.decl) := by
    rw [hmap]; exact List.mem_filter.mpr ⟨hown, hdsafe⟩
  obtain ⟨r', hr'⟩ := embed_mem_of_decl_mem (entries_decl_nodup_of_inv h) heq hmem
  have hlt : r' < r := hmono.lt_iff_lt.mp (by rw [hr']; exact hkr)
  have hrow' : row ∈ (esSafe[r'.val]).rows := by
    have h0 : esSafe[r'.val] = es[(idx r').val] := heq r'
    have hEq : es[(idx r').val] = es[k] := by simp [hr']
    rw [h0, hEq]; exact hrow
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, Model.getElem_mem_take r'.isLt hlt, hrow'⟩, ?_⟩
  simp [hsafe.1, hsafe.2]

/-- A cone grows with its seed. -/
theorem cone_nil_subset {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row} :
    ∀ row ∈ cone sp before d List.nil, row ∈ cone sp before d rs := by
  have key := Model.cone_ind (sp := sp) (before := before) (d := d) (rs := List.nil)
    (P := fun n => ∀ x ∈ logical before, x.name = n → x ∈ cone sp before d rs)
    (fun n hn x hx hxn => by
      subst hxn
      simp only [List.flatMap_nil, List.append_nil] at hn
      exact Model.mem_cone_of_seed hx (List.mem_append_left _ hn))
    (fun x hx hPx n hn y hy hyn => by
      subst hyn
      exact Model.cone_closed_refs (hPx x hx rfl) hn hy)
    (fun x hx hPx n hn y hy hyn => by
      subst hyn
      exact Model.cone_closed_indBlockSiblings (hPx x hx rfl) hn hy)
  intro row hrow
  exact key row hrow row ((Model.cone_sublist _ _ _ _).subset hrow) rfl

/-- One `coneStep` preserves membership in `logical (esSafe.take r)` when all earlier safe entries
`r₀ < r` already have their `cone` inside `logical (esSafe.take r₀)`.
Proof idea: if `r₀ ∈ logical (es.take (idx r))` has `r₀.name ∈ cur`, locate its owning entry
`esSafe[r₀_idx]` (`r₀_idx < r`): `indBlockSiblings` stays in `esSafe[r₀_idx]`; `r₀.refs` is
discharged by `rowsOf_safe_nonInd_refs` (non-inductive) or `blockRows_refs_closed` + `hprev r₀_idx`
(inductive), then `DepClosed` + `row_name_shape_of_rowsOf` + `spelled_not_recursor` +
`declaresRec_unique_entry` + `entry_safe_of_safe_row` + `embed_mem_of_decl_mem`. -/
theorem coneStep_closed_in_safe {es esSafe : List Entry} {ds' : List Decl}
    (h : Inv ⟨es, List.nil, false⟩) (hsq : StandardQuots es)
    (hdep : DepClosed (es.map (·.decl)) ds')
    (idx : Fin esSafe.length → Fin es.length) (hmono : StrictMono idx)
    (heq : ∀ r : Fin esSafe.length, esSafe[r] = es[idx r])
    (hmap : esSafe.map (·.decl) = ds'.filter Decl.safe)
    (r : Fin esSafe.length)
    (hprev : ∀ r₀ : Fin esSafe.length, r₀ < r →
      let e₀ := esSafe[r₀]
      ∀ row ∈ cone e₀.spelled (es.take (idx r₀).val) e₀.decl e₀.rows,
        row ∈ logical (esSafe.take r₀.val))
    {cur : List Name}
    (hcur : ∀ row ∈ logical (es.take (idx r).val), row.name ∈ cur → row ∈ logical (esSafe.take r.val)) :
    ∀ row ∈ logical (es.take (idx r).val),
      row.name ∈ coneStep (es.take (idx r).val) (logical (es.take (idx r).val)) cur →
      row ∈ logical (esSafe.take r.val) := by
  sorry

/-- Every `DepClosed` sublist `ds'` of `es.map (·.decl)` (in an invariant single-process history
`es` satisfying `StandardQuots`) yields a safe entry sublist `esSafe` that is a `DepClosedSublist`
of `es` and whose declarations equal `ds'.filter Decl.safe`.
Proof idea: obtain `(es', idx')` via `sublist_entry_embed`, filter to `esSafe := es'.filter (Decl.safe ·.decl)`
with induced `StrictMono idx`, and prove `coneIn` by strong induction on `r : Fin esSafe.length`
iterating `coneStep_closed_in_safe` over `coneIter`. -/
theorem depClosedSublist_of_depClosed {es : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsq : StandardQuots es)
    {ds' : List Decl} (hsub : ds'.Sublist (es.map (·.decl)))
    (hdep : DepClosed (es.map (·.decl)) ds') :
    ∃ (esSafe : List Entry),
      Nonempty (DepClosedSublist es esSafe) ∧
      esSafe.map (·.decl) = ds'.filter Decl.safe ∧
      ((∀ e ∈ es, e.checked = true) → ∀ e' ∈ esSafe, e'.checked = true) := by
  sorry

/-- In an invariant history `es`, no flagged declaration in `es.map (·.decl)` shares a submitted
name with any safe row in `logical es`.
Proof idea: `allRows_names_nodup` + `primaryNames_subset_rowsOf` + `entry_safe_of_safe_row`. -/
theorem flagged_disjoint_logical {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {d : Decl} (hd : d ∈ es.map (·.decl)) (hflag : Decl.safe d = false) :
    ∀ s ∈ Decl.sigs d, ∀ r ∈ logical es, r.name ≠ s.name := by
  intro s hs r hr hrn
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hrows := h.rows i _ (List.getElem?_eq_getElem hi)
  obtain ⟨x, hx, hxn⟩ := List.mem_map.mp
    (primaryNames_subset_rowsOf hrows s.name (List.mem_map_of_mem hs))
  obtain ⟨hra, hrs⟩ := List.mem_filter.mp hr
  have hxa : x ∈ allRows es := List.mem_flatMap.mpr ⟨_, he, hx⟩
  have hrx := List.inj_on_of_nodup_map (allRows_names_nodup h) hra hxa (hrn.trans hxn.symm)
  subst hrx
  have hsafe : r.unsafeFlag = false ∧ r.partialFlag = false := by
    revert hrs; cases r.unsafeFlag <;> cases r.partialFlag <;> simp
  rw [entry_safe_of_safe_row hrows hx hsafe] at hflag
  cases hflag

/-! ### Per-part consistency (`kernel_sound` clause 4) -/

/-- Per-part consistency (`stateful-layer-end.md` §2.5): given a checked invariant single-process
history `es` (`StandardQuots es`) and any dependency-closed sublist `ds'` of `es.map (·.decl)`
satisfying `StandardAxioms ds'`, there exists a well-formed environment `(E', ρ')` realizing `ds'`
that is consistent (`Consistent E'`).
Proof idea: obtain `esSafe` via `depClosedSublist_of_depClosed`; fold `extendPred` + `realizes_step`
via `realizes_fold_depClosedSublist` to get `P'` denoting `logical esSafe` and realizing
`ds'.filter Decl.safe`; lift `Realizes` to `ds'` via `Realizes.of_filter_safe` +
`flagged_disjoint_logical`; obtain `Inv ⟨esSafe, [], false⟩` via `inv_of_depClosedSublist`,
`Model.StandardAxioms P'` via `standardAxioms_to_pred`, and `Consistent P'.E` via
`Model.K_consistent`. -/
theorem consistent_of_part {es : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsq : StandardQuots es)
    (hck : ∀ e ∈ es, e.checked = true)
    {ds' : List Decl} (hsub : ds'.Sublist (es.map (·.decl)))
    (hdep : DepClosed (es.map (·.decl)) ds') (hax : StandardAxioms ds') :
    ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
      EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E' := by
  sorry

end Leap.Statement
