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

/-! ### Proof helpers: `cone` as a `GClosure` iteration -/

theorem coneIter_eq (before : List Entry) (rows : List Row) :
    ∀ n cur, coneIter before rows n cur =
      GClosure.iter rows (·.name) (fun r => r.refs ++ indBlockSiblings before r.name) n cur
  | 0, _ => rfl
  | n + 1, cur => coneIter_eq before rows n _

theorem mem_cone_iff {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row} {r : Row} :
    r ∈ cone sp before d rs ↔ r ∈ logical before ∧
      r.name ∈ GClosure.iter (logical before) (·.name)
        (fun r => r.refs ++ indBlockSiblings before r.name) (logical before).length
        (d.mentions ++ sp ++ rs.flatMap Row.refs) := by
  unfold cone
  simp only [List.mem_filter, List.contains_iff_mem, coneIter_eq]

/-- Two entries of a list whose row names are pairwise distinct and which share a row name are
equal. -/
theorem entry_eq_of_names_nodup {L : List MEntry}
    (hnd : ((L.flatMap (·.rows)).map (·.name)).Nodup)
    {e₁ e₂ : MEntry} (h₁ : e₁ ∈ L) (h₂ : e₂ ∈ L) {r₁ r₂ : Row} (hr₁ : r₁ ∈ e₁.rows)
    (hr₂ : r₂ ∈ e₂.rows) (hn : r₁.name = r₂.name) : e₁ = e₂ := by
  induction L with
  | nil => cases h₁
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append] at hnd
    have ⟨_, hndL, hdisj⟩ := List.nodup_append.mp hnd
    have hmemA : ∀ r ∈ a.rows, r.name ∈ a.rows.map (·.name) := fun r hr => List.mem_map_of_mem hr
    have hmemL : ∀ e ∈ L, ∀ r ∈ e.rows, r.name ∈ (L.flatMap (·.rows)).map (·.name) :=
      fun e he r hr => List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, he, hr⟩)
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd hn (hdisj _ (hmemA r₁ hr₁) _ (hmemL e₂ h₂' r₂ hr₂))
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd hn.symm (hdisj _ (hmemA r₂ hr₂) _ (hmemL e₁ h₁' r₁ hr₁))
      · exact ih hndL h₁' h₂'

theorem allRows_toK (k : KM) : allRows k.toK.entries = k.entries.flatMap (·.rows) := by
  simp [allRows, KM.toK, List.flatMap_map]

theorem mem_toK_take {k : KM} {i : Nat} {e : Entry} (he : e ∈ k.toK.entries.take i) :
    ∃ me ∈ k.entries, ∃ j, k.entries[j]? = some me ∧ j < i ∧ me.toEntry = e := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  have hji : j < i := by
    by_contra hge
    rw [List.getElem?_take_eq_none (by omega)] at hj
    cases hj
  rw [List.getElem?_take_of_lt hji] at hj
  simp only [KM.toK, List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨me, hme, rfl⟩ := hj
  exact ⟨me, List.mem_of_getElem? hme, j, hme, hji, rfl⟩

theorem VisibleAt_some_iff {k : KM} {o : ModIdx} {n : Name} :
    VisibleAt k (some o) n ↔ ∀ ow, k.ownerOf n = some ow → ow ∈ closureOfAt k o := by
  unfold VisibleAt
  cases k.ownerOf n <;> simp

theorem closureOfAt_of_view_some {k : KM} {v : View} (hv : k.view = some v) (o : ModIdx) :
    closureOfAt k o = if v.module = o then v.closure else closureReach k.artifacts ([o]) := by
  simp [closureOfAt, hv]

theorem closureOfAt_of_view_none {k : KM} (hv : k.view = none) (o : ModIdx) :
    closureOfAt k o = closureReach k.artifacts ([o]) := by
  simp [closureOfAt, hv]

theorem ArtifactsClosed.direct_mem {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) {p : ModIdx × Nat × Installed} (hp : p ∈ arts) {d : ModIdx}
    (hd : d ∈ p.2.2.direct) : ∃ q ∈ arts, q.1 = d := by
  induction hcl with
  | nil => cases hp
  | @cons idx ts art rest hdir _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨q, hq, hqd⟩ := hdir d hd
      exact ⟨q, List.mem_cons_of_mem _ hq, hqd⟩
    · obtain ⟨q, hq, hqd⟩ := ih hp
      exact ⟨q, List.mem_cons_of_mem _ hq, hqd⟩

theorem mem_closureReach_single {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) {o m : ModIdx} (hm : m ∈ closureReach arts ([o])) :
    m = o ∨ ∃ p ∈ arts, p.1 = m :=
  closureReach_ind (P := fun m => m = o ∨ ∃ p ∈ arts, p.1 = m)
    (fun x hx => Or.inl (by simpa using hx))
    (fun _ _ _ _ hart _ hd => Or.inr (hcl.direct_mem hart hd)) m hm

theorem eq_of_mem_of_key_nodup {arts : List (ModIdx × Nat × Installed)}
    (hnd : (arts.map Prod.fst).Nodup) {p q : ModIdx × Nat × Installed} (hp : p ∈ arts)
    (hq : q ∈ arts) (hpq : p.1 = q.1) : p = q :=
  List.inj_on_of_nodup_map hnd hp hq hpq

/-! ### Basic membership and closure properties of `cone` -/

/-- `coneIter` is monotone in its initial name list (`cur ⊆ coneIter ... cur`).
Proof idea: `cur ⊆ coneStep ... cur` by `List.mem_append_left`, then induct on `n`. -/
theorem coneIter_subset (before : List Entry) (rows : List Row) (n : Nat) (cur : List Name) :
    ∀ x, x ∈ cur → x ∈ coneIter before rows n cur := by
  rw [coneIter_eq]
  exact GClosure.subset_iter _ _ _ n cur

/-- `coneStep` is monotone in `cur`.
Proof idea: unfold `coneStep` and check both sides of `++`. -/
theorem coneStep_mono (before : List Entry) (rows : List Row) {cur₁ cur₂ : List Name}
    (hsub : ∀ x, x ∈ cur₁ → x ∈ cur₂) :
    ∀ x, x ∈ coneStep before rows cur₁ → x ∈ coneStep before rows cur₂ := by
  exact GClosure.step_mono rows (·.name) (fun r => r.refs ++ indBlockSiblings before r.name) hsub

/-- Every row in `logical before` whose name lies in the seed belongs to `cone`.
Proof idea: unfold `cone`, use `coneIter_subset` and `List.mem_filter`. -/
theorem mem_cone_of_seed {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r : Row} (hr : r ∈ logical before)
    (hseed : r.name ∈ d.mentions ++ sp ++ rs.flatMap Row.refs) :
    r ∈ cone sp before d rs := by
  exact mem_cone_iff.mpr ⟨hr, GClosure.subset_iter _ _ _ _ _ _ hseed⟩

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
  obtain ⟨hrL, hrS⟩ := mem_cone_iff.mp hr
  exact mem_cone_iff.mpr ⟨hr', GClosure.closed _ _ _ hrL hrS (List.mem_append_left _ href)⟩

/-- `cone` is closed under inductive-block siblings.
Proof idea: same fixpoint property of `coneIter` at `rows.length` steps, using `indBlockSiblings`. -/
theorem cone_closed_indBlockSiblings {sp : List Name} {before : List Entry} {d : Decl}
    {rs : List Row} {r r' : Row} (hr : r ∈ cone sp before d rs)
    (hsib : r'.name ∈ indBlockSiblings before r.name) (hr' : r' ∈ logical before) :
    r' ∈ cone sp before d rs := by
  obtain ⟨hrL, hrS⟩ := mem_cone_iff.mp hr
  exact mem_cone_iff.mpr ⟨hr', GClosure.closed _ _ _ hrL hrS (List.mem_append_right _ hsib)⟩

/-- Elimination principle for `cone`: any predicate `P : Name → Prop` containing `seed` and closed
under `Row.refs` and `indBlockSiblings` on `logical before` holds on every row in `cone`.
Proof idea: induct on `n` in `coneIter before (logical before) n seed`. -/
theorem cone_ind {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {P : Name → Prop}
    (hbase : ∀ n ∈ d.mentions ++ sp ++ rs.flatMap Row.refs, P n)
    (hrefs : ∀ r ∈ logical before, P r.name → ∀ n ∈ r.refs, P n)
    (hsibs : ∀ r ∈ logical before, P r.name → ∀ n ∈ indBlockSiblings before r.name, P n) :
    ∀ r ∈ cone sp before d rs, P r.name := by
  intro r hr
  obtain ⟨_, hrS⟩ := mem_cone_iff.mp hr
  refine GClosure.iter_ind _ _ _ _ _ hbase ?_ _ hrS
  intro x hx hPx y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hrefs x hx hPx y hy
  · exact hsibs x hx hPx y hy

/-! ### Prefix stability of `ownerOf` and `VisibleAt` -/

/-- For a row installed in `k.entries.take i`, `ownerOf` in `k` equals its entry's `owner`.
Proof idea: `KM.allRows_names_nodup` ensures `find?` finds the unique entry containing `r.name`. -/
theorem KM.ownerOf_of_mem_entry {k : KM} (h : KM.Inv k) {e : MEntry} (he : e ∈ k.entries)
    {r : Row} (hr : r ∈ e.rows) :
    k.ownerOf r.name = e.owner := by
  have hnd : ((k.entries.flatMap (·.rows)).map (·.name)).Nodup := by
    simpa [allRows_toK] using KM.allRows_names_nodup h
  unfold KM.ownerOf
  cases hf : k.entries.find? (fun e => e.rows.any (·.name == r.name)) with
  | none =>
    have := List.find?_eq_none.mp hf e he
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at this
    exact absurd rfl (this r hr)
  | some e' =>
    have hmem := List.mem_of_find?_eq_some hf
    obtain ⟨r', hr', hn⟩ := List.any_eq_true.mp
      (List.find?_some (p := fun e : MEntry => e.rows.any fun x => x.name == r.name) hf)
    have := entry_eq_of_names_nodup hnd hmem he hr' hr (by simpa using hn)
    subst this
    rfl

/-- Transitivity of `closureOfAt` in a valid `KM` state: if `ow ∈ closureOfAt k o`, then
`closureOfAt k ow ⊆ closureOfAt k o`.
Proof idea: if `o` is the active view (`h.viewOK`), `v.closure` is closed under `art.direct`, so
`closureReach_ind` yields `closureReach k.artifacts [ow] ⊆ v.closure`; otherwise use
`closureReach_trans`. -/
theorem closureOfAt_trans {k : KM} (h : KM.Inv k) {o ow ow' : ModIdx}
    (h₁ : ow ∈ closureOfAt k o) (h₂ : ow' ∈ closureOfAt k ow) :
    ow' ∈ closureOfAt k o := by
  have hcl := h.artifactsClosed
  have hkeys := h.artifactsNodup.1
  cases hv : k.view with
  | none =>
    rw [closureOfAt_of_view_none hv] at h₁ h₂ ⊢
    exact closureReach_trans h₁ h₂
  | some v =>
    have hvok := h.viewOK
    rw [hv] at hvok
    obtain ⟨_, _, hnoart, hclos, _⟩ := hvok
    have hnokey : ∀ p ∈ k.artifacts, p.1 ≠ v.module :=
      fun p hp => hnoart p hp (h.artifactsMono.2 p hp)
    rw [closureOfAt_of_view_some hv] at h₁ h₂ ⊢
    by_cases ho : v.module = o
    · rw [if_pos ho] at h₁ ⊢
      by_cases hw : v.module = ow
      · rw [if_pos hw] at h₂
        exact h₂
      · rw [if_neg hw] at h₂
        refine closureReach_ind (P := fun x => x ∈ v.closure)
          (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact hx ▸ h₁)
          ?_ ow' h₂
        intro m ts art d hart hm hd
        have hne : m ≠ v.module := hnokey _ hart
        obtain ⟨p, hp, hp1, _, hdir⟩ := hclos m hm hne
        have hpeq : p = (m, ts, art) := eq_of_mem_of_key_nodup hkeys hp hart hp1
        subst hpeq
        exact hdir d hd
    · rw [if_neg ho] at h₁ ⊢
      by_cases hw : v.module = ow
      · exfalso
        rcases mem_closureReach_single hcl h₁ with hwo | ⟨p, hp, hp1⟩
        · exact ho (hw.trans hwo)
        · exact hnokey p hp (hp1.trans hw.symm)
      · rw [if_neg hw] at h₂
        exact closureReach_trans h₁ h₂

/-- Every inductive-block sibling of a row owned by `ow` has the same owner `ow` (both live in the
same `MEntry`!).
Proof idea: `KM.allRows_names_nodup` forces the unique entry matching `r.name` in `indBlockSiblings`
to be the entry owning `r`, so every sibling in `e.rows` shares `e.owner`. -/
theorem ownerOf_indBlockSibling {k : KM} (h : KM.Inv k) {i : Nat} {r : Row} {n : Name}
    (hr : r ∈ logical (k.toK.entries.take i))
    (hsib : n ∈ indBlockSiblings (k.toK.entries.take i) r.name) :
    k.ownerOf n = k.ownerOf r.name := by
  unfold indBlockSiblings at hsib
  obtain ⟨e, he, hn⟩ := List.mem_flatMap.mp hsib
  obtain ⟨me, hme, _, _, _, rfl⟩ := mem_toK_take he
  split at hn
  · split at hn
    · rename_i hany
      obtain ⟨rr, hrr, hrrn⟩ := List.any_eq_true.mp hany
      obtain ⟨rn, hrn, rfl⟩ := List.mem_map.mp hn
      have hrrn' : rr.name = r.name := by simpa using hrrn
      rw [KM.ownerOf_of_mem_entry h hme hrn, ← hrrn', KM.ownerOf_of_mem_entry h hme hrr]
    · cases hn
  · cases hn

/-- Lemma M1 when every entry before `e` is owned: every row in `e`'s cone is visible to its
owner. -/
theorem cone_in_closure_of_owned_before {k : KM} (h : KM.Inv k) {i : Nat} {e : MEntry}
    (hown : ∀ j me, k.entries[j]? = some me → j < i → me.owner.isSome)
    (he : k.entries[i]? = some e) {o : ModIdx} (ho : e.owner = some o) :
    ∀ r ∈ cone e.spelled (k.toK.entries.take i) e.decl e.rows,
      VisibleAt k (some o) r.name := by
  refine cone_ind (P := fun n => VisibleAt k (some o) n) ?_ ?_ ?_
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · rcases List.mem_append.mp hn with hn | hn
      · have := (h.depsVisible i e he n (List.mem_append_left _ hn)).2
        rwa [ho] at this
      · have := (h.spelledVisible i e he n hn).2.2.2
        rwa [ho] at this
    · have := (h.depsVisible i e he n (List.mem_append_right _ hn)).2
      rwa [ho] at this
  · intro r hr hP n hn
    have hrA : r ∈ allRows (k.toK.entries.take i) := (List.mem_filter.mp hr).1
    obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp hrA
    obtain ⟨me, hme, j, hj, hji, rfl⟩ := mem_toK_take he'
    obtain ⟨owr, howr⟩ := Option.isSome_iff_exists.mp (hown j me hj hji)
    have hownr : k.ownerOf r.name = some owr := (KM.ownerOf_of_mem_entry h hme hre').trans howr
    have hwr : owr ∈ closureOfAt k o := VisibleAt_some_iff.mp hP owr hownr
    have hvis := (h.depsVisible j me hj n
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hre', hn⟩))).2
    rw [howr] at hvis
    refine VisibleAt_some_iff.mpr fun ow hown => ?_
    exact closureOfAt_trans h hwr (VisibleAt_some_iff.mp hvis ow hown)
  · intro r hr hP n hn
    have heq := ownerOf_indBlockSibling h hr hn
    refine VisibleAt_some_iff.mpr fun ow hown => ?_
    exact VisibleAt_some_iff.mp hP ow (heq ▸ hown)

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
  refine cone_in_closure_of_owned_before h (fun j me hj hji => ?_) he ho
  exact h.ownedPrefix i e he (by rw [ho]; rfl) j hji me hj

/-- Corollary of Lemma M1 when `NoUnowned k` holds (as required by `beginModule` and
`importModule`): every row in `e`'s cone has an explicit owner `ow ∈ closureOfAt k o`.
Proof idea: combine `cone_in_closure` with `NoUnowned k` and `KM.ownerOf_of_mem_entry`. -/
theorem cone_in_closure_owned {k : KM} (h : KM.Inv k) (hno : NoUnowned k) {i : Nat} {e : MEntry}
    (he : k.entries[i]? = some e) {o : ModIdx} (ho : e.owner = some o) :
    ∀ r ∈ cone e.spelled (k.toK.entries.take i) e.decl e.rows,
      ∃ ow, k.ownerOf r.name = some ow ∧ ow ∈ closureOfAt k o := by
  intro r hr
  have hvis := cone_in_closure h he ho r hr
  have hrA : r ∈ allRows (k.toK.entries.take i) := (List.mem_filter.mp (cone_sublist _ _ _ _ |>.subset hr)).1
  obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp hrA
  obtain ⟨me, hme, _, _, _, rfl⟩ := mem_toK_take he'
  obtain ⟨owr, howr⟩ := Option.isSome_iff_exists.mp (hno me hme)
  have hownr : k.ownerOf r.name = some owr := (KM.ownerOf_of_mem_entry h hme hre').trans howr
  exact ⟨owr, hownr, VisibleAt_some_iff.mp hvis owr hownr⟩

/-! ### Cone transport under `Renaming` (bridges Lemma D to Lemmas M2 & M3) -/

/-- `Term.mentions` commutes with `Renaming`.
Proof idea: structural induction on `t`. -/
theorem Term.mentions_rename (φ : Renaming) (t : Term) :
    (t.rename φ).mentions = t.mentions.map φ.f := by
  induction t with
  | _ => simp_all [Term.rename, Term.mentions]

theorem Decl.mentions_rename (φ : Renaming) (d : Decl) :
    (d.rename φ).mentions = d.mentions.map φ.f := by
  cases d <;> simp [Decl.rename, Decl.mentions, Signature.rename, IndDecl.rename,
    CtorDecl.rename, MutualDef.rename, Term.mentions_rename, List.map_flatMap, List.flatMap_map,
    Function.comp_def]

theorem Kind.refs_rename (φ : Renaming) (kd : Kind) :
    (kd.rename φ).refs = kd.refs.map φ.f := by
  cases kd <;> simp [Kind.rename, Kind.refs, Rule.rename, Term.mentions_rename,
    List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem Row.refs_rename (φ : Renaming) (r : Row) :
    (r.rename φ).refs = r.refs.map φ.f := by
  simp [Row.rename, Row.refs, Term.mentions_rename, Kind.refs_rename]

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
  have key : ∀ n ∈ GClosure.iter (logical before) (·.name)
      (fun r => r.refs ++ indBlockSiblings before r.name) (logical before).length
      (d.mentions ++ sp ++ rs.flatMap Row.refs),
      φ.f n ∈ GClosure.iter (logical before') (·.name)
        (fun r => r.refs ++ indBlockSiblings before' r.name) (logical before').length
        ((d.rename φ).mentions ++ sp ++ (rs.map (·.rename φ)).flatMap Row.refs) := by
    intro n hn
    have := GClosure.iter_ind (logical before) (·.name)
      (fun r => r.refs ++ indBlockSiblings before r.name) (P := fun n =>
        n ∈ GClosure.iter (logical before) (·.name)
          (fun r => r.refs ++ indBlockSiblings before r.name) (logical before).length
          (d.mentions ++ sp ++ rs.flatMap Row.refs) ∧
        φ.f n ∈ GClosure.iter (logical before') (·.name)
          (fun r => r.refs ++ indBlockSiblings before' r.name) (logical before').length
          ((d.rename φ).mentions ++ sp ++ (rs.map (·.rename φ)).flatMap Row.refs))
      (logical before).length (d.mentions ++ sp ++ rs.flatMap Row.refs) ?_ ?_ n hn
    · exact this.2
    · intro y hy
      refine ⟨GClosure.subset_iter _ _ _ _ _ y hy, GClosure.subset_iter _ _ _ _ _ _ ?_⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hy ⊢
      rw [Decl.mentions_rename]
      rcases hy with (hy | hy) | ⟨r, hr, hy⟩
      · exact Or.inl (Or.inl (List.mem_map_of_mem hy))
      · exact Or.inl (Or.inr (by rw [φ.fixed y (hsp hy)]; exact hy))
      · refine Or.inr ⟨r.rename φ, ⟨r, hr, rfl⟩, ?_⟩
        rw [Row.refs_rename]
        exact List.mem_map_of_mem hy
    · rintro x hx ⟨hxS, hxS'⟩ y hy
      have hxc : x ∈ cone sp before d rs := mem_cone_iff.mpr ⟨hx, hxS⟩
      refine ⟨GClosure.closed _ _ _ hx hxS hy, ?_⟩
      have hx' := hrows x hxc
      refine GClosure.closed (logical before') (·.name)
        (fun r => r.refs ++ indBlockSiblings before' r.name) (x := x.rename φ) hx' hxS' ?_
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (by rw [Row.refs_rename]; exact List.mem_map_of_mem hy)
      · exact List.mem_append_right _ (hsibs x hxc y hy)
  intro r hr
  obtain ⟨_, hrS⟩ := mem_cone_iff.mp hr
  exact mem_cone_iff.mpr ⟨hrows r hr, key r.name hrS⟩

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
      ∃ n ∈ indBlockSiblings before r.name, n' = φ.f n ∧
        ∀ r' ∈ logical before', r'.name = n' → ∃ r₀ ∈ logical before, r₀.name = n) :
    ∀ r', r' ∈ cone sp before' (d.rename φ) (rs.map (·.rename φ)) ↔
      ∃ r ∈ cone sp before d rs, r' = r.rename φ := by
  have hback' : ∀ n, n ∈ GClosure.iter (logical before) (·.name)
        (fun r => r.refs ++ indBlockSiblings before r.name) (logical before).length
        (d.mentions ++ sp ++ rs.flatMap Row.refs) →
      ∀ r' ∈ logical before', r'.name = φ.f n → (∃ r₀ ∈ logical before, r₀.name = n) →
        ∃ r ∈ cone sp before d rs, r' = r.rename φ := by
    intro n hnS r' hr' hn' hex
    obtain ⟨r, hr, hrn, rfl⟩ := hback n hex r' hr' hn'
    exact ⟨r, mem_cone_iff.mpr ⟨hr, hrn ▸ hnS⟩, rfl⟩
  intro r'
  constructor
  · intro hr'
    obtain ⟨hr'L, hr'S⟩ := mem_cone_iff.mp hr'
    refine GClosure.iter_ind (logical before') (·.name)
      (fun r => r.refs ++ indBlockSiblings before' r.name)
      (P := fun n' => ∀ r' ∈ logical before', r'.name = n' →
        ∃ r ∈ cone sp before d rs, r' = r.rename φ) _ _ ?_ ?_ r'.name hr'S r' hr'L rfl
    · intro n' hn' r'' hr'' hn''
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hn'
      rw [Decl.mentions_rename] at hn'
      have hseed : ∀ n, n ∈ d.mentions ++ sp ++ rs.flatMap Row.refs → n' = φ.f n →
          ∃ r ∈ cone sp before d rs, r'' = r.rename φ := by
        intro n hn hnn
        subst hnn
        exact hback' n (GClosure.subset_iter _ _ _ _ _ n hn) r'' hr'' hn''
          (hseedBack n hn r'' hr'' hn'')
      rcases hn' with (hn' | hn') | ⟨rr, ⟨r₀, hr₀, rfl⟩, hn'⟩
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hn'
        exact hseed n (List.mem_append_left _ (List.mem_append_left _ hn)) rfl
      · exact hseed n' (List.mem_append_left _ (List.mem_append_right _ hn'))
          (φ.fixed n' (hsp hn')).symm
      · rw [Row.refs_rename] at hn'
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hn'
        exact hseed n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r₀, hr₀, hn⟩)) rfl
    · intro x' hx' hPx y' hy' r'' hr'' hn''
      obtain ⟨x, hx, rfl⟩ := hPx x' hx' rfl
      have hxS := (mem_cone_iff.mp hx).2
      rcases List.mem_append.mp hy' with hy' | hy'
      · rw [Row.refs_rename] at hy'
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hy'
        exact hback' n (GClosure.closed _ _ _ (mem_cone_iff.mp hx).1 hxS
            (List.mem_append_left _ hn)) r'' hr'' hn''
          (hrefBack x hx n hn r'' hr'' hn'')
      · obtain ⟨n, hn, rfl, hex⟩ := hsibBack x hx y' hy'
        exact hback' n (GClosure.closed _ _ _ (mem_cone_iff.mp hx).1 hxS
            (List.mem_append_right _ hn)) r'' hr'' hn'' (hex r'' hr'' hn'')
  · rintro ⟨r, hr, rfl⟩
    exact cone_rename_subset hsp hrows hsibFwd r hr

end Model
