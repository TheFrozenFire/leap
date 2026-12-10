import Layered.Check.MapSpec
import Layered.Check.EnvName
import Layered.Check.ArcLaw
import Layered.Check.Unwind

/-!
# Installing a Declaration

`Environment::insert` (`env.rs:632-645`) refuses a name that is already declared, and otherwise
writes the row at the declaration's name and drops the checking tables. The rows after it are the
earlier rows updated at that name, and the name tables are untouched.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Check

theorem lawfulEq_u32 : LawfulEq core.cmp.EqU32 := by
  intro a b
  rw [Leap.Refinement.Models.eqSpec_u32 a b]
  congr

theorem decls_mut_back {ev : env.Environment} {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment}
    (h : env.Environment.decls_mut ev = Result.ok (m, back)) (m' : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    m = ev.decls ∧ (back m').decls = m' ∧ (back m').checking_cache = none ∧ (back m').names = ev.names ∧
      (back m').name_map = ev.name_map ∧ (back m').name_keys = ev.name_keys ∧
      (back m').name_intern = ev.name_intern := by
  unfold env.Environment.decls_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `decls_mut`'s write-back leaves every environment field but `decls` and `checking_cache` alone. -/
theorem decls_mut_back_fields {ev : env.Environment} {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment}
    (h : env.Environment.decls_mut ev = Result.ok (m, back)) (m' : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    (back m').decls_ledger.holders = ev.decls_ledger.holders ∧
      (back m').names_ledger = ev.names_ledger ∧
      (back m').saved_decls_undo = ev.saved_decls_undo ∧
      (back m').compact_name_intern = ev.compact_name_intern ∧
      (back m').written = ev.written := by
  unfold env.Environment.decls_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- `inductive.replace` (an `Environment::put`) keeps the ledgers' holders, the saved-decls undo
counter, the compact name intern table and the written-label list of the input's environment.
(`decls_ledger.label` and `last_label` are the map's own mutation label and do change.) -/
theorem replace_env_fields {inp inp' : parse.Input} {d : env.Decl}
    (h : inductive.replace inp d = Result.ok inp') :
    inp'.env.decls_ledger.holders = inp.env.decls_ledger.holders ∧
      inp'.env.names_ledger = inp.env.names_ledger ∧
      inp'.env.saved_decls_undo = inp.env.saved_decls_undo ∧
      inp'.env.compact_name_intern = inp.env.compact_name_intern := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, hput, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.put at hput
  split at hput
  · obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    cases Result.ok_injective hput
    obtain ⟨a1, a2, a3, a4, -⟩ := decls_mut_back_fields hdm _
    exact ⟨a1, a2, a3, a4⟩
  · obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    cases Result.ok_injective hput
    obtain ⟨a1, a2, a3, a4, -⟩ := decls_mut_back_fields hdm _
    exact ⟨a1, a2, a3, a4⟩

/-- Writing the row of `d` through `Environment::decls_mut` updates the rows at `d.name` and keeps
the name tables. -/
theorem decls_insert_rows {ev ev0 : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    {m1 m2 : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment} (h : EnvRows ev rows)
    (hdm : env.Environment.decls_mut ev0 = Result.ok (m1, back)) (hdec : ev0.decls = ev.decls)
    (hnm : ev0.names = ev.names) (hnmap : ev0.name_map = ev.name_map) (hnk : ev0.name_keys = ev.name_keys)
    (hni : ev0.name_intern = ev.name_intern)
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m1 d.name d = Result.ok m2) :
    EnvRows (back m2) (Function.update rows d.name (some d)) ∧ (back m2).names = ev.names ∧
      (back m2).name_map = ev.name_map ∧ (back m2).name_keys = ev.name_keys ∧
      (back m2).name_intern = ev.name_intern := by
  sorry

/-- `Environment::put` writes `d` at `d.name` and keeps the name tables. -/
theorem env_put_rows {ev ev0 ev' : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : EnvRows ev rows) (hpu : env.Environment.put ev0 d = Result.ok ev')
    (hd : ev0.decls = ev.decls) (hn : ev0.names = ev.names) (hm : ev0.name_map = ev.name_map)
    (hk : ev0.name_keys = ev.name_keys) (hint : ev0.name_intern = ev.name_intern) :
    EnvRows ev' (Function.update rows d.name (some d)) ∧
      ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧ ev'.name_keys = ev.name_keys ∧
      ev'.name_intern = ev.name_intern := by
  unfold env.Environment.put at hpu
  cases hw : ev0.written with
  | none =>
    rw [hw] at hpu; dsimp only at hpu
    obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
    obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
    cases Result.ok_injective hpu
    exact decls_insert_rows h hdm hd hn hm hk hint hins
  | some w =>
    rw [hw] at hpu; dsimp only at hpu
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
    obtain ⟨w1, _, hpu⟩ := bind_eq_ok hpu
    obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
    obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
    cases Result.ok_injective hpu
    exact decls_insert_rows h hdm hd hn hm hk hint hins

/-- An accepted `Environment::insert` of `d` writes the row of `d.name`, which was undeclared. -/
theorem env_insert_rows {ev ev' : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : EnvRows ev rows) (hi : env.Environment.insert ev d = Result.ok (.Ok (), ev')) :
    rows d.name = none ∧ EnvRows ev' (Function.update rows d.name (some d)) ∧
      ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧ ev'.name_keys = ev.name_keys ∧
      ev'.name_intern = ev.name_intern := by
  sorry

private theorem map_insert_if_absent_refused {K V : Type} [DecidableEq K]
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : storage.StableHash K}
    {C : core.clone.Clone K} {P : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {key : K} {value : V}
    (law : LawfulEq E)
    (h : storage.Map.insert_if_absent H E SH C P m key value = .ok (false, m')) : m' = m := by
  unfold storage.Map.insert_if_absent at h
  obtain ⟨step, run, h⟩ := bind_eq_ok h
  cases step with
  | inl _ =>
    peel h as ⟨present, _found⟩
    cases present with
    | true => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
  | inr out =>
    obtain ⟨b, output⟩ := out
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases flat : m.flat
    · cases undo : m.undo
      · simp only [flat, undo, core.option.Option.is_none] at run
        obtain ⟨⟨entry, back⟩, got, run⟩ := bind_eq_ok run
        cases entry with
        | Vacant ve =>
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective run))).1
        | Occupied oe =>
          have hout := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective run))).2
          rw [← hout]
          unfold std.collections.hash.map.HashMap.entry at got
          rw [search_find (B := ⟨fun k => .ok k⟩) (f := id) (fun _ => rfl) law, bind_ok] at got
          split at got
          · rename_i stored v hf
            obtain ⟨he, hb⟩ := Prod.mk.inj (Result.ok_injective got)
            cases he
            subst back
            have atKey := List.mem_of_find?_eq_some hf
            have same : (KernelModel.updateValue m.local.contents stored v).entries =
                m.local.contents.entries := by
              unfold KernelModel.updateValue
              simp only
              conv_rhs => rw [← List.map_id m.local.contents.entries]
              apply List.map_congr_left
              intro x mem
              by_cases keyEq : x.1 = stored
              · have eq : x = (stored, v) := by
                  have unique := m.local.contents.unique
                  rw [List.nodup_iff_injective_get] at unique
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
                  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem atKey
                  have ij := @unique ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
                    (by simpa [hjv] using keyEq)
                  have := congrArg Fin.val ij
                  simp only at this
                  subst j
                  exact hjv
                simp [eq]
              · simp [keyEq]
            have mapExt (a b : KernelModel.FiniteMap K V) (eq : a.entries = b.entries) : a = b := by
              cases a
              cases b
              cases eq
              rfl
            have hashExt (a b : std.collections.hash.map.HashMap K V
                rustc_hash.FxBuildHasher alloc.alloc.Global) (eq : a.contents = b.contents) : a = b := by
              cases a
              cases b
              cases eq
              rfl
            have mapEq : (⟨KernelModel.updateValue m.local.contents stored v, by
                simpa [KernelModel.updateValue] using m.local.sizeBound⟩ :
                std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global) = m.local :=
              hashExt _ _ (mapExt _ _ same)
            dsimp only
            rw [mapEq, ← flat, ← undo]
          · split at got
            · cases (Prod.mk.inj (Result.ok_injective got)).1
            · simp at got
      · simp only [flat, undo, core.option.Option.is_none] at run
        cases Result.ok_injective run
    · simp only [flat, core.option.Option.is_none] at run
      cases Result.ok_injective run

/-- A refused insertion returns the environment unchanged. -/
theorem env_insert_err {ev ev' : env.Environment} {d : env.Decl} {e : error_ast.Error error.Diagnostic}
    (h : env.Environment.insert ev d = Result.ok (.Err e, ev')) : ev' = ev := by
  unfold env.Environment.insert env.Environment.insert_arc at h
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at h
  by_cases anon : d.name = 0#u32
  · simp only [anon, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  simp only [anon, ↓reduceIte] at h
  obtain ⟨held, _, h⟩ := bind_eq_ok h
  obtain ⟨step, choose, h⟩ := bind_eq_ok h
  have keep : match step with
      | .inl out => out = ev
      | .inr out => (∃ err, out.1 = .Err err) → out.2 = ev := by
    cases held with
    | true =>
      simp only [↓reduceIte] at choose
      cases Result.ok_injective choose
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at choose
      obtain ⟨path, select, choose⟩ := bind_eq_ok choose
      have keepPath : match path with
          | .inl m => m = ev.decls
          | .inr out => (∃ err, out.1 = .Err err) → out.2 = ev := by
        by_cases noWrites : core.option.Option.is_none ev.written = true
        · rw [ite_eq_left noWrites] at select
          obtain ⟨⟨opened, back⟩, borrow, select⟩ := bind_eq_ok select
          rcases arcGetMutLaw ev.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective select
            exact restore
          · obtain ⟨⟨added, m⟩, insert, select⟩ := bind_eq_ok select
            cases added with
            | true =>
              obtain ⟨⟨_, _⟩, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              rintro ⟨err, bad⟩
              change core.result.Result.Ok () = core.result.Result.Err err at bad
              cases bad
            | false =>
              have same := map_insert_if_absent_refused lawfulEq_u32 insert
              iterate 6 obtain ⟨_, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              intro _
              rw [restore, same]
        · rw [ite_eq_right noWrites] at select
          cases Result.ok_injective select
          rfl
      cases path with
      | inl m => cases Result.ok_injective choose; cases keepPath; rfl
      | inr out => cases Result.ok_injective choose; exact keepPath
  cases step with
  | inl out =>
    rw [show out = ev from keep] at h
    peel h as ⟨present, _found⟩
    cases present with
    | true =>
      simp only [↓reduceIte] at h
      unwind h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      peel h as ⟨out, _put⟩
      cases (Prod.mk.inj (Result.ok_injective h)).1
  | inr out =>
    cases Result.ok_injective h
    exact keep ⟨e, rfl⟩

#print axioms env_insert_err
#print axioms decls_mut_back

end Layered.Check
