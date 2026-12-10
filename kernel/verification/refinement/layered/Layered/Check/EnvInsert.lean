import Layered.Check.MapSpec
import Layered.Check.EnvName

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

/-- A refused insertion returns the environment unchanged. -/
theorem env_insert_err {ev ev' : env.Environment} {d : env.Decl} {e : error_ast.Error error.Diagnostic}
    (h : env.Environment.insert ev d = Result.ok (.Err e, ev')) : ev' = ev := by
  sorry

#print axioms decls_mut_back

end Layered.Check
