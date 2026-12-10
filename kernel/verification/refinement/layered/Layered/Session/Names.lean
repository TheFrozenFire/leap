import Layered.Session.Spelling

/-!
# The physical core across the name builders

Interning a name component keeps every old row, cell and display, appends at most the key at the old length, and maps its text. A fixed spelling's text keeps mapping to its slot: an old slot's derivation reads only old cells, and a new slot's text is mapped to the one slot that denotes the spelling.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Check

namespace Layered.Session

/-- The rows stay those of an environment whose declarations are kept and whose checking cache is kept or cleared. -/
theorem _root_.Layered.Check.EnvRows.of_declsKept {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows)
    (hk : DeclsKept ev ev') : EnvRows ev' rows := by
  obtain ⟨hd, hc⟩ := hk
  rcases hc with hc | hc
  · exact { map := fun n => by rw [lookupDeclInMap, hd]; exact h.map n
            names := h.names
            dense := fun c ds hcc => h.dense c ds (hc ▸ hcc)
            metaAbsent := fun c ms hcc => h.metaAbsent c ms (hc ▸ hcc)
            metaClass := fun c ms hcc => h.metaClass c ms (hc ▸ hcc)
            metaNonrec := fun c ms hcc => h.metaNonrec c ms (hc ▸ hcc)
            metaPresent := fun c ms hcc => h.metaPresent c ms (hc ▸ hcc) }
  · exact { map := fun n => by rw [lookupDeclInMap, hd]; exact h.map n
            names := h.names
            dense := fun _ _ hcc => by rw [hc] at hcc; cases hcc
            metaAbsent := fun _ _ hcc => by rw [hc] at hcc; cases hcc
            metaClass := fun _ _ hcc => by rw [hc] at hcc; cases hcc
            metaNonrec := fun _ _ hcc => by rw [hc] at hcc; cases hcc
            metaPresent := fun _ _ hcc => by rw [hc] at hcc; cases hcc }

/-- A derivation over grown keys whose parents precede their children reads only the old cells below its slot. -/
theorem denotes_restrict {keys keys' : Nat → Option env.NameKey} {L : Nat} (hagree : ∀ i < L, keys' i = keys i)
    (hs : ∀ i p s, keys' i = some (.Str p s) → p.val < i) (hn : ∀ i p k, keys' i = some (.Num p k) → p.val < i)
    {n : U32} {sp : Lean.Name} (hd : NameKeyDenotes keys' n sp) (hl : n.val < L) : NameKeyDenotes keys n sp := by
  induction hd with
  | root hk => exact .root (hagree _ hl ▸ hk)
  | str hk hu _ ih => exact .str (hagree _ hl ▸ hk) hu (ih (by have := hs _ _ _ hk; omega))
  | num hk _ ih => exact .num (hagree _ hl ▸ hk) (ih (by have := hn _ _ _ hk; omega))

/-- Interning a string component under a live parent (with no compact interner) keeps the name keys consistent. -/
theorem NameKeysOK.strName {ev ev' : env.Environment} {pre n : U32} {part : Str} (hk : NameKeysOK ev)
    (hcomp : ev.compact_name_intern = none)
    (hpre : pre.val < arenaLen ev.name_keys) (hutf : ∃ str, strToUTF8? part = some str)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    NameKeysOK ev' ∧ ev'.compact_name_intern = none := by
  sorry

/-- Interning a numeric component under a live parent (with no compact interner) keeps the name keys consistent. -/
theorem NameKeysOK.numName {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hk : NameKeysOK ev) (hcomp : ev.compact_name_intern = none) (hpre : pre.val < arenaLen ev.name_keys)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    NameKeysOK ev' ∧ ev'.compact_name_intern = none := by
  sorry

/-- Interning a string component under a live parent keeps the physical core. -/
theorem InputCore.envStrName {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {part : Str} {ev' : env.Environment} (hc : InputCore inp rows k) (hpre : pre.val < arenaLen inp.env.name_keys)
    (hutf : ∃ str, strToUTF8? part = some str) (h : env.Environment.str_name inp.env pre part = Result.ok (n, ev')) :
    InputCore { inp with env := ev' } rows k := by
  sorry

/-- Interning a numeric component under a live parent keeps the physical core. -/
theorem InputCore.envNumName {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {num : num_bigint.biguint.BigUint} {ev' : env.Environment} (hc : InputCore inp rows k)
    (hpre : pre.val < arenaLen inp.env.name_keys) (h : env.Environment.num_name inp.env pre num = Result.ok (n, ev')) :
    InputCore { inp with env := ev' } rows k := by
  sorry

theorem input_str_name_call {inp inp' : parse.Input} {pre n : U32} {part : Str}
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    env.Environment.str_name inp.env pre part = Result.ok (n, inp'.env) ∧ inp' = { inp with env := inp'.env } := by
  unfold parse.Input.str_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨he, rfl⟩

theorem input_num_name_call {inp inp' : parse.Input} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (h : parse.Input.num_name inp pre num = Result.ok (n, inp')) :
    env.Environment.num_name inp.env pre num = Result.ok (n, inp'.env) ∧ inp' = { inp with env := inp'.env } := by
  unfold parse.Input.num_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨he, rfl⟩

theorem InputCore.strName {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {part : Str} (hc : InputCore inp rows k) (hpre : pre.val < arenaLen inp.env.name_keys)
    (hutf : ∃ str, strToUTF8? part = some str) (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    InputCore inp' rows k := by
  obtain ⟨intern, returnAt⟩ := input_str_name_call h
  rw [returnAt]
  exact hc.envStrName hpre hutf intern

theorem InputCore.numName {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {num : num_bigint.biguint.BigUint} (hc : InputCore inp rows k) (hpre : pre.val < arenaLen inp.env.name_keys)
    (h : parse.Input.num_name inp pre num = Result.ok (n, inp')) :
    InputCore inp' rows k := by
  obtain ⟨intern, returnAt⟩ := input_num_name_call h
  rw [returnAt]
  exact hc.envNumName hpre intern

end Layered.Session
