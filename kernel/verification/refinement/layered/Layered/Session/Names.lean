import Layered.Session.Spelling

/-!
# The physical core across the name builders

Interning a name key keeps every old row, cell and display, appends at most the key at the old length, and maps its text. A fixed spelling's text keeps mapping to its slot: an old slot's derivation reads only old cells, and a new slot's text is mapped to the one slot that denotes the spelling.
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

/-- What a key needs to be interned: a live parent, and a text component that decodes. -/
def KeyLive (ev : env.Environment) : env.NameKey → Prop
  | .Root => True
  | .Str p s => p.val < arenaLen ev.name_keys ∧ ∃ str, strToUTF8? s = some str
  | .Num p _ => p.val < arenaLen ev.name_keys

/-- Interning a live key keeps the name keys consistent. -/
theorem NameKeysOK.intern {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hk : NameKeysOK ev)
    (hkey : KeyLive ev key) (h : env.Environment.intern_name ev key = Result.ok (n, ev')) : NameKeysOK ev' := by
  obtain ⟨hnt', hget, -, hxk⟩ := intern_name_tables hk.tables h
  obtain ⟨hcells, -, -⟩ := intern_name_shape hk.tables h
  have hnames := (intern_name_facts hk.tables h).2.1
  have hstr : ∀ i p s, arenaCell ev'.name_keys i = some (.Str p s) → p.val < i := by
    intro i p s hc
    rcases hcells i _ hc with hc | ⟨rfl, -, rfl, -⟩
    · exact hk.strParent i p s hc
    · exact hkey.1
  have hnum : ∀ i p k, arenaCell ev'.name_keys i = some (.Num p k) → p.val < i := by
    intro i p k hc
    rcases hcells i _ hc with hc | ⟨rfl, -, rfl, -⟩
    · exact hk.numParent i p k hc
    · exact hkey
  refine ⟨hnt', hstr, hnum, fun i p s hc => ?_, fun sp hsp m q hd hq => ?_⟩
  · rcases hcells i _ hc with hc | ⟨rfl, -, rfl, -⟩
    · exact hk.utf8 i p s hc
    · exact hkey.2
  · -- the text is mapped to some slot, which is then the slot denoting the spelling
    suffices hm : ∃ m', nameGet ev' q = Result.ok (some m') by
      obtain ⟨m', hm'⟩ := hm
      rw [spelling_of_mapped hnt' hsp hd hq hm'] at hm'
      exact hm'
    have hkm : ∃ x, arenaCell ev'.name_keys m.val = some x := by cases hd <;> exact ⟨_, ‹_›⟩
    obtain ⟨x, hx⟩ := hkm
    rcases hcells m.val x hx with hold | ⟨_, _, _, d, m', hd', hm'⟩
    · have hlt : m.val < arenaLen ev.name_keys := arenaCell_some_lt hk.tables.2.1 hold
      have hagree : ∀ i < arenaLen ev.name_keys, arenaCell ev'.name_keys i = arenaCell ev.name_keys i := by
        intro i hi
        obtain ⟨y, hy⟩ := arenaCell_of_lt hk.tables.2.1 hi
        rw [hy, hxk i y hy]
      have hdo := denotes_restrict hagree hstr hnum hd hlt
      obtain ⟨q0, hq0⟩ := arenaCell_of_lt hk.tables.1 (hk.tables.2.2.1 ▸ hlt)
      have hqq : q0 = q := Option.some.inj ((hnames _ _ hq0).symm.trans hq)
      subst hqq
      have hold' := hk.spelling sp hsp m q0 hdo hq0
      rcases hget q0 with hg | ⟨_, _, _, hg⟩
      · exact ⟨m, hg.trans hold'⟩
      · exact ⟨_, hg⟩
    · rw [hq] at hd'
      cases Option.some.inj hd'
      exact ⟨m', hm'⟩

/-- Interning a live key keeps the physical core. -/
theorem InputCore.intern {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {key : env.NameKey}
    {n : U32} {ev' : env.Environment} (hc : InputCore inp rows k) (hkey : KeyLive inp.env key)
    (h : env.Environment.intern_name inp.env key = Result.ok (n, ev')) :
    InputCore { inp with env := ev' } rows k := by
  have hkept := (intern_name_facts hc.keys.tables h).2.2
  have hkeys' := hc.keys.intern hkey h
  obtain ⟨-, -, -, hxk⟩ := intern_name_tables hc.keys.tables h
  obtain ⟨-, hfi, hfm⟩ := intern_name_shape hc.keys.tables h
  have hlen : ∀ i, i < arenaLen inp.env.name_keys → i < arenaLen ev'.name_keys := fun i hi => by
    obtain ⟨y, hy⟩ := arenaCell_of_lt hc.keys.tables.2.1 hi
    exact arenaCell_some_lt hkeys'.tables.2.1 (hxk i y hy)
  have hcells : InputCellsLe inp { inp with env := ev' } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun i y hy => hxk i y hy,
      fun _ d hd => ⟨d, by change lookupDeclInMap ev'.decls _ = _; rw [hkept.1]; exact hd⟩⟩
  obtain ⟨u1, u2, u3, u4, -, -, -, -, u9⟩ := hc.unpacked
  refine
    { rows := hc.rows.of_declsKept hkept
      partialShape := fun m d hd hp => hc.partialShape m d (by rw [lookupDeclInMap, ← hkept.1]; exact hd) hp
      keys := hkeys'
      store := hc.store
      levels := hc.levels
      inst := hc.inst
      unpacked := ⟨u1, u2, u3, u4, hkeys'.tables.1.unpacked, hkeys'.tables.2.1.unpacked,
        by rw [hfm]; exact hc.unpacked.2.2.2.2.2.2.1, by rw [hfi]; exact hc.unpacked.2.2.2.2.2.2.2.1,
        by rw [hkept.1]; exact u9⟩
      views := hc.views.congr rfl rfl
      fingerprints := hc.fingerprintsTo hcells rfl (hc.views.congr rfl rfl) hc.store hc.levels hkeys'.tables.2.1 }

theorem input_str_name_call {inp inp' : parse.Input} {pre n : U32} {part : Str}
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    env.Environment.intern_name inp.env (.Str pre part) = Result.ok (n, inp'.env) ∧
      inp' = { inp with env := inp'.env } := by
  unfold parse.Input.str_name env.Environment.str_name at h
  simp only [core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at h
  obtain ⟨⟨n', ev'⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨hs, rfl⟩

theorem input_num_name_call {inp inp' : parse.Input} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (h : parse.Input.num_name inp pre num = Result.ok (n, inp')) :
    env.Environment.intern_name inp.env (.Num pre num) = Result.ok (n, inp'.env) ∧
      inp' = { inp with env := inp'.env } := by
  unfold parse.Input.num_name env.Environment.num_name at h
  obtain ⟨⟨n', ev'⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨hs, rfl⟩

theorem InputCore.strName {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {part : Str} (hc : InputCore inp rows k) (hpre : pre.val < arenaLen inp.env.name_keys)
    (hutf : ∃ str, strToUTF8? part = some str) (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    InputCore inp' rows k := by
  obtain ⟨intern, returnAt⟩ := input_str_name_call h
  rw [returnAt]
  exact hc.intern (key := .Str pre part) ⟨hpre, hutf⟩ intern

theorem InputCore.numName {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {pre n : U32}
    {num : num_bigint.biguint.BigUint} (hc : InputCore inp rows k) (hpre : pre.val < arenaLen inp.env.name_keys)
    (h : parse.Input.num_name inp pre num = Result.ok (n, inp')) :
    InputCore inp' rows k := by
  obtain ⟨intern, returnAt⟩ := input_num_name_call h
  rw [returnAt]
  exact hc.intern (key := .Num pre num) hpre intern

end Layered.Session
