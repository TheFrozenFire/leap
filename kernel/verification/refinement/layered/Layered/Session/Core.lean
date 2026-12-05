import Layered.Check.InputShape
import Layered.Check.InputBuilders
import Layered.Check.EnvTransaction
import Layered.Check.EnvInsert
import LeapRefinement.EndStatement.Statement

/-!
# The physical core of a live input

`InputCore inp rows k` is what every live input satisfies after every returned call, on either verdict and also on a failed input, with `k` open frames: its declaration rows, its name tables and keys, its term and level arenas with live references, idle module views and valid fingerprint caches.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- The universe cells a universe cell refers to. -/
def univChildren : level_ast.Univ → List U32
  | .Succ a => [a]
  | .Max a b => [a, b]
  | .IMax a b => [a, b]
  | _ => []

/-- Name and level references of term cells are live, and children precede parents. -/
structure TermRefsLive (t : term.Terms) (ev : env.Environment) : Prop where
  nodeNames : ∀ e nd, arenaCell t.scope.nodes e = some nd → ∀ n ∈ nodeConsts nd, n.val < arenaLen ev.name_keys
  nodeLevels : ∀ e nd, arenaCell t.scope.nodes e = some nd → NodeLevelsOK (fun l => l.val < arenaLen t.u.levels) nd
  nodeOrder : ∀ e nd, arenaCell t.scope.nodes e = some nd → ∀ c ∈ nodeChildren nd, c.val < e
  univNames : ∀ l p, arenaCell t.u.levels l = some (.Param p) → p.val < arenaLen ev.name_keys
  univOrder : ∀ l u, arenaCell t.u.levels l = some u → ∀ c ∈ univChildren u, c.val < l

structure NameKeysOK (ev : env.Environment) : Prop where
  tables : NameTablesOK ev
  strParent : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → p.val < i
  numParent : ∀ i p k, arenaCell ev.name_keys i = some (.Num p k) → p.val < i
  utf8 : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → ∃ str, strToUTF8? s = some str
  /-- The text of a slot whose key is a fixed spelling is mapped to that slot. -/
  spelling : ∀ sp ∈ fixedSpellings, ∀ (n : U32) q, NameKeyDenotes (arenaCell ev.name_keys) n sp →
    arenaCell ev.names n.val = some q → nameGet ev q = Result.ok (some n)

/-- The length of a map with `U32` keys. -/
noncomputable abbrev mapLen {V : Type} (m : storage.Map U32 V) : Result Usize :=
  storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m

/-- A map with no flat table and no local entries. -/
def MapEmpty {K V : Type} (m : storage.Map K V) : Prop :=
  m.flat = none ∧ m.«local».contents.entries = []

theorem MapEmpty.len {V : Type} {m : storage.Map U32 V} (h : MapEmpty m) : mapLen m = Result.ok 0#usize := by
  unfold mapLen storage.Map.impl.len
  simp only [core.option.Option.is_none, h.1, Option.isNone, ↓reduceIte,
    std.collections.hash.map.HashMap.len, h.2]
  rfl

theorem MapEmpty.get {V : Type} {m : storage.Map U32 V} (h : MapEmpty m) (n : U32) :
    lookupU32Key m n = Result.ok none := by
  unfold lookupU32Key storage.Map.get
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32]
  simp [h.1, h.2, core.option.Option.is_none]

theorem mapEmpty_default {K V : Type} {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) : MapEmpty m ∧ m.undo = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- An empty map with `k` open checkpoints, each of which saved the empty state. -/
def MapIdle {V : Type} (m : storage.Map U32 V) (k : Nat) : Prop :=
  mapLen m = Result.ok 0#usize ∧ (∀ n, lookupU32Key m n = Result.ok none) ∧ Journaled m (List.replicate k (mapSnap m))

/-- The module views of an input that never entered a module, with `k` open frames. -/
structure ViewsIdle (inp : parse.Input) (k : Nat) : Prop where
  root : inp.root = false
  current : inp.views.current = none
  localMap : mapLen inp.views.«local» = Result.ok 0#usize ∧ ∀ n, lookupU32Key inp.views.«local» n = Result.ok none
  minted : mapLen inp.views.minted = Result.ok 0#usize ∧ ∀ n, lookupU32Key inp.views.minted n = Result.ok none
  copies : MapIdle inp.views.copies k
  copyOf : MapIdle inp.views.copy_of k
  ownerBase : inp.views.owners.base = none
  ownerEntries : inp.views.owners.local.contents.entries = []
  ownerStoredLen : inp.views.owners.len = 0#usize
  ownerLen : storage.packed.OwnerMap.impl.len inp.views.owners = Result.ok 0#usize
  ownerGet : ∀ n, storage.packed.OwnerMap.lookup_entry inp.views.owners n = Result.ok none
  ownerUndo : match inp.views.owners.undo with
    | none => k = 0
    | some u => 0 < k ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate k (0#usize, 0#usize)

theorem ViewsIdle.congr {inp inp' : parse.Input} {k : Nat} (h : ViewsIdle inp k) (hv : inp'.views = inp.views)
    (hr : inp'.root = inp.root) : ViewsIdle inp' k := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := h
  exact ⟨by rw [hr]; exact v1, by rw [hv]; exact v2, by rw [hv]; exact v3, by rw [hv]; exact v4,
    by rw [hv]; exact v5, by rw [hv]; exact v6, by rw [hv]; exact v7, by rw [hv]; exact v8, by rw [hv]; exact v9,
    by rw [hv]; exact v10, by rw [hv]; exact v11, by rw [hv]; exact v12⟩

/-- Every cached fingerprint is the specified structural fingerprint at the input. -/
structure FingerprintCacheOK (inp : parse.Input) : Prop where
  names : ∀ n h, fxGetU32 inp.fingerprints.names n = some h → SpecFpName (arenaCell inp.env.name_keys) n h.val
  levels : ∀ l h, fxGetU32 inp.fingerprints.levels l = some h →
    SpecFpLevel (arenaCell inp.env.name_keys) (arenaCell inp.t.u.levels) l h.val
  constants : ∀ n h, fxGetU32 inp.fingerprints.constants n = some h → SpecFpConstId inp n h.val
  exprs : ∀ e h, fxGetU32 inp.fingerprints.exprs e = some h → SpecFpExpr inp e h.val

/-! ### Transport of fingerprint derivations along extended cells -/

/-- Every occupied cell of `a` is occupied by the same value in `b`. -/
def CellsKept {α : Type} (a b : Nat → Option α) : Prop := ∀ i x, a i = some x → b i = some x

theorem _root_.Leap.EndStatement.SpecFpName.mono {keys keys' : Nat → Option env.NameKey} (hk : CellsKept keys keys')
    {n : U32} {h : Nat} (d : SpecFpName keys n h) : SpecFpName keys' n h := by
  induction d with
  | root hn => exact .root (hk _ _ hn)
  | str hn _ ih => exact .str (hk _ _ hn) ih
  | num hn _ ih => exact .num (hk _ _ hn) ih

theorem _root_.Leap.EndStatement.SpecFpLevel.mono {keys keys' : Nat → Option env.NameKey} {lv lv' : Nat → Option level_ast.Univ}
    (hk : CellsKept keys keys') (hl : CellsKept lv lv') {l : U32} {h : Nat}
    (d : SpecFpLevel keys lv l h) : SpecFpLevel keys' lv' l h := by
  induction d with
  | zero hn => exact .zero (hl _ _ hn)
  | param hn hp => exact .param (hl _ _ hn) (hp.mono hk)
  | succ hn _ ih => exact .succ (hl _ _ hn) ih
  | max hn _ _ iha ihb => exact .max (hl _ _ hn) iha ihb
  | imax hn _ _ iha ihb => exact .imax (hl _ _ hn) iha ihb

/-- `b` keeps every cell and every declaration row of `a`. -/
structure InputCellsLe (a b : parse.Input) : Prop where
  nodes : CellsKept (arenaCell a.t.scope.nodes) (arenaCell b.t.scope.nodes)
  levels : CellsKept (arenaCell a.t.u.levels) (arenaCell b.t.u.levels)
  keys : CellsKept (arenaCell a.env.name_keys) (arenaCell b.env.name_keys)
  decls : ∀ n d, lookupDeclInMap a.env.decls n = Result.ok (some d) → ∃ d', lookupDeclInMap b.env.decls n = Result.ok (some d')

theorem InputCellsLe.refl (a : parse.Input) : InputCellsLe a a :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ d h => ⟨d, h⟩⟩

theorem specFpConstId_mono {a b : parse.Input} (hc : InputCellsLe a b) {n : U32} {h : Nat}
    (d : SpecFpConstId a n h) : SpecFpConstId b n h :=
  ⟨let ⟨d0, hd⟩ := d.1; hc.decls n d0 hd, d.2⟩

theorem _root_.Leap.EndStatement.SpecFpExpr.mono {a b : parse.Input} (hc : InputCellsLe a b) {e : U32} {h : Nat}
    (d : SpecFpExpr a e h) : SpecFpExpr b e h := by
  induction d with
  | bound hn => exact .bound (hc.nodes _ _ hn)
  | free hn => exact .free (hc.nodes _ _ hn)
  | sort hn hl => exact .sort (hc.nodes _ _ hn) (hl.mono hc.keys hc.levels)
  | const hn hid hls =>
    exact .const (hc.nodes _ _ hn) (specFpConstId_mono hc hid) (hls.imp fun _ _ hl => hl.mono hc.keys hc.levels)
  | app hn _ _ iha ihb => exact .app (hc.nodes _ _ hn) iha ihb
  | lam hn _ _ iha ihb => exact .lam (hc.nodes _ _ hn) iha ihb
  | pi hn _ _ iha ihb => exact .pi (hc.nodes _ _ hn) iha ihb
  | letE hn _ _ _ iha ihb ihc => exact .letE (hc.nodes _ _ hn) iha ihb ihc
  | proj hn hid _ iha => exact .proj (hc.nodes _ _ hn) (specFpConstId_mono hc hid) iha
  | natLit hn => exact .natLit (hc.nodes _ _ hn)
  | strLit hn => exact .strLit (hc.nodes _ _ hn)

/-- The cached fingerprints stay valid along extended cells when the caches are unchanged. -/
theorem FingerprintCacheOK.mono {a b : parse.Input} (h : FingerprintCacheOK a) (hc : InputCellsLe a b)
    (hf : b.fingerprints = a.fingerprints) : FingerprintCacheOK b where
  names n x hx := (h.names n x (hf ▸ hx)).mono hc.keys
  levels l x hx := (h.levels l x (hf ▸ hx)).mono hc.keys hc.levels
  constants n x hx := specFpConstId_mono hc (h.constants n x (hf ▸ hx))
  exprs e x hx := (h.exprs e x (hf ▸ hx)).mono hc

structure InputCore (inp : parse.Input) (rows : U32 → Option env.Decl) (k : Nat) : Prop where
  rows : EnvRows inp.env rows
  partialShape : PartialShape inp.env
  keys : NameKeysOK inp.env
  store : StoreOK inp.t.u.levels inp.t.scope
  levels : LevelArenaWF inp.t.u.levels
  inst : InstOK inp.t
  unpacked : InputUnpacked inp
  refs : TermRefsLive inp.t inp.env
  views : ViewsIdle inp k
  fingerprints : FingerprintCacheOK inp

/-- A call that leaves the environment, terms, views, root flag and fingerprint caches alone keeps the core. -/
theorem InputCore.congr {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    (h : InputCore inp rows k) (he : inp'.env = inp.env) (ht : inp'.t = inp.t) (hv : inp'.views = inp.views)
    (hr : inp'.root = inp.root) (hf : inp'.fingerprints = inp.fingerprints) : InputCore inp' rows k := by
  have hc : InputCellsLe inp inp' :=
    ⟨fun _ _ h => by rw [ht]; exact h, fun _ _ h => by rw [ht]; exact h, fun _ _ h => by rw [he]; exact h,
      fun _ d h => ⟨d, by rw [he]; exact h⟩⟩
  have hfp := h.fingerprints.mono hc hf
  have hu : InputUnpacked inp' := by
    have h7 := h.unpacked
    unfold InputUnpacked at h7 ⊢
    rw [he, ht]
    exact h7
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, hvi, -⟩ := h
  exact ⟨by rw [he]; exact h1, by rw [he]; exact h2, by rw [he]; exact h3, by rw [ht]; exact h4,
    by rw [ht]; exact h5, by rw [ht]; exact h6, hu, by rw [he, ht]; exact h8, hvi.congr hv hr, hfp⟩

end Layered.Session
