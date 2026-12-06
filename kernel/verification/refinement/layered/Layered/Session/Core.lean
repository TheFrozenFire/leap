import Layered.Check.InputShape
import Layered.Check.InputBuilders
import Layered.Check.EnvTransaction
import Layered.Check.EnvInsert
import LeapRefinement.EndStatement.Statement
import Layered.Check.Fingerprints

/-!
# The physical core of a live input

`InputCore inp rows k` is what every live input satisfies after every returned call, on either verdict and also on a failed input, with `k` open frames: its declaration rows, its name tables and keys, its well-formed term and level arenas, idle module views and fingerprint caches valid at the input.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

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
  /-- No partial definition is masked by an axiom. -/
  partialDefs : inp.views.partial_definitions.val = []
  ownerUndo : match inp.views.owners.undo with
    | none => k = 0
    | some u => 0 < k ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate k (0#usize, 0#usize)

theorem ViewsIdle.congr {inp inp' : parse.Input} {k : Nat} (h : ViewsIdle inp k) (hv : inp'.views = inp.views)
    (hr : inp'.root = inp.root) : ViewsIdle inp' k := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := h
  exact ⟨by rw [hr]; exact v1, by rw [hv]; exact v2, by rw [hv]; exact v3, by rw [hv]; exact v4,
    by rw [hv]; exact v5, by rw [hv]; exact v6, by rw [hv]; exact v7, by rw [hv]; exact v8, by rw [hv]; exact v9,
    by rw [hv]; exact v10, by rw [hv]; exact v11, by rw [hv]; exact v12, by rw [hv]; exact v13⟩

/-- Every occupied cell of `a` is occupied by the same value in `b`. -/
def CellsKept {α : Type} (a b : Nat → Option α) : Prop := ∀ i x, a i = some x → b i = some x

/-- `b` keeps every cell and every declaration row of `a`. -/
structure InputCellsLe (a b : parse.Input) : Prop where
  nodes : CellsKept (arenaCell a.t.scope.nodes) (arenaCell b.t.scope.nodes)
  levels : CellsKept (arenaCell a.t.u.levels) (arenaCell b.t.u.levels)
  keys : CellsKept (arenaCell a.env.name_keys) (arenaCell b.env.name_keys)
  decls : ∀ n d, lookupDeclInMap a.env.decls n = Result.ok (some d) → ∃ d', lookupDeclInMap b.env.decls n = Result.ok (some d')

theorem InputCellsLe.refl (a : parse.Input) : InputCellsLe a a :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ d h => ⟨d, h⟩⟩

/-- Under idle views a name's declaration identity is `Local 0` at its own row exactly when the row is present. -/
theorem declaration_identity_idle {inp : parse.Input} {k : Nat} (hv : ViewsIdle inp k) (n : U32)
    {d : parse.DeclarationIdentity} :
    parse.views.Input.declaration_identity inp n = Result.ok (some d) ↔
      d = { module := .Local 0#u32, row := n } ∧ ∃ x, lookupDeclInMap inp.env.decls n = Result.ok (some x) := by
  have hdr : storage.packed.OwnerMap.declaration_row inp.views.owners n = Result.ok none := by
    unfold storage.packed.OwnerMap.declaration_row
    rw [hv.ownerGet n, bind_ok]
    rfl
  have how : storage.packed.OwnerMap.owner inp.views.owners n = Result.ok none := by
    unfold storage.packed.OwnerMap.owner
    rw [hv.ownerGet n, bind_ok]
    rfl
  unfold parse.views.Input.declaration_identity
  rw [hdr, bind_ok]
  simp only
  rw [how, bind_ok]
  simp only [bind_ok]
  unfold env.Environment.impl.decls storage.Map.contains_key
  simp only [bind_ok]
  have hget : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) (alloc.sync.Arc.deref inp.env.decls) n = lookupDeclInMap inp.env.decls n := rfl
  rw [hget]
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
    cases Result.ok_injective hb
    cases o with
    | none => simp [core.option.Option.is_some] at h
    | some x =>
      simp [core.option.Option.is_some] at h
      exact ⟨h.symm, x, ho⟩
  · rintro ⟨rfl, x, hx⟩
    rw [hx]
    simp [bind_ok, core.option.Option.is_some]

/-- Cell extension between two inputs with idle views carries the fingerprint lookups. -/
theorem fingerprintsAgree_of_cells {a b : parse.Input} {ka kb : Nat} (hcl : InputCellsLe a b)
    (hva : ViewsIdle a ka) (hvb : ViewsIdle b kb)
    (hNa : InMemoryArenaWF a.t.scope.nodes) (hNb : InMemoryArenaWF b.t.scope.nodes)
    (hLa : InMemoryArenaWF a.t.u.levels) (hLb : InMemoryArenaWF b.t.u.levels)
    (hKa : InMemoryArenaWF a.env.name_keys) (hKb : InMemoryArenaWF b.env.name_keys) : FingerprintsAgree a b :=
  FingerprintsAgree.of_arenaExtends hcl.nodes hcl.levels hcl.keys hNa hNb hLa hLb hKa hKb fun n d hd => by
    obtain ⟨rfl, x, hx⟩ := (declaration_identity_idle hva n).mp hd
    obtain ⟨x', hx'⟩ := hcl.decls n x hx
    exact (declaration_identity_idle hvb n).mpr ⟨rfl, x', hx'⟩

structure InputCore (inp : parse.Input) (rows : U32 → Option env.Decl) (k : Nat) : Prop where
  rows : EnvRows inp.env rows
  partialShape : PartialShape inp.env
  keys : NameKeysOK inp.env
  store : StoreOK inp.t.u.levels inp.t.scope
  levels : LevelArenaWF inp.t.u.levels
  inst : InstOK inp.t
  unpacked : InputUnpacked inp
  views : ViewsIdle inp k
  fingerprints : FingerprintsValidFor inp inp.fingerprints

/-- The fingerprint caches of the core stay valid at an input with idle views and well-formed arenas that keeps every cell and row and the same caches. -/
theorem InputCore.fingerprintsTo {a b : parse.Input} {rows : U32 → Option env.Decl} {k k' : Nat}
    (hc : InputCore a rows k) (hcl : InputCellsLe a b) (hfp : b.fingerprints = a.fingerprints)
    (hvb : ViewsIdle b k') (hsb : StoreOK b.t.u.levels b.t.scope) (hlb : LevelArenaWF b.t.u.levels)
    (hkb : InMemoryArenaWF b.env.name_keys) : FingerprintsValidFor b b.fingerprints := by
  rw [hfp]
  exact hc.fingerprints.mono (fingerprintsAgree_of_cells hcl hc.views hvb hc.store.terms.nodesWF hsb.terms.nodesWF
    hc.levels.mem hlb.mem hc.keys.tables.2.1 hkb)

/-- A call that leaves the environment, terms, views, root flag and fingerprint caches alone keeps the core. -/
theorem InputCore.congr {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    (h : InputCore inp rows k) (he : inp'.env = inp.env) (ht : inp'.t = inp.t) (hv : inp'.views = inp.views)
    (hr : inp'.root = inp.root) (hf : inp'.fingerprints = inp.fingerprints) : InputCore inp' rows k := by
  have hc : InputCellsLe inp inp' :=
    ⟨fun _ _ h => by rw [ht]; exact h, fun _ _ h => by rw [ht]; exact h, fun _ _ h => by rw [he]; exact h,
      fun _ d h => ⟨d, by rw [he]; exact h⟩⟩
  have hvi := h.views.congr hv hr
  have hfp := h.fingerprintsTo hc hf hvi (by rw [ht]; exact h.store) (by rw [ht]; exact h.levels)
    (by rw [he]; exact h.keys.tables.2.1)
  have hu : InputUnpacked inp' := by
    have h7 := h.unpacked
    unfold InputUnpacked at h7 ⊢
    rw [he, ht]
    exact h7
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -⟩ := h
  exact ⟨by rw [he]; exact h1, by rw [he]; exact h2, by rw [he]; exact h3, by rw [ht]; exact h4,
    by rw [ht]; exact h5, by rw [ht]; exact h6, hu, hvi, hfp⟩

end Layered.Session
