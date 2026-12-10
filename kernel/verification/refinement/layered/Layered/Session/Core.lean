import Layered.Check.InputShape
import Layered.Check.NameTables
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

theorem MapEmpty.get {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m : storage.Map U32 V} (h : MapEmpty m) (n : U32) :
    lookupU32Key m n = Result.ok none := by
  sorry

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
def MapIdle {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] (m : storage.Map U32 V) (k : Nat) : Prop :=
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
  nodes : CellsKept (termCell a.t.scope) (termCell b.t.scope)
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
  sorry

/-- Cell extension between two inputs with idle views carries the fingerprint lookups. -/
theorem fingerprintsAgree_of_cells {a b : parse.Input} {ka kb : Nat} (hcl : InputCellsLe a b)
    (hva : ViewsIdle a ka) (hvb : ViewsIdle b kb)
    (hNa : TermStoreWF a.t.scope) (hNb : TermStoreWF b.t.scope)
    (hLa : ArenaWF a.t.u.levels) (hLb : ArenaWF b.t.u.levels)
    (hKa : ArenaWF a.env.name_keys) (hKb : ArenaWF b.env.name_keys) : FingerprintsAgree a b := by
  sorry

/-- Every term, metadata, level and level-map arena keeps its backing (`base.flat`) across a terms rewrite. -/
def TermsBackingKept (a b : term.Terms) : Prop :=
  b.scope.packed.base.flat = a.scope.packed.base.flat ∧
  b.scope.extra.base.flat = a.scope.extra.base.flat ∧
  b.scope.level_args.base.flat = a.scope.level_args.base.flat ∧
  b.scope.wide_masks.base.flat = a.scope.wide_masks.base.flat ∧
  b.scope.nats.base.flat = a.scope.nats.base.flat ∧
  b.scope.strs.base.flat = a.scope.strs.base.flat ∧
  b.scope.free_bounds.base.flat = a.scope.free_bounds.base.flat ∧
  b.u.levels.base.flat = a.u.levels.base.flat ∧
  b.u.map.base.flat = a.u.map.base.flat

theorem TermsBackingKept.refl (a : term.Terms) : TermsBackingKept a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TermsBackingKept.trans {a b c : term.Terms}
    (h1 : TermsBackingKept a b) (h2 : TermsBackingKept b c) : TermsBackingKept a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩

structure InputCore (inp : parse.Input) (rows : U32 → Option env.Decl) (k : Nat) : Prop where
  rows : EnvRows inp.env rows
  partialShape : PartialShape inp.env
  keys : NameKeysOK inp.env
  compactNone : inp.env.compact_name_intern = none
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
    (hkb : ArenaWF b.env.name_keys) : FingerprintsValidFor b b.fingerprints := by
  sorry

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
  obtain ⟨h1, h2, h3, h3c, h4, h5, h6, -, -, -⟩ := h
  exact ⟨by rw [he]; exact h1, by rw [he]; exact h2, by rw [he]; exact h3, by rw [he]; exact h3c,
    by rw [ht]; exact h4, by rw [ht]; exact h5, by rw [ht]; exact h6, hu, hvi, hfp⟩

end Layered.Session
