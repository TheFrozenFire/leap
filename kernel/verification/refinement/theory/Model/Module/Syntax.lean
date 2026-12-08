module

public import Model.Step

/-!
# Module-layer model state, visibility, closures, and masking (milestone 6a §2.1)

Abstract module state `KM` extending `Model.K`, accessors (`toK`, `flushed`, `ownerOf`,
`artifactOf`, `nativeNameOf`, `nativeIdxOf`, `artifactByName`), transitive import closures
(`closureReach`, `closureOf`, `closureOf'`, `closureOfAt`), visibility (`Visible`, `VisibleAt`,
`VisibleInClosure`), effective rows (`KM.effectiveRows`), and `effectiveRows_safe_eq`.
-/

@[expose] public section

namespace Model

/-! ### Module identities, installed records, views, marks, and `KM` -/

/-- How a module artifact's accepted declarations were obtained (`artifact/manifest.rs:19-23`). -/
inductive Provenance where
  | source
  | standIn
  | stockBootstrap
  deriving DecidableEq, Repr

abbrev ModIdx := UInt32
abbrev Digest := Vector UInt8 32

/-- Abstract module argument at the model level.
`partialAxioms` carries `(ownerModIdx, actualRowName)` because display-name routing (`copies`,
`local`) lives in `RepViews` (§5.1) rather than `KM`. -/
structure ModuleArg where
  index : ModIdx
  name : String
  toolchain : Digest
  imports : List (ModIdx × Digest)
  partialAxioms : List (ModIdx × Name)
  deriving DecidableEq

/-- An installed module artifact record (`artifact/mod.rs:58-65`). -/
structure Installed where
  name : String
  hash : Digest
  toolchain : Digest
  provenance : Provenance
  direct : List ModIdx
  rows : List Name
  deriving DecidableEq

/-- An active module or root view (`parse/views.rs`). -/
structure View where
  module : ModIdx
  closure : List ModIdx
  root : Bool
  deriving DecidableEq

/-- A masked partial definition seen as an unsafe axiom while a view is open
(`views.rs:222-257`). `original` satisfies `original.partialFlag = true ∧ original.unsafeFlag = false`. -/
structure MaskedDef where
  actualName : Name
  original : Row
  deriving DecidableEq

/-- Which call opened a checkpoint. A module's begin opens `modOuter` and then `modInner`
(`ModuleCheckpoint.publication` and `.module`, `artifact/mod.rs:213-214`). -/
inductive MarkKind where
  | session
  | modOuter
  | modInner
  deriving DecidableEq, Repr

/-- An open checkpoint: entry length, kind, and the view and masks to restore on rollback
(`parse/transaction.rs:520`). -/
structure Mark where
  len : Nat
  kind : MarkKind
  view : Option View
  masked : List MaskedDef
  deriving DecidableEq

/-- An entry in `KM`: extends `Entry` with its owning module and whether it was imported. -/
structure MEntry extends Entry where
  owner : Option ModIdx
  imported : Bool
  deriving DecidableEq

/-- Minimal abstract module-layer kernel state (`stateful-layer-m6.md` §2.1). -/
structure KM where
  entries : List MEntry
  marks : List Mark
  failed : Bool
  natives : List (ModIdx × String)
  artifacts : List (ModIdx × Nat × Installed)
  view : Option View
  isRoot : Bool
  masked : List MaskedDef
  deriving DecidableEq

/-- Initial state for a regular (`root = false`) or import-root (`root = true`) input. -/
def KM.init (root : Bool) : KM :=
  ⟨[], [], false, [], [], none, root, []⟩

/-- Underlying 1a `K` projection (`entries.map (·.toEntry)`). -/
def KM.toK (k : KM) : K :=
  ⟨k.entries.map (·.toEntry), k.marks.map (·.len), k.failed⟩

/-- Mark every entry checked, leaving all other module state unchanged. -/
def KM.flushed (k : KM) : KM :=
  { k with entries := k.entries.map fun e => { e with checked := true } }

/-- All row names installed by a list of `MEntry`s, in order. -/
def rowNamesOf (es : List MEntry) : List Name :=
  (es.flatMap (·.rows)).map (·.name)

/-- Owning module of an installed row name, derived directly from `k.entries`. -/
def KM.ownerOf (k : KM) (n : Name) : Option ModIdx :=
  (k.entries.find? (fun e => e.rows.any (·.name == n))).bind (·.owner)

/-- Active installed artifact for module index `idx`. -/
def KM.artifactOf (k : KM) (idx : ModIdx) : Option Installed :=
  (k.artifacts.find? (fun p => p.1 == idx)).map (·.2.2)

/-- Registered native module name for index `idx`. -/
def KM.nativeNameOf (k : KM) (idx : ModIdx) : Option String :=
  (k.natives.find? (fun p => p.1 == idx)).map (·.2)

/-- Registered native module index for logical name `name`. -/
def KM.nativeIdxOf (k : KM) (name : String) : Option ModIdx :=
  (k.natives.find? (fun p => p.2 == name)).map (·.1)

/-- Active installed artifact with logical module name `name`. -/
def KM.artifactByName (k : KM) (name : String) : Option (ModIdx × Installed) :=
  (k.artifacts.find? (fun p => p.2.2.name == name)).map fun p => (p.1, p.2.2)

/-! ### Transitive import closures -/

/-- One expansion step of a module set along direct imports in `arts`. -/
def closureStep (arts : List (ModIdx × Nat × Installed)) (cur : List ModIdx) : List ModIdx :=
  cur ++ arts.flatMap fun p => if cur.contains p.1 then p.2.2.direct else []

/-- Iterate `closureStep` `n` times. -/
def closureIter (arts : List (ModIdx × Nat × Installed)) : Nat → List ModIdx → List ModIdx
  | 0, cur => cur
  | n + 1, cur => closureIter arts n (closureStep arts cur)

/-- Transitive import closure of `seeds` through `arts`. -/
def closureReach (arts : List (ModIdx × Nat × Installed)) (seeds : List ModIdx) : List ModIdx :=
  closureIter arts arts.length seeds

/-- Transitive closure of a list of direct import module indices in `k`. -/
def closureOf' (k : KM) (imports : List ModIdx) : List ModIdx :=
  closureReach k.artifacts imports

/-- Transitive closure of `M` in `k`, including `M.index` itself. -/
def closureOf (k : KM) (M : ModuleArg) : List ModIdx :=
  M.index :: closureOf' k (M.imports.map Prod.fst)

/-- Transitive closure of module `o` in `k`: uses `v.closure` if `o` is the active view, otherwise
the transitive closure of `[o]` through `k.artifacts`. -/
def closureOfAt (k : KM) (o : ModIdx) : List ModIdx :=
  match k.view with
  | some v => if v.module == o then v.closure else closureReach k.artifacts ([o])
  | none => closureReach k.artifacts ([o])

/-! ### Visibility predicates -/

/-- A row visible to declarations in the current view (`views.rs:216-220`). -/
def Visible (k : KM) (n : Name) : Prop :=
  match k.view with
  | none => True
  | some v => match k.ownerOf n with | none => True | some o => o ∈ v.closure

/-- A row visible from module `owner` (`none` sees everything; `some o` sees unowned rows and rows
owned by modules in `closureOfAt k o`). -/
def VisibleAt (k : KM) (owner : Option ModIdx) (n : Name) : Prop :=
  match owner with
  | none => True
  | some o => match k.ownerOf n with | none => True | some ow => ow ∈ closureOfAt k o

/-- A row visible inside `M`'s closure (`M.index` and its transitive imports). -/
def VisibleInClosure (k : KM) (M : ModuleArg) (n : Name) : Prop :=
  match k.ownerOf n with
  | none => True
  | some o => o ∈ closureOf k M

/-! ### Effective rows and `effectiveRows_safe_eq` -/

/-- Whether a row is logically safe (neither unsafe nor partial). -/
def Row.safe (r : Row) : Bool :=
  !r.unsafeFlag && !r.partialFlag

/-- Apply active partial-axiom masks to one row (`views.rs:249-255`): masked rows become unsafe
axioms. -/
def maskRow (masked : List MaskedDef) (r : Row) : Row :=
  if masked.any (·.actualName == r.name) then
    { r with kind := .axiom, unsafeFlag := true, partialFlag := false }
  else
    r

/-- Rows as observed by `getDecl`: masked partial defs appear as unsafe axioms while `view` is
open (`stateful-layer-m6.md` §2.1). -/
def KM.effectiveRows (k : KM) : List Row :=
  (allRows k.toK.entries).map (maskRow k.masked)

/-! ### Basic projection and closure lemmas -/

theorem KM.toK_init (root : Bool) : (KM.init root).toK = K.init := by
  sorry

theorem KM.toK_flushed (k : KM) : k.flushed.toK = k.toK.flushed := by
  sorry

theorem KM.ownerOf_flushed (k : KM) (n : Name) : k.flushed.ownerOf n = k.ownerOf n := by
  sorry

theorem KM.artifactOf_flushed (k : KM) (idx : ModIdx) :
    k.flushed.artifactOf idx = k.artifactOf idx := by
  sorry

theorem KM.Visible_flushed (k : KM) (n : Name) : Visible k.flushed n ↔ Visible k n := by
  sorry

theorem KM.VisibleAt_flushed (k : KM) (o : Option ModIdx) (n : Name) :
    VisibleAt k.flushed o n ↔ VisibleAt k o n := by
  sorry

theorem KM.VisibleInClosure_flushed (k : KM) (M : ModuleArg) (n : Name) :
    VisibleInClosure k.flushed M n ↔ VisibleInClosure k M n := by
  sorry

/-- Proof idea: unfold `maskRow` and `Row.safe`; the masked branch has `unsafeFlag = true`, so its
`Row.safe` is `false`. -/
theorem maskRow_safe_eq_of_partial {masked : List MaskedDef} {r : Row}
    (hpart : ∀ m ∈ masked, m.actualName = r.name → r.partialFlag = true) :
    (maskRow masked r).safe = r.safe := by
  sorry

/-- Proof idea: if `r.safe = true`, then `r.partialFlag = false`, so by `hpart` no mask entry
matches `r.name` and `maskRow` takes the `else` branch. -/
theorem maskRow_eq_of_safe {masked : List MaskedDef} {r : Row}
    (hpart : ∀ m ∈ masked, m.actualName = r.name → r.partialFlag = true)
    (hsafe : r.safe = true) :
    maskRow masked r = r := by
  sorry

/-- Partial-axiom masking leaves safe rows and `logical k.toK.entries` invariant (§2.2 item 2).
Proof idea: `List.filter_map` on `allRows k.toK.entries`, then `List.filter_congr` with
`maskRow_safe_eq_of_partial` and `List.map_congr_left` with `maskRow_eq_of_safe`. -/
theorem effectiveRows_safe_eq {k : KM}
    (hmasked : ∀ r ∈ allRows k.toK.entries, ∀ m ∈ k.masked,
      m.actualName = r.name → r.partialFlag = true) :
    k.effectiveRows.filter Row.safe = logical k.toK.entries := by
  sorry

/-! #### Transitive closure properties -/

/-- Proof idea: `cur ⊆ closureStep arts cur` by `List.mem_append_left`, then induct on `n`. -/
theorem closureIter_subset (arts : List (ModIdx × Nat × Installed)) (n : Nat) (cur : List ModIdx) :
    ∀ m, m ∈ cur → m ∈ closureIter arts n cur := by
  sorry

theorem closureReach_self (arts : List (ModIdx × Nat × Installed)) (seeds : List ModIdx)
    {m : ModIdx} (hm : m ∈ seeds) : m ∈ closureReach arts seeds := by
  sorry

/-- Proof idea: `closureStep` is monotone in `cur`; induct on `n`. -/
theorem closureIter_mono (arts : List (ModIdx × Nat × Installed)) (n : Nat)
    {cur₁ cur₂ : List ModIdx} (hsub : ∀ m, m ∈ cur₁ → m ∈ cur₂) :
    ∀ m, m ∈ closureIter arts n cur₁ → m ∈ closureIter arts n cur₂ := by
  sorry

theorem closureReach_mono_seeds (arts : List (ModIdx × Nat × Installed))
    {seeds₁ seeds₂ : List ModIdx} (hsub : ∀ m, m ∈ seeds₁ → m ∈ seeds₂) :
    ∀ m, m ∈ closureReach arts seeds₁ → m ∈ closureReach arts seeds₂ := by
  sorry

/-- Every single expansion step adds `art.direct` for any `(m, ts, art) ∈ arts` with `m ∈ cur`.
Proof idea: unfold `closureStep` and use `List.mem_append_right` + `List.mem_flatMap`. -/
theorem mem_closureStep_direct {arts : List (ModIdx × Nat × Installed)} {cur : List ModIdx}
    {m d : ModIdx} {ts : Nat} {art : Installed}
    (hm : m ∈ cur) (hart : (m, ts, art) ∈ arts) (hd : d ∈ art.direct) :
    d ∈ closureStep arts cur := by
  sorry

/-- `closureIter` stabilizes on `arts` after `arts.length` steps.
Proof idea: track the count of indices in `arts.map Prod.fst` belonging to `cur`. If step `i` does
not add any new element of `arts.map Prod.fst` to `cur`, then every subsequent `closureStep` leaves
membership unchanged (`closureIter_fixpoint`); otherwise the count strictly increases, which can
happen at most `arts.length` times. -/
theorem closureReach_closed {arts : List (ModIdx × Nat × Installed)} {seeds : List ModIdx}
    {m d : ModIdx} {ts : Nat} {art : Installed}
    (hm : m ∈ closureReach arts seeds) (hart : (m, ts, art) ∈ arts) (hd : d ∈ art.direct) :
    d ∈ closureReach arts seeds := by
  sorry

/-- Every element of `closureReach arts seeds` either belongs to `seeds` or is reachable via a chain
of direct imports in `arts`. Equivalently, any `S` containing `seeds` and closed under `art.direct`
for `arts` contains `closureReach arts seeds`.
Proof idea: induct on `n` in `closureIter arts n seeds`. -/
theorem closureReach_ind {arts : List (ModIdx × Nat × Installed)} {seeds : List ModIdx}
    {P : ModIdx → Prop}
    (hbase : ∀ m ∈ seeds, P m)
    (hstep : ∀ m ts art d, (m, ts, art) ∈ arts → P m → d ∈ art.direct → P d) :
    ∀ m ∈ closureReach arts seeds, P m := by
  sorry

/-- Transitivity of `closureReach`.
Proof idea: apply `closureReach_ind` to `closureReach arts ([m₁])` with `P x := x ∈ closureReach arts seeds`,
using `hm₁` for the base case and `closureReach_closed` for the step. -/
theorem closureReach_trans {arts : List (ModIdx × Nat × Installed)} {seeds : List ModIdx}
    {m₁ m₂ : ModIdx}
    (hm₁ : m₁ ∈ closureReach arts seeds) (hm₂ : m₂ ∈ closureReach arts ([m₁])) :
    m₂ ∈ closureReach arts seeds := by
  sorry

/-- `closureReach` is preserved when prepending a fresh artifact `a` not in `closureReach arts seeds`.
Proof idea: show by `closureReach_ind` in both directions that `a.1` is never hit from `seeds` when
`a.1 ∉ closureReach arts seeds` and `(arts.map Prod.fst)` is disjoint from `{a.1}`. -/
theorem closureReach_cons_of_not_mem {a : ModIdx × Nat × Installed}
    {arts : List (ModIdx × Nat × Installed)} {seeds : List ModIdx}
    (hfresh : a.1 ∉ closureReach arts seeds) :
    ∀ m, m ∈ closureReach (a :: arts) seeds ↔ m ∈ closureReach arts seeds := by
  sorry

/-- `closureReach` on a closed suffix `arts'` of `arts` agrees with `closureReach` on `arts`.
Proof idea: both directions follow from `closureReach_ind` and `closureReach_closed`. -/
theorem closureReach_sublist_closed {arts arts' : List (ModIdx × Nat × Installed)}
    {seeds : List ModIdx}
    (hsub : ∀ p ∈ arts', p ∈ arts)
    (hclosed : ∀ m ∈ closureReach arts' seeds, ∀ ts art, (m, ts, art) ∈ arts → (m, ts, art) ∈ arts') :
    ∀ m, m ∈ closureReach arts seeds ↔ m ∈ closureReach arts' seeds := by
  sorry

end Model
