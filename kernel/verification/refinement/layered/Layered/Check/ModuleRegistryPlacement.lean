import Layered.Check.ModuleReceiverPlacement

/-! # Recovering qualified placement from registry ownership -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire Leap.SessionTheory
open Layered.Session Layered.Check

namespace Layered.Check.ModuleCodec

/-- A published declaration table agrees with the native name map and the
owner map. The owner map stores the module ordinal and the row's table index. -/
structure RegistryOwnership (input : parse.Input) : Prop where
  nativeInverse : ∀ i text, parse.views.Input.native_module_name input i = .ok (some text) →
    parse.views.Input.native_module_index input text = .ok (some i)
  nameAt : ∀ moduleIndex entry, moduleMapGet input.views.artifacts moduleIndex = .ok (some entry) →
    parse.views.Input.native_module_index input (alloc.sync.Arc.as_ref (alloc.sync.Arc.deref entry).name) =
      .ok (some moduleIndex)
  ordinalInj : ∀ {i j o}, moduleMapGet input.views.modules i = .ok (some o) →
    moduleMapGet input.views.modules j = .ok (some o) → i = j
  owner : ∀ moduleIndex entry (slot : Usize) key,
    moduleMapGet input.views.artifacts moduleIndex = .ok (some entry) →
    (alloc.sync.Arc.deref entry).rows.get .Declarations slot = .ok (some key) →
    ∃ (ordinal row : U32), moduleMapGet input.views.modules moduleIndex = .ok (some ordinal) ∧
      storage.packed.OwnerMap.lookup_entry input.views.owners key = .ok (some (ordinal, row)) ∧ row.val = slot.val

/-- Decode both directions of the qualified declaration lookup from the native
name map, the registry and the recorded owner/index pair. -/
theorem RegistryOwnership.dependency_keys {input : parse.Input} (store : RegistryOwnership input)
    {direct : List U32} :
    (∀ {address k k'}, DependencyDeclAt input direct address k →
      DependencyDeclAt input direct address k' → k = k') ∧
    (∀ {address address' k}, DependencyDeclAt input direct address k →
      DependencyDeclAt input direct address' k → address = address') := by
  constructor
  · intro address k k' left right
    obtain ⟨_, i, e, slot, _, reg, utf8, _, _, atSlot, fetched⟩ := left
    obtain ⟨_, j, e', slot', _, reg', utf8', _, _, atSlot', fetched'⟩ := right
    have lookup := store.nameAt _ _ reg
    rw [strToUTF8_inj utf8 utf8'] at lookup
    have same := Option.some.inj (Result.ok_injective (lookup.symm.trans (store.nameAt _ _ reg')))
    subst j
    have same := Option.some.inj (Result.ok_injective (reg.symm.trans reg'))
    subst e'
    have sameSlot : slot = slot' := UScalar.eq_of_val_eq (atSlot.trans atSlot'.symm)
    subst slot'
    exact Option.some.inj (Result.ok_injective (fetched.symm.trans fetched'))
  · intro address address' k left right
    obtain ⟨t, i, e, slot, _, reg, utf8, tool, digest, atSlot, fetched⟩ := left
    obtain ⟨t', j, e', slot', _, reg', utf8', tool', digest', atSlot', fetched'⟩ := right
    obtain ⟨owner, index, moduleAt, found, ix⟩ := store.owner i e slot k reg fetched
    obtain ⟨owner', index', moduleAt', found', ix'⟩ := store.owner j e' slot' k reg' fetched'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective (found.symm.trans found')))
    have same := store.ordinalInj moduleAt moduleAt'
    subst j
    have same := Option.some.inj (Result.ok_injective (reg.symm.trans reg'))
    subst e'
    have sectionEq : address.sectionId = address'.sectionId := by
      have names := Option.some.inj (utf8.symm.trans utf8')
      have tools := tool.symm.trans tool'
      have hashes := digest.symm.trans digest'
      cases left : address.sectionId with
      | mk textA toolA hashA =>
        cases right : address'.sectionId with
        | mk textB toolB hashB =>
          simpa only [left, right, SectionId.mk.injEq] using And.intro names (And.intro tools hashes)
    have position := atSlot.symm.trans (ix.symm.trans (ix'.trans atSlot'))
    cases address
    cases address'
    simp_all

/-- Construct the placement supplied by the predecessor history. Key identity
is proved from the owner's actual row index, while the history supplies each
installed key's occurrence and its event. -/
theorem predecessorAddresses_of_ownership {before : parse.Input} {direct : List U32}
    {event : Nat} {sectionId : SectionId} {byKey : U32 → Option Placement}
    (registered : RegistryOwnership before)
    (historical : ∀ addr k, DependencyDeclAt before direct addr k →
      ∃ o, byKey k = some o ∧ o.eventIdx < event)
    (keyInj : ∀ {n k o}, byKey n = some o → byKey k = some o → n = k)
    (foreign : ∀ addr k, DependencyDeclAt before direct addr k → addr.sectionId ≠ sectionId) :
    Nonempty (PredecessorAddresses before direct event sectionId byKey) := by
  classical
  let Hits := fun addr (o : Placement) => ∃ k, DependencyDeclAt before direct addr k ∧ byKey k = some o
  have unique {addr o o'} (one : Hits addr o) (other : Hits addr o') : o = o' := by
    obtain ⟨n, x, atX⟩ := one
    obtain ⟨k, y, atY⟩ := other
    have eq := registered.dependency_keys.1 x y
    subst k
    exact Option.some.inj (atX.symm.trans atY)
  let occurrence := fun addr => if h : ∃ o, Hits addr o then some h.choose else none
  have graph (addr o) : occurrence addr = some o ↔ Hits addr o := by
    unfold occurrence
    split
    · rename_i h
      constructor
      · intro same
        exact (Option.some.inj same) ▸ h.choose_spec
      · intro found
        exact congrArg some (unique h.choose_spec found)
    · rename_i miss
      exact iff_of_false (by simp) (fun found => miss ⟨o, found⟩)
  refine ⟨⟨occurrence, graph, ?_, ?_, ?_, ?_⟩⟩
  · intro addr n row
    obtain ⟨o, placed, _⟩ := historical addr n row
    exact ⟨o, (graph _ _).mpr ⟨n, row, placed⟩, placed⟩
  · intro a z o x y
    obtain ⟨n, dep, atDep⟩ := (graph _ _).mp x
    obtain ⟨k, dep', atDep'⟩ := (graph _ _).mp y
    obtain rfl := keyInj atDep atDep'
    exact registered.dependency_keys.2 dep dep'
  · intro a o read
    obtain ⟨k, dep, atDep⟩ := (graph _ _).mp read
    obtain ⟨p, atEarlier, earlier⟩ := historical a k dep
    exact Option.some.inj (atEarlier.symm.trans atDep) ▸ earlier
  · intro a o read
    obtain ⟨k, dep, _⟩ := (graph _ _).mp read
    exact foreign a k dep


/-- Successful module opening separates local declaration addresses from
every dependency address in its predecessor's direct closure. -/
theorem ReceiverLocalAt.dependency_foreign {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unmasked : l.before.views.partial_definitions.val = [])
    (ownership : RegistryOwnership l.before) {address : RowAddress} {key : U32}
    (read : DependencyDeclAt l.before l.bind.imports.direct.val address key) :
    address.sectionId ≠ l.sectionId := by
  intro same
  obtain ⟨_, i, entry, _, closure, reg, text, _, _, _, _⟩ := read
  obtain ⟨openAt⟩ := open_module_binds l.bind.openModule
  have nameAt : strToUTF8? l.module.name = some l.sectionId.moduleName := by
    have identity := l.identity
    unfold physicalSectionId at identity
    cases decoded : strToUTF8? l.module.name with
    | none => simp [decoded] at identity
    | some spelling =>
      simp only [decoded, Option.map_some] at identity
      exact congrArg (fun id : SectionId => some id.moduleName) (Option.some.inj identity)
  have spellings : alloc.sync.Arc.as_ref (alloc.sync.Arc.deref entry).name = l.module.name :=
    strToUTF8_inj (text.trans (congrArg (fun id : SectionId => some id.moduleName) same)) nameAt
  have lookup := ownership.nameAt i entry reg
  rw [spellings] at lookup
  have sameIndex := Option.some.inj (Result.ok_injective
    (lookup.symm.trans (ownership.nativeInverse _ _ openAt.preflight.registered)))
  subst i
  obtain ⟨_, registeredAt, _⟩ := l.bind.opened_rows_registry arc mapErrOk l.preRows unmasked
  obtain ⟨marked, registered, owner, ⟨registration⟩, _, modules, _⟩ := registeredAt
  obtain ⟨earlier, found, _⟩ := closure
  rw [← modules, registration.indexFresh] at found
  cases Result.ok_injective found

/-- The physical history associates each earlier installed row key with
its occurrence, independently of whether a later section mentions it. -/
structure RegistryHistoryAt (before : parse.Input) (event : Nat) where
  byKey : U32 → Option Placement
  injective : ∀ {n k o}, byKey n = some o → byKey k = some o → n = k
  placed : ∀ i entry (slot : Usize) key,
    moduleMapGet before.views.artifacts i = .ok (some entry) →
    (alloc.sync.Arc.deref entry).rows.get .Declarations slot = .ok (some key) →
    ∃ o, byKey key = some o ∧ o.eventIdx < event

/-- Build the receiver witness using recorded registry entries and row
occurrences, deriving the qualified address lookup and its exact domain. -/
theorem receiver_at_return_of_history {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} (run : ModuleExec I p) (a : Acq p)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (reachable : ∀ before, a.before = some before →
      (∃ prior, EnvRows before.env prior) ∧ before.views.partial_definitions.val = [] ∧
        ClosureOrder before.views ∧ RegistryOwnership before)
    (history : ∀ before, a.before = some before → Nonempty (RegistryHistoryAt before a.event.val)) :
    Nonempty (ReceiverAt I a) := by
  apply receiver_at_return_of_ready run a arc mapErr mapErrOk
  · intro before read
    obtain ⟨rows, unmasked, closure, _⟩ := reachable before read
    exact ⟨rows, unmasked, closure⟩
  · intro l
    obtain ⟨_, unmasked, _, ownership⟩ := reachable l.before l.source
    obtain ⟨h⟩ := history l.before l.source
    refine ⟨h.byKey, predecessorAddresses_of_ownership ownership ?_ h.injective ?_⟩
    · rintro addr key ⟨_, i, entry, slot, _, reg, _, _, _, _, fetched⟩
      exact h.placed i entry slot key reg fetched
    · intro addr key read
      exact l.dependency_foreign arc mapErrOk unmasked ownership read

end Layered.Check.ModuleCodec
