import Layered.Check.EnvInsert
import Layered.Check.NdjsonDeps
import Layered.Check.PackageContext
import Layered.Check.ViewRoutes
import LeapRefinement.Decode

/-! # Name resolution at a module checker capture -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

def ViewSpellingAt (inp : parse.Input) (rows : U32 → Option env.Decl) (text : Str) (n : U32) : Prop :=
  nameGet inp.env text = Result.ok (some n) ∧ (rows n).isSome ∧
  parse.views.ModuleViews.visible inp.views n = Result.ok true ∧
  parse.views.Input.visible_constant inp n = Result.ok n

def ScopedContextAt (inp : parse.Input) (rows : U32 → Option env.Decl) (ctx : synthetic.Context) : Prop :=
  ∀ text, SpellingText text → ∀ n,
    synthetic.resolve inp.env ctx text = Result.ok (some n) ↔ ViewSpellingAt inp rows text n

/-- A fixed spelling resolves to its exact installed key when that key is visible
and its route is the identity. -/
theorem input_spelling_physical_iff {inp : parse.Input}
    {rows : U32 → Option env.Decl}
    (hTable : ∀ m, lookupDeclInMap inp.env.decls m = Result.ok (rows m))
    (text : Str) (n : U32) :
    parse.views.Input.spelling inp text = Result.ok (some n) ↔
      ViewSpellingAt inp rows text n := by
  sorry

theorem owner_lookup_local {owners : storage.packed.OwnerMap} (hBase : owners.base = none)
    (n : U32) :
    storage.packed.OwnerMap.lookup_entry owners n =
      Result.ok ((owners.local.contents.entries.find? fun p => decide (p.1 = n)).map Prod.snd) := by
  unfold storage.packed.OwnerMap.lookup_entry
  rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
    U32.Insts.CoreHashHash lawfulEq_u32 owners.local n, bind_ok]
  simp only [id_eq]
  cases ((owners.local.contents.entries.find? fun p => decide (p.1 = n)).map Prod.snd) <;>
    simp [hBase, core.option.Option.as_ref]

theorem get_dependency_fields {inp : parse.Input} {n : U32} {d : env.Decl}
    (h : parse.views.Input.get_dependency inp n = Result.ok (.Ok d)) :
    parse.views.ModuleViews.visible inp.views n = Result.ok true ∧
    env.Environment.get inp.env n = Result.ok (.Ok d) := by
  unfold parse.views.Input.get_dependency at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    unfold parse.views.Input.check_dependency_visibility at hr
    obtain ⟨b, hb, hr⟩ := bind_eq_ok hr
    cases b with
    | true => exact ⟨hb, h⟩
    | false =>
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr

/-- In an active view over owned declarations, the dependency walk keeps explicit
constant and projection-owner references inside the module's installed closure. -/
theorem check_dependencies_in_imports {inp out : parse.Input} {root current : U32}
    {rows : U32 → Option env.Decl}
    (hRows : EnvRows inp.env rows) (hArena : TermStoreWF inp.t.scope)
    (hDeps : DepClosed inp) (hCurrent : inp.views.current = some current)
    (hOwned : ∀ n d, rows n = some d → ∃ owner index,
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = Result.ok (some (owner, index)))
    (h : parse.Input.check_dependencies inp root = Result.ok (.Ok (), out)) :
    ∀ n, ConstReach (termCell inp.t.scope) root n →
      ∃ d owner index, rows n = some d ∧
        storage.packed.OwnerMap.lookup_entry inp.views.owners n = Result.ok (some (owner, index)) ∧
        parse.views.ModuleViews.includes inp.views current owner = Result.ok true := by
  obtain ⟨_, _, _, _, _, hUses, _⟩ := dep_ok hArena hDeps h
  intro n hn
  obtain ⟨d, hGet⟩ := hUses n hn
  obtain ⟨hVisible, hDecl⟩ := get_dependency_fields hGet
  have hRow := (env_get_rows hRows n d).mp hDecl
  obtain ⟨owner, index, hOwner⟩ := hOwned n d hRow
  exact ⟨d, owner, index, hRow, hOwner, (visible_owned hCurrent hOwner).symm.trans hVisible⟩

private theorem literal_dependencies_loop_spellings (inp : parse.Input) :
    ∀ iter, parse.Input.literal_dependencies_loop iter inp = Result.ok (.Ok ()) →
      ∀ text ∈ sliceRest iter, ∃ n, parse.views.Input.spelling inp text = Result.ok (some n) := by
  partial_induct parse.Input.literal_dependencies_loop
  intro loop ih iter h text hText
  dsimp only at h
  obtain ⟨⟨o, next⟩, hNext, h⟩ := bind_eq_ok h
  obtain ⟨hO, hTail⟩ := slice_next_rest hNext
  cases hRest : sliceRest iter with
  | nil => simp [hRest] at hText
  | cons first rest =>
    rw [hRest] at hO hTail hText
    subst o
    obtain ⟨selected, hName, h⟩ := bind_eq_ok h
    cases selected with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte] at h
      iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨result, _, h⟩ := bind_eq_ok h
      cases result with
      | Ok _ =>
        obtain ⟨dependency, _, h⟩ := bind_eq_ok h
        cases dependency with
        | Ok _ =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
        | Err _ => cases Result.ok_injective h
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
    | some n =>
      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hText with rfl | hText
      · exact ⟨n, hName⟩
      · exact ih next h text (by simpa only [hTail, List.tail_cons] using hText)

/-- Every fixed spelling requested by a successful literal guard resolves at the actual view. -/
theorem literal_dependencies_spellings {inp : parse.Input} {names : Slice Str}
    (h : parse.Input.literal_dependencies inp names = Result.ok (.Ok ())) :
    ∀ text ∈ names.val, ∃ n, parse.views.Input.spelling inp text = Result.ok (some n) := by
  unfold parse.Input.literal_dependencies at h
  obtain ⟨iter, hIter, h⟩ := bind_eq_ok h
  have hRest : sliceRest iter = names.val := by
    change core.slice.Slice.iter names = Result.ok iter at hIter
    unfold core.slice.Slice.iter at hIter
    cases Result.ok_injective hIter
    simp [sliceRest]
  simpa only [hRest] using literal_dependencies_loop_spellings inp iter h

theorem context_scoped {inp : parse.Input} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hRows : EnvRows inp.env rows) (hCache : CachedContextOK inp)
    (hTotal : ∀ text, SpellingText text → ∃ v, parse.views.Input.spelling inp text = Result.ok v)
    (h : parse.views.Input.context inp = Result.ok ctx) : ScopedContextAt inp rows ctx := by
  sorry

theorem spelling_in_imports {inp : parse.Input} {text : Str} {current key : U32}
    {rows : U32 → Option env.Decl} (hRows : EnvRows inp.env rows)
    (hCurrent : inp.views.current = some current)
    (hOwned : ∀ n d, rows n = some d → ∃ owner index,
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = Result.ok (some (owner, index)))
    (found : parse.views.Input.spelling inp text = Result.ok (some key)) :
    ∃ d owner index, rows key = some d ∧
      storage.packed.OwnerMap.lookup_entry inp.views.owners key = Result.ok (some (owner, index)) ∧
      parse.views.ModuleViews.includes inp.views current owner = Result.ok true := by
  obtain ⟨_, hSome, hVisible, _⟩ := (input_spelling_physical_iff hRows.map text key).mp found
  obtain ⟨d, hRow⟩ := Option.isSome_iff_exists.mp hSome
  obtain ⟨owner, index, hOwner⟩ := hOwned key d hRow
  exact ⟨d, owner, index, hRow, hOwner, (visible_owned hCurrent hOwner).symm.trans hVisible⟩

/-- A fixed spelling captured by the checker belongs to the active module's owned closure. -/
theorem context_resolution_in_imports {inp : parse.Input} {ctx : synthetic.Context} {current : U32}
    {rows : U32 → Option env.Decl} (hRows : EnvRows inp.env rows)
    (hCurrent : inp.views.current = some current)
    (hOwned : ∀ n d, rows n = some d → ∃ owner index,
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = Result.ok (some (owner, index)))
    (scope : ScopedContextAt inp rows ctx) {text : Str} (fixed : SpellingText text)
    {key : U32} (found : synthetic.resolve inp.env ctx text = Result.ok (some key)) :
    ∃ d owner index, rows key = some d ∧
      storage.packed.OwnerMap.lookup_entry inp.views.owners key = Result.ok (some (owner, index)) ∧
      parse.views.ModuleViews.includes inp.views current owner = Result.ok true := by
  have spelling := (input_spelling_physical_iff hRows.map text key).mpr ((scope text fixed key).mp found)
  exact spelling_in_imports hRows hCurrent hOwned spelling

theorem literal_dependencies_in_imports {inp : parse.Input} {names : Slice Str} {current : U32}
    {rows : U32 → Option env.Decl} (hRows : EnvRows inp.env rows)
    (hCurrent : inp.views.current = some current)
    (hOwned : ∀ n d, rows n = some d → ∃ owner index,
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = Result.ok (some (owner, index)))
    (checked : parse.Input.literal_dependencies inp names = Result.ok (.Ok ())) :
    ∀ text ∈ names.val, ∃ key d owner index,
      parse.views.Input.spelling inp text = Result.ok (some key) ∧ rows key = some d ∧
      storage.packed.OwnerMap.lookup_entry inp.views.owners key = Result.ok (some (owner, index)) ∧
      parse.views.ModuleViews.includes inp.views current owner = Result.ok true := by
  intro text hText
  obtain ⟨key, found⟩ := literal_dependencies_spellings checked text hText
  obtain ⟨d, owner, index, hRow, hOwner, hIncluded⟩ :=
    spelling_in_imports hRows hCurrent hOwned found
  exact ⟨key, d, owner, index, found, hRow, hOwner, hIncluded⟩

noncomputable instance : MapRecord (U32 × alloc.sync.Arc Str) := ⟨PairU32ArcStr.Insts.Leap_kernelStoragePageRecord⟩

noncomputable abbrev moduleMapGet {α : Type} [MapRecord (U32 × α)] (m : storage.Map U32 α) (key : U32) :
    Result (Option α) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) MapRecord.record m key

/-- The section writer's dependency lookup uses the closure of the registered module, even
after the active view has closed. -/
theorem artifact_imports_fields {inp : parse.Input} {importing dependency : U32}
    (h : parse.views.Input.artifact_imports inp importing dependency = Result.ok true) :
    ∃ src dst, moduleMapGet inp.views.modules importing = Result.ok (some src) ∧
      moduleMapGet inp.views.modules dependency = Result.ok (some dst) ∧ src ≠ dst ∧
      parse.views.ModuleViews.includes inp.views src dst = Result.ok true := by
  sorry

/-- A qualified declaration operand comes from its exact row in a registered dependency. -/
theorem imported_declaration_fields {inp : parse.Input} {importing key dependency row : U32}
    {installed : alloc.sync.Arc parse.artifact.Installed}
    (h : parse.artifact.imported_declaration inp importing key = Result.ok (some (dependency, row, installed))) :
    ∃ moduleName,
      parse.views.Input.declaration_identity inp key = Result.ok (some ⟨.Native moduleName, row⟩) ∧
      parse.views.Input.native_module_index inp moduleName = Result.ok (some dependency) ∧
      parse.views.Input.artifact_imports inp importing dependency = Result.ok true ∧
      moduleMapGet inp.views.artifacts dependency = Result.ok (some installed) ∧
      parse.artifact.InstalledRows.get (alloc.sync.Arc.deref installed).rows .Declarations
        (UScalar.cast .Usize row) = Result.ok (some key) := by
  sorry

end Layered.Check
