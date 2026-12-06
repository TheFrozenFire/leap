import Layered.Check.EnvInsert
import Layered.Check.NdjsonDeps
import Layered.Check.PackageContext

/-! # Name resolution at a module checker capture -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

def ViewSpellingAt (inp : parse.Input) (rows : U32 → Option env.Decl) (text : Str) (n : U32) : Prop :=
  nameGet inp.env text = ok (some n) ∧ (rows n).isSome ∧
  parse.views.ModuleViews.visible inp.views n = ok true ∧
  parse.views.Input.visible_constant inp n = ok n

def ScopedContextAt (inp : parse.Input) (rows : U32 → Option env.Decl) (ctx : synthetic.Context) : Prop :=
  ∀ text, SpellingText text → ∀ n,
    synthetic.resolve inp.env ctx text = ok (some n) ↔ ViewSpellingAt inp rows text n

/-- A fixed spelling resolves to its exact installed key when that key is visible
and its route is the identity. -/
theorem input_spelling_physical_iff {inp : parse.Input}
    {rows : U32 → Option env.Decl}
    (hTable : ∀ m, lookupDeclInMap inp.env.decls m = Result.ok (rows m))
    (text : Str) (n : U32) :
    parse.views.Input.spelling inp text = Result.ok (some n) ↔
      ViewSpellingAt inp rows text n := by
  have hck : ∀ m, storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      inp.env.decls m = Result.ok (rows m).isSome := fun m => by
    unfold storage.Map.contains_key
    have hm := hTable m
    unfold lookupDeclInMap at hm
    rw [hm, bind_ok]
    cases rows m <;> rfl
  constructor
  · intro h
    unfold parse.views.Input.spelling at h
    simp only [env.Environment.impl.name_map, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | none => cases Result.ok_injective h
    | some val =>
      obtain ⟨vis, hvis, h⟩ := bind_eq_ok h
      by_cases hveq : vis = val
      · subst hveq
        simp only [↓reduceIte, env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at h
        rw [hck vis, bind_ok] at h
        cases hsm : (rows vis).isSome with
        | false =>
          rw [hsm] at h
          simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at h
          cases Result.ok_injective h
        | true =>
          rw [hsm] at h
          simp only [↓reduceIte] at h
          obtain ⟨bv, hbv, h⟩ := bind_eq_ok h
          unfold core.bool.Bool.then_some at h
          cases bv with
          | false => simp at h
          | true =>
            simp only [↓reduceIte] at h
            cases Option.some.inj (Result.ok_injective h)
            exact ⟨ho, hsm, hbv, hvis⟩
      · simp only [hveq, ↓reduceIte, core.bool.Bool.then_some] at h
        cases Result.ok_injective h
  · rintro ⟨hng, hsm, hvis, hvc⟩
    unfold parse.views.Input.spelling
    simp only [env.Environment.impl.name_map, alloc.sync.Arc.deref, bind_ok]
    simp only [nameGet, alloc.sync.Arc.deref] at hng
    rw [hng, bind_ok]
    dsimp only
    rw [hvc, bind_ok]
    simp only [↓reduceIte, env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok]
    rw [hck n, hsm, bind_ok]
    simp only [↓reduceIte]
    rw [hvis, bind_ok]
    rfl

theorem owner_lookup_local {owners : storage.packed.OwnerMap} (hBase : owners.base = none)
    (n : U32) :
    storage.packed.OwnerMap.lookup_entry owners n =
      ok ((owners.local.contents.entries.find? fun p => decide (p.1 = n)).map Prod.snd) := by
  unfold storage.packed.OwnerMap.lookup_entry
  rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
    U32.Insts.CoreHashHash lawfulEq_u32 owners.local n, bind_ok]
  simp only [id_eq]
  cases ((owners.local.contents.entries.find? fun p => decide (p.1 = n)).map Prod.snd) <;>
    simp [hBase, core.option.Option.as_ref]

theorem visible_owned {views : parse.views.ModuleViews} {cur owner row n : U32}
    (hCurrent : views.current = some cur)
    (hOwner : storage.packed.OwnerMap.lookup_entry views.owners n = ok (some (owner, row))) :
    parse.views.ModuleViews.visible views n = parse.views.ModuleViews.includes views cur owner := by
  unfold parse.views.ModuleViews.visible storage.packed.OwnerMap.owner
  simp [hCurrent, hOwner, core.option.Option.map,
    storage.packed.OwnerMap.owner.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32U32.call_once]

private theorem includes_total {views : parse.views.ModuleViews} {cur owner : U32}
    {closure : alloc.vec.Vec U64}
    (hClosure : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index views.closures
      (UScalar.cast .Usize cur) = ok closure) :
    ∃ b, parse.views.ModuleViews.includes views cur owner = ok b := by
  unfold parse.views.ModuleViews.includes
  simp only [lift, bind_ok, hClosure]
  obtain ⟨q, hq, _⟩ := UScalar.div_spec (UScalar.cast .Usize owner) (y := 64#usize) (by decide)
  rw [hq, bind_ok]
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
  simp only [bind_ok]
  cases hWord : (alloc.vec.Vec.deref closure).val[q.val]? with
  | none => exact ⟨false, rfl⟩
  | some word =>
    unfold core.option.Option.is_some_and
      parse.views.ModuleViews.includes.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool
      parse.views.ModuleViews.includes.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool.call_once
    dsimp only
    have hRem : ∃ r, owner % 64#u32 = ok r := by
      change ∃ r, UScalar.rem owner 64#u32 = ok r
      unfold UScalar.rem
      have h64 : (64#u32).val = 64 := rfl
      split
      · exact ⟨_, rfl⟩
      · rename_i h; simp [h64] at h
    obtain ⟨r, hr⟩ := hRem
    simp only [hr, lift, bind_ok]
    unfold Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand
    simp only [bind_ok]
    exact ⟨_, rfl⟩

theorem visible_total {views : parse.views.ModuleViews}
    (ownerLookup : ∀ n, ∃ entry, storage.packed.OwnerMap.lookup_entry views.owners n = ok entry)
    (hClosure : ∀ cur, views.current = some cur →
      ∃ closure, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index views.closures
        (UScalar.cast .Usize cur) = ok closure) (n : U32) :
    ∃ b, parse.views.ModuleViews.visible views n = ok b := by
  cases hCurrent : views.current with
  | none => exact ⟨true, by simp [parse.views.ModuleViews.visible, hCurrent]⟩
  | some cur =>
    obtain ⟨entry, hOwner⟩ := ownerLookup n
    cases entry with
    | none =>
      exact ⟨true, by
        simp [parse.views.ModuleViews.visible, hCurrent, storage.packed.OwnerMap.owner, hOwner,
          core.option.Option.map]⟩
    | some pair =>
      obtain ⟨owner, row⟩ := pair
      rw [visible_owned hCurrent hOwner]
      obtain ⟨_, hCl⟩ := hClosure cur hCurrent
      exact includes_total (owner := owner) hCl

theorem get_dependency_fields {inp : parse.Input} {n : U32} {d : env.Decl}
    (h : parse.views.Input.get_dependency inp n = ok (.Ok d)) :
    parse.views.ModuleViews.visible inp.views n = ok true ∧
    env.Environment.get inp.env n = ok (.Ok d) := by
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
    (hRows : EnvRows inp.env rows) (hArena : InMemoryArenaWF inp.t.scope.nodes)
    (hDeps : DepClosed inp) (hCurrent : inp.views.current = some current)
    (hOwned : ∀ n d, rows n = some d → ∃ owner index,
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = ok (some (owner, index)))
    (h : parse.Input.check_dependencies inp root = ok (.Ok (), out)) :
    ∀ n, ConstReach (arenaCell inp.t.scope.nodes) root n →
      ∃ d owner index, rows n = some d ∧
        storage.packed.OwnerMap.lookup_entry inp.views.owners n = ok (some (owner, index)) ∧
        parse.views.ModuleViews.includes inp.views current owner = ok true := by
  obtain ⟨_, _, _, _, _, hUses, _⟩ := dep_ok hArena hDeps h
  intro n hn
  obtain ⟨d, hGet⟩ := hUses n hn
  obtain ⟨hVisible, hDecl⟩ := get_dependency_fields hGet
  have hRow := (env_get_rows hRows n d).mp hDecl
  obtain ⟨owner, index, hOwner⟩ := hOwned n d hRow
  exact ⟨d, owner, index, hRow, hOwner, (visible_owned hCurrent hOwner).symm.trans hVisible⟩

private theorem literal_dependencies_loop_spellings (inp : parse.Input) :
    ∀ iter, parse.Input.literal_dependencies_loop iter inp = ok (.Ok ()) →
      ∀ text ∈ sliceRest iter, ∃ n, parse.views.Input.spelling inp text = ok (some n) := by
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
    (h : parse.Input.literal_dependencies inp names = ok (.Ok ())) :
    ∀ text ∈ names.val, ∃ n, parse.views.Input.spelling inp text = ok (some n) := by
  unfold parse.Input.literal_dependencies at h
  obtain ⟨iter, hIter, h⟩ := bind_eq_ok h
  have hRest : sliceRest iter = names.val := by
    change core.slice.Slice.iter names = ok iter at hIter
    unfold core.slice.Slice.iter at hIter
    cases Result.ok_injective hIter
    simp [sliceRest]
  simpa only [hRest] using literal_dependencies_loop_spellings inp iter h

/-- The unpacked local map supplies a returning route for any raw key,
including one whose declaration is still absent. -/
theorem visible_constant_total {inp : parse.Input} (hLocal : inp.views.local.flat = none) (n : U32) :
    ∃ dst, parse.views.Input.visible_constant inp n = ok dst := by
  unfold parse.views.Input.visible_constant
  have hLen : ∃ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok len := by
    simp only [storage.Map.impl.len, hLocal, core.option.Option.is_none, Option.isNone,
      ↓reduceIte, std.collections.hash.map.HashMap.len]
    exact ⟨_, rfl⟩
  obtain ⟨_, hLen⟩ := hLen
  rw [hLen, bind_ok]
  split
  · exact ⟨n, rfl⟩
  · unfold storage.Map.get
    rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
      U32.Insts.CoreHashHash lawfulEq_u32 inp.views.local.local n, bind_ok]
    cases ((inp.views.local.local.contents.entries.find? fun p => decide (id p.1 = n)).map Prod.snd) with
    | none =>
      exact ⟨n, by simp [hLocal, core.option.Option.is_none, core.option.OptionShared0T.copied,
        core.option.Option.unwrap_or]⟩
    | some dst =>
      exact ⟨dst, by simp [core.option.OptionShared0T.copied, core.option.Option.unwrap_or]⟩

theorem spelling_total {inp : parse.Input} {rows : U32 → Option env.Decl}
    (hRows : EnvRows inp.env rows)
    (hLocal : inp.views.local.flat = none) (hNames : inp.env.name_map.flat = none)
    (hOwner : inp.views.owners.base = none)
    (hClosure : ∀ cur, inp.views.current = some cur →
      ∃ closure, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index inp.views.closures
        (UScalar.cast .Usize cur) = ok closure) (text : Str) :
    ∃ v, parse.views.Input.spelling inp text = ok v := by
  have hName : ∃ o, nameGet inp.env text = ok o := by
    unfold nameGet storage.Map.get
    simp only [alloc.sync.Arc.deref]
    rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) Str.Insts.CoreHashHash lawfulEq_str _ text, bind_ok]
    cases ((inp.env.name_map.local.contents.entries.find? fun p => decide (id p.1 = text)).map Prod.snd) with
    | none => exact ⟨none, by simp [hNames, core.option.Option.is_none]⟩
    | some v => exact ⟨some v, rfl⟩
  obtain ⟨o, hGet⟩ := hName
  unfold parse.views.Input.spelling
  simp only [env.Environment.impl.name_map, bind_ok]
  rw [show storage.Map.get _ _ _ _ _ _ _ _ _ = ok o from hGet, bind_ok]
  cases o with
  | none => exact ⟨none, rfl⟩
  | some n =>
    obtain ⟨dst, hDst⟩ := visible_constant_total hLocal n
    dsimp only
    rw [hDst, bind_ok]
    by_cases hEq : dst = n
    · subst dst
      simp only [↓reduceIte, env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok,
        storage.Map.contains_key]
      have hRow := hRows.map n
      unfold lookupDeclInMap at hRow
      rw [hRow, bind_ok]
      obtain ⟨_, hVisible⟩ := visible_total (fun key => ⟨_, owner_lookup_local hOwner key⟩) hClosure n
      cases rows n <;> simp [hVisible, bind_ok, core.bool.Bool.then_some]
    · exact ⟨none, by simp [hEq, core.bool.Bool.then_some]⟩

theorem context_scoped {inp out : parse.Input} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hRows : EnvRows inp.env rows) (hCache : CachedContextOK inp)
    (hTotal : ∀ text, SpellingText text → ∃ v, parse.views.Input.spelling inp text = ok v)
    (h : parse.views.Input.context inp = ok (ctx, out)) : ScopedContextAt inp rows ctx := by
  obtain ⟨shape, same, _⟩ := input_context_fields hCache.1 h
  obtain ⟨reset, source, cached⟩ := input_context_cached hCache h
  intro text hText n
  obtain ⟨v, hSpelling⟩ := hTotal text hText
  have hSpellingOut : parse.views.Input.spelling out text = ok v := by rw [shape]; exact hSpelling
  have hResolve := cached.2.2.2 reset source text hText v hSpellingOut
  have hEnv : out.env = inp.env := by rw [shape]
  rw [← same, hEnv] at hResolve
  rw [← input_spelling_physical_iff hRows.map]
  rw [hResolve, hSpelling]

theorem spelling_in_imports {inp : parse.Input} {text : Str} {current key : U32}
    {rows : U32 → Option env.Decl} (hRows : EnvRows inp.env rows)
    (hCurrent : inp.views.current = some current)
    (hOwned : ∀ n d, rows n = some d → ∃ owner index,
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = ok (some (owner, index)))
    (found : parse.views.Input.spelling inp text = ok (some key)) :
    ∃ d owner index, rows key = some d ∧
      storage.packed.OwnerMap.lookup_entry inp.views.owners key = ok (some (owner, index)) ∧
      parse.views.ModuleViews.includes inp.views current owner = ok true := by
  obtain ⟨_, hSome, hVisible, _⟩ := (input_spelling_physical_iff hRows.map text key).mp found
  obtain ⟨d, hRow⟩ := Option.isSome_iff_exists.mp hSome
  obtain ⟨owner, index, hOwner⟩ := hOwned key d hRow
  exact ⟨d, owner, index, hRow, hOwner, (visible_owned hCurrent hOwner).symm.trans hVisible⟩

/-- A fixed spelling captured by the checker belongs to the active module's owned closure. -/
theorem context_resolution_in_imports {inp : parse.Input} {ctx : synthetic.Context} {current : U32}
    {rows : U32 → Option env.Decl} (hRows : EnvRows inp.env rows)
    (hCurrent : inp.views.current = some current)
    (hOwned : ∀ n d, rows n = some d → ∃ owner index,
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = ok (some (owner, index)))
    (scope : ScopedContextAt inp rows ctx) {text : Str} (fixed : SpellingText text)
    {key : U32} (found : synthetic.resolve inp.env ctx text = ok (some key)) :
    ∃ d owner index, rows key = some d ∧
      storage.packed.OwnerMap.lookup_entry inp.views.owners key = ok (some (owner, index)) ∧
      parse.views.ModuleViews.includes inp.views current owner = ok true := by
  have spelling := (input_spelling_physical_iff hRows.map text key).mpr ((scope text fixed key).mp found)
  exact spelling_in_imports hRows hCurrent hOwned spelling

theorem literal_dependencies_in_imports {inp : parse.Input} {names : Slice Str} {current : U32}
    {rows : U32 → Option env.Decl} (hRows : EnvRows inp.env rows)
    (hCurrent : inp.views.current = some current)
    (hOwned : ∀ n d, rows n = some d → ∃ owner index,
      storage.packed.OwnerMap.lookup_entry inp.views.owners n = ok (some (owner, index)))
    (checked : parse.Input.literal_dependencies inp names = ok (.Ok ())) :
    ∀ text ∈ names.val, ∃ key d owner index,
      parse.views.Input.spelling inp text = ok (some key) ∧ rows key = some d ∧
      storage.packed.OwnerMap.lookup_entry inp.views.owners key = ok (some (owner, index)) ∧
      parse.views.ModuleViews.includes inp.views current owner = ok true := by
  intro text hText
  obtain ⟨key, found⟩ := literal_dependencies_spellings checked text hText
  obtain ⟨d, owner, index, hRow, hOwner, hIncluded⟩ :=
    spelling_in_imports hRows hCurrent hOwned found
  exact ⟨key, d, owner, index, found, hRow, hOwner, hIncluded⟩

noncomputable abbrev moduleMapGet {α : Type} (m : storage.Map U32 α) (key : U32) :
    Result (Option α) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) m key

/-- The section writer's dependency lookup uses the closure of the registered module, even
after the active view has closed. -/
theorem artifact_imports_fields {inp : parse.Input} {importing dependency : U32}
    (h : parse.views.Input.artifact_imports inp importing dependency = ok true) :
    ∃ src dst, moduleMapGet inp.views.modules importing = ok (some src) ∧
      moduleMapGet inp.views.modules dependency = ok (some dst) ∧ src ≠ dst ∧
      parse.views.ModuleViews.includes inp.views src dst = ok true := by
  unfold parse.views.Input.artifact_imports at h
  obtain ⟨parent, hParent, h⟩ := bind_eq_ok h
  cases parent with
  | none => cases Result.ok_injective h
  | some src =>
    obtain ⟨child, hChild, h⟩ := bind_eq_ok h
    cases child with
    | none => cases Result.ok_injective h
    | some dst =>
      by_cases equal : src = dst
      · simp [equal] at h
      · exact ⟨src, dst, hParent, hChild, equal, by simpa [equal] using h⟩

/-- A qualified declaration operand comes from its exact row in a registered dependency. -/
theorem imported_declaration_fields {inp : parse.Input} {importing key dependency row : U32}
    {installed : alloc.sync.Arc parse.artifact.Installed}
    (h : parse.artifact.imported_declaration inp importing key = ok (some (dependency, row, installed))) :
    ∃ moduleName,
      parse.views.Input.declaration_identity inp key = ok (some ⟨.Native moduleName, row⟩) ∧
      parse.views.Input.native_module_index inp moduleName = ok (some dependency) ∧
      parse.views.Input.artifact_imports inp importing dependency = ok true ∧
      moduleMapGet inp.views.artifacts dependency = ok (some installed) ∧
      parse.artifact.InstalledRows.get (alloc.sync.Arc.deref installed).rows .Declarations
        (UScalar.cast .Usize row) = ok (some key) := by
  unfold parse.artifact.imported_declaration at h
  obtain ⟨id, hId, h⟩ := bind_eq_ok h
  cases id with
  | none => cases Result.ok_injective h
  | some id =>
    obtain ⟨identity, declRow⟩ := id
    cases identity with
    | Local _ => cases Result.ok_injective h
    | Native moduleName =>
      obtain ⟨idx, hIdx, h⟩ := bind_eq_ok h
      cases idx with
      | none => cases Result.ok_injective h
      | some idx =>
        obtain ⟨b, hImports, h⟩ := bind_eq_ok h
        cases b with
        | false => cases Result.ok_injective h
        | true =>
          obtain ⟨artifact, hArtifact, h⟩ := bind_eq_ok h
          cases artifact with
          | none => cases Result.ok_injective h
          | some entry =>
            simp only [lift, bind_ok] at h
            obtain ⟨value, hRow, h⟩ := bind_eq_ok h
            obtain ⟨different, hDifferent, h⟩ := bind_eq_ok h
            cases different with
            | true => cases Result.ok_injective h
            | false =>
              have same := Option.some.inj (Result.ok_injective h)
              obtain ⟨rfl, paired⟩ := Prod.mk.inj same
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj paired
              have hv : value = some key := by
                cases value with
                | none =>
                  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                    core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hDifferent
                | some n =>
                  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                    core.cmp.impls.PartialEqU32.eq, liftFun2] at hDifferent
                  exact congrArg some hDifferent
              exact ⟨moduleName, hId, hIdx, hImports, hArtifact, hv ▸ hRow⟩

end Layered.Check
