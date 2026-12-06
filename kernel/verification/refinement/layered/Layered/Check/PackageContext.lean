import Layered.Check.KnownResolutions
import Layered.Check.Iter
import Layered.Check.EnvOKSteps
import Layered.Check.ViewRoutes

/-! # The spelling cache at a package context capture -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement

namespace Layered.Check

def SpellingText (text : Str) : Prop := ∃ i : Nat, synthetic.SPELLINGS.val[i]? = some text

/-- A clean cache gives the input's current spellings. Its intrinsic key and generation
bound persist while a refresh is due. -/
def CachedContextOK (inp : parse.Input) : Prop :=
  KnownResolutions inp.env inp.context inp.context.known ∧
  inp.context.live = false ∧ inp.context.generation.val ≤ inp.generations.val ∧
  (inp.context_reset = false →
   inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation) →
   ∀ text, SpellingText text → ∀ o, parse.views.Input.spelling inp text = ok o →
     synthetic.resolve inp.env inp.context text = ok o)

private theorem source_eq_of_ne_false (a b : U64 × Option U32 × U64)
    (h : TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqU64
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32)
      core.cmp.PartialEqU64 a b = ok false) : a = b := by
  obtain ⟨i, o, j⟩ := a
  obtain ⟨i', o', j'⟩ := b
  cases o <;> cases o' <;>
    simp_all [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne, core.cmp.impls.PartialEqU64.ne,
      core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      liftFun2, core.cmp.impls.PartialEqU32.eq, bind_ok]
  all_goals repeat' split at h
  all_goals simp_all
  all_goals first
    | exact ⟨UScalar.eq_of_val_eq (by assumption), UScalar.eq_of_val_eq (by assumption)⟩
    | exact ⟨UScalar.eq_of_val_eq (by assumption), UScalar.eq_of_val_eq (by assumption), UScalar.eq_of_val_eq (by assumption)⟩

private theorem matching_names {ctx : synthetic.Context} {names : Array (Option U32) spellingSlotCount}
    (h : synthetic.Context.resolves_as ctx names = ok true) : ctx.names = names := by
  unfold synthetic.Context.resolves_as core.array.equality.PartialEqArray.eq at h
  have hl := ctx.names.property.trans names.property.symm
  simp only [hl, ↓reduceIte] at h
  apply Std.Array.ext
  generalize hx : ctx.names.val = xs at hl h ⊢
  generalize hy : names.val = ys at hl h ⊢
  clear hx hy
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM] at h
      obtain ⟨same, hs, h⟩ := bind_eq_ok h
      cases same with
      | false => cases Result.ok_injective h
      | true =>
        have hxy : x = y := by
          cases x <;> cases y <;> simp_all [
            core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
            liftFun2, core.cmp.impls.PartialEqU32.eq]
        exact List.cons.injEq _ _ _ _ |>.mpr ⟨hxy, ih ys (by simpa using hl) h⟩

/-- The kernel can reduce the search on a fixed table after eliminating the result binds. -/
private def pureSearch {α : Type} (cmp : α → α → Ordering) (xs : List α) (key : α) :
    Nat → Nat → Nat → core.result.Result Nat Nat
  | 0, lo, _ => .Err lo
  | fuel + 1, lo, hi =>
    if lo ≥ hi then .Err lo else
      let mid := lo + (hi - lo) / 2
      match xs[mid]? with
      | none => .Err lo
      | some x => match cmp x key with
        | .eq => .Ok mid
        | .lt => pureSearch cmp xs key fuel (mid + 1) hi
        | .gt => pureSearch cmp xs key fuel lo mid

private theorem search_bytes (xs : List Str) (key : Str) (fuel lo hi : Nat) :
    StdModel.binarySearchAux (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp xs key fuel lo hi =
      ok (pureSearch StdModel.cmpByteList (xs.map (·.val)) key.val fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    rw [StdModel.binarySearchAux, pureSearch]
    split
    · rfl
    · simp only [List.getElem?_map]
      cases atMid : xs[lo + (hi - lo) / 2]? with
      | none => rfl
      | some v =>
        simp only [Option.map_some, Shared0A.Insts.CoreCmpOrd.cmp,
          Str.Insts.CoreCmpOrd.cmp, bind_ok]
        cases StdModel.cmpByteList v.val key.val <;> first | rfl | apply ih

theorem spelling_position {text : Str} (member : SpellingText text) :
    ∃ i : Usize, synthetic.position text = ok (some i) ∧ synthetic.SPELLINGS.val[i.val]? = some text := by
  obtain ⟨j, hj⟩ := member
  have bound : j < 25 := by
    obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp hj
    simpa [synthetic.SPELLINGS.property] using hl
  have small : 25 < 2 ^ UScalarTy.Usize.numBits := (25#usize).hBounds
  have indexed (i : Fin 25) : StdModel.binarySearchAux (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp
      synthetic.SPELLINGS.val (synthetic.SPELLINGS.val[i.val]'(by simp [synthetic.SPELLINGS.property]))
      26 0 25 = ok (.Ok i.val) := by
    rw [search_bytes]
    unfold synthetic.SPELLINGS
    simp only [Array.make_val, List.map_cons, List.map_nil]
    fin_cases i <;>
      simp (disch := (rw [U32.max_eq]; decide +kernel)) only [toStr_eq, toStrOfLe, Slice.from_val, Leap.Refinement.Terms.byteArray_toList_eq_data_toList,
        ← String.utf8Encode_toList] <;> rfl
  obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp hj
  subst text
  refine ⟨(UScalar.ofNatCore j (Nat.lt_trans bound small) : Usize), ?_, hj⟩
  unfold synthetic.position core.slice.Slice.binary_search
  simp only [lift, bind_ok, Array.to_slice, Slice.from_val, synthetic.SPELLINGS.property]
  have found := indexed ⟨j, bound⟩
  dsimp only [Fin.val, Shared0A.Insts.CoreCmpOrd] at found
  simp only [show (25#usize).val = 25 from rfl, Nat.reduceAdd, found, bind_ok]
  have fits : j < 2 ^ System.Platform.numBits := Nat.lt_trans bound small
  simp [fits, core.result.Result.ok]
  exact UScalar.eq_of_val_eq rfl

/-- `names` records the exact `parse.views.Input.spelling inp` resolution for every entry of
`synthetic.SPELLINGS` (`parse/views.rs:806-809`). -/
def SpellingNames (inp : parse.Input) (names : Array (Option U32) spellingSlotCount) : Prop :=
  ∀ (i : Nat) (text : Str),
    synthetic.SPELLINGS.val[i]? = some text →
    ∃ o, names.val[i]? = some o ∧ parse.views.Input.spelling inp text = Result.ok o

private theorem context_loop_spellings (self : parse.Input) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (names names1 : Array (Option U32) spellingSlotCount),
      (∀ (i : Nat) (text : Str), i < iter.count.val →
        synthetic.SPELLINGS.val[i]? = some text →
        ∃ o, names.val[i]? = some o ∧ parse.views.Input.spelling self text = Result.ok o) →
      iter.count.val + (sliceRest iter.iter).length = spellingSlotCount.val →
      (∀ (k : Nat) text, (sliceRest iter.iter)[k]? = some text →
        synthetic.SPELLINGS.val[iter.count.val + k]? = some text) →
      parse.views.Input.context_loop iter self names = Result.ok names1 →
      SpellingNames self names1 := by
  partial_induct parse.views.Input.context_loop
  intro loop ih iter names names1 hSp hSum hIter h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨o0, it1⟩, hnext0, hnext⟩ := bind_eq_ok hnext
  cases o0 with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    have hrestNil : sliceRest iter.iter = [] := by
      obtain ⟨h1, _⟩ := slice_next_rest hnext0
      cases hsr : sliceRest iter.iter with
      | nil => rfl
      | cons _ _ => rw [hsr] at h1; cases h1
    have hcount : iter.count.val = spellingSlotCount.val := by rw [hrestNil] at hSum; simpa using hSum
    intro i text hti
    have hilt : i < spellingSlotCount.val := by
      have hlen : synthetic.SPELLINGS.val.length = spellingSlotCount.val := synthetic.SPELLINGS.property
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hti; cases hti
    exact hSp i text (by omega) hti
  | some text =>
    obtain ⟨c1, hc1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hrest : sliceRest iter.iter = text :: sliceRest it1 := by
      obtain ⟨h1, h2⟩ := slice_next_rest hnext0
      cases hsr : sliceRest iter.iter with
      | nil => rw [hsr] at h1; cases h1
      | cons hd tl =>
        rw [hsr] at h1 h2; cases Option.some.inj h1; exact congrArg (text :: ·) h2.symm
    have hc1Val : c1.val = iter.count.val + 1 := by
      have ha := UScalar.add_equiv iter.count 1#usize
      have h1 : (1#usize).val = 1 := rfl
      rw [hc1] at ha; simp only [Result.match.ok] at ha; omega
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have haVal : a.val = names.val.set iter.count.val o1 := by
      unfold Array.update at ha
      split at ha
      · simp at ha
      · cases Result.ok_injective ha; simp
    have ht0 : synthetic.SPELLINGS.val[iter.count.val]? = some text := by
      have := hIter 0 text (by rw [hrest]; rfl)
      simpa using this
    have hcntLt : iter.count.val < names.val.length := by
      have hlen : names.val.length = spellingSlotCount.val := names.property
      rw [hrest, List.length_cons] at hSum; omega
    have hSpA : ∀ (i : Nat) (t : Str), i < c1.val →
        synthetic.SPELLINGS.val[i]? = some t →
        ∃ o, a.val[i]? = some o ∧ parse.views.Input.spelling self t = Result.ok o := by
      intro i t hi hti
      rw [haVal]
      by_cases heq : i = iter.count.val
      · subst heq
        rw [List.getElem?_set_self hcntLt]
        have hteq : t = text := Option.some.inj (hti.symm.trans ht0)
        subst hteq
        exact ⟨o1, rfl, ho1⟩
      · rw [List.getElem?_set_ne (Ne.symm heq)]
        exact hSp i t (by omega) hti
    have hSum1 : c1.val + (sliceRest it1).length = spellingSlotCount.val := by
      rw [hrest, List.length_cons] at hSum; omega
    have hIter1 : ∀ k t, (sliceRest it1)[k]? = some t →
        synthetic.SPELLINGS.val[c1.val + k]? = some t := by
      intro k t hk
      have := hIter (k + 1) t (by rw [hrest]; exact hk)
      simpa [hc1Val, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    exact ih _ a names1 hSpA hSum1 hIter1 h


private theorem resolve_from_slots {inp : parse.Input} {ctx : synthetic.Context} (dead : ctx.live = false)
    (slots : SpellingNames inp ctx.names) {text : Str} (member : SpellingText text)
    {o : Option U32} (spelling : parse.views.Input.spelling inp text = ok o) :
    synthetic.resolve inp.env ctx text = ok o := by
  obtain ⟨i, pos, atText⟩ := spelling_position member
  obtain ⟨value, read, hvalue⟩ := slots _ _ atText
  cases Result.ok_injective (hvalue.symm.trans spelling)
  unfold synthetic.resolve
  rw [pos, bind_ok, dead]
  simp [core.option.Option.and_then, synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,
    Array.index_usize, read]

/-- Every context capture returns a clean cache at the current source, including a refresh
that reuses the previous array. -/
theorem input_context_cached {inp out : parse.Input} {ctx : synthetic.Context}
    (cache : CachedContextOK inp) (h : parse.views.Input.context inp = ok (ctx, out)) :
    out.context_reset = false ∧
    out.context_source = (out.env.synthetic_installs, out.views.current, out.views.generation) ∧
    CachedContextOK out := by
  obtain ⟨shape, same, key, le, _⟩ := input_context_fields cache.1 h
  unfold parse.views.Input.context at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr pair =>
    split at hs
    · cases Result.ok_injective hs
    · rename_i hsource
      split at hs
      · cases Result.ok_injective hs
      · rename_i hreset
        simp only [lift, alloc.sync.Arc.clone, bind_ok] at hs
        cases Sum.inr.inj (Result.ok_injective hs)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have eq := source_eq_of_ne_false _ _ (hb.trans (congrArg ok (Bool.eq_false_iff.mpr hsource)))
        exact ⟨Bool.eq_false_iff.mpr hreset, eq.symm, cache⟩
  | inl _ =>
    simp only [lift, bind_ok, alloc.sync.Arc.new, alloc.sync.Arc.clone, alloc.sync.Arc.deref] at h
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    obtain ⟨slots, hloop, h⟩ := bind_eq_ok h
    have read : SpellingNames inp slots := by
      cases Result.ok_injective hit
      cases Result.ok_injective hiter
      apply context_loop_spellings _ _ _ _ _ _ _ hloop
      · simp
      · simp [sliceRest, Array.to_slice]
      · intro k text hread; simpa [sliceRest, Array.to_slice] using hread
    have fresh {gen : U64} {c : synthetic.Context} (hc : synthetic.Context.new gen slots = ok c) :
        c.live = false ∧ c.generation = gen ∧ SpellingNames inp c.names := by
      unfold synthetic.Context.new at hc
      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      exact ⟨rfl, rfl, read⟩
    split at h
    · obtain ⟨gen, _, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨dead, count, hslots⟩ := fresh hc
      exact ⟨rfl, rfl, key, dead, count ▸ Nat.le_refl _, fun _ _ _ ht _ sp => resolve_from_slots dead hslots ht sp⟩
    · rename_i reset
      obtain ⟨answer, hmatch, h⟩ := bind_eq_ok h
      split at h
      · rename_i yes
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hslots : SpellingNames inp inp.context.names := matching_names (yes ▸ hmatch) ▸ read
        exact ⟨Bool.eq_false_iff.mpr reset, rfl, key, cache.2.1, cache.2.2.1, fun _ _ _ ht _ sp => resolve_from_slots cache.2.1 hslots ht sp⟩
      · obtain ⟨gen, _, h⟩ := bind_eq_ok h
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨dead, count, hslots⟩ := fresh hc
        exact ⟨Bool.eq_false_iff.mpr reset, rfl, key, dead, count ▸ Nat.le_refl _, fun _ _ _ ht _ sp => resolve_from_slots dead hslots ht sp⟩

private theorem reserved_spelling {text : Str} (member : text ∈ reservedTexts) : SpellingText text := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · refine ⟨11, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨13, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨12, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨3, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨2, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl

theorem nameGet_total {ev : env.Environment} (unpacked : ev.name_map.flat = none) (text : Str) :
    ∃ o, nameGet ev text = ok o := by
  unfold nameGet storage.Map.get
  simp only [alloc.sync.Arc.deref]
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) Str.Insts.CoreHashHash lawfulEq_str _ text, bind_ok]
  cases ((ev.name_map.local.contents.entries.find? (fun p => decide (id p.1 = text))).map Prod.snd) with
  | none => exact ⟨none, by simp [unpacked, core.option.Option.is_none]⟩
  | some v => exact ⟨some v, rfl⟩

/-- All fixed raw spelling keys have a returning view route. Requiring
visibility even for an absent identity-routed key makes this fact
independent of the row table while provisional declarations are added. -/
def SpellingRouteTotal (inp : parse.Input) : Prop :=
  ∀ text, SpellingText text → ∀ key, nameGet inp.env text = ok (some key) →
    ∃ routed, parse.views.Input.visible_constant inp key = ok routed ∧
      (routed = key → ∃ visible, parse.views.ModuleViews.visible inp.views key = ok visible)

theorem SpellingRouteTotal.idle {inp : parse.Input} (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize) :
    SpellingRouteTotal inp := by
  intro _ _ key _
  exact ⟨key, by simp [parse.views.Input.visible_constant, localLen, bind_ok],
    fun _ => ⟨true, by simp [parse.views.ModuleViews.visible, idle, core.option.Option.is_none]⟩⟩

/-- The active view's route is total when the local routing map is unpacked
and the owner lookup and occupied closure read return at each needed key. -/
theorem SpellingRouteTotal.of_owner_lookup {inp : parse.Input} (localMap : inp.views.local.flat = none)
    (ownerLookup : ∀ text, SpellingText text → ∀ key, nameGet inp.env text = ok (some key) →
      ∃ entry, storage.packed.OwnerMap.lookup_entry inp.views.owners key = ok entry)
    (closure : ∀ current, inp.views.current = some current →
      ∃ words, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index inp.views.closures
        (UScalar.cast .Usize current) = ok words) :
    SpellingRouteTotal inp := by
  intro text fixed key raw
  obtain ⟨routed, read⟩ := visible_constant_total localMap key
  exact ⟨routed, read, fun _ => visible_total (ownerLookup text fixed key raw) closure⟩

/-- The owner overlay can fall through to the mapped index. A decoded
index with words supplies a return for every key, including a miss. -/
theorem owner_lookup_total {owners : storage.packed.OwnerMap}
    (index : ∀ base, owners.base = some base → (alloc.sync.Arc.deref base).declIndex.words.isSome)
    (key : U32) : ∃ entry, storage.packed.OwnerMap.lookup_entry owners key = ok entry := by
  unfold storage.packed.OwnerMap.lookup_entry
  rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
    U32.Insts.CoreHashHash lawfulEq_u32 owners.local key, bind_ok]
  simp only [id_eq]
  cases ((owners.local.contents.entries.find? fun p => decide (p.1 = key)).map Prod.snd) with
  | some entry => exact ⟨some entry, rfl⟩
  | none =>
    cases baseAt : owners.base with
    | none => exact ⟨none, by simp [core.option.Option.as_ref, bind_ok]⟩
    | some base =>
      obtain ⟨words, buffer⟩ := Option.isSome_iff_exists.mp (index base baseAt)
      change base.declIndex.words = some words at buffer
      simp only [core.option.Option.as_ref, bind_ok, lift, alloc.sync.Arc.deref,
        storage.packed.MappedOwnerBase.get, storage.packed.DenseIndex.as_slice]
      rw [buffer, bind_ok]
      exact ⟨_, rfl⟩

theorem SpellingRouteTotal.of_owner_data {inp : parse.Input}
    (localMap : inp.views.local.flat = none)
    (index : ∀ base, inp.views.owners.base = some base → (alloc.sync.Arc.deref base).declIndex.words.isSome)
    (closure : ∀ current, inp.views.current = some current →
      ∃ words, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index inp.views.closures
        (UScalar.cast .Usize current) = ok words) :
    SpellingRouteTotal inp :=
  .of_owner_lookup localMap (fun _ _ key _ => owner_lookup_total index key) closure

theorem SpellingRouteTotal.of_frame {before after : parse.Input} (route : SpellingRouteTotal before)
    (views : after.views = before.views)
    (lookupFrame : ∀ text, SpellingText text → nameGet after.env text = nameGet before.env text) :
    SpellingRouteTotal after := by
  intro text fixed key lookup
  obtain ⟨routed, atRoute, atVisibility⟩ := route text fixed key (by rw [← lookupFrame text fixed]; exact lookup)
  refine ⟨routed, ?_, fun same => views.symm ▸ atVisibility same⟩
  unfold parse.views.Input.visible_constant at atRoute ⊢
  rwa [views]

/-- Resolve a raw spelling key in the actual view and declaration table. -/
noncomputable def spellingWithRows (inp : parse.Input) (rows : U32 → Option env.Decl) :
    Option U32 → Result (Option U32)
  | none => ok none
  | some key => do
    let routed ← parse.views.Input.visible_constant inp key
    if routed = key then
      if (rows key).isSome then
        let visible ← parse.views.ModuleViews.visible inp.views key
        core.bool.Bool.then_some visible key
      else ok none
    else ok none

/-- Spelling returns the exact raw key when the view routes it to itself
and the declaration exists and is visible. -/
theorem spelling_rows {inp : parse.Input} {text : Str} {rows : U32 → Option env.Decl} {raw : Option U32}
    (table : EnvRows inp.env rows) (lookup : nameGet inp.env text = ok raw) :
    parse.views.Input.spelling inp text = spellingWithRows inp rows raw := by
  unfold parse.views.Input.spelling
  simp only [env.Environment.impl.name_map, bind_ok]
  rw [show storage.Map.get _ _ _ _ _ _ _ _ _ = ok raw from lookup, bind_ok]
  cases raw with
  | none => rfl
  | some key =>
    have present : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
        (alloc.sync.Arc.deref inp.env.decls) key = ok (rows key).isSome := by
      unfold storage.Map.contains_key
      have read := table.map key
      unfold lookupDeclInMap at read
      simp only [alloc.sync.Arc.deref]
      rw [read, bind_ok]
      cases rows key <;> rfl
    simp only [env.Environment.impl.decls, bind_ok, present, core.bool.Bool.then_some]
    rfl

theorem spelling_positive {inp : parse.Input} {text : Str} {rows : U32 → Option env.Decl} {key : U32}
    (table : EnvRows inp.env rows) (read : parse.views.Input.spelling inp text = ok (some key)) :
    nameGet inp.env text = ok (some key) ∧ (rows key).isSome ∧
      parse.views.Input.visible_constant inp key = ok key ∧ parse.views.ModuleViews.visible inp.views key = ok true := by
  have observed := read
  unfold parse.views.Input.spelling at observed
  simp only [env.Environment.impl.name_map, bind_ok] at observed
  obtain ⟨raw, atRaw, _⟩ := bind_eq_ok observed
  change nameGet inp.env text = ok raw at atRaw
  rw [spelling_rows table atRaw] at read
  cases raw with
  | none => cases Result.ok_injective read
  | some n =>
    unfold spellingWithRows at read
    obtain ⟨routed, route, read⟩ := bind_eq_ok read
    split at read
    · rename_i same
      subst routed
      split at read
      · rename_i present
        obtain ⟨visible, atVisible, read⟩ := bind_eq_ok read
        cases visible
        · cases Result.ok_injective read
        · cases Option.some.inj (Result.ok_injective read)
          exact ⟨atRaw, present, route, atVisible⟩
      · cases Result.ok_injective read
    · cases Result.ok_injective read

theorem spelling_returns {inp : parse.Input} {rows : U32 → Option env.Decl}
    (table : EnvRows inp.env rows) (unpacked : inp.env.name_map.flat = none) (route : SpellingRouteTotal inp)
    {text : Str} (fixed : SpellingText text) :
    ∃ result, parse.views.Input.spelling inp text = ok result := by
  obtain ⟨raw, lookup⟩ := nameGet_total unpacked text
  rw [spelling_rows table lookup]
  cases raw with
  | none => exact ⟨none, rfl⟩
  | some key =>
    obtain ⟨routed, atRoute, atVisibility⟩ := route text fixed key lookup
    simp only [spellingWithRows, atRoute, bind_ok]
    split
    · rename_i same
      split
      · obtain ⟨visible, atVisible⟩ := atVisibility same
        simp only [atVisible, bind_ok, core.bool.Bool.then_some]
        exact ⟨_, rfl⟩
      · exact ⟨none, rfl⟩
    · exact ⟨none, rfl⟩

/-- At the returned capture, positive reserved slots have the same names as in the live environment. -/
theorem input_context_envOK {inp out : parse.Input} {ctx : synthetic.Context} {t : term.Terms} {rows}
    (live : EnvOK t inp.env synthetic.Context.LIVE rows) (cache : CachedContextOK inp)
    (unpacked : inp.env.name_map.flat = none) (route : SpellingRouteTotal inp)
    (capture : parse.views.Input.context inp = ok (ctx, out)) : EnvOK t inp.env ctx rows := by
  obtain ⟨shape, same, _⟩ := input_context_fields cache.1 capture
  obtain ⟨reset, source, cached⟩ := input_context_cached cache capture
  refine { live with reservedNamed := ?_ }
  intro text n member resolves
  obtain ⟨o, spelling⟩ := spelling_returns live.table unpacked route (reserved_spelling member)
  have sp : parse.views.Input.spelling out text = ok o := by rw [shape]; exact spelling
  have h := cached.2.2.2 reset source text (reserved_spelling member) o sp
  rw [← same, show out.env = inp.env by rw [shape], resolves] at h
  rw [← Result.ok_injective h] at spelling
  have nameSlot := (spelling_positive live.table spelling).1
  apply live.reservedNamed text n member
  rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE]), nameSlot, bind_ok]

end Layered.Check
