import Proof.Reader.NameCoherence
import Proof.Terms.OverlayEntry

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec Classical

noncomputable section

set_option maxHeartbeats 1000000

/-- Appending at the fresh handle changes exactly its arena lookup. -/
theorem name_arena_append_lookup {α : Type} {xs : List α} {x : α} {fresh id : U32}
    (hf : fresh.val = xs.length) :
    (xs ++ [x])[id.val]? = if id = fresh then some x else xs[id.val]? := by
  by_cases he : id = fresh
  · subst id
    simp [hf]
  · have hv : id.val ≠ xs.length := fun h => he (UScalar.eq_of_val_eq (h.trans hf.symm))
    by_cases hi : id.val < xs.length
    · simp [List.getElem?_append_left hi, he]
    · have ht : xs.length < id.val := by omega
      have hn : (xs ++ [x])[id.val]? = none := List.getElem?_eq_none (by simp; omega)
      have ho : xs[id.val]? = none := List.getElem?_eq_none (by omega)
      simp [he, hn, ho]

/-- An atomic structural insertion preserves coherence even when its display string replaces another display-map owner. -/
theorem NamesCoherent.append {before after : env.Environment} {key : env.NameKey}
    {text : alloc.sync.Arc Str} {fresh : U32} {n : Lean.Name}
    (hw : NamesCoherent before)
    (hf : fresh.val = (arenaData before.name_keys).length)
    (ha : nameLookup before key = ok none)
    (hk : arenaData after.name_keys = arenaData before.name_keys ++ [key])
    (hn : arenaData after.names = arenaData before.names ++ [text])
    (hi : ∀ q, nameLookup after q = if q = key then ok (some fresh) else nameLookup before q)
    (hd : ∀ s, displayLookup after s = if s = text then ok (some fresh) else displayLookup before s)
    (hr : NameReads after.name_keys fresh n)
    (hkw : ArenaWF after.name_keys) (hnw : ArenaWF after.names) : NamesCoherent after := by
  have hext : ArenaExtends before.name_keys after.name_keys := by
    apply arenaExtends_of_prefix
    rw [hk]
    exact List.prefix_append _ _
  have oldAbsent : ∀ (id : U32), (arenaData before.name_keys)[id.val]? ≠ some key := by
    intro id hg
    have hm := (hw.intern _ _).mpr hg
    rw [ha] at hm
    cases Result.ok_injective hm
  have oldFresh : (arenaData before.name_keys)[fresh.val]? = none := by
    simp [hf]
  have hfNames : fresh.val = (arenaData before.names).length := hf.trans hw.aligned.symm
  refine ⟨hext _ _ hw.root, by simp [hk, hn, hw.aligned], ?_, ?_, ?_, ?_, hkw, hnw, ?_⟩
  · intro q id
    rw [hi, hk, name_arena_append_lookup hf]
    by_cases hq : q = key
    · subst q
      simp only [ite_true]
      by_cases hid : id = fresh
      · simp [hid]
      · have hneq : fresh ≠ id := Ne.symm hid
        simp only [if_neg hid, Result.ok.injEq, Option.some.injEq]
        exact iff_of_false hneq (oldAbsent id)
    · rw [if_neg hq]
      by_cases hid : id = fresh
      · subst id
        have hm : nameLookup before q ≠ ok (some fresh) := by
          intro hg
          have := (hw.intern _ _).mp hg
          simp [oldFresh] at this
        simpa only [ite_true, Result.ok.injEq, Option.some.injEq] using iff_of_false hm (Ne.symm hq)
      · simpa [hid] using hw.intern q id
  · intro id q hg
    rw [hk, name_arena_append_lookup hf] at hg
    split at hg
    · next hid => subst id; exact ⟨n, hr⟩
    · obtain ⟨m, hm⟩ := hw.readable _ _ hg
      exact ⟨m, hm.mono hext⟩
  · intro s id hg
    rw [hd] at hg
    by_cases hs : s = text
    · subst s
      simp only [ite_true] at hg
      cases Option.some.inj (Result.ok_injective hg)
      simp [hn, hfNames]
    · rw [if_neg hs] at hg
      exact (arenaExtends_of_prefix (a := before.names)
        (b := after.names) (by rw [hn]; exact List.prefix_append _ _)) _ _ (hw.displaySound _ _ hg)
  · intro id s hg
    rw [hn, name_arena_append_lookup hfNames] at hg
    split at hg
    · cases Option.some.inj hg
      exact ⟨fresh, by simp [hd]⟩
    · obtain ⟨owner, ho⟩ := hw.displayComplete _ _ hg
      by_cases hs : s = text
      · subst s
        exact ⟨fresh, by simp [hd]⟩
      · exact ⟨owner, by simp [hd, hs, ho]⟩

  · intro query
    rw [hd]
    by_cases same : query = text
    · exact ⟨some fresh, by simp only [same, ↓reduceIte]⟩
    · simpa only [same, ↓reduceIte] using hw.displayValid query

/-- A structural component's reading resolves its parentName in the current arena. -/
inductive NameKeyReads (names : verified_arena.Arena env.NameKey) : env.NameKey → Lean.Name → Prop
  | root : NameKeyReads names .Root .anonymous
  | str {pre part n text} : NameReads names pre n → StrReads (alloc.sync.Arc.deref part) text →
      NameKeyReads names (.Str pre part) (.str n text)
  | num {pre value n k} : NameReads names pre n → NatReads value k →
      NameKeyReads names (.Num pre value) (.num n k)

/-- Reading a key and finding it at a handle gives a reading of the handle. -/
theorem NameKeyReads.at_handle {names key n id}
    (h : NameKeyReads names key n) (hg : (arenaData names)[id.val]? = some key) :
    NameReads names id n := by
  cases h with
  | root => exact .root hg
  | str hp hs => exact .str hg hp hs
  | num hp hn => exact .num hg hp hn

/-- Component readings survive append-only structural arena growth. -/
theorem NameKeyReads.mono {names names' key n} (h : NameKeyReads names key n)
    (he : ArenaExtends names names') : NameKeyReads names' key n := by
  cases h with
  | root => exact .root
  | str hp hs => exact .str (hp.mono he) hs
  | num hp hn => exact .num (hp.mono he) hn

/-- Changes to map representation and declaration storage preserve coherence when every relevant lookup and arena slot is unchanged. -/
theorem NamesCoherent.congr {before after : env.Environment} (hw : NamesCoherent before)
    (hk : after.name_keys = before.name_keys)
    (hn : after.names = before.names)
    (hi : ∀ key, nameLookup after key = nameLookup before key)
    (hd : ∀ text, displayLookup after text = displayLookup before text) :
    NamesCoherent after := by
  have hext : ArenaExtends before.name_keys after.name_keys := fun _ _ h => by simpa only [hk] using h
  refine ⟨by simpa [hk] using hw.root, by simpa [hk, hn] using hw.aligned, ?_, ?_, ?_, ?_,
    by simpa only [hk] using hw.storage, by simpa only [hn] using hw.displayStorage, ?_⟩
  · intro key id; simpa [hi, hk] using hw.intern key id
  · intro id key hg
    obtain ⟨n, hr⟩ := hw.readable id key (by simpa [hk] using hg)
    exact ⟨n, hr.mono hext⟩
  · intro text id hg
    simpa [hn] using hw.displaySound text id (by simpa [hd] using hg)
  · intro id text hg
    obtain ⟨owner, ho⟩ := hw.displayComplete id text (by simpa [hn] using hg)
    exact ⟨owner, by simpa [hd] using ho⟩

  · intro text
    simpa only [hd] using hw.displayValid text

/-- Cloning a structural name key preserves its value. -/
theorem name_key_clone (key : env.NameKey) : env.NameKey.Insts.CoreCloneClone.clone key = ok key := by
  cases key <;> simp [env.NameKey.Insts.CoreCloneClone.clone, lift, core.clone.impls.CloneU32.clone, alloc.sync.Arc.clone]

/-- A successful address-space conversion preserves the arena's natural length. -/
private theorem name_length_cast {length : Usize} {r : core.result.Result U32 core.num.error.TryFromIntError}
    {fresh : U32}
    (hc : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from length = ok r)
    (he : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r (toStr "name arena exhausted its index type") = ok fresh) : fresh.val = length.val := by
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at hc
  split at hc
  · cases Result.ok_injective hc
    simp only [core.result.Result.expect, bind_ok] at he
    cases Result.ok_injective he
    simp only [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    scalar_tac
  · cases Result.ok_injective hc
    simp [core.result.Result.expect] at he


private theorem name_commit_spec {before after : env.Environment} {key : env.NameKey}
    {n : Lean.Name} {id fresh : U32} {text : alloc.sync.Arc Str}
    {intern : storage.Map env.NameKey U32}
    (hw : NamesCoherent before) (hr : NameKeyReads before.name_keys key n)
    (hf : fresh.val = (arenaData before.name_keys).length)
    (ha : nameLookup before key = ok none)
    (hb : ∀ q, storage.Map.get env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreHashHash
      env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket env.NameKey) intern q =
        if q = key then ok (some fresh) else nameLookup before q)
    (h : (do
      let keys ← verified_arena.Arena.push before.name_keys key
      let names ← verified_arena.Arena.push before.names text
      let (borrowed, commit) ← env.copy_on_write
        (storage.Map.Insts.CoreCloneClone (core.clone.CloneArc Str) core.clone.CloneU32) before.name_map
      let display ← storage.Map.insert
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str) borrowed text fresh
      ok (fresh, {before with name_keys := keys, names := names, name_map := commit display, name_intern := intern})) = ok (id, after)) :
    NamesCoherent after ∧ ArenaExtends before.name_keys after.name_keys ∧
      NameReads after.name_keys id n := by
  have step := bind_eq_ok h
  clear h
  obtain ⟨keys, hk, h⟩ := step
  have step := bind_eq_ok h
  clear h
  obtain ⟨names, hn, h⟩ := step
  have step := bind_eq_ok h
  clear h
  obtain ⟨⟨borrowed, commit⟩, hc, h⟩ := step
  obtain ⟨contents, hcommit⟩ := Terms.copy_on_write_overlay
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash display_eq_spec
    (core.clone.CloneArc Str) core.clone.CloneU32 (fun _ => rfl) (fun _ => rfl) hc
  obtain ⟨display, hd, h⟩ := bind_eq_ok h
  simp only [hcommit] at h
  cases Result.ok_injective h
  have he := Levels.arena_push_extends hk
  have hread := (hr.mono he).at_handle (id := id) (by rw [Levels.arena_push hk, hf]; simp)
  have hbound : (arenaData before.name_keys).length ≤ Usize.max := by
    rw [← hf]
    scalar_tac
  have hkw := Levels.ArenaWF.push_full hw.storage hk hbound
  have hnw := Levels.ArenaWF.push_full hw.displayStorage hn (by simpa [hw.aligned] using hbound)
  exact ⟨hw.append hf ha (Levels.arena_push hk) (Levels.arena_push hn) hb
    (by intro s; unfold displayLookup; rw [Terms.overlay_insert_get _ _ _ _ display_eq_spec hd, contents]; by_cases same : s = text <;> simp only [same, ↓reduceIte]) hread hkw hnw, he, hread⟩

/-- Name interning preserves coherent structural identity and reads the requested component. -/
theorem intern_name_spec {before after : env.Environment} {key : env.NameKey}
    {n : Lean.Name} {id : U32}
    (hw : NamesCoherent before) (hr : NameKeyReads before.name_keys key n)
    (h : env.Environment.intern_name before key = ok (id, after)) :
    NamesCoherent after ∧ ArenaExtends before.name_keys after.name_keys ∧
      NameReads after.name_keys id n := by
  unfold env.Environment.intern_name at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨length, hlen, h⟩ := step
  have step := bind_eq_ok h
  clear h
  obtain ⟨cast, hc, h⟩ := step
  have step := bind_eq_ok h
  clear h
  obtain ⟨fresh, hf, h⟩ := step
  have hfresh : fresh.val = (arenaData before.name_keys).length :=
    (name_length_cast hc hf).trans ((Levels.arena_len hlen hw.displayStorage.base).trans hw.aligned)
  have step := bind_eq_ok h
  clear h
  obtain ⟨⟨entry, back⟩, he, h⟩ := step
  have heffect := Terms.overlay_entry_effect _ _ _ _ _ name_key_eq_spec
    name_key_clone (fun _ => rfl) he
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases entry with
  | Occupied occupied =>
    cases Result.ok_injective h
    refine ⟨hw.congr rfl rfl heffect.2 (fun _ => rfl), .refl _, ?_⟩
    exact hr.at_handle ((hw.intern _ _).mp heffect.1)
  | Vacant vacant =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨habsent, vacancy⟩ := heffect
    change nameLookup before key = ok none at habsent
    obtain ⟨⟨⟨copied, prepared⟩, keyBack⟩, withKey, h⟩ := bind_eq_ok h
    obtain ⟨hkey, hback⟩ := vacancy _ _ _ withKey
    subst copied
    cases key with
    | Root =>
      have hex := (hw.intern .Root 0#u32).mpr hw.root
      rw [habsent] at hex
      cases Result.ok_injective hex
    | Str pre component =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
      have step := bind_eq_ok h
      clear h
      obtain ⟨escape, _, h⟩ := step
      have step := bind_eq_ok h
      clear h
      obtain ⟨part, _, h⟩ := step
      try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      split at h
      · obtain ⟨inserted, insertion, h⟩ := bind_eq_ok h
        simp only [bind_ok, lift, alloc.sync.Arc.clone] at h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        exact name_commit_spec hw hr hfresh habsent (hback fresh inserted insertion) h
      · try simp only [lift, bind_ok] at h
        iterate 10
          have step := bind_eq_ok h
          clear h
          obtain ⟨_, _, h⟩ := step
        obtain ⟨inserted, insertion, h⟩ := bind_eq_ok h
        simp only [bind_ok, lift, alloc.sync.Arc.clone] at h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        exact name_commit_spec hw hr hfresh habsent (hback fresh inserted insertion) h
    | Num pre number =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
      have step := bind_eq_ok h
      clear h
      obtain ⟨text, _, h⟩ := step
      have step := bind_eq_ok h
      clear h
      obtain ⟨rendered, _, h⟩ := step
      have step := bind_eq_ok h
      clear h
      obtain ⟨part, _, h⟩ := step
      try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      split at h
      · obtain ⟨inserted, insertion, h⟩ := bind_eq_ok h
        simp only [bind_ok, lift, alloc.sync.Arc.clone] at h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        exact name_commit_spec hw hr hfresh habsent (hback fresh inserted insertion) h
      · try simp only [lift, bind_ok] at h
        iterate 10
          have step := bind_eq_ok h
          clear h
          obtain ⟨_, _, h⟩ := step
        obtain ⟨inserted, insertion, h⟩ := bind_eq_ok h
        simp only [bind_ok, lift, alloc.sync.Arc.clone] at h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        exact name_commit_spec hw hr hfresh habsent (hback fresh inserted insertion) h

/-- Interning a string component preserves canonical structural names. -/
theorem str_name_spec {before after : env.Environment} {pre id : U32}
    {part : Str} {parentName : Lean.Name} {text : String}
    (hw : NamesCoherent before) (hp : NameReads before.name_keys pre parentName)
    (hs : StrReads part text)
    (h : env.Environment.str_name before pre part = ok (id, after)) :
    NamesCoherent after ∧ ArenaExtends before.name_keys after.name_keys ∧
      NameReads after.name_keys id (.str parentName text) := by
  simp only [env.Environment.str_name, core.convert.IntoFrom.into,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at h
  exact intern_name_spec hw (.str hp hs) h

/-- Interning a numeric component preserves canonical structural names. -/
theorem num_name_spec {before after : env.Environment} {pre id : U32}
    {value : num_bigint.biguint.BigUint} {parentName : Lean.Name} {k : Nat}
    (hw : NamesCoherent before) (hp : NameReads before.name_keys pre parentName)
    (hn : NatReads value k)
    (h : env.Environment.num_name before pre value = ok (id, after)) :
    NamesCoherent after ∧ ArenaExtends before.name_keys after.name_keys ∧
      NameReads after.name_keys id (.num parentName k) :=
  intern_name_spec hw (.num hp hn) h

end
end Kernel.Proof.Reader
