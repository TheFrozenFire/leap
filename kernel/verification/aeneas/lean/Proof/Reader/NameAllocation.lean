import Proof.Reader.NameCoherence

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
    (ha : before.name_intern.contents.lookup key = none)
    (hk : arenaData after.name_keys = arenaData before.name_keys ++ [key])
    (hn : arenaData after.names = arenaData before.names ++ [text])
    (hi : after.name_intern.contents = before.name_intern.contents.put key fresh)
    (hd : after.name_map.contents = before.name_map.contents.put text fresh)
    (hr : NameReads after.name_keys fresh n)
    (hkw : ArenaWF after.name_keys) (hnw : ArenaWF after.names) : NamesCoherent after := by
  have hext : ArenaExtends before.name_keys after.name_keys := by
    apply arenaExtends_of_prefix
    rw [hk]
    exact List.prefix_append _ _
  have oldAbsent : ∀ (id : U32), (arenaData before.name_keys)[id.val]? ≠ some key := by
    intro id hg
    have hm := (hw.intern _ _).mpr hg
    simp [ha] at hm
  have oldFresh : (arenaData before.name_keys)[fresh.val]? = none := by
    simp [hf]
  have hfNames : fresh.val = (arenaData before.names).length := hf.trans hw.aligned.symm
  refine ⟨hext _ _ hw.root, by simp [hk, hn, hw.aligned], ?_, ?_, ?_, ?_, hkw, hnw⟩
  · intro q id
    rw [hi, hk, name_arena_append_lookup hf]
    by_cases hq : q = key
    · subst q
      rw [Model.FiniteMap.lookup_put_same]
      by_cases hid : id = fresh
      · simp [hid]
      · have hneq : fresh ≠ id := Ne.symm hid
        simp only [if_neg hid, Option.some.injEq]
        exact iff_of_false hneq (oldAbsent id)
    · rw [Model.FiniteMap.lookup_put_other _ _ _ _ hq]
      by_cases hid : id = fresh
      · subst id
        have hm : before.name_intern.contents.lookup q ≠ some fresh := by
          intro hg
          have := (hw.intern _ _).mp hg
          simp [oldFresh] at this
        simpa only [ite_true, Option.some.injEq] using iff_of_false hm (Ne.symm hq)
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
      rw [Model.FiniteMap.lookup_put_same] at hg
      cases Option.some.inj hg
      simp [hn, hfNames]
    · rw [Model.FiniteMap.lookup_put_other _ _ _ _ hs] at hg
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

private theorem lookup_update_self {K V : Type} (m : Model.FiniteMap K V) (k : K) (v : V)
    (hk : m.lookup k = some v) (q : K) :
    (Model.updateValue m k v).lookup q = m.lookup q := by
  by_cases hq : q = k
  · subst q
    rw [Model.lookup_updateValue_same _ _ _ _ hk, hk]
  · rw [Model.lookup_updateValue]
    generalize hf : m.entries.find? (fun p => decide (p.1 = q)) = found
    cases found with
    | none => simp [Model.FiniteMap.lookup, hf]
    | some p =>
      have hp := Model.find_key _ _ _ hf
      have hpk : p.1 ≠ k := by simpa [hp] using hq
      simp [Model.FiniteMap.lookup, hf, hpk]

/-- The backward entry borrow preserves occupied bindings and commits vacant insertions at exactly the requested key. -/
theorem map_entry_effect {K V S A H : Type} {eq : core.cmp.Eq K}
    {hash : core.hash.Hash K} {build : core.hash.BuildHasher S H}
    {m : std.collections.hash.map.HashMap K V S A} {key : K} {e back}
    (heq : Model.EqSpec eq)
    (h : std.collections.hash.map.HashMap.entry eq hash build m key = ok (e, back)) :
    match e with
    | .Occupied o => m.contents.lookup key = some o.value ∧
        ∀ q, (back e).contents.lookup q = m.contents.lookup q
    | .Vacant v => v.keyValue = key ∧ m.contents.lookup key = none ∧
        ∀ value, (back (.Vacant {v with value := some value})).contents =
          m.contents.put key value := by
  unfold std.collections.hash.map.HashMap.entry at h
  rw [Model.search_identity _ heq] at h
  simp only [bind_ok] at h
  generalize hf : m.contents.entries.find? (fun p => decide (p.1 = key)) = found at h
  cases found with
  | none =>
    dsimp only at h
    split at h
    · cases Result.ok_injective h
      exact ⟨rfl, by simp [Model.FiniteMap.lookup, hf], fun _ => rfl⟩
    · simp at h
  | some p =>
    rcases p with ⟨stored, value⟩
    dsimp only at h
    cases Result.ok_injective h
    have hp := Model.find_key _ _ _ hf
    change stored = key at hp
    have hl : m.contents.lookup key = some value := by simp [Model.FiniteMap.lookup, hf]
    exact ⟨hl, fun q => lookup_update_self _ _ _ (by simpa [hp] using hl) q⟩

/-- Changes to map representation and declaration storage preserve coherence when every relevant lookup and arena slot is unchanged. -/
theorem NamesCoherent.congr {before after : env.Environment} (hw : NamesCoherent before)
    (hk : after.name_keys = before.name_keys)
    (hn : after.names = before.names)
    (hi : ∀ key, after.name_intern.contents.lookup key = before.name_intern.contents.lookup key)
    (hd : ∀ text, after.name_map.contents.lookup text = before.name_map.contents.lookup text) :
    NamesCoherent after := by
  have hext : ArenaExtends before.name_keys after.name_keys := fun _ _ h => by simpa only [hk] using h
  refine ⟨by simpa [hk] using hw.root, by simpa [hk, hn] using hw.aligned, ?_, ?_, ?_, ?_,
    by simpa only [hk] using hw.storage, by simpa only [hn] using hw.displayStorage⟩
  · intro key id; simpa [hi, hk] using hw.intern key id
  · intro id key hg
    obtain ⟨n, hr⟩ := hw.readable id key (by simpa [hk] using hg)
    exact ⟨n, hr.mono hext⟩
  · intro text id hg
    simpa [hn] using hw.displaySound text id (by simpa [hd] using hg)
  · intro id text hg
    obtain ⟨owner, ho⟩ := hw.displayComplete id text (by simpa [hn] using hg)
    exact ⟨owner, by simpa [hd] using ho⟩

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
    {vacant : std.collections.hash.map.VacantEntry env.NameKey U32 alloc.alloc.Global}
    {back : std.collections.hash.map.Entry env.NameKey U32 alloc.alloc.Global →
      std.collections.hash.map.HashMap env.NameKey U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hw : NamesCoherent before) (hr : NameKeyReads before.name_keys key n)
    (hf : fresh.val = (arenaData before.name_keys).length)
    (ha : before.name_intern.contents.lookup key = none)
    (hb : (back (.Vacant {vacant with value := some fresh})).contents =
      before.name_intern.contents.put key fresh)
    (h : (do
      let keys ← verified_arena.Arena.push before.name_keys key
      let names ← verified_arena.Arena.push before.names text
      let (borrowed, commit) ← env.copy_on_write
        (std.collections.hash.map.HashMap.Insts.CoreCloneClone
          (core.clone.CloneArc Str) core.clone.CloneU32
          rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal) before.name_map
      let (_, display) ← std.collections.hash.map.HashMap.insert
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher borrowed text fresh
      ok (fresh, {before with name_keys := keys, names := names, name_map := commit display, name_intern := back (.Vacant {vacant with value := some fresh})})) = ok (id, after)) :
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
  obtain ⟨contents, hcommit⟩ := Terms.copy_on_write_map (by intro k; rfl) (by intro v; rfl) hc
  obtain ⟨⟨_, display⟩, hd, h⟩ := bind_eq_ok h
  simp only [hcommit] at h
  cases Result.ok_injective h
  have he := Levels.arena_push_extends hk
  have hread := (hr.mono he).at_handle (id := id) (by rw [Levels.arena_push hk, hf]; simp)
  have hbound : (arenaData before.name_keys).length < Usize.max := by
    rw [← hf]
    scalar_tac
  have hkw := Levels.ArenaWF.push hw.storage hk hbound
  have hnw := Levels.ArenaWF.push hw.displayStorage hn (by simpa [hw.aligned] using hbound)
  exact ⟨hw.append hf ha (Levels.arena_push hk) (Levels.arena_push hn) hb
    (by rw [map_insert_contents display_eq_spec hd, contents]) hread hkw hnw, he, hread⟩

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
  have heffect := map_entry_effect name_key_eq_spec he
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases entry with
  | Occupied occupied =>
    simp only [std.collections.hash.map.OccupiedEntry.get, bind_ok] at h
    cases Result.ok_injective h
    refine ⟨hw.congr rfl rfl heffect.2 (fun _ => rfl), .refl _, ?_⟩
    exact hr.at_handle ((hw.intern _ _).mp heffect.1)
  | Vacant vacant =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨hkey, habsent, hback⟩ := heffect
    simp only [std.collections.hash.map.VacantEntry.key, bind_ok, hkey, name_key_clone] at h
    cases key with
    | Root =>
      have hex := (hw.intern .Root 0#u32).mpr hw.root
      simp [habsent] at hex
    | Str pre component =>
      simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
      have step := bind_eq_ok h
      clear h
      obtain ⟨escape, _, h⟩ := step
      have step := bind_eq_ok h
      clear h
      obtain ⟨part, _, h⟩ := step
      try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      split at h
      · simp only [std.collections.hash.map.VacantEntry.insert, bind_ok, lift,
          alloc.sync.Arc.clone] at h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        exact name_commit_spec hw hr hfresh habsent (hback fresh) h
      · try simp only [lift, bind_ok] at h
        iterate 10
          have step := bind_eq_ok h
          clear h
          obtain ⟨_, _, h⟩ := step
        simp only [std.collections.hash.map.VacantEntry.insert, bind_ok, lift,
          alloc.sync.Arc.clone] at h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        exact name_commit_spec hw hr hfresh habsent (hback fresh) h
    | Num pre number =>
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
      · simp only [std.collections.hash.map.VacantEntry.insert, bind_ok, lift,
          alloc.sync.Arc.clone] at h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        exact name_commit_spec hw hr hfresh habsent (hback fresh) h
      · try simp only [lift, bind_ok] at h
        iterate 10
          have step := bind_eq_ok h
          clear h
          obtain ⟨_, _, h⟩ := step
        simp only [std.collections.hash.map.VacantEntry.insert, bind_ok, lift,
          alloc.sync.Arc.clone] at h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        exact name_commit_spec hw hr hfresh habsent (hback fresh) h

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
