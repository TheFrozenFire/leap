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
    (hr : NameReads after.name_keys fresh n) : NamesCoherent after := by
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
  refine ⟨hext _ _ hw.root, by simp [hk, hn, hw.aligned], ?_, ?_, ?_, ?_⟩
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

/-- A structural component's reading resolves its prefix in the current arena. -/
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
    (hk : arenaData after.name_keys = arenaData before.name_keys)
    (hn : arenaData after.names = arenaData before.names)
    (hi : ∀ key, after.name_intern.contents.lookup key = before.name_intern.contents.lookup key)
    (hd : ∀ text, after.name_map.contents.lookup text = before.name_map.contents.lookup text) :
    NamesCoherent after := by
  have hext : ArenaExtends before.name_keys after.name_keys := fun _ _ h => hk ▸ h
  refine ⟨by simpa [hk] using hw.root, by simpa [hk, hn] using hw.aligned, ?_, ?_, ?_, ?_⟩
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

end
end Kernel.Proof.Reader
