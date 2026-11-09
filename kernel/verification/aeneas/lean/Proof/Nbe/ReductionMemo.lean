import Proof.Nbe.ReductionStep

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem StoreExtends.redMemo (R : Rd) (i : Std.Usize) (slot : nbe.Slot)
    (h : R.s.vals.val[i.val]? = some slot) (red : Std.U32) :
    StoreExtends R ⟨R.names, { R.s with vals := R.s.vals.set i { slot with red := red } }, R.environment⟩ := by
  refine ⟨Spec.ArenaExtends.refl _, Spec.ArenaExtends.refl _, ?_, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, .refl _⟩
  intro w x hw
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq] at hw ⊢
  by_cases hi : w.val = i.val
  · rw [hi] at hw ⊢
    rw [h] at hw
    have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.getElem?_set_self hb, Option.map_some] at hw ⊢
    exact hw
  · rw [List.getElem?_set_ne (Ne.symm hi)]
    exact hw

theorem slotVal_setRed (R : Rd) (i : Std.Usize) (slot : nbe.Slot)
    (hs : R.s.vals.val[i.val]? = some slot) (red : Std.U32) (w : nbe.V) :
    Rd.slotVal ⟨R.names, { R.s with vals := R.s.vals.set i { slot with red := red } }, R.environment⟩ w =
      R.slotVal w := by
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq]
  by_cases hw : w.val = i.val
  · have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hw, List.getElem?_set_self hb, hs]; rfl
  · rw [List.getElem?_set_ne (Ne.symm hw)]

/-- The slots of a store whose slot `i` got a weak-head memo. -/
theorem slot_setRed {R : Rd} {i : Std.Usize} {slot : nbe.Slot}
    (hs : R.s.vals.val[i.val]? = some slot) {red : Std.U32} {w : nbe.V} {s' : nbe.Slot}
    (h : (R.s.vals.set i { slot with red := red }).val[w.val]? = some s') :
    (w.val = i.val ∧ s' = { slot with red := red }) ∨ (w.val ≠ i.val ∧ R.s.vals.val[w.val]? = some s') := by
  simp only [alloc.vec.Vec.set_val_eq] at h
  by_cases hw : w.val = i.val
  · have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hw, List.getElem?_set_self hb] at h
    exact Or.inl ⟨hw, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne (Ne.symm hw)] at h
    exact Or.inr ⟨hw, h⟩

/-- A memo write keeps handle coherence: the slots keep their values. -/
theorem HandlesOK.setRed {W H} {R : Rd} {i : Std.Usize} {slot : nbe.Slot}
    (hs : R.s.vals.val[i.val]? = some slot) {red : Std.U32} (h : HandlesOK W H R) :
    HandlesOK W H ⟨R.names, { R.s with vals := R.s.vals.set i { slot with red := red } }, R.environment⟩ := by
  have hx := StoreExtends.redMemo R i slot hs red
  have hsv := slotVal_setRed R i slot hs red
  refine ⟨fun w s' hw => ?_, fun e node hn => ?_, fun sp node hne hsp => ?_, h.root, h.empty, h.localHeads.congr hsv rfl, ⟨by rw [hsv]; exact h.unused.1, h.unused.2⟩, h.substRoots⟩
  · have hval : ∃ s0, R.s.vals.val[w.val]? = some s0 ∧ s0.val = s'.val := by
      rcases slot_setRed hs hw with ⟨hwi, rfl⟩ | ⟨_, hw⟩
      · exact ⟨slot, hwi ▸ hs, rfl⟩
      · exact ⟨s', hw, rfl⟩
    obtain ⟨s0, hs0, heq⟩ := hval
    have := h.slots w s0 hs0
    rw [heq] at this
    unfold SlotOrigins at this ⊢
    split at this
    · obtain ⟨h1, h2, h3⟩ := this
      refine ⟨h1, h2, ?_⟩
      unfold HeadOrigins at h3 ⊢
      split at h3
      · exact ⟨by rw [hsv]; exact h3.1, h3.2⟩
      · obtain ⟨info, hi', h1, h2, back, origin⟩ := h3
        exact ⟨info, hi', by rw [hsv]; exact h1, h2, by rw [hsv]; exact back, origin⟩
      · trivial
    · exact this
    · exact this
    · exact ⟨by rw [hsv]; exact this.1, this.2⟩
    all_goals trivial
  · obtain ⟨h1, h2⟩ := h.envs e node hn
    refine ⟨fun hf hl => ?_, fun hf fr hfr j w hb hfv => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h1 hf hl
      exact ⟨a1, by rw [hsv]; exact a2, a3, a4⟩
    · obtain ⟨a1, a2⟩ := h2 hf fr hfr j w hb hfv
      exact ⟨by rw [hsv]; exact a1, a2⟩
  · obtain ⟨h1, h2, h3⟩ := h.spines sp node hne hsp
    exact ⟨h1, h2, fun a ha => ⟨by rw [hsv]; exact (h3 a ha).1, (h3 a ha).2⟩⟩


/-- Recording a reduct preserves the cache invariant when every replayable entry has evidence. -/
theorem CacheOK.setRed {W G} {R : Rd} {v : nbe.V} {i : Std.Usize} (hi : i.val = v.val)
    {slot : nbe.Slot} (hs : R.s.vals.val[i.val]? = some slot) {red : Std.U32}
    (h : CacheOK W G R)
    (hred : ∀ r, Memo red = some r → r.val ≠ U32.max - 1 →
      ∃ a b, ReadsVal R v a ∧ ReadsVal R r b ∧ ScopedBy a.Below b ∧
        UsableBy (G.handles.val v) (G.handles.val r) ∧
        Evidence W G.locals (G.handles.val v) (.step a b)) :
    CacheOK W G ⟨R.names, { R.s with vals := R.s.vals.set i { slot with red := red } }, R.environment⟩ := by
  have hx := StoreExtends.redMemo R i slot hs red
  have back : ∀ (w : nbe.V) s', (R.s.vals.set i { slot with red := red }).val[w.val]? = some s' →
      (w = v ∧ s' = { slot with red := red }) ∨ (w ≠ v ∧ R.s.vals.val[w.val]? = some s') := by
    intro w s' hw
    rcases slot_setRed hs hw with ⟨hwi, rfl⟩ | ⟨hwi, hw⟩
    · exact Or.inl ⟨UScalar.eq_of_val_eq (by omega), rfl⟩
    · exact Or.inr ⟨fun he => hwi (by rw [he, hi]), hw⟩
  have hsv : R.s.vals.val[v.val]? = some slot := hi ▸ hs
  refine CacheOK.transfer (vals := R.s.vals.set i { slot with red := red }) (envs := R.s.envs)
    (ext := R.s.extended) rfl h hx (fun w s' hw hne => ?_) (fun w s' r hw hm => ?_)
    (fun w s' r hw hm hst => ?_) (fun k e hk => ?_) (fun e node hn hp => ?_)
  · rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := h.domains w slot hsv hne
      exact ⟨a, D, ha.mono hx, hD.mono hx, hsc, hu, hev⟩
    · obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := h.domains w s' hw hne
      exact ⟨a, D, ha.mono hx, hD.mono hx, hsc, hu, hev⟩
  · rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.whnf w slot r hsv hm
      exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
    · obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.whnf w s' r hw hm
      exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
  · rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := hred r hm hst
      exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
    · obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.red w s' r hw hm hst
      exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
  · obtain ⟨parent, value, hkey, hp, hval, hen, hu⟩ := h.extended k e hk
    exact ⟨parent, value, hkey, hp, by rw [slotVal_setRed R i slot hs red]; exact hval, hen, hu⟩
  · obtain ⟨σ, σ', hσ, hσ', hsub, hcell, hu⟩ := h.pruned e node hn hp
    exact ⟨σ, σ', hσ.mono hx, hσ'.mono hx, hsub, hcell, hu⟩

/-- A checked reduction memo write preserves the complete invariant. -/
theorem Inv.setRed {W G Δ names} {en : nbe.Engine} {v : nbe.V} {i : Std.Usize} (hi : i.val = v.val)
    {slot : nbe.Slot} (hs : en.s.vals.val[i.val]? = some slot) {red : Std.U32}
    (h : Inv W G Δ names en)
    (hred : ∀ r, Memo red = some r → r.val ≠ U32.max - 1 →
      ∃ a b, ReadsVal (Rd.ofEngine names en) v a ∧ ReadsVal (Rd.ofEngine names en) r b ∧
        ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val r) ∧
        Evidence W G.locals (G.handles.val v) (.step a b))
    (bound : ∀ r, Memo red = some r → r.val ≠ U32.max - 1 →
      MemoValuePrefix W (Rd.ofEngine names en) v r) :
    Inv W G Δ names { en with s := { en.s with vals := en.s.vals.set i { slot with red := red } } } where
  frame := by
    have hx := StoreExtends.redMemo (Rd.ofEngine names en) i slot hs red
    refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree, ?_, h.frame.termLocals, h.frame.recorded⟩
    · intro j l hl
      obtain ⟨info, term, ht, hj, hidx, hv, hr, he⟩ := h.frame.locals j l hl
      exact ⟨info, term, ht, hj, hidx, hv, hr.mono hx, he⟩
    · intro j ty value w hw
      obtain ⟨l, hl, hr⟩ := h.frame.created j ty value w hw
      exact ⟨l, hl, hr.mono hx⟩
  current := h.current
  scope := h.scope
  world := by
    refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer, h.world.known,
      h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩
    intro view e n hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ e n rfl hn
  store := by
    refine ⟨h.store.extended, (fun w n l c sp hw => h.store.classes w n l c sp ?_), h.store.emptySpine,
      h.store.rootEnv.mono (StoreExtends.redMemo (Rd.ofEngine names en) i slot hs red), (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, ?_, h.store.bounds.setVal _ _, h.store.frameStorage⟩
    · rw [← slotVal_setRed (Rd.ofEngine names en) i slot hs red w]
      exact hw
    · intro w e hw
      apply h.store.strings w e
      rw [← slotVal_setRed (Rd.ofEngine names en) i slot hs red w]
      exact hw
  cache := h.cache.setRed hi hs hred
  handles := h.handles.setRed hs
  termScopes := ⟨h.termScopes.declarations, fun w val hw huw => by
    rw [slotVal_setRed (Rd.ofEngine names en) i slot hs red] at hw
    exact h.termScopes.closures w val hw huw, fun w lid sp hw huw => by
    rw [slotVal_setRed (Rd.ofEngine names en) i slot hs red] at hw
    exact h.termScopes.localHeads w lid sp hw huw⟩
  prefixes := h.prefixes.transfer (StoreExtends.redMemo (Rd.ofEngine names en) i slot hs red) rfl rfl
  termStore := h.termStore
  termRoots := h.termRoots.congr rfl (funext fun w => slotVal_setRed (Rd.ofEngine names en) i slot hs red w) rfl rfl
  clearable := { h.clearable with }
  memoPrefixes := h.memoPrefixes.setRed hi hs bound
  localFresh := h.localFresh

end Kernel.Proof.Nbe
