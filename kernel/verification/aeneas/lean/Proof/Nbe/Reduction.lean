import Proof.Nbe.PrefixContracts
import Proof.Nbe.Bodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Usability persists when a frame gains locals. -/
theorem FrameGrows.usable {Δ Δ' : Ctx} (h : FrameGrows Δ Δ') {o : LocalOrigin}
    (hu : o.Allows Δ) : o.Allows Δ' := by
  cases o with
  | independent => trivial
  | dependent c => exact h.context.trans hu

/-- Evidence at a call's scope is evidence at a grown frame's scope. -/
theorem AtOrigin.frameGrows {G o Δ Δ' P} (h : AtOrigin G o Δ P) (hg : FrameGrows Δ Δ') :
    AtOrigin G o Δ' P := by
  intro d hc ho hp hs
  exact h d hc ho (hp.trans hg.extends_.params) (hs.trans hg.scope)

/-- A stored weak-head memo replays wherever its key is usable. -/
theorem Inv.whnfMemo {W G Δ names} {self : nbe.Engine} (h : Inv W G Δ names self)
    {v : nbe.V} {slot : nbe.Slot} {a : CVal}
    (hs : self.s.vals.val[v.val]? = some slot) (ha : ReadsVal (Rd.ofEngine names self) v a)
    (hne : slot.whnf ≠ nbe.NONE) :
    ValOut a.Below (G.handles.val v) (fun d b => WhnfD W d a b)
      Δ G (Rd.ofEngine names self) slot.whnf := by
  obtain ⟨a', b, ha', hb, hsc, hu, hev⟩ := h.cache.whnf v slot slot.whnf hs (by simp [Memo, hne])
  rw [Reads.functional ha ha'] at *
  exact ⟨b, hb, hsc, hu, fun d hc ho _ _ => hev d hc ho⟩

/-- The weak-head loop derives each reduction, including memo replay and Rust errors. -/
theorem whnf_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.whnf_loop W names (Proof.Core.body fs) := by
  intro self i cur i1 env out h G Δ a hinv ha hb hu
  obtain ⟨x, hx⟩ : ∃ x, Rd.slotVal (Rd.ofEngine names self) cur = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hcast := U32.cast_Usize_val_eq cur
  dsimp only [Proof.Core.whnf_loop, Proof.Core.body] at h
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i hne
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ hv => by cases hv; exact hinv.whnfMemo hs ha (by simpa using hne)⟩
  · simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ := ih.step self cur _ he G Δ a hinv ha hb hu
    cases r with
    | Err err =>
      dsimp! at h
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp! at h
        simp only [bind_ok] at h
        cases Result.ok_injective h
        have hgo := hg1.vals cur _ hx
        refine ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => ?_⟩
        cases hv
        exact ⟨a, ha.mono hx1, fun _ h => h, by rw [hgo]; exact LocalOrigin.Refines.refl _,
          fun _ _ _ _ _ => .whnfRefl⟩
      | some next =>
        dsimp! at h
        obtain ⟨b, hr, hsc, hus, hat⟩ := hq1 (some next) rfl next rfl
        obtain ⟨x, hv⟩ : ∃ x, Rd.slotVal (Rd.ofEngine names self1) next = some x := by
          cases hr <;> exact ⟨_, by assumption⟩
        obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
        simp only [hv1, hv2, bind_ok] at h
        have finish : ∀ {out2},
            EnginePost W names G1 Δ1 self1 out2
              (fun d g => ValOut b.Below (G1.handles.val next) (fun d' c => WhnfD W d' b c) d g) →
            EnginePost W names G Δ self out2
              (fun d g => ValOut a.Below (G.handles.val cur) (fun d' c => WhnfD W d' a c) d g) := by
          intro out2 hp
          obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ := hp
          refine ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2, fun v hv => ?_⟩
          obtain ⟨c, hc, hsc2, hus2, hat2⟩ := hq2 v hv
          have hat' := (hat.grow hg2.locals).frameGrows hfg2
          exact ⟨c, hc, fun k hk => hsc2 k (hsc k hk), hus2.trans hus,
            fun d hd ho hp hs => .whnfStep (hat' d hd ho hp hs)
              (hat2 d hd (hus d ho) hp hs)⟩
        cases x <;> simp only [bind_ok, ite_true, Bool.false_eq_true, ite_false] at h
        all_goals first
          | (cases Result.ok_injective h
             apply finish
             exact ⟨G1, Δ1, GhostExtends.refl G1 _, FrameGrows.refl Δ1, hinv1,
               EngineExtends.refl _, fun _ hv => by cases hv; exact
                 ⟨b, hr, fun _ h => h, LocalOrigin.Refines.refl _, fun _ _ _ _ _ => .whnfRefl⟩⟩)
          | (apply finish
             exact ih.whnf_loop self1 i next i1 env out h G1 Δ1 b hinv1 hr
               (by rw [hfg1.depth]; exact hsc _ hb) (hus _ (hfg1.usable hu)))

theorem StoreExtends.whnfMemo (R : Rd) (i : Std.Usize) (slot : nbe.Slot)
    (h : R.s.vals.val[i.val]? = some slot) (whnf : Std.U32) :
    StoreExtends R ⟨R.names, { R.s with vals := R.s.vals.set i { slot with whnf := whnf } }, R.environment⟩ := by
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

theorem slotVal_setWhnf (R : Rd) (i : Std.Usize) (slot : nbe.Slot)
    (hs : R.s.vals.val[i.val]? = some slot) (whnf : Std.U32) (w : nbe.V) :
    Rd.slotVal ⟨R.names, { R.s with vals := R.s.vals.set i { slot with whnf := whnf } }, R.environment⟩ w =
      R.slotVal w := by
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq]
  by_cases hw : w.val = i.val
  · have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hw, List.getElem?_set_self hb, hs]; rfl
  · rw [List.getElem?_set_ne (Ne.symm hw)]

/-- The slots of a store whose slot `i` got a weak-head memo. -/
theorem slot_setWhnf {R : Rd} {i : Std.Usize} {slot : nbe.Slot}
    (hs : R.s.vals.val[i.val]? = some slot) {whnf : Std.U32} {w : nbe.V} {s' : nbe.Slot}
    (h : (R.s.vals.set i { slot with whnf := whnf }).val[w.val]? = some s') :
    (w.val = i.val ∧ s' = { slot with whnf := whnf }) ∨ (w.val ≠ i.val ∧ R.s.vals.val[w.val]? = some s') := by
  simp only [alloc.vec.Vec.set_val_eq] at h
  by_cases hw : w.val = i.val
  · have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hw, List.getElem?_set_self hb] at h
    exact Or.inl ⟨hw, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne (Ne.symm hw)] at h
    exact Or.inr ⟨hw, h⟩

/-- Recording a weak-head reduct, with evidence valid wherever the value is
usable, keeps the cache evidence. -/
theorem CacheOK.setWhnf {W G} {R : Rd} {v : nbe.V} {i : Std.Usize} (hi : i.val = v.val)
    {slot : nbe.Slot} (hs : R.s.vals.val[i.val]? = some slot) {whnf : Std.U32} {a D}
    (h : CacheOK W G R) (ha : ReadsVal R v a) (hd : ReadsVal R whnf D)
    (hsc : ScopedBy a.Below D) (hu : UsableBy (G.handles.val v) (G.handles.val whnf))
    (hev : Evidence W G.locals (G.handles.val v) (.whnf a D)) :
    CacheOK W G ⟨R.names, { R.s with vals := R.s.vals.set i { slot with whnf := whnf } }, R.environment⟩ := by
  have hx := StoreExtends.whnfMemo R i slot hs whnf
  have back : ∀ (w : nbe.V) s', (R.s.vals.set i { slot with whnf := whnf }).val[w.val]? = some s' →
      (w = v ∧ s' = { slot with whnf := whnf }) ∨ (w ≠ v ∧ R.s.vals.val[w.val]? = some s') := by
    intro w s' hw
    rcases slot_setWhnf hs hw with ⟨hwi, rfl⟩ | ⟨hwi, hw⟩
    · exact Or.inl ⟨UScalar.eq_of_val_eq (by omega), rfl⟩
    · exact Or.inr ⟨fun he => hwi (by rw [he, hi]), hw⟩
  have hsv : R.s.vals.val[v.val]? = some slot := hi ▸ hs
  refine CacheOK.transfer (vals := R.s.vals.set i { slot with whnf := whnf }) (envs := R.s.envs)
    (ext := R.s.extended) rfl h hx (fun w s' hw hne => ?_) (fun w s' r hw hm => ?_)
    (fun w s' r hw hm hst => ?_) (fun k e hk => ?_) (fun e node hn hp => ?_)
  · rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · obtain ⟨a', D', ha', hD', hsc', hu', hev'⟩ := h.domains w slot hsv hne
      exact ⟨a', D', ha'.mono hx, hD'.mono hx, hsc', hu', hev'⟩
    · obtain ⟨a', D', ha', hD', hsc', hu', hev'⟩ := h.domains w s' hw hne
      exact ⟨a', D', ha'.mono hx, hD'.mono hx, hsc', hu', hev'⟩
  · rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · have hr : whnf = r := by exact (show whnf ≠ nbe.NONE ∧ whnf = r by simpa [Memo] using hm).2
      subst r
      exact ⟨a, D, ha.mono hx, hd.mono hx, hsc, hu, hev⟩
    · obtain ⟨a', b, ha', hb, hsc', hu', hev'⟩ := h.whnf w s' r hw hm
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hu', hev'⟩
  · rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · obtain ⟨a', b, ha', hb, hsc', hu', hev'⟩ := h.red w slot r hsv hm hst
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hu', hev'⟩
    · obtain ⟨a', b, ha', hb, hsc', hu', hev'⟩ := h.red w s' r hw hm hst
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hu', hev'⟩
  · obtain ⟨parent, value, hkey, hp, hval, hen, hu'⟩ := h.extended k e hk
    exact ⟨parent, value, hkey, hp, by rw [slotVal_setWhnf R i slot hs whnf]; exact hval, hen, hu'⟩
  · obtain ⟨σ, σ', hσ, hσ', hsub, hcell, hu'⟩ := h.pruned e node hn hp
    exact ⟨σ, σ', hσ.mono hx, hσ'.mono hx, hsub, hcell, hu'⟩

/-- A memo write keeps handle coherence: the slots keep their values. -/
theorem HandlesOK.setWhnf {W H} {R : Rd} {i : Std.Usize} {slot : nbe.Slot}
    (hs : R.s.vals.val[i.val]? = some slot) {whnf : Std.U32} (h : HandlesOK W H R) :
    HandlesOK W H ⟨R.names, { R.s with vals := R.s.vals.set i { slot with whnf := whnf } }, R.environment⟩ := by
  have hx := StoreExtends.whnfMemo R i slot hs whnf
  have hsv := slotVal_setWhnf R i slot hs whnf
  refine ⟨fun w s' hw => ?_, fun e node hn => ?_, fun sp node hne hsp => ?_, h.root, h.empty, h.localHeads.congr hsv rfl, ⟨by rw [hsv]; exact h.unused.1, h.unused.2⟩, h.substRoots⟩
  · have hval : ∃ s0, R.s.vals.val[w.val]? = some s0 ∧ s0.val = s'.val := by
      rcases slot_setWhnf hs hw with ⟨hwi, rfl⟩ | ⟨_, hw⟩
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

/-- Recording a weak-head reduct with evidence keeps the invariant. -/
theorem Inv.setWhnf {W G Δ names} {en : nbe.Engine} {v : nbe.V} {i : Std.Usize} (hi : i.val = v.val)
    {slot : nbe.Slot} (hs : en.s.vals.val[i.val]? = some slot) {whnf : Std.U32} {a D}
    (h : Inv W G Δ names en) (ha : ReadsVal (Rd.ofEngine names en) v a)
    (hd : ReadsVal (Rd.ofEngine names en) whnf D) (hsc : ScopedBy a.Below D)
    (hu : UsableBy (G.handles.val v) (G.handles.val whnf))
    (hev : Evidence W G.locals (G.handles.val v) (.whnf a D))
    (bound : ∀ n, a.LocalPrefix W n → D.LocalPrefix W n) :
    Inv W G Δ names { en with s := { en.s with vals := en.s.vals.set i { slot with whnf := whnf } } } where
  frame := by
    have hx := StoreExtends.whnfMemo (Rd.ofEngine names en) i slot hs whnf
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
      h.store.rootEnv.mono (StoreExtends.whnfMemo (Rd.ofEngine names en) i slot hs whnf), (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, ?_, h.store.bounds.setVal _ _, h.store.frameStorage⟩
    · rw [← slotVal_setWhnf (Rd.ofEngine names en) i slot hs whnf w]
      exact hw
    · intro w e hw
      apply h.store.strings w e
      rw [← slotVal_setWhnf (Rd.ofEngine names en) i slot hs whnf w]
      exact hw
  cache := h.cache.setWhnf hi hs ha hd hsc hu hev
  handles := h.handles.setWhnf hs
  termScopes := ⟨h.termScopes.declarations, fun w val hw huw => by
    rw [slotVal_setWhnf (Rd.ofEngine names en) i slot hs whnf] at hw
    exact h.termScopes.closures w val hw huw, fun w lid sp hw huw => by
    rw [slotVal_setWhnf (Rd.ofEngine names en) i slot hs whnf] at hw
    exact h.termScopes.localHeads w lid sp hw huw⟩
  prefixes := h.prefixes.transfer (StoreExtends.whnfMemo (Rd.ofEngine names en) i slot hs whnf) rfl rfl
  termStore := h.termStore
  termRoots := h.termRoots.congr rfl (funext fun w => slotVal_setWhnf (Rd.ofEngine names en) i slot hs whnf w) rfl rfl
  clearable := { h.clearable with }
  memoPrefixes := h.memoPrefixes.setWhnf hi hs ⟨a, D, ha, hd, bound⟩
  localFresh := h.localFresh


/-- Weak-head reduction returns a derived reduct and records replayable memo evidence. -/
theorem whnf_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (loopPrefix : WhnfLoopPrefixContract W names (Proof.Core.whnf_loop fs)) :
    Contract.whnf W names (Proof.Core.body fs) := by
  intro self v out h G Δ a hinv ha hb hu
  obtain ⟨x, hx⟩ : ∃ x, Rd.slotVal (Rd.ofEngine names self) v = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
  have hcast := U32.cast_Usize_val_eq v
  dsimp only [Proof.Core.whnf, Proof.Core.body] at h
  simp only [hv1, hv2, bind_ok] at h
  cases hv : slot.val <;> simp only [hv, bind_ok, ite_true, Bool.false_eq_true, ite_false] at h
  all_goals try
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ hr => by cases hr; exact
        ⟨a, ha, fun _ h => h, LocalOrigin.Refines.refl _, fun _ _ _ _ _ => .whnfRefl⟩⟩
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i hne
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ hr => by cases hr; exact hinv.whnfMemo hs ha (by simpa using hne)⟩
  · obtain ⟨res, hl, h⟩ := bind_eq_ok h
    have hp := ih.whnf_loop self v v nbe.NONE self.env res hl G Δ a hinv ha hb hu
    cases res with
    | inr out1 =>
      dsimp! at h
      cases Result.ok_injective h
      exact hp
    | inl p =>
      obtain ⟨en, cur⟩ := p
      obtain ⟨G1, Δ1, hg, hfg, hinv1, hx1, hq⟩ := hp
      obtain ⟨b, hr, hsc, hus, hat⟩ := hq cur rfl
      obtain ⟨slot1, hs1, -⟩ := Option.map_eq_some_iff.mp (hx1.vals v _ hx)
      have hs1' : en.s.vals.val[v.val]? = some slot1 := hs1
      dsimp! at h
      simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hs1'] at h
      cases h
      have hgo := hg.vals v _ hx
      have hm := StoreExtends.whnfMemo (Rd.ofEngine names en) (UScalar.cast .Usize v) slot1
        (by rw [hcast]; exact hs1) cur
      refine ⟨G1, Δ1, hg, hfg,
        hinv1.setWhnf hcast (by rw [hcast]; exact hs1) (ha.mono hx1) hr hsc
          (by rw [hgo]; exact hus) (by rw [hgo]; exact hat.evidence trivial) (by
            intro n within
            obtain ⟨b', read, pref⟩ := (loopPrefix self v v nbe.NONE self.env (.inl (en, cur)) hl
              G Δ a hinv ha hb hu hinv.memoPrefixes n hinv.prefixes within).1.2.2 cur rfl
            exact Reads.functional read hr ▸ pref), hx1.trans (hm.issued (EvaluatorIssuance.of_eq rfl rfl rfl rfl
              (funext fun w => slotVal_setWhnf _ _ _ (by rw [hcast]; exact hs1) _ w) rfl rfl)),
        fun _ hv => ?_⟩
      cases hv
      exact ⟨b, hr.mono hm, hsc, hus, hat⟩

end Kernel.Proof.Nbe
