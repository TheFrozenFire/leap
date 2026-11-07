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
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, StoreExtends.refl _,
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
               StoreExtends.refl _, fun _ hv => by cases hv; exact
                 ⟨b, hr, fun _ h => h, LocalOrigin.Refines.refl _, fun _ _ _ _ _ => .whnfRefl⟩⟩)
          | (apply finish
             exact ih.whnf_loop self1 i next i1 env out h G1 Δ1 b hinv1 hr
               (by rw [hfg1.depth]; exact hsc _ hb) (hus _ (hfg1.usable hu)))

end Kernel.Proof.Nbe
