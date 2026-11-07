import Proof.Nbe.SpineDispatch

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- The collected tail compares all retained pairs and rebuilds its full spines. -/
noncomputable def probeSpineTail (fs : Proof.Core.Functions) (self : nbe.Engine)
    (x y : nbe.V) (sx sy : U32) (mask : U64) (env0 : env.Environment) :
    Result (core.result.Result Bool error_ast.Error × nbe.Engine) := do
  let pairs ← smallvec.SmallVec.new (ArrayT8.Insts.SmallvecArray SpinePair)
  let (pairs1, sx1, sy1) ← nbe.Engine.probe_spines_loop0 self mask pairs sx sy
  let slice ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT8.Insts.SmallvecArray SpinePair) pairs1
  let iter0 ← core.slice.Slice.iter slice
  let iter ← core.iter.traits.iterator.Iterator.rev.trait_default
    (core.iter.traits.iterator.IteratorSliceIter SpinePair)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT SpinePair) iter0
  let r ← Proof.Core.probe_spines_loop1 fs iter self x y sx sy mask pairs1 sx1 sy1 true slice
    env0 self.nodes self.meta self.env
  match r with
  | .inl (b, en) => ok (.Ok b, en)
  | .inr p => ok p

/-- The tail's positive verdict certifies its head's full elimination comparison. -/
theorem probeSpineTail_spec {W names fs self G Δ x y sx sy mask ch ex ey o out env0} {key : Nat → Prop}
    (ih : CoreSpec W names fs) (hi : Inv W G Δ names self)
    (hguard : CollectorSkipGuard nbe.Engine.probe_spines_loop0 self) (hmask : IgnorableMask W G.locals ch mask)
    (hx : Reads (Rd.ofEngine names self) .spine sx ex)
    (hy : Reads (Rd.ofEngine names self) .spine sy ey) (hlen : ex.length = ey.length)
    (hbx : ∀ k, key k → CElim.BelowAll k ex) (hby : ∀ k, key k → CElim.BelowAll k ey)
    (hux : UsableBy o (G.handles.spine sx)) (huy : UsableBy o (G.handles.spine sy))
    (hk : key Δ.depth) (ho : o.Allows Δ) (hc : probeSpineTail fs self x y sx sy mask env0 = ok out) :
    EnginePost W names G Δ self out (fun d g _ b => b = true →
      AtOrigin g o d fun d' => Derives W d' (.spines ch ex ey)) := by
  unfold probeSpineTail at hc
  simp only [smallvec.SmallVec.new, alloc.vec.Vec.new, bind_ok] at hc
  obtain ⟨⟨pairs, sx1, sy1⟩, hcollect, hc⟩ := bind_eq_ok hc
  have hresult := probe_spines_collect hi hmask hguard sx sy _ ex ey [] _ hcollect hx hy hlen
    hbx hby hux huy (.nil) (fun _ _ _ _ _ hs _ => hs)
  obtain ⟨heq, pre, codes, hpre, hpairs, hcomplete⟩ := hresult
  simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.deref, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok] at hc
  try dsimp! at hc
  obtain ⟨result, hloop, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.probe_spines_loop1 _ self x y sx sy mask pairs sx1 sy1 true _ env0 self.nodes self.meta self.env
      result hloop G Δ codes key o hi hk ho (by simpa only [List.drop_zero, alloc.vec.Vec.val] using hpairs)
  have finish : ∀ b, (match result with | .inl p => ((core.result.Result.Ok p.1 : core.result.Result Bool error_ast.Error), p.2) | .inr p => p).1 = .Ok b →
      b = true → AtOrigin G1 o Δ1 fun Δ' => Derives W Δ' (.spines ch ex ey) := by
    intro b hb ht Δ' hcurrent horigin hparams hscope
    exact hcomplete G1.locals hg1.locals Δ' hcurrent horigin
      (spines_refl W _ ch pre) ((hq1 b hb ht).2 Δ' hcurrent horigin hparams hscope)

  cases result <;> simp only [bind_ok] at hc <;> cases Result.ok_injective hc
  all_goals exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, finish⟩

/-- Spine dispatch checks length before obtaining the signature and collecting pairs. -/
noncomputable def probeSpinesDispatch (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result Bool error_ast.Error × nbe.Engine) := do
    let view ← nbe.Engine.view self
    let (_, sx) ← nbe.View.spine view x
    let (_, sy) ← nbe.View.spine view y
    let lx ← nbe.View.spine_len view sx
    let ly ← nbe.View.spine_len view sy
    if lx != ly then ok (.Ok false, self)
    else
      let vx ← nbe.View.val view x
      let (en, mask) ← spineMask fs self vx
      probeSpineTail fs en x y sx sy mask self.env


noncomputable def probeSpinesEntry (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result Bool error_ast.Error × nbe.Engine) :=
  if self.probe.isSome then Proof.Core.conv_spines fs self x y
  else probeSpinesDispatch fs self x y
private theorem bind_cont_congr {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Aeneas.Std.bind x f = Aeneas.Std.bind x g :=
  congrArg (fun k => Aeneas.Std.bind x k) (funext h)

/-- The two dispatch phases are the generated spine-conversion body. -/
theorem probe_spines_body_eq (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Proof.Core.probe_spines (Proof.Core.body fs) self x y = probeSpinesEntry fs self x y := by
  dsimp only [Proof.Core.probe_spines, Proof.Core.body]
  unfold probeSpinesEntry probeSpinesDispatch spineMask probeSpineTail
  by_cases hp : self.probe.isSome = true
  · simp only [core.option.Option.is_some, hp, ite_true]
  · simp only [core.option.Option.is_some, hp, ite_false]
    apply bind_cont_congr
    intro view
    apply bind_cont_congr
    rintro ⟨rh, sx⟩
    try dsimp!
    apply bind_cont_congr
    rintro ⟨rh', sy⟩
    try dsimp!
    apply bind_cont_congr
    intro lx
    apply bind_cont_congr
    intro ly
    try dsimp!
    split
    · rfl
    · apply bind_cont_congr
      intro vx
      cases vx with
      | Neutral rh sp =>
        cases rh <;> repeat' (first | dsimp! | rfl | cold_bind_congr |
          simp only [bind_ok, Aeneas.Std.bind_assoc] | split)
      | _ => all_goals repeat' (first | dsimp! | rfl | cold_bind_congr |
          simp only [bind_ok, Aeneas.Std.bind_assoc] | split)

theorem probeSpinesDispatch_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hguard : ∀ self G Δ, Inv W G Δ names self → CollectorSkipGuard nbe.Engine.probe_spines_loop0 self) :
    SpineContract W names (probeSpinesDispatch fs) := by
  intro self x y out hc G Δ ch ex ch' ey hi hx hy hbx hby hux huy hhead
  unfold probeSpinesDispatch at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hv
  obtain ⟨⟨rh, sx⟩, hsx, hc⟩ := bind_eq_ok hc
  obtain ⟨⟨rh', sy⟩, hsy, hc⟩ := bind_eq_ok hc
  obtain ⟨hhx, hspx, hvx⟩ := view_spine_reads hx hsx
  obtain ⟨hhy, hspy, hvy⟩ := view_spine_reads hy hsy
  obtain ⟨lx, hlx, hc⟩ := bind_eq_ok hc
  obtain ⟨ly, hly, hc⟩ := bind_eq_ok hc
  have hlx' := spine_len_spec hi.store.spines hspx hlx
  have hly' := spine_len_spec hi.store.spines hspy hly
  split at hc
  · cases Result.ok_injective hc
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, StoreExtends.refl _,
      fun _ hr ht => by cases hr; cases ht⟩
  · rename_i hlen
    have hlen' : ex.length = ey.length := by
      have hle : lx.val = ly.val := by simpa using hlen
      omega
    rw [hvx, bind_ok] at hc
    obtain ⟨⟨en, mask⟩, hmask, hc⟩ := bind_eq_ok hc
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := spineMask_spec ih hi hhx hmask
    obtain ⟨hexistsX, horiginX⟩ := neutral_spine_origins hi hx hvx
    obtain ⟨hexistsY, horiginY⟩ := neutral_spine_origins hi hy hvy
    obtain ⟨nx, hnx⟩ := Option.isSome_iff_exists.mp hexistsX
    obtain ⟨ny, hny⟩ := Option.isSome_iff_exists.mp hexistsY
    have hp := probeSpineTail_spec ih hi1 (hguard _ _ _ hi1) (hq1 mask rfl)
      (hspx.mono hs1) (hspy.mono hs1) hlen'
      (key := fun k => (CVal.neutral ch ex).Below k ∧ (CVal.neutral ch' ey).Below k)
      (o := G.pairOrigin x y)
      (fun _ hk => hk.1.2) (fun _ hk => hk.2.2)
      (by rw [hg1.spines _ _ hnx]; exact horiginX.trans (LocalOrigin.Refines.join_left _ _))
      (by rw [hg1.spines _ _ hny]; exact horiginY.trans (LocalOrigin.Refines.join_right hux huy))
      (by rw [hf1.depth]; exact ⟨hbx, hby⟩)
      (hf1.allows _ (LocalOrigin.join_allows hux huy)) hc
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hp
    exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2,
      fun b hb ht Δ' hcur ho hp hs => .convSpines hhead (hq2 b hb ht Δ' hcur ho hp hs)⟩

/-- Probe spine conversion derives a positive verdict from all retained comparisons. -/
theorem probe_spines_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hguard : ∀ self G Δ, Inv W G Δ names self → CollectorSkipGuard nbe.Engine.probe_spines_loop0 self) :
    Contract.probe_spines W names (Proof.Core.body fs) := by
  intro self x y out hc G Δ ch ex ch' ey hi hx hy hbx hby hux huy hhead
  rw [probe_spines_body_eq] at hc
  unfold probeSpinesEntry at hc
  split at hc
  · exact ih.conv_spines self x y out hc G Δ ch ex ch' ey hi hx hy hbx hby hux huy hhead
  · exact probeSpinesDispatch_spec W names fs ih hguard self x y out hc G Δ ch ex ch' ey
      hi hx hy hbx hby hux huy hhead

end Kernel.Proof.Nbe
