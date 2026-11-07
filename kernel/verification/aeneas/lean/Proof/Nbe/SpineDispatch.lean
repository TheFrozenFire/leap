import Proof.Nbe.SpineCollect
import Proof.Nbe.Cold

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A returned spine exposes exactly its neutral value's head and elimination reading. -/
theorem view_spine_reads {names view v h es rh sp}
    (hr : ReadsVal ⟨names, view.s⟩ v (.neutral h es))
    (hc : nbe.View.spine view v = ok (rh, sp)) :
    Reads ⟨names, view.s⟩ .head rh h ∧ Reads ⟨names, view.s⟩ .spine sp es ∧
      nbe.View.val view v = ok (.Neutral rh sp) := by
  cases hr with
  | neutral hs hh hsp =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv := view_val_of_slot view v slot hslot
    rw [hval] at hv
    simp only [nbe.View.spine, hv, bind_ok] at hc
    cases Result.ok_injective hc
    exact ⟨hh, hsp, hv⟩

/-- Signature acquisition chooses a certified ignorable mask for a neutral head. -/
noncomputable def spineMask (fs : Proof.Core.Functions) (self : nbe.Engine) (v : nbe.Val) :
    Result (nbe.Engine × U64) :=
  match v with
  | .Neutral (.Const n _ _) _ => do
    let (sig, en) ← Proof.Core.signature fs self n
    let mask ← nbe.Signature.ignorable sig
    ok (en, mask)
  | _ => ok (self, 0#u64)

theorem spineMask_spec {W names fs self rh sp ch G Δ en mask}
    (ih : CoreSpec W names fs) (hi : Inv W G Δ names self)
    (hh : Reads (Rd.ofEngine names self) .head rh ch)
    (hc : spineMask fs self (.Neutral rh sp) = ok (en, mask)) :
    EnginePost W names G Δ self (.Ok mask, en)
      (fun _ G' _ m => IgnorableMask W G'.locals ch m) := by
  cases hh with
  | const hl =>
    unfold spineMask at hc
    obtain ⟨⟨sig, en1⟩, hs, hc⟩ := bind_eq_ok hc
    simp only [nbe.Signature.ignorable, bind_ok] at hc
    cases Result.ok_injective hc
    obtain ⟨G1, Δ1, hg, hf, hi1, hx, hq⟩ := ih.signature self _ _ hs G Δ hi
    refine ⟨G1, Δ1, hg, hf, hi1, hx, ?_⟩
    intro m hm i hlt hbit
    cases hm
    have hb : sig.argument_props.val.testBit i = true ∨ sig.absent.val.testBit i = true := by
      change (sig.argument_props.val ||| sig.absent.val).testBit i = true at hbit
      simpa only [Nat.testBit_or, Bool.or_eq_true] using hbit
    refine ⟨_, _, _, rfl, ?_⟩
    exact hb.elim (fun hb => Or.inl ((hq sig rfl i hlt).1 hb))
      (fun hb => Or.inr ((hq sig rfl i hlt).2 hb))
  | rigid _ | loc =>
    simp only [spineMask, Result.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, StoreExtends.refl _,
      fun _ hr i _ hb => by cases hr; simp at hb⟩

/-- The collected tail compares all retained pairs and rebuilds its full spines. -/
noncomputable def spineTail (fs : Proof.Core.Functions) (self : nbe.Engine)
    (x y : nbe.V) (sx sy : U32) (mask : U64) (env0 : env.Environment) :
    Result (core.result.Result Bool error_ast.Error × nbe.Engine) := do
  let pairs ← smallvec.SmallVec.new (ArrayT8.Insts.SmallvecArray SpinePair)
  let (pairs1, sx1, sy1) ← nbe.Engine.conv_spines_loop0 self mask pairs sx sy
  let slice ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT8.Insts.SmallvecArray SpinePair) pairs1
  let iter0 ← core.slice.Slice.iter slice
  let iter ← core.iter.traits.iterator.Iterator.rev.trait_default
    (core.iter.traits.iterator.IteratorSliceIter SpinePair)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT SpinePair) iter0
  let r ← Proof.Core.conv_spines_loop1 fs iter self x y sx sy mask pairs1 sx1 sy1 slice
    env0 self.nodes self.meta self.env
  match r with
  | .inl en => ok (.Ok true, en)
  | .inr p => ok p

/-- The tail's positive verdict certifies its head's full elimination comparison. -/
theorem spineTail_spec {W names fs self G Δ x y sx sy mask ch ex ey o out env0} {key : Nat → Prop}
    (ih : CoreSpec W names fs) (hi : Inv W G Δ names self)
    (hguard : CollectorSkipGuard nbe.Engine.conv_spines_loop0 self) (hmask : IgnorableMask W G.locals ch mask)
    (hx : Reads (Rd.ofEngine names self) .spine sx ex)
    (hy : Reads (Rd.ofEngine names self) .spine sy ey) (hlen : ex.length = ey.length)
    (hbx : ∀ k, key k → CElim.BelowAll k ex) (hby : ∀ k, key k → CElim.BelowAll k ey)
    (hux : UsableBy o (G.handles.spine sx)) (huy : UsableBy o (G.handles.spine sy))
    (hk : key Δ.depth) (ho : o.Allows Δ) (hc : spineTail fs self x y sx sy mask env0 = ok out) :
    EnginePost W names G Δ self out (fun d g _ b => b = true →
      AtOrigin g o d fun d' => Derives W d' (.spines ch ex ey)) := by
  unfold spineTail at hc
  simp only [smallvec.SmallVec.new, alloc.vec.Vec.new, bind_ok] at hc
  obtain ⟨⟨pairs, sx1, sy1⟩, hcollect, hc⟩ := bind_eq_ok hc
  have hresult := conv_spines_collect hi hmask hguard sx sy _ ex ey [] _ hcollect hx hy hlen
    hbx hby hux huy (.nil) (fun _ _ _ _ _ hs _ => hs)
  obtain ⟨heq, pre, codes, hpre, hpairs, hcomplete⟩ := hresult
  simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.deref, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok] at hc
  try dsimp! at hc
  obtain ⟨result, hloop, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.conv_spines_loop1 _ self x y sx sy mask pairs sx1 sy1 _ env0 self.nodes self.meta self.env
      result hloop G Δ codes key o hi hk ho (by simpa only [List.drop_zero, alloc.vec.Vec.val] using hpairs)
  have finish : ∀ b, (match result with | .inl en => ((core.result.Result.Ok true : core.result.Result Bool error_ast.Error), en) | .inr p => p).1 = .Ok b →
      b = true → AtOrigin G1 o Δ1 fun Δ' => Derives W Δ' (.spines ch ex ey) := by
    intro b hb ht Δ' hcurrent horigin hparams hscope
    exact hcomplete G1.locals hg1.locals Δ' hcurrent horigin
      (spines_refl W _ ch pre) (hq1 b hb ht Δ' hcurrent horigin hparams hscope)

  cases result <;> simp only [bind_ok] at hc <;> cases Result.ok_injective hc
  all_goals exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, finish⟩

/-- Spine dispatch checks length before obtaining the signature and collecting pairs. -/
noncomputable def spinesEntry (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result Bool error_ast.Error × nbe.Engine) := do
  let view ← nbe.Engine.view self
  let (_, sx) ← nbe.View.spine view x
  let (_, sy) ← nbe.View.spine view y
  if sx = sy then ok (.Ok true, self)
  else
    let lx ← nbe.View.spine_len view sx
    let ly ← nbe.View.spine_len view sy
    if lx != ly then ok (.Ok false, self)
    else
      let vx ← nbe.View.val view x
      let (en, mask) ← spineMask fs self vx
      spineTail fs en x y sx sy mask self.env

private theorem bind_cont_congr {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Aeneas.Std.bind x f = Aeneas.Std.bind x g :=
  congrArg (fun k => Aeneas.Std.bind x k) (funext h)

/-- The two dispatch phases are the generated spine-conversion body. -/
theorem conv_spines_body_eq (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Proof.Core.conv_spines (Proof.Core.body fs) self x y = spinesEntry fs self x y := by
  dsimp only [Proof.Core.conv_spines, Proof.Core.body]
  unfold spinesEntry spineMask spineTail
  apply bind_cont_congr
  intro view
  apply bind_cont_congr
  rintro ⟨rh, sx⟩
  try dsimp!
  apply bind_cont_congr
  rintro ⟨rh', sy⟩
  try dsimp!
  split
  · rfl
  · apply bind_cont_congr
    intro lx
    apply bind_cont_congr
    intro ly
    split
    · rfl
    · apply bind_cont_congr
      intro vx
      cases vx with
      | Neutral rh sp =>
        cases rh <;> repeat' (first | dsimp! | rfl | cold_bind_congr |
          simp only [bind_ok, Aeneas.Std.bind_assoc] | split)
      | _ => all_goals rfl

/-- Matching-head spine conversion derives every retained or ignorable elimination. -/
theorem conv_spines_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hguard : ∀ self G Δ, Inv W G Δ names self → CollectorSkipGuard nbe.Engine.conv_spines_loop0 self) :
    Contract.conv_spines W names (Proof.Core.body fs) := by
  intro self x y out hc G Δ ch ex ch' ey hi hx hy hbx hby hux huy hhead
  rw [conv_spines_body_eq] at hc
  unfold spinesEntry at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hv
  obtain ⟨⟨rh, sx⟩, hsx, hc⟩ := bind_eq_ok hc
  obtain ⟨⟨rh', sy⟩, hsy, hc⟩ := bind_eq_ok hc
  obtain ⟨hhx, hspx, hvx⟩ := view_spine_reads hx hsx
  obtain ⟨hhy, hspy, hvy⟩ := view_spine_reads hy hsy
  try dsimp! at hc
  split at hc
  · rename_i heq
    subst sy
    cases Result.ok_injective hc
    have hxy := Reads.functional hspx hspy
    subst ey
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, StoreExtends.refl _,
      fun _ hr _ => by cases hr; exact fun _ _ _ _ _ => .convSpines hhead (spines_refl W _ ch ex)⟩
  · obtain ⟨lx, hlx, hc⟩ := bind_eq_ok hc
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
      have hp := spineTail_spec ih hi1 (hguard _ _ _ hi1) (hq1 mask rfl)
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

end Kernel.Proof.Nbe
