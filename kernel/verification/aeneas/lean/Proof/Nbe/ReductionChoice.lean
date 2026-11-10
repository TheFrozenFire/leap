import Proof.Nbe.ConversionActions

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- An optional reduct retains its default input or carries a derived head reduction. -/
def ReductionChoice (W : World) (R : Rd) (G : Ghost) (key : Nat → Prop)
    (o : LocalOrigin) (a : CVal) (v : nbe.V) : Prop :=
  ∃ a', ReadsVal R v a' ∧ ScopedBy key a' ∧ UsableBy o (G.handles.val v) ∧
    (a = a' ∨ Evidence W G.locals o (.step a a'))

theorem ReductionChoice.grow {W R R' G G' key o a v}
    (h : ReductionChoice W R G key o a v) (hs : StoreExtends R R') (hg : GhostExtends G G' R) :
    ReductionChoice W R' G' key o a v := by
  obtain ⟨a', hv, hsc, hu, hd⟩ := h
  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hv)
  exact ⟨a', hv.mono hs, hsc, by rw [hg.vals _ _ hslot]; exact hu,
    hd.imp id (fun hd => hd.grow hg.locals)⟩

/-- The step contract certifies the selected reduct, including its unchanged default. -/
theorem stepChoice {W names fs self v out G Δ a key o}
    (ih : CoreSpec W names fs) (hi : Inv W G Δ names self)
    (hv : ReadsVal (Rd.ofEngine names self) v a) (hsc : ScopedBy key a)
    (hu : UsableBy o (G.handles.val v)) (hk : key Δ.depth) (ho : o.Allows Δ)
    (hc : Proof.Core.step fs self v = ok out) :
    EnginePost W names G Δ self out (fun _ G' R r => ReductionChoice W R G' key o a (r.getD v)) := by
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.step self v out hc G Δ a hi hv (hsc _ hk) (hu _ ho)
  refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, ?_⟩
  intro result hr
  cases result with
  | none =>
    obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hv)
    exact ⟨a, hv.mono hs1, hsc, by change UsableBy o (G1.handles.val v); rw [hg1.vals _ _ hslot]; exact hu, .inl rfl⟩
  | some v' =>
    obtain ⟨a', hv', hsc', hu', hd⟩ := hq1 _ hr v' rfl
    exact ⟨a', hv', fun k hk => hsc' k (hsc k hk), hu'.trans hu,
      .inr ((hd.evidence trivial).restrict hu)⟩

/-- Two optional reductions reconstruct conversion of their original pair. -/
theorem ReductionChoice.next {W names G Δ self out G1 Δ1 en x y a b x' y'}
    (hg : GhostExtends G G1 (Rd.ofEngine names self)) (hf : FrameGrows Δ Δ1)
    (hi : Inv W G1 Δ1 names en) (hs : EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en))
    (hx : ReductionChoice W (Rd.ofEngine names en) G1 (fun k => a.Below k ∧ b.Below k) (G.pairOrigin x y) a x')
    (hy : ReductionChoice W (Rd.ofEngine names en) G1 (fun k => a.Below k ∧ b.Below k) (G.pairOrigin x y) b y')
    (hout : out = (.Ok (.Next x' y'), en)) :
    EnginePost W names G Δ self out
      (ConvStepOut W (fun k => a.Below k ∧ b.Below k) (G.pairOrigin x y) a b) := by
  subst out
  obtain ⟨a', hx', hbx, hux, hdx⟩ := hx
  obtain ⟨b', hy', hby, huy, hdy⟩ := hy
  refine ⟨G1, Δ1, hg, hf, hi, hs, fun _ hr => ?_⟩
  cases hr
  refine ⟨a', b', hx', hy', hbx, hby, hux, huy, ?_⟩
  intro T ht Δ' hcurrent ho hconv
  have hright : ConvD W Δ' a' b ∨ ConvD W Δ' b a' := by
    rcases hdy with rfl | hd
    · exact hconv
    · exact hconv.imp (Derives.convStepR (hd.grow ht Δ' hcurrent ho))
        (Derives.convStepL (hd.grow ht Δ' hcurrent ho))
  rcases hdx with rfl | hd
  · exact hright
  · exact hright.imp (Derives.convStepL (hd.grow ht Δ' hcurrent ho))
      (Derives.convStepR (hd.grow ht Δ' hcurrent ho))

/-- Reducing both inputs returns their available reducts or continues if neither changes. -/
noncomputable def reduceBothAction (fs : Proof.Core.Functions) : ConvAction := fun self x y => do
  let (rx, en1) ← Proof.Core.step fs self x
  match rx with
  | .Err err => ok (.inr (.Err err, en1))
  | .Ok ox =>
    let (ry, en2) ← Proof.Core.step fs en1 y
    match ry with
    | .Err err => ok (.inr (.Err err, en2))
    | .Ok oy =>
      if ox.isSome || oy.isSome then ok (.inr (.Ok (.Next (ox.getD x) (oy.getD y)), en2))
      else ok (.inl en2)

/-- The double-reduction action combines both reduction certificates. -/
theorem reduceBothAction_spec {W names fs} (ih : CoreSpec W names fs) :
    ActionContract W names (reduceBothAction fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold reduceBothAction at hc
  obtain ⟨⟨rx, en1⟩, hcx, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := stepChoice ih hi hx
    (key := fun k => a.Below k ∧ b.Below k) (o := G.pairOrigin x y)
    (fun _ hk => hk.1) (LocalOrigin.Refines.join_left _ _) ⟨hba, hbb⟩
    (LocalOrigin.join_allows hux huy) hcx
  cases rx with
  | Err err =>
    cases Result.ok_injective hc
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok ox =>
    obtain ⟨⟨ry, en2⟩, hcy, hc⟩ := bind_eq_ok hc
    obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := stepChoice ih hi1 (hy.mono hs1)
      (key := fun k => a.Below k ∧ b.Below k) (o := G.pairOrigin x y)
      (fun _ hk => hk.2) (by rw [hg1.vals _ _ hslot]; exact LocalOrigin.Refines.join_right hux huy)
      (by rw [hf1.depth]; exact ⟨hba, hbb⟩)
      (hf1.allows (LocalOrigin.join_allows hux huy)) hcy
    cases ry with
    | Err err =>
      cases Result.ok_injective hc
      exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ hr => by cases hr⟩
    | Ok oy =>
      dsimp! at hc
      split at hc
      · cases Result.ok_injective hc
        exact ReductionChoice.next (hg1.trans hg2 hs1) (hf1.trans hf2) hi2 (hs1.trans hs2)
          ((hq1 ox rfl).grow hs2 hg2) (hq2 oy rfl) rfl
      · cases Result.ok_injective hc
        exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ hr => by cases hr; intro ht; cases ht⟩

end Kernel.Proof.Nbe
