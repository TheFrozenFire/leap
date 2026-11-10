import Proof.Nbe.ColdSupport

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Nat expansion on the left returns a constructor comparison. -/
noncomputable def coldNatL (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine) := do
  let (r, en1) ← nbe.Engine.nat_constructor self x
  match r with
  | .Err err => ok (.Err err, en1)
  | .Ok c =>
    ok (.Ok (.Next c y), en1)

/-- Nat expansion preserves the evaluator and its conversion continuation. -/
theorem coldNatL_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (hNat : NeedsBC.NatConstructorSpec W names) :
    ∀ self x y out, coldNatL self x y = ok out →
      ∀ G Δ k ch es, Inv W G Δ names self →
        ReadsVal (Rd.ofEngine names self) x (.nat k) →
        ReadsVal (Rd.ofEngine names self) y (.neutral ch es) →
        (CVal.nat k).Below Δ.depth → (CVal.neutral ch es).Below Δ.depth →
        G.UsableVal Δ x → G.UsableVal Δ y →
        EnginePost W names G Δ self out
          (ConvStepOut W (fun d => (CVal.nat k).Below d ∧ (CVal.neutral ch es).Below d) (G.pairOrigin x y) (.nat k) (.neutral ch es)) := by
  intro self x y out h G Δ k ch es hi hx hy hba hbb hux huy
  unfold coldNatL at h
  obtain ⟨⟨result, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    hNat self x _ hc1 G Δ (.nat k) hi hx hba hux
  cases result with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok c =>
    obtain ⟨C, hc, hsc, hu, hat⟩ := hq1 c rfl
    have huse : UsableBy (G.pairOrigin x y) (G1.handles.val c) :=
      hu.trans (LocalOrigin.Refines.join_left _ _)
    cases Result.ok_injective h
    have hctor : NatCtor W k C := hat Δ1 hi1.current (hf1.allows hux) rfl rfl
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, ?_⟩
    intro step heq
    cases heq
    refine ⟨C, .neutral ch es, hc, hy.mono hs1, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd; exact hsc d hd.1
    · intro d hd; exact hd.2
    · exact huse
    · obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
      rw [hg1.vals y slot hslot]
      exact LocalOrigin.Refines.join_right hux huy
    · intro T ht Δ' hcurrent ho hconv
      exact hconv.imp (Derives.convNatL hctor) (Derives.convNatR hctor)

/-- Nat expansion on the right returns a constructor comparison. -/
noncomputable def coldNatR (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine) := do
  let (r, en1) ← nbe.Engine.nat_constructor self y
  match r with
  | .Err err => ok (.Err err, en1)
  | .Ok c =>
    ok (.Ok (.Next x c), en1)

/-- Nat expansion preserves the evaluator and its conversion continuation. -/
theorem coldNatR_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (hNat : NeedsBC.NatConstructorSpec W names) :
    ∀ self x y out, coldNatR self x y = ok out →
      ∀ G Δ k ch es, Inv W G Δ names self →
        ReadsVal (Rd.ofEngine names self) x (.neutral ch es) →
        ReadsVal (Rd.ofEngine names self) y (.nat k) →
        (CVal.neutral ch es).Below Δ.depth → (CVal.nat k).Below Δ.depth →
        G.UsableVal Δ x → G.UsableVal Δ y →
        EnginePost W names G Δ self out
          (ConvStepOut W (fun d => (CVal.neutral ch es).Below d ∧ (CVal.nat k).Below d) (G.pairOrigin x y) (.neutral ch es) (.nat k)) := by
  intro self x y out h G Δ k ch es hi hx hy hba hbb hux huy
  unfold coldNatR at h
  obtain ⟨⟨result, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    hNat self y _ hc1 G Δ (.nat k) hi hy hbb huy
  cases result with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok c =>
    obtain ⟨C, hc, hsc, hu, hat⟩ := hq1 c rfl
    have huse : UsableBy (G.pairOrigin x y) (G1.handles.val c) :=
      hu.trans (LocalOrigin.Refines.join_right hux huy)
    cases Result.ok_injective h
    have hctor : NatCtor W k C := hat Δ1 hi1.current (hf1.allows huy) rfl rfl
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, ?_⟩
    intro step heq
    cases heq
    refine ⟨.neutral ch es, C, hx.mono hs1, hc, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd; exact hd.1
    · intro d hd; exact hsc d hd.2
    · obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
      rw [hg1.vals x slot hslot]
      exact LocalOrigin.Refines.join_left _ _
    · exact huse
    · intro T ht Δ' hcurrent ho hconv
      exact hconv.imp (Derives.convNatR hctor) (Derives.convNatL hctor)

/-- Str expansion on the left returns a constructor comparison. -/
noncomputable def coldStrL (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine) := do
  let (r, en1) ← Proof.Core.string_constructor fs self x
  match r with
  | .Err err => ok (.Err err, en1)
  | .Ok c =>
    let (r1, en2) ← Proof.Core.whnf fs en1 c
    match r1 with
    | .Err err => ok (.Err err, en2)
    | .Ok d => ok (.Ok (.Next d y), en2)

/-- Str expansion preserves the evaluator and its conversion continuation. -/
theorem coldStrL_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    ∀ self x y out, coldStrL fs self x y = ok out →
      ∀ G Δ e ch es, Inv W G Δ names self →
        ReadsVal (Rd.ofEngine names self) x (.str e) →
        ReadsVal (Rd.ofEngine names self) y (.neutral ch es) →
        (CVal.str e).Below Δ.depth → (CVal.neutral ch es).Below Δ.depth →
        G.UsableVal Δ x → G.UsableVal Δ y →
        EnginePost W names G Δ self out
          (ConvStepOut W (fun d => (CVal.str e).Below d ∧ (CVal.neutral ch es).Below d) (G.pairOrigin x y) (.str e) (.neutral ch es)) := by
  intro self x y out h G Δ e ch es hi hx hy hba hbb hux huy
  unfold coldStrL at h
  obtain ⟨⟨result, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.string_constructor self x _ hc1 G Δ (.str e) hi hx hba hux
  cases result with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok c =>
    obtain ⟨C, hc, hsc, hu, hat⟩ := hq1 c rfl
    have huse : UsableBy (G.pairOrigin x y) (G1.handles.val c) :=
      hu.trans (LocalOrigin.Refines.join_left _ _)
    obtain ⟨⟨result1, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      ih.whnf en1 c _ hc2 G1 Δ1 C hi1 hc
        (by rw [hf1.depth]; exact hsc Δ.depth hba)
        (hu Δ1 (hf1.allows hux))
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases result1 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
    | Ok d =>
      obtain ⟨D, hd, hsd, hud, hatd⟩ := hq2 d rfl
      cases Result.ok_injective h
      have hctor : Evidence W G2.locals (G.pairOrigin x y) (.strCtor (.str e) C) :=
        ((hat.evidence trivial).restrict
        (LocalOrigin.Refines.join_left _ _)).grow hg2.locals
      have hwh := (hatd.evidence trivial).restrict huse
      refine ⟨G2, Δ2, hg02, hf02, hi2, hs02, ?_⟩
      intro step heq
      cases heq
      refine ⟨D, .neutral ch es, hd, hy.mono hs02, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; exact hsd j (hsc j hj.1)
      · intro j hj; exact hj.2
      · exact hud.trans huse
      · obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
        rw [hg02.vals y slot hslot]
        exact LocalOrigin.Refines.join_right hux huy
      · intro T ht Δ' hcurrent ho hconv
        exact hconv.imp (Derives.convStrL (hctor.grow ht Δ' hcurrent ho) (hwh.grow ht Δ' hcurrent ho))
          (Derives.convStrR (hctor.grow ht Δ' hcurrent ho) (hwh.grow ht Δ' hcurrent ho))

/-- Str expansion on the right returns a constructor comparison. -/
noncomputable def coldStrR (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine) := do
  let (r, en1) ← Proof.Core.string_constructor fs self y
  match r with
  | .Err err => ok (.Err err, en1)
  | .Ok c =>
    let (r1, en2) ← Proof.Core.whnf fs en1 c
    match r1 with
    | .Err err => ok (.Err err, en2)
    | .Ok d => ok (.Ok (.Next x d), en2)

/-- Str expansion preserves the evaluator and its conversion continuation. -/
theorem coldStrR_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    ∀ self x y out, coldStrR fs self x y = ok out →
      ∀ G Δ e ch es, Inv W G Δ names self →
        ReadsVal (Rd.ofEngine names self) x (.neutral ch es) →
        ReadsVal (Rd.ofEngine names self) y (.str e) →
        (CVal.neutral ch es).Below Δ.depth → (CVal.str e).Below Δ.depth →
        G.UsableVal Δ x → G.UsableVal Δ y →
        EnginePost W names G Δ self out
          (ConvStepOut W (fun d => (CVal.neutral ch es).Below d ∧ (CVal.str e).Below d) (G.pairOrigin x y) (.neutral ch es) (.str e)) := by
  intro self x y out h G Δ e ch es hi hx hy hba hbb hux huy
  unfold coldStrR at h
  obtain ⟨⟨result, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.string_constructor self y _ hc1 G Δ (.str e) hi hy hbb huy
  cases result with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok c =>
    obtain ⟨C, hc, hsc, hu, hat⟩ := hq1 c rfl
    have huse : UsableBy (G.pairOrigin x y) (G1.handles.val c) :=
      hu.trans (LocalOrigin.Refines.join_right hux huy)
    obtain ⟨⟨result1, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      ih.whnf en1 c _ hc2 G1 Δ1 C hi1 hc
        (by rw [hf1.depth]; exact hsc Δ.depth hbb)
        (hu Δ1 (hf1.allows huy))
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases result1 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
    | Ok d =>
      obtain ⟨D, hd, hsd, hud, hatd⟩ := hq2 d rfl
      cases Result.ok_injective h
      have hctor : Evidence W G2.locals (G.pairOrigin x y) (.strCtor (.str e) C) :=
        ((hat.evidence trivial).restrict
        (LocalOrigin.Refines.join_right hux huy)).grow hg2.locals
      have hwh := (hatd.evidence trivial).restrict huse
      refine ⟨G2, Δ2, hg02, hf02, hi2, hs02, ?_⟩
      intro step heq
      cases heq
      refine ⟨.neutral ch es, D, hx.mono hs02, hd, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; exact hj.1
      · intro j hj; exact hsd j (hsc j hj.2)
      · obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
        rw [hg02.vals x slot hslot]
        exact LocalOrigin.Refines.join_left _ _
      · exact hud.trans huse
      · intro T ht Δ' hcurrent ho hconv
        exact hconv.imp (Derives.convStrR (hctor.grow ht Δ' hcurrent ho) (hwh.grow ht Δ' hcurrent ho))
          (Derives.convStrL (hctor.grow ht Δ' hcurrent ho) (hwh.grow ht Δ' hcurrent ho))

end Kernel.Proof.Nbe
