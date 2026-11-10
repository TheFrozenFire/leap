import Proof.Nbe.ColdLiterals

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A string runtime value retains its term handle in the code reading. -/
theorem str_of_runtime {names} {view : nbe.View} {v a e}
    (ha : ReadsVal ⟨names, view.s, view.env⟩ v a)
    (hc : nbe.View.val view v = ok (.Str e)) : a = .str e := by
  cases ha with
  | str hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv := view_val_of_slot view v slot hslot
    rw [hval] at hv
    cases Result.ok_injective (hv.symm.trans hc)
    rfl
  | neutral hs | lam hs | pi hs | lamType hs | sort hs | nat hs | unused hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    simp only [view_val_of_slot view v slot hslot, hval] at hc
    cases Result.ok_injective hc

/-- Lambda and eta verdicts map to final conversion transitions. -/
noncomputable def coldBool (f : nbe.Engine → nbe.V → nbe.V →
    Result (core.result.Result Bool nbe.Failure × nbe.Engine))
    (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine) := do
  let (r, en) ← f self x y
  let r1 ← core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r ()
  ok (r1, en)

/-- The cold dispatcher uses literal expansion, binder comparisons, and its
 final eta and unit tests. -/
noncomputable def coldRuntime (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine) := do
  let view ← nbe.Engine.view self
  let vx ← nbe.View.val view x
  let vy ← nbe.View.val view y
  match vx, vy with
  | .Lam .., .Lam .. => coldBool (Proof.Core.conv_lambdas fs) self x y
  | .Lam .., .Neutral .. => coldBool (Proof.Core.conv_eta fs) self x y
  | .Neutral .., .Lam .. => coldBool (Proof.Core.conv_eta fs) self y x
  | .Nat _, .Neutral .. => coldNatL self x y
  | .Neutral .., .Nat _ => coldNatR self x y
  | .Str _, .Neutral .. => coldStrL fs self x y
  | .Neutral .., .Str _ => coldStrR fs self x y
  | _, _ => coldFallback fs self x y

/-- The proof-irrelevance phase precedes the runtime-shape dispatcher. -/
noncomputable def coldEntry (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine) := do
  let (r, en) ← Proof.Core.proof_irrelevant fs self x y
  match r with
  | .Err err => ok (.Err err, en)
  | .Ok (some same) => ok (.Ok (.Done same), en)
  | .Ok none => coldRuntime fs en x y

private theorem bind_cont_congr {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Aeneas.Std.bind x f = Aeneas.Std.bind x g :=
  congrArg (fun k => Aeneas.Std.bind x k) (funext h)

open Lean Elab Tactic Meta in
elab "cold_bind_congr" : tactic => do
  let ty ← getMainTarget
  let_expr Eq _ lhs rhs := ty | throwError "expected equality"
  let heads := [``Aeneas.Std.bind, ``Bind.bind]
  unless heads.contains lhs.getAppFn.constName! && heads.contains rhs.getAppFn.constName! do
    throwError "expected two binds"
  evalTactic (← `(tactic| (apply bind_cont_congr; intro a; try rcases a with ⟨_, _⟩)))

/-- The dispatcher phases are the generated cold-conversion body. -/
theorem conv_cold_body_eq (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Proof.Core.conv_cold (Proof.Core.body fs) self x y = coldEntry fs self x y := by
  dsimp only [Proof.Core.conv_cold, Proof.Core.body]
  unfold coldEntry coldRuntime coldBool coldNatL coldNatR coldStrL coldStrR coldFallback
  try simp only [Aeneas.Std.bind_assoc]
  repeat' (first | dsimp! | rfl | cold_bind_congr | simp only [bind_ok, Aeneas.Std.bind_assoc] | split)

/-- Mapping a certified Boolean comparison preserves its final verdict. -/
theorem coldBool_post {W names G Δ self x y a b key o f out}
    (h : coldBool f self x y = ok out)
    (hcall : ∀ result, f self x y = ok result →
      EnginePost W names G Δ self result (fun Δ' G' _ r =>
        r = true → AtOrigin G' o Δ' fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a)) :
    EnginePost W names G Δ self out (ConvStepOut W key o a b) := by
  unfold coldBool at h
  obtain ⟨⟨result, en1⟩, hc, h⟩ := bind_eq_ok h
  have hp := hcall (result, en1) hc
  cases result
  all_goals
    repeat' (first | dsimp! at h | simp only [core.result.Result.map, bind_ok,
      nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep.call_once,
      nbe.Step.Done.constructor] at h)
    cases Result.ok_injective h
    exact convDone_map hp

/-- Runtime-shape dispatch establishes each literal continuation and binder verdict. -/
theorem coldRuntime_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hNat : NeedsBC.NatConstructorSpec W names) :
    ConvStepContract W names (coldRuntime fs) := by
  intro self x y out h G Δ a b hi hx hy hba hbb hux huy
  unfold coldRuntime at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective hv
  obtain ⟨vx, hvx, h⟩ := bind_eq_ok h
  obtain ⟨vy, hvy, h⟩ := bind_eq_ok h
  cases vx <;> cases vy
  all_goals dsimp only at h
  all_goals first
    | exact coldFallback_spec W names fs ih self x y out h G Δ a b hi hx hy hba hbb hux huy
    | (
      obtain ⟨σ, rfl⟩ := lam_of_runtime hx hvx
      obtain ⟨σ', rfl⟩ := lam_of_runtime hy hvy
      apply coldBool_post h
      intro result hc
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
        ih.conv_lambdas self x y result hc G Δ _ _ hi hx hy hba hbb hux huy trivial trivial
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun r hr ht => (hq1 r hr ht).mono fun _ hd => .inl hd⟩)
    | (
      obtain ⟨σ, rfl⟩ := lam_of_runtime hx hvx
      obtain ⟨ch, es, rfl, hh, hsp⟩ := neutral_of_runtime hy hvy
      apply coldBool_post h
      intro result hc
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
        ih.conv_eta self x y result hc G Δ _ _ hi hx hy hba hbb hux huy trivial trivial
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun r hr ht Δ' hc ho hp hs =>
        .inl (hq1 r hr ht Δ' hc ho hp hs).1⟩)
    | (
      obtain ⟨ch, es, rfl, hh, hsp⟩ := neutral_of_runtime hx hvx
      obtain ⟨σ, rfl⟩ := lam_of_runtime hy hvy
      apply coldBool_post h
      intro result hc
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
        ih.conv_eta self y x result hc G Δ _ _ hi hy hx hbb hba huy hux trivial trivial
      refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, ?_⟩
      intro r hr ht
      have he := (hq1 r hr ht).restrict (G.reversePair_refines hux huy)
      exact fun Δ' hc ho hp hs => .inl (he Δ' hc ho hp hs).2)
    | (
      obtain ⟨k, rfl, hk⟩ := nat_of_runtime hx hvx
      obtain ⟨ch, es, rfl, hh, hsp⟩ := neutral_of_runtime hy hvy
      exact coldNatL_spec W names hNat self x y out h G Δ k ch es hi hx hy hba hbb hux huy)
    | (
      obtain ⟨ch, es, rfl, hh, hsp⟩ := neutral_of_runtime hx hvx
      obtain ⟨k, rfl, hk⟩ := nat_of_runtime hy hvy
      exact coldNatR_spec W names hNat self x y out h G Δ k ch es hi hx hy hba hbb hux huy)
    | (
      have ha := str_of_runtime hx hvx
      subst a
      obtain ⟨ch, es, rfl, hh, hsp⟩ := neutral_of_runtime hy hvy
      exact coldStrL_spec W names fs ih self x y out h G Δ _ ch es hi hx hy hba hbb hux huy)
    | (
      obtain ⟨ch, es, rfl, hh, hsp⟩ := neutral_of_runtime hx hvx
      have hb := str_of_runtime hy hvy
      subst b
      exact coldStrR_spec W names fs ih self x y out h G Δ _ ch es hi hx hy hba hbb hux huy)

/-- Cold conversion derives proof irrelevance, literal continuations, eta,
 binder equality and unit equality through its generated branches. -/
theorem conv_cold_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hNat : NeedsBC.NatConstructorSpec W names) :
    Contract.conv_cold W names (Proof.Core.body fs) := by
  intro self x y out h G Δ a b hi hx hy hba hbb hux huy
  rw [conv_cold_body_eq] at h
  unfold coldEntry at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.proof_irrelevant self x y _ hc1 G Δ a b hi hx hy hba hbb hux huy
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok verdict =>
    cases verdict with
    | some same =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by
        cases hr
        intro ht
        cases ht
        exact (hq1 (some true) rfl rfl).mono fun _ hd => .inl hd⟩
    | none =>
      apply convStep_prepend hx hy hg1 hf1 hs1
      exact coldRuntime_spec W names fs ih hNat en1 x y out h G1 Δ1 a b hi1
        (hx.mono hs1) (hy.mono hs1) (by rw [hf1.depth]; exact hba)
        (by rw [hf1.depth]; exact hbb) (hg1.usableVal hf1 hx hux) (hg1.usableVal hf1 hy huy)

end Kernel.Proof.Nbe
