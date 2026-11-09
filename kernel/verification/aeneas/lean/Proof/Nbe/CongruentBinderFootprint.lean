import Proof.Nbe.CongruentSpineFootprint
import Proof.Nbe.PiFootprint
import Proof.Nbe.FootprintRun

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A structural binder continuation preserves the common prefix of its captures and argument. -/
def CongruentCallbackFootprint (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine.congruent_step.closure → (nbe.Engine × nbe.V) →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine × nbe.Engine.congruent_step.closure)) : Prop :=
  ∀ useApply p q budget self x out, f (useApply, p, q, budget) (self, x) = ok out →
    ∀ G Δ P Q A, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x A →
      P.Below Δ.depth → Q.Below Δ.depth → A.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) →
      P.LocalPrefix W n → Q.LocalPrefix W n → A.LocalPrefix W n →
      LocalFootprint n self out.2.1 ∧ StorePrefixInv W (Rd.ofEngine names out.2.1)

/-- The structural congruence binder retains the prefix shared by its domain and captures. -/
def UnderCongruentFootprint (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.Engine.congruent_step.closure →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine × nbe.Engine.congruent_step.closure)) : Prop :=
  ∀ self dom useApply p q budget out, f self dom (useApply, p, q, budget) = ok out →
    ∀ G Δ P Q D, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) dom D →
      P.Below Δ.depth → Q.Below Δ.depth → D.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ dom →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) →
      P.LocalPrefix W n → Q.LocalPrefix W n → D.LocalPrefix W n →
      LocalFootprint n self out.2.1 ∧ StorePrefixInv W (Rd.ofEngine names out.2.1)

/-- Both structural binder actions return prefix-bounded bodies before recursive congruence. -/
theorem congruent_step_closure_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs))
    (compare : CongruentFootprintContract W names (Proof.Core.congruent fs)) :
    CongruentCallbackFootprint W names
      (Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once
        (Proof.Core.body fs)) := by
  intro useApply p q budget self x out h G Δ P Q A hi hp hq hx bp bq bx up uq ux n prefixes wp wq wx
  dsimp only [Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once,
    Proof.Core.body] at h
  let action := if useApply then Proof.Core.apply fs else Proof.Core.instantiate fs
  have semantic : Val2Contract W names
      (fun Δ P a B => Derives W Δ (if useApply then .apply P a B else .inst P a B)) action := by
    cases useApply
    · exact ih.instantiate
    · exact ih.apply
  have safe : Val2FootprintContract W names action := by
    cases useApply
    · exact instantiate
    · exact ih.apply_footprint
  have hrun : (do
      let (r, en) ← action self p x
      match r with
      | .Ok b =>
        let (r1, en1) ← action en q x
        match r1 with
        | .Ok c =>
          let (r2, en2, budget2) ← Proof.Core.congruent fs en1 b c budget
          ok (r2, en2, (useApply, p, q, budget2))
        | .Err err => ok (.Err err, en1, (useApply, p, q, budget))
      | .Err err => ok (.Err err, en, (useApply, p, q, budget))) = ok out := by
    cases useApply <;> simp only [action, Bool.false_eq_true, ite_false, ite_true]
    all_goals (convert h using 1; congr 2)
  obtain ⟨⟨r1, en1⟩, first, h⟩ := bind_eq_ok hrun
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, foot1, prefixes1, result1⟩ :=
    Val2Contract.prefixRun semantic safe first hi hp hx bp bx up ux wp wx
  cases r1 with
  | Err err => cases Result.ok_injective h; exact ⟨foot1, prefixes1⟩
  | Ok b =>
    obtain ⟨B, hb, bb, ub, wb⟩ := result1 b rfl
    obtain ⟨⟨r2, en2⟩, second, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, foot2, prefixes2, result2⟩ :=
      Val2Contract.prefixRun semantic safe second inv1 (hq.mono growth1) (hx.mono growth1)
        (frame1.depth ▸ bq) (frame1.depth ▸ bx) (ghost1.usableVal frame1 hq uq)
        (ghost1.usableVal frame1 hx ux) wq wx
    cases r2 with
    | Err err => cases Result.ok_injective h; exact ⟨foot1.trans foot2, prefixes2⟩
    | Ok c =>
      obtain ⟨C, hc, bc, uc, wc⟩ := result2 c rfl
      obtain ⟨⟨r3, en3, budget3⟩, compared, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨foot3, prefixes3⟩ := compare en2 b c budget _ compared G2 Δ2 B C inv2
        (hb.mono growth2) hc (frame2.depth ▸ bb) bc (ghost2.usableVal frame2 hb ub) uc
        n prefixes2 wb wc
      exact ⟨(foot1.trans foot2).trans foot3, prefixes3⟩

/-- Fresh-variable entry and depth restoration preserve a structural callback's prefix. -/
theorem under_congruent_footprint_body {W names fs}
    (callback : CongruentCallbackFootprint W names
      (Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once fs)) :
    UnderCongruentFootprint W names (Proof.Core.under01Boolcongruent_stepclosure (Proof.Core.body fs)) := by
  intro self dom useApply p q budget out call G Δ P Q D inv hp hq hd bp bq bd up uq ud n prefixes wp wq wd
  dsimp only [Proof.Core.under01Boolcongruent_stepclosure, Proof.Core.body] at call
  obtain ⟨⟨x, en1⟩, allocated, call⟩ := bind_eq_ok call
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ :=
    fresh_spec W names self self.d dom x en1 allocated G Δ D inv hd ud
  obtain ⟨rx, ux⟩ := result1 x rfl
  have foot1 : LocalFootprint n self en1 := .of_eq (congrArg (·.contents) (fresh_local_ids allocated))
  obtain ⟨upDepth, incremented, call⟩ := bind_eq_ok call
  have hu : upDepth.val = Δ.depth + 1 := by
    have h := UScalar.add_equiv en1.d 1#u32
    rw [incremented] at h
    simpa only [← inv1.frame.depth, frame1.depth, UScalar.ofNatCore_val_eq] using h.2.1
  let Δup := {Δ1 with depth := upDepth.val}
  have entry : BinderEntry W names G Δ self dom D G1 Δup {en1 with d := upDepth} x :=
    ⟨ghost1, ⟨rfl, frame1.scope, frame1.context, ⟨frame1.extends_.params, frame1.extends_.locals⟩, frame1.termLocals⟩,
      growth1, inv1.withDepth upDepth, hu, by simpa only [← inv.frame.depth] using rx, ux⟩
  obtain ⟨⟨r, en2, capture⟩, invoked, call⟩ := bind_eq_ok call
  obtain ⟨hp1, bp1, up1⟩ := entry.val hp bp up
  obtain ⟨hq1, bq1, uq1⟩ := entry.val hq bq uq
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  obtain ⟨foot2, prefixes2⟩ := callback useApply p q budget _ x _ invoked G1 Δup P Q
    (.rigidVar Δ.depth D) entry.inv hp1 hq1 entry.reads bp1 bq1 bx up1 uq1 ux n entry.inv.prefixes wp wq ⟨wd, trivial⟩
  obtain ⟨down, _, call⟩ := bind_eq_ok call
  rcases capture with ⟨useApply', p', q', budget'⟩
  cases Result.ok_injective call
  exact ⟨foot1.trans foot2, prefixes2⟩

end Kernel.Proof.Nbe
