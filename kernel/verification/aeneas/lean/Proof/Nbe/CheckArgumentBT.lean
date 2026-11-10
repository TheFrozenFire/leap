import Proof.Nbe.TypingSupportBT
import Proof.Nbe.TypingStateBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

/-- The eager-argument flag does not change the evaluator's logical invariant. -/
theorem Inv.withEager {W G Δ names self} (h : Inv W G Δ names self) (eager : Bool) :
    Inv W G Δ names { self with eager := eager } := by
  refine ⟨⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context,
    h.frame.locals, h.frame.rigidFree, h.frame.created, h.frame.termLocals, h.frame.recorded⟩,
    h.current, h.scope, ?_, h.store, h.cache, h.handles, h.termScopes, h.prefixes, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, (by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), h.localFresh⟩
  refine { h.world with terms := ?_ }
  intro view e node hv hn
  exact h.world.terms view e node (by simpa [nbe.Engine.view] using hv) hn

/-- Argument checking infers the argument's type fully and accepts it only when it converts to the domain; a mismatch is a Rust error carrying both types. -/
theorem check_argument_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.check_argument W names (Proof.Core.body fs) := by
  intro self e env a dom out h G Δ σ D hi he hD hσ hDb hue hud hsa
  dsimp only [Contract.check_argument, CheckArgumentContractBT, Proof.Core.check_argument,
    Proof.Core.body] at h ⊢
  obtain ⟨view, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, self1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.infer { self with eager := self.eager || b } true env a _ hc1 G Δ σ (hi.withEager _) he hσ hue hsa
  obtain ⟨⟨self2, r1⟩, hc2, h⟩ := bind_eq_ok h
  cases r with
  | Err err =>
    cases Result.ok_injective hc2
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1.withEager _, hs1, fun _ h => by cases h⟩
  | Ok argType =>
    obtain ⟨ta, hta, hscta, huta, hatta⟩ := hq1 argType rfl
    obtain ⟨⟨r2, self3⟩, hc3, hc2⟩ := bind_eq_ok hc2
    cases Result.ok_injective hc2
    have hoa : (G.termOrigin W Δ env a).Allows Δ := LocalOrigin.join_allows hue (termOrigin_allows W Δ a)
    have hud1 : G1.UsableVal Δ1 dom := by
      unfold Ghost.UsableVal
      rw [hg1.valBT hD]
      exact LocalOrigin.allows_frameBT hud hf1
    have huat : G1.UsableVal Δ1 argType := huta _ (LocalOrigin.allows_frameBT hoa hf1)
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      ih.conv_types self1 dom argType _ hc3 G1 Δ1 D ta hi1 (hD.mono hs1) hta
        (by rw [hf1.depth]; exact hDb) (hscta _ (by rw [hf1.depth]; exact hσ)) hud1 huat
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r1 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2.withEager _, hs02, fun _ h => by cases h⟩
    | Ok verdict =>
      cases verdict with
      | true =>
        cases Result.ok_injective h
        refine ⟨G2, Δ2, hg02, hf02, hi2.withEager _, hs02, fun _ _ => ?_⟩
        have hinf := ((hatta.grow hg2.locals).frameBT hf2).restrict
          (LocalOrigin.Refines.join_left (G.termOrigin W Δ env a) (G.handles.val dom))
        have hpair : (G1.pairOrigin dom argType).Refines
            ((G.termOrigin W Δ env a).join (G.handles.val dom)) := by
          unfold Ghost.pairOrigin
          rw [hg1.valBT hD]
          exact LocalOrigin.Refines.join (LocalOrigin.Refines.join_right hoa hud)
            (huta.trans (LocalOrigin.Refines.join_left _ _))
        have hconv := (hq2 true rfl rfl).restrict hpair
        exact fun Δ'' hc ho hp hs => ⟨ta, by simpa using hinf Δ'' hc ho hp hs, hconv Δ'' hc ho hp hs⟩
      | false =>
        obtain ⟨⟨r3, self4⟩, hc4, h⟩ := bind_eq_ok h
        have hue2 : G2.UsableEnv Δ2 env := by
          unfold Ghost.UsableEnv
          rw [hg02.envBT he]
          exact LocalOrigin.allows_frameBT hue hf02
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, -⟩ :=
          ih.infer { self2 with eager := self.eager } true env a _ hc4 G2 Δ2 σ (hi2.withEager _)
            (he.mono hs02) (by rw [hf02.depth]; exact hσ) hue2 (by rw [hf02.termLocals]; exact hsa)
        cases r3 <;> cases Result.ok_injective h <;>
          exact ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, fun _ h => by cases h⟩

end Kernel.Proof.Nbe
