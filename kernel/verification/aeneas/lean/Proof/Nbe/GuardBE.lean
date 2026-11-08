import Proof.Nbe.Bodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The recursion counter does not change the evaluator's logical invariant. -/
theorem Inv.recursionDepth {W G Δ names self} (h : Inv W G Δ names self) (d : U32) :
    Inv W G Δ names { self with depth := d } := by
  refine ⟨⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context,
    h.frame.locals, h.frame.rigidFree, h.frame.created, h.frame.termLocals, h.frame.recorded⟩,
    h.current, h.scope, ?_, h.store, h.cache, h.handles, h.termScopes, h.prefixes, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, (by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), h.localFresh⟩
  refine { h.world with terms := ?_ }
  intro view e node hv hn
  exact h.world.terms view e node (by simpa [nbe.Engine.view] using hv) hn

/-- A recursion guard preserves the contract of its term evaluator. -/
theorem guarded_eval_contract {W names T}
    (fn : core.ops.function.FnOnce T nbe.Engine
      (core.result.Result nbe.V nbe.Failure × nbe.Engine))
    (capture : nbe.EnvId → U32 → T)
    (hf : EvalSemantics W names (fun self env e => fn.call_once (capture env e) self)) :
    EvalSemantics W names (fun self env e => nbe.Engine.guarded fn self (capture env e)) := by
  intro self env e out h G Δ σ hinv henv hb hu hterms
  unfold nbe.Engine.guarded at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hinv.recursionDepth i1, .refl _, fun _ h => by cases h⟩
  · obtain ⟨⟨r, self1⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg, hframe, hinv1, hstore, hq⟩ :=
      hf { self with depth := i } env e _ hc G Δ σ (hinv.recursionDepth i) henv hb hu hterms
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg, hframe, hinv1.recursionDepth i1, hstore, hq⟩

/-- Recursion guards create no locals and retain the evaluator's footprint. -/
theorem guarded_eval_footprint {W names T}
    (fn : core.ops.function.FnOnce T nbe.Engine
      (core.result.Result nbe.V nbe.Failure × nbe.Engine))
    (capture : nbe.EnvId → U32 → T)
    (hf : EvalFootprintContract W names (fun self env e => fn.call_once (capture env e) self)) :
    EvalFootprintContract W names (fun self env e => nbe.Engine.guarded fn self (capture env e)) := by
  intro self env e out h G Δ σ hinv henv hb hu hterms n hp ht hσ
  unfold nbe.Engine.guarded at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _ _, hp, fun _ h => by cases h⟩
  · obtain ⟨⟨r, self1⟩, hc, h⟩ := bind_eq_ok h
    have hpost := hf { self with depth := i } env e _ hc G Δ σ
      (hinv.recursionDepth i) henv hb hu hterms n hp ht hσ
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hpost


/-- A recursion guard retains every successful read-only result property of its continuation. -/
theorem guarded_read_property {T α : Type} {names self c out}
    (fn : core.ops.function.FnOnce T nbe.Engine (core.result.Result α nbe.Failure × nbe.Engine))
    (P : Nat → Prop) (Q : Nat → Rd → α → Prop)
    (call : nbe.Engine.guarded fn self c = ok out)
    (safe : ∀ depth result, fn.call_once c {self with depth} = ok result →
      ∀ n, P n → ∀ r, result.1 = .Ok r → Q n (Rd.ofEngine names result.2) r) :
    ∀ n, P n → ∀ r, out.1 = .Ok r → Q n (Rd.ofEngine names out.2) r := by
  unfold nbe.Engine.guarded at call
  obtain ⟨depth, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    intro n within r result
    cases result
  · obtain ⟨⟨r, en⟩, callback, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact safe depth (r, en) callback

end Kernel.Proof.Nbe
