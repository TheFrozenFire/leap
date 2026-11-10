import Proof.Nbe.QuoteSpec
import Proof.Nbe.GuardBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Keeping a world and its term storage is a terms-only world extension. -/
theorem TermsWorldExtends.refl (W : World) (t : term.Terms) (environment : env.Environment) :
    TermsWorldExtends W W t t environment :=
  ⟨⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, fun _ _ => rfl, fun _ h => h⟩,
    rfl, rfl, fun _ _ h => .inl h, fun _ _ h => .inl h⟩

/-- The recursion guard preserves read-back's terms-only extension and exact reading. -/
theorem guarded_quote_contract {W names T}
    (fn : core.ops.function.FnOnce T nbe.Engine
      (core.result.Result U32 nbe.Failure × nbe.Engine))
    (capture : nbe.V → T)
    (hf : QuoteContract W names (fun self v => fn.call_once (capture v) self)) :
    QuoteContract W names (fun self v => nbe.Engine.guarded fn self (capture v)) := by
  intro self v out h G Δ a context hinv ha hb hu hl
  unfold nbe.Engine.guarded at h
  obtain ⟨depth, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨depth', _, h⟩ := bind_eq_ok h
    obtain ⟨message, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨W, .refl W self.t self.env, ⟨rfl, List.prefix_rfl, List.prefix_rfl, rfl⟩,
      fun _ _ hw => hw, fun _ _ hw => hw,
      G, Δ, .refl _ _, .refl _, hinv.recursionDepth depth', .refl _, fun _ h => by cases h⟩
  · obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨W', hx, storage, hw, hs, G', Δ', hg, hframe, hinv', hstore, hq⟩ :=
      hf {self with depth} v _ hc G Δ a context (hinv.recursionDepth depth) ha hb hu hl
    obtain ⟨depth', _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨W', hx, ⟨storage.environment, storage.nodes, storage.levels, storage.locals⟩,
      hw, hs, G', Δ', hg, hframe,
      hinv'.recursionDepth depth', hstore, hq⟩

/-- The body of `quote` forwards its guarded continuation's read-back contract. -/
theorem quote_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (ih : QuoteSpec W names fs) :
    QuoteContract W names (Proof.Quote.quote (Proof.Quote.body fs)) := by
  exact guarded_quote_contract
    ({call_once := Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs})
    id ih.2.1

end Kernel.Proof.Nbe
