import Proof.Nbe.QuoteBinder

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Returning a read-back failure without changing the engine preserves its invariant and storage. -/
theorem QuotePost.error {W names G Δ self α} (inv : Inv W G Δ names self) (failure : nbe.Failure)
    (Q : World → Ctx → Ghost → Rd → α → Prop) :
    QuotePost W names G Δ self (.Err failure, self) Q :=
  ⟨W, .refl W self.t self.env, ⟨rfl, List.prefix_rfl, List.prefix_rfl, rfl⟩,
    fun _ _ h => h, fun _ _ h => h,
    G, Δ, .refl _ _, .refl _, inv, .refl _, fun _ h => by cases h⟩

/-- The string branch of the quote continuation returns its stored string syntax. -/
theorem quote_continuation_str (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) {self v out G Δ e context}
    (call : Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
      (Proof.Quote.body fs) v self = ok out)
    (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v (.str e)) :
    QuotePost W names G Δ self out (fun W' Δ' _ _ result => ∃ expr,
      Spec.ExprReads out.2.t out.2.env (Spec.localTypes context) result expr ∧
      CodeReadback W' out.2.t out.2.env (Spec.localTypes context) Δ' (.str e) expr) := by
  dsimp only [Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Quote.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨value, selected, call⟩ := bind_eq_ok call
  have raw := view_val_slot (names := names) viewed selected
  cases read with
  | str slot =>
    rw [slot] at raw
    cases Option.some.inj raw
    quote_reduce call
    cases Result.ok_injective call
    obtain ⟨str, node⟩ := inv.store.strings v e slot
    have stored := inv.termStore.choose_spec.2.2.2.1 e _ node
    have storedRead : Spec.ExprReads self.t self.env (Spec.localTypes context) e
        (.lit (.strVal (alloc.sync.Arc.deref str))) := .str stored
    exact ⟨W, .refl W self.t self.env, ⟨rfl, List.prefix_rfl, List.prefix_rfl, rfl⟩,
      fun _ _ h => h, fun _ _ h => h, G, Δ, .refl _ _, .refl _, inv, .refl _,
      fun result returned => by cases returned; exact ⟨_, storedRead, .str storedRead⟩⟩

/-- The unused branch of the quote continuation returns its generated failure. -/
theorem quote_continuation_unused (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) {self v out G Δ}
    (call : Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
      (Proof.Quote.body fs) v self = ok out)
    (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v .unused)
    {α} (Q : World → Ctx → Ghost → Rd → α → Prop) :
    ∃ failure, out = (.Err failure, self) ∧ QuotePost W names G Δ self (.Err failure, self) Q := by
  dsimp only [Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Quote.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨value, selected, call⟩ := bind_eq_ok call
  have raw := view_val_slot (names := names) viewed selected
  cases read with
  | unused slot =>
    rw [slot] at raw
    cases Option.some.inj raw
    quote_reduce call
    obtain ⟨failure, converted, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨failure, rfl, QuotePost.error inv failure Q⟩

end Kernel.Proof.Nbe
