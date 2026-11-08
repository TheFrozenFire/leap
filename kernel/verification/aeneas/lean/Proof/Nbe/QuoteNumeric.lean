import Proof.Nbe.QuoteNode
import Proof.Nbe.QuoteLeaves

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The natural-literal continuation constructs the exact stored numeral and preserves the read-back invariant. -/
theorem quote_continuation_nat (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (gate : Inductive.Needs.NativeTermsFrame)
    {self v out G Δ n context}
    (call : Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
      (Proof.Quote.body fs) v self = ok out)
    (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v (.nat n)) :
    QuotePost W names G Δ self out (fun W' Δ' _ _ result => ∃ expr,
      ExprReads out.2.t out.2.env (localTypes context) result expr ∧
      CodeReadback W' out.2.t out.2.env (localTypes context) Δ' (.nat n) expr) := by
  dsimp only [Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Quote.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨value, selected, call⟩ := bind_eq_ok call
  have raw := view_val_slot (names := names) viewed selected
  cases read with
  | nat slot natural =>
    rw [slot] at raw
    cases Option.some.inj raw
    quote_reduce call
    simp only [lift, bind_ok] at call
    obtain ⟨b, indexed, call⟩ := bind_eq_ok call
    have stored := vec_index indexed
    simp only [U32.cast_Usize_val_eq] at stored
    obtain ⟨original, originalRead, numerical⟩ := natural
    change self.s.nats.val[_]? = some original at originalRead
    rw [stored] at originalRead
    cases Option.some.inj originalRead
    simp only [alloc.sync.Arc.clone, lift, bind_ok] at call
    obtain ⟨⟨index, terms⟩, constructed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    apply (quote_node gate inv (fun _ _ _ => ⟨.lit (.natVal n), .nat numerical⟩) constructed).mono
    intro W' Δ' G' R result hr
    exact ⟨.lit (.natVal n), hr _ _ (.nat numerical), .nat⟩

end Kernel.Proof.Nbe
