import Proof.Nbe.QuoteNumeric
import Proof.Nbe.QuoteExportLevel

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The sort continuation exports its universe and constructs a sort with that value at every valuation. -/
theorem quote_continuation_sort (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (gate : Inductive.Needs.NativeTermsFrame)
    {self v out G Δ u context}
    (call : Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
      (Proof.Quote.body fs) v self = ok out)
    (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v (.sort u)) :
    QuotePost W names G Δ self out (fun W' Δ' _ _ result => ∃ expr,
      ExprReads out.2.t out.2.env (localTypes context) result expr ∧
      CodeReadback W' out.2.t out.2.env (localTypes context) Δ' (.sort u) expr) := by
  dsimp only [Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Quote.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨value, selected, call⟩ := bind_eq_ok call
  have raw := view_val_slot (names := names) viewed selected
  cases read with
  | sort slot levelRead =>
    rw [slot] at raw
    cases Option.some.inj raw
    quote_reduce call
    obtain ⟨⟨j, en1⟩, exported, call⟩ := bind_eq_ok call
    obtain ⟨⟨index, terms⟩, constructed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨W1, wx1, st1, wf1, si1, G1, Δ1, hg1, hf1, hi1, hs1, result1⟩ :=
      export_level_quote gate inv levelRead exported
    obtain ⟨level, reading, same⟩ := result1 j rfl
    apply QuotePost.trans wx1 st1 wf1 si1 hg1 hf1 hs1
    apply (quote_node gate hi1 (fun _ _ _ => ⟨.sort level, .sort reading⟩) constructed).mono
    intro W' Δ' G' R result hr
    exact ⟨.sort level, hr _ _ (.sort reading), .sort same⟩

end Kernel.Proof.Nbe
