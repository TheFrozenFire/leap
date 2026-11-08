import Proof.Nbe.QuoteComposition
import Proof.Inductive.WorldClosure
import Proof.Nbe.Evaluation

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

macro "quote_reduce " h:ident : tactic => `(tactic|
  (repeat' first
   | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident ⊢
   | simp only [bind_ok, Aeneas.Std.bind_assoc, Bool.false_eq_true, ↓reduceIte] at $h:ident ⊢))

/-- The evaluator call used to obtain the body of a read-back binder. -/
noncomputable def quoteBinderEval (self : nbe.Engine) (c x : nbe.V) := do
  let view ← nbe.Engine.view self
  let value ← nbe.View.val view c
  match value with
  | .Lam .. => nbe.Engine.apply self c x
  | _ => nbe.Engine.instantiate self c x

/-- Binder-body evaluation selects application for lambdas and instantiation for every other code. -/
theorem quoteBinderEval_contract {W names}
    (core : CoreSpec W names Proof.Core.functions) :
    Val2Contract W names (fun Δ P x B => BinderBody W Δ P x B) quoteBinderEval := by
  intro self c x out call G Δ P X inv hp hx bp bx uc ux
  have applySpec : Val2Contract W names (fun Δ a b r => Derives W Δ (.apply a b r)) nbe.Engine.apply := by
    simpa only [Contract.apply, Proof.Core.apply.eq_functions] using core.apply
  have instSpec : Val2Contract W names (fun Δ a b r => InstD W Δ a b r) nbe.Engine.instantiate := by
    simpa only [Contract.instantiate, Proof.Core.instantiate.eq_functions] using core.instantiate
  have hp0 := hp
  unfold quoteBinderEval at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨value, selected, call⟩ := bind_eq_ok call
  have raw := view_val_slot (names := names) viewed selected
  cases value <;> cases hp
  all_goals simp_all only [Option.some.injEq]
  all_goals try contradiction
  all_goals first
  | (simpa only [BinderBody, Proof.Core.apply.eq_functions] using
      applySpec self c x out call G Δ _ X inv hp0 hx bp bx uc ux)
  | (simpa only [BinderBody, Proof.Core.instantiate.eq_functions] using
      instSpec self c x out call G Δ _ X inv hp0 hx bp bx uc ux)


/-- The read-back binder callback evaluates the binder body and recursively quotes its resulting code. -/
theorem quote_binder_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (ih : ∀ W, QuoteSpec W names fs)
    (core : CoreSpec W names Proof.Core.functions) :
    QuoteBinderContract W names
      (Proof.Quote.quote.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        (Proof.Quote.body fs)) := by
  intro c self x out call G Δ P k D context inv depth hp hx bp bd shape uc ux locals
  have bP : P.Below Δ.depth := bp.mono (by omega)
  have bX : (CVal.rigidVar k D).Below Δ.depth := by
    change (k < Δ.depth ∧ D.Below Δ.depth) ∧ True
    exact ⟨⟨by omega, bd.mono (by omega)⟩, trivial⟩
  have finish : ∀ r en, quoteBinderEval self c x = ok (r, en) →
      (match r with
        | .Ok v => Proof.Quote.quote fs en v
        | .Err failure => ok (.Err failure, en)) = ok out →
      QuotePost W names G Δ self out (fun W' Δ' _ _ e => ∃ B expr,
        BinderBody W' Δ' P (.rigidVar k D) B ∧
        Spec.ExprReads out.2.t out.2.env (Spec.localTypes context) e expr ∧
        CodeReadback W' out.2.t out.2.env (Spec.localTypes context) Δ' B expr) := by
    intro r en evaluated rest
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, result⟩ :=
      quoteBinderEval_contract core self c x _ evaluated G Δ P (.rigidVar k D) inv hp hx bP bX uc ux
    cases r with
    | Err failure =>
      cases Result.ok_injective rest
      exact (EnginePost.toQuote (Q := fun _ _ _ _ => False) inv
        ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ returned => by cases returned⟩).mono
          (fun _ _ _ _ _ impossible => impossible.elim)
    | Ok v =>
      obtain ⟨B, read, bounded, usable, derived⟩ := result v rfl
      have allowed : (G.pairOrigin c x).Allows Δ1 :=
        hf1.allows (LocalOrigin.join_allows uc ux)
      have body1 : BinderBody W Δ1 P (.rigidVar k D) B :=
        derived Δ1 hi1.current allowed rfl rfl
      obtain ⟨ht, he, hl⟩ := Inductive.inv_same_storage inv hi1 hf1
      have post := (ih W).1 en v out rest G1 Δ1 B context hi1 read
        (bounded Δ1.depth ⟨by rw [hf1.depth]; exact bP, by rw [hf1.depth]; exact bX⟩)
        (usable Δ1 allowed) (by rw [ht, he, hl]; exact locals)
      obtain ⟨W', wx, storage, wf, si, G2, Δ2, hg2, hf2, hi2, hs2, quoted⟩ := post
      have body2 : BinderBody W' Δ2 P (.rigidVar k D) B := by
        cases P <;>
          exact (wx.toWorldExtends.derives (Inductive.inv_closed hi1) body1).unscoped trivial hf2.extends_.locals
      apply QuotePost.prepend inv hi1 hg1 hf1 hs1
      refine ⟨W', wx, storage, wf, si, G2, Δ2, hg2, hf2, hi2, hs2, ?_⟩
      intro e returned
      obtain ⟨expr, read, quotation⟩ := quoted e returned
      exact ⟨B, expr, body2, read, quotation⟩
  dsimp only [Proof.Quote.quote.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once,
    Proof.Quote.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨value, selected, call⟩ := bind_eq_ok call
  cases value <;> quote_reduce call
  all_goals
    obtain ⟨⟨r, en⟩, evaluated, call⟩ := bind_eq_ok call
    apply finish r en
    · simpa [quoteBinderEval, viewed, selected] using evaluated
    · exact call

end Kernel.Proof.Nbe
