import Proof.Nbe.QuoteNode
import Proof.Inductive.ReadbackTransport

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The spine-loop body reads back applications and projections whose structural names exist in its environment. -/
theorem quote_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (ih : ∀ W, QuoteSpec W names fs)
    (gate : Inductive.Needs.NativeTermsFrame)
    {iter self e out G Δ es H context}
    (call : Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1
      (Proof.Quote.body fs) iter self e = ok out)
    (inv : Inv W G Δ names self)
    (refs : List.Forall₂ (Reads (Rd.ofEngine names self) .elim) iter.remaining es)
    (bounds : CElim.BelowAll Δ.depth es)
    (usable : ∀ a, nbe.Elim.App a ∈ iter.remaining → G.UsableVal Δ a)
    (localRead : LocalContextReads self.t self.env self.locals.val context)
    (headRead : ExprReads self.t self.env (localTypes context) e H) :
    QuotePost W names G Δ self (quoteLoopResult out) (fun W' Δ' _ _ e' => ∃ expr,
      ExprReads (quoteLoopResult out).2.t (quoteLoopResult out).2.env (localTypes context) e' expr ∧
      SpineReadback W' (quoteLoopResult out).2.t (quoteLoopResult out).2.env
        (localTypes context) Δ' H es expr) := by
  dsimp only [Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1,
    Proof.Quote.body] at call
  cases iter with
  | mk elements =>
    cases elements with
    | nil =>
      simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at call
      cases Result.ok_injective call
      cases refs
      exact ⟨W, .refl W self.t self.env, ⟨rfl, List.prefix_rfl, List.prefix_rfl, rfl⟩,
        fun _ _ h => h, fun _ _ h => h, G, Δ, .refl _ _, .refl _, inv, .refl _,
        fun result returned => by cases returned; exact ⟨H, headRead, .nil⟩⟩
    | cons elim elements =>
      simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at call
      cases refs with
      | cons ref refs =>
        have usableTail {G' Δ'} (hg : GhostExtends G G' (Rd.ofEngine names self))
            (hf : FrameGrows Δ Δ') : ∀ a, nbe.Elim.App a ∈ elements → G'.UsableVal Δ' a := by
          intro a member
          obtain ⟨code, _, ha⟩ := forall₂_mem_left refs member
          cases ha with
          | app ha => exact hg.usableVal hf ha (usable a (List.mem_cons_of_mem _ member))
        cases elim with
        | App a =>
          cases ref with
          | app argRead =>
            obtain ⟨⟨r, en1⟩, invoked, call⟩ := bind_eq_ok call
            have post := (ih W).1 self a _ invoked G Δ _ context inv argRead bounds.1
              (usable a List.mem_cons_self) localRead
            cases r with
            | Err failure =>
              cases Result.ok_injective call
              exact post.failure _
            | Ok value =>
              obtain ⟨W1, wx1, st1, wf1, si1, G1, Δ1, hg1, hf1, hi1, hs1, result1⟩ := post
              obtain ⟨A, readA, quoteA⟩ := result1 value rfl
              have readH := headRead.mono st1.reading
              obtain ⟨⟨index, terms⟩, constructed, call⟩ := bind_eq_ok call
              have nodePost := quote_node gate hi1 (node := .App e value) (by
                intro assignment _ valid
                obtain ⟨hn, storedH, _⟩ := Terms.exprReads_node readH
                obtain ⟨an, storedA, _⟩ := Terms.exprReads_node readA
                obtain ⟨HH, hh⟩ := valid.reads e hn storedH
                obtain ⟨AA, aa⟩ := valid.reads value an storedA
                exact ⟨.app HH AA, .app hh aa⟩) constructed
              obtain ⟨W2, wx2, st2, wf2, si2, G2, Δ2, hg2, hf2, hi2, hs2, result2⟩ := nodePost
              have readApp := result2 index rfl (localTypes context) (.app H A) (.app readH readA)
              have hg02 := hg1.trans hg2 hs1
              have hf02 := hf1.trans hf2
              have hs02 := hs1.trans hs2
              have locals1 : en1.locals = self.locals := st1.locals
              have tailPost := (ih W2).2.2.2 ⟨elements⟩ {en1 with t := terms} index out call
                G2 Δ2 _ (.app H A) context hi2
                (refs.imp fun _ _ h => h.mono hs02)
                (by simpa only [hf02.depth] using bounds.2)
                (usableTail hg02 hf02)
                (by simpa only [locals1] using
                  Inductive.localContextReads_mono localRead (Terms.readingExtends_trans st1.reading st2.reading)) readApp
              obtain ⟨W3, wx3, st3, wf3, si3, G3, Δ3, hg3, hf3, hi3, hs3, result3⟩ := tailPost
              apply QuotePost.trans wx1 st1 wf1 si1 hg1 hf1 hs1
              apply QuotePost.trans wx2 st2 wf2 si2 hg2 hf2 hs2
              refine ⟨W3, wx3, st3, wf3, si3, G3, Δ3, hg3, hf3, hi3, hs3, ?_⟩
              intro result returned
              obtain ⟨expr, reading, spine⟩ := result3 result returned
              exact ⟨expr, reading, .app
                (quoteA.transport (show WorldExtends W1 W3 from
                  ⟨fun _ _ h => wx3.node _ _ (wx2.node _ _ h),
                    fun _ _ h => wx3.level _ _ (wx2.level _ _ h),
                    fun _ _ h => wx3.decl _ _ (wx2.decl _ _ h),
                    wx3.known.trans wx2.known, fun n h => (wx3.natOp n (wx2.toWorldExtends.classIs h)).trans (wx2.natOp n h),
                    fun _ h => wx3.authorized _ (wx2.authorized _ h)⟩)
                  (Inductive.inv_closed hi1) (Terms.readingExtends_trans st2.reading st3.reading) (hf2.trans hf3)) spine⟩
        | Proj n i =>
          cases ref with
          | proj hnm =>
            obtain ⟨cname, nameRead⟩ := hnm
            obtain ⟨ln, namedLean, cnameEq⟩ := nameRead
            obtain ⟨⟨index, terms⟩, constructed, call⟩ := bind_eq_ok call
            have nodePost := quote_node gate inv (node := .Proj n i e) (by
              intro assignment _ valid
              obtain ⟨hn, stored, _⟩ := Terms.exprReads_node headRead
              obtain ⟨HH, hh⟩ := valid.reads e hn stored
              exact ⟨.proj (ConLeche.Name.ofLeanName ln) i.val HH, .proj namedLean hh⟩) constructed
            obtain ⟨W1, wx1, st1, wf1, si1, G1, Δ1, hg1, hf1, hi1, hs1, result1⟩ := nodePost
            subst cname
            have readProj := result1 index rfl (localTypes context) _ (.proj namedLean headRead)
            have tailPost := (ih W1).2.2.2 ⟨elements⟩ {self with t := terms} index out call
              G1 Δ1 _ _ context hi1 (refs.imp fun _ _ h => h.mono hs1)
              (by simpa only [CElim.BelowAll, hf1.depth] using bounds)
              (usableTail hg1 hf1)
              (by simpa only [st1.locals] using
                Inductive.localContextReads_mono localRead st1.reading) readProj
            obtain ⟨W2, wx2, st2, wf2, si2, G2, Δ2, hg2, hf2, hi2, hs2, result2⟩ := tailPost
            apply QuotePost.trans wx1 st1 wf1 si1 hg1 hf1 hs1
            refine ⟨W2, wx2, st2, wf2, si2, G2, Δ2, hg2, hf2, hi2, hs2, ?_⟩
            intro result returned
            obtain ⟨expr, reading, spine⟩ := result2 result returned
            exact ⟨expr, reading, .proj (CNameReads.mono ⟨ln, namedLean, rfl⟩
              (Terms.readingExtends_trans st1.reading st2.reading)) spine⟩

end Kernel.Proof.Nbe
