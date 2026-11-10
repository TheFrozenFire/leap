import Proof.Nbe.QuoteNode
import Proof.Nbe.QuoteBinder
import Proof.Inductive.ReadbackTransport

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The binder continuation quotes its domain and its body under a fresh rigid variable, then constructs its lambda or dependent function syntax. -/
theorem quote_continuation_binder (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (ih : ∀ W, QuoteSpec W names fs)
    (core : CoreSpec W names Proof.Core.functions)
    (gate : Inductive.Needs.NativeTermsFrame)
    {self v out G Δ P context}
    (call : Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
      (Proof.Quote.body fs) v self = ok out)
    (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v P)
    (bound : P.Below Δ.depth) (usable : G.UsableVal Δ v)
    (localRead : LocalContextReads self.t self.env self.locals.val context)
    (shape : (∃ d σ b, P = .lam d σ b) ∨ (∃ d σ b, P = .pi d σ b) ∨
      (∃ d σ b, P = .lamType d σ b)) :
    QuotePost W names G Δ self out (fun W' Δ' _ _ result => ∃ expr,
      ExprReads out.2.t out.2.env (localTypes context) result expr ∧
      CodeReadback W' out.2.t out.2.env (localTypes context) Δ' P expr) := by
  have domainSpec : DomainContract W names nbe.Engine.lam_domain := by
    simpa only [Contract.lam_domain, Proof.Core.lam_domain.eq_functions] using core.lam_domain
  have original := read
  dsimp only [Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Quote.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨value, selected, call⟩ := bind_eq_ok call
  have raw := view_val_slot (names := names) viewed selected
  rcases shape with ⟨d, σ, b, rfl⟩ | ⟨d, σ, b, rfl⟩ | ⟨d, σ, b, rfl⟩
  all_goals cases value <;> cases read <;> simp_all only [Option.some.injEq]
  all_goals try contradiction
  all_goals
    obtain ⟨⟨r, en⟩, obtained, call⟩ := bind_eq_ok call
    have post := domainSpec self v _ obtained G Δ _ inv original bound usable
    cases r with
    | Err failure =>
      cases Result.ok_injective call
      exact (EnginePost.toQuote inv post).failure _
    | Ok dom =>
      obtain ⟨G0, Δ0, hg0, hf0, hi0, hs0, result0⟩ := post
      obtain ⟨D, domRead, domBound, domUsable, domain⟩ := result0 dom rfl
      have allowed := hf0.allows usable
      have domain0 := domain Δ0 hi0.current allowed rfl rfl
      have bounded : D.Below Δ0.depth := domBound Δ0.depth (by simpa only [hf0.depth] using bound)
      have domUse := domUsable Δ0 allowed
      obtain ⟨ht0, he0, hl0⟩ := Inductive.inv_same_storage inv hi0 hf0
      dsimp only at ht0 he0 hl0
      obtain ⟨⟨r1, en1⟩, quoted, call⟩ := bind_eq_ok call
      have post1 := (ih W).1 en dom _ quoted G0 Δ0 D context hi0 domRead bounded domUse
        (by simpa only [ht0, he0, hl0] using localRead)
      cases r1 with
      | Err failure =>
        cases Result.ok_injective call
        exact QuotePost.prepend inv hi0 hg0 hf0 hs0 (post1.failure _)
      | Ok de =>
        obtain ⟨W1, wx1, st1, wf1, si1, G1, Δ1, hg1, hf1, hi1, hs1, result1⟩ := post1
        obtain ⟨A, readA, quoteA⟩ := result1 de rfl
        have hg01 := hg0.trans hg1 hs0
        have hf01 := hf0.trans hf1
        have hs01 := hs0.trans hs1
        obtain ⟨⟨r2, en2⟩, entered, call⟩ := bind_eq_ok call
        have post2 := under_quote_contract _ (ih W1).2.2.1 entered hi1
          (original.mono hs01) (domRead.mono hs1)
          (by simpa only [hf01.depth] using bound)
          (by simpa only [hf1.depth] using bounded)
          (by first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr (.inl ⟨_, _, _, rfl⟩) |
            exact .inr (.inr ⟨_, _, _, rfl⟩))
          (hg01.usableVal hf01 original usable) (hg1.usableVal hf1 domRead domUse)
          (by
            have locals1 : en1.locals = en.locals := st1.locals
            simpa only [locals1, hl0] using
              Inductive.localContextReads_mono localRead
                (show ReadingExtends self.t en1.t self.env en1.env from
                  by simpa only [ht0, he0] using st1.reading))
        cases r2 with
        | Err failure =>
          cases Result.ok_injective call
          exact QuotePost.prepend inv hi0 hg0 hf0 hs0
            (QuotePost.trans wx1 st1 wf1 si1 hg1 hf1 hs1 (post2.failure _))
        | Ok be =>
          obtain ⟨W2, wx2, st2, wf2, si2, G2, Δ2, hg2, hf2, hi2, hs2, result2⟩ := post2
          obtain ⟨B, expr, body, readB, quoteB⟩ := result2 be rfl
          obtain ⟨view2, viewed2, call⟩ := bind_eq_ok call
          obtain ⟨value2, selected2, call⟩ := bind_eq_ok call
          have raw2 := view_val_slot (names := names) viewed2 selected2
          have read2 := original.mono (hs01.trans hs2).toStoreExtends
          clear ht0 he0 hl0
          cases value2 <;> cases read2
          all_goals simp_all only [Option.some.injEq]
          all_goals try contradiction
          all_goals quote_reduce call
          all_goals
            obtain ⟨⟨index, terms⟩, constructed, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            have readA2 := readA.mono st2.reading
            have nodePost := quote_node gate hi2 (by
              intro assignment _ valid
              obtain ⟨an, storedA, _⟩ := Terms.exprReads_node readA2
              obtain ⟨bn, storedB, _⟩ := Terms.exprReads_node readB
              obtain ⟨AA, aa⟩ := valid.reads de an storedA
              obtain ⟨BB, bb⟩ := valid.reads be bn storedB
              first | exact ⟨.lam AA BB, .lam aa bb⟩ | exact ⟨.forallE AA BB, .pi aa bb⟩) constructed
            obtain ⟨W3, wx3, st3, wf3, si3, G3, Δ3, hg3, hf3, hi3, hs3, result3⟩ := nodePost
            apply QuotePost.prepend inv hi0 hg0 hf0 hs0
            apply QuotePost.trans wx1 st1 wf1 si1 hg1 hf1 hs1
            apply QuotePost.trans wx2 st2 wf2 si2 hg2 hf2 hs2
            refine ⟨W3, wx3, st3, wf3, si3, G3, Δ3, hg3, hf3, hi3, hs3, ?_⟩
            intro result returned
            have domain3 := wx3.toWorldExtends.derives (Inductive.inv_closed hi2)
              (wx2.toWorldExtends.derives (Inductive.inv_closed hi1)
                (wx1.toWorldExtends.derives (Inductive.inv_closed hi0) domain0))
            have quotedA := quoteA.transport
              (show WorldExtends W1 W3 from
                ⟨fun _ _ h => wx3.node _ _ (wx2.node _ _ h),
                  fun _ _ h => wx3.level _ _ (wx2.level _ _ h),
                  fun _ _ h => wx3.decl _ _ (wx2.decl _ _ h),
                  wx3.known.trans wx2.known, fun n h => (wx3.natOp n (wx2.toWorldExtends.classIs h)).trans (wx2.natOp n h),
                  fun _ h => wx3.authorized _ (wx2.authorized _ h)⟩)
              (Inductive.inv_closed hi1) (Terms.readingExtends_trans st2.reading st3.reading)
              (hf2.trans hf3)
            have quotedB := quoteB.transport wx3.toWorldExtends (Inductive.inv_closed hi2)
              st3.reading
              (show FrameGrows {Δ2 with depth := Δ2.depth + 1} {Δ3 with depth := Δ3.depth + 1} from
                ⟨by simp only [hf3.depth], hf3.scope, hf3.context,
                  ⟨hf3.extends_.params, hf3.extends_.locals⟩, hf3.termLocals⟩)
            have body3 := wx3.toWorldExtends.derives (Inductive.inv_closed hi2) body
            first
            | exact ⟨.lam A expr, result3 result returned _ _ (.lam readA2 readB),
                .lam (domain3.locals_mono (hf1.trans (hf2.trans hf3)).extends_) quotedA
                  (by simpa only [hf3.depth, hf2.depth, hf1.depth] using
                    body3.unscoped trivial (Δ' := {Δ3 with depth := Δ3.depth + 1}) hf3.extends_.locals) quotedB⟩
            | exact ⟨.forallE A expr, result3 result returned _ _ (.pi readA2 readB),
                .pi (domain3.locals_mono (hf1.trans (hf2.trans hf3)).extends_) quotedA
                  (by simpa only [hf3.depth, hf2.depth, hf1.depth] using
                    body3.unscoped trivial (Δ' := {Δ3 with depth := Δ3.depth + 1}) hf3.extends_.locals) quotedB⟩
            | exact ⟨.forallE A expr, result3 result returned _ _ (.pi readA2 readB),
                .lamType (domain3.locals_mono (hf1.trans (hf2.trans hf3)).extends_) quotedA
                  (by simpa only [hf3.depth, hf2.depth, hf1.depth] using
                    body3.unscoped trivial (Δ' := {Δ3 with depth := Δ3.depth + 1}) hf3.extends_.locals) quotedB⟩

end Kernel.Proof.Nbe
