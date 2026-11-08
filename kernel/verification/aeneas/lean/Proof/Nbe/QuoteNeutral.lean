import Proof.Nbe.QuoteLoop
import Proof.Nbe.ReductionSpines
import Proof.Nbe.QuoteLeaves

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Read-back traverses a neutral's stored eliminations after constructing its head. -/
noncomputable def quoteNeutralSpine (fs : Proof.Quote.Functions) (self : nbe.Engine)
    (sp e : U32) : Result (core.result.Result U32 nbe.Failure × nbe.Engine) := do
  let view ← nbe.Engine.view self
  let sv ← nbe.View.elims view sp
  let iter ← smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter
    (ArrayT8.Insts.SmallvecArray nbe.Elim) sv
  let result ← Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1
    fs iter self e
  match result with
  | .inl p => ok (.Ok p.2, p.1)
  | .inr out => ok out

/-- A neutral's readable head and usable spine compose to the full read-back. -/
theorem quoteNeutralSpine_contract {W names fs self sp e out G Δ v rh h es H context}
    (ih : QuoteSpec W names fs) (inv : Inv W G Δ names self)
    (raw : (Rd.ofEngine names self).slotVal v = some (.Neutral rh sp))
    (spineRead : Reads (Rd.ofEngine names self) .spine sp es)
    (bounded : CElim.BelowAll Δ.depth es) (usable : G.UsableVal Δ v)
    (localRead : LocalContextReads self.t self.env self.locals.val context)
    (exprRead : ExprReads self.t self.env (localTypes context) e H)
    (headRead : HeadReadback W self.t self.env (localTypes context) Δ h H)
    (call : quoteNeutralSpine fs self sp e = ok out) :
    QuotePost W names G Δ self out (fun W' Δ' _ _ result => ∃ expr,
      ExprReads out.2.t out.2.env (localTypes context) result expr ∧
      CodeReadback W' out.2.t out.2.env (localTypes context) Δ' (.neutral h es) expr) := by
  unfold quoteNeutralSpine at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  cases Result.ok_injective viewed
  obtain ⟨elims, collected, call⟩ := bind_eq_ok call
  have refs := elims_spec spineRead collected
  obtain ⟨slot, stored, value⟩ := Option.map_eq_some_iff.mp raw
  have parts := inv.handles.slots v slot stored
  rw [value] at parts
  have origins := elims_origins inv.handles spineRead parts.2.1 collected
  simp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter,
    bind_ok] at call
  obtain ⟨loop, invoked, call⟩ := bind_eq_ok call
  have post := ih.2.2.2 ⟨elims.data.val⟩ self e loop invoked G Δ es H context inv refs bounded
    (fun a ha => origins a ha Δ usable) localRead exprRead
  have eq : out = quoteLoopResult loop := by
    cases loop <;> cases Result.ok_injective call <;> rfl
  subst out
  obtain ⟨W', wx, st, wf, si, G', Δ', hg, hf, hi, hs, result⟩ := post
  refine ⟨W', wx, st, wf, si, G', Δ', hg, hf, hi, hs, ?_⟩
  intro e' returned
  obtain ⟨expr, reading, spine⟩ := result e' returned
  refine ⟨expr, reading, .neutral ?_ spine⟩
  cases headRead with
  | rigid bound =>
    rw [← hf.depth] at bound ⊢
    exact .rigid bound
  | «local» index type => exact .local index type
  | constant cname levels => exact .constant (cname.mono st.reading) levels

/-- A rigid head reads back to its de Bruijn index and then its stored spine. -/
theorem quote_continuation_rigid (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (ih : ∀ W, QuoteSpec W names fs)
    (gate : Inductive.Needs.NativeTermsFrame)
    {self v out G Δ k D es context}
    (call : Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
      (Proof.Quote.body fs) v self = ok out)
    (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v (.neutral (.rigid k D) es))
    (bound : (CVal.neutral (.rigid k D) es).Below Δ.depth) (usable : G.UsableVal Δ v)
    (localRead : LocalContextReads self.t self.env self.locals.val context) :
    QuotePost W names G Δ self out (fun W' Δ' _ _ result => ∃ expr,
      ExprReads out.2.t out.2.env (localTypes context) result expr ∧
      CodeReadback W' out.2.t out.2.env (localTypes context) Δ' (.neutral (.rigid k D) es) expr) := by
  have original := read
  dsimp only [Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Quote.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨value, selected, call⟩ := bind_eq_ok call
  have raw := view_val_slot (names := names) viewed selected
  cases read with
  | neutral slot head spine =>
    rw [slot] at raw
    cases Option.some.inj raw
    cases head with
    | @rigid level ty _ typed =>
      quote_reduce call
      split at call
      all_goals quote_reduce call
      · obtain ⟨failure, converted, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact QuotePost.error inv failure _
      · obtain ⟨offset, subtracted, call⟩ := bind_eq_ok call
        obtain ⟨index, indexed, call⟩ := bind_eq_ok call
        have offsetEq := UScalar.sub_equiv self.d 1#u32
        rw [subtracted] at offsetEq
        have indexEq := UScalar.sub_equiv offset level
        rw [indexed] at indexEq
        have debruijn : index.val = Δ.depth - 1 - level.val := by
          have depth := inv.frame.depth
          have one : (1#u32 : U32).val = 1 := rfl
          have sub1 : self.d.val = offset.val + 1 := by simpa only [one] using offsetEq.2.1
          have sub2 : offset.val = index.val + level.val := indexEq.2.1
          omega
        obtain ⟨⟨e, terms⟩, constructed, call⟩ := bind_eq_ok call
        quote_reduce call
        change quoteNeutralSpine fs {self with t := terms} _ e = ok out at call
        obtain ⟨W1, wx, st, wf, si, G1, Δ1, hg, hf, hi, hs, result⟩ :=
          quote_node gate inv (fun _ _ _ => ⟨.bvar index.val, .bound⟩) constructed
        apply QuotePost.trans wx st wf si hg hf hs
        have stored : (Rd.ofEngine names {self with t := terms}).slotVal v = some (.Neutral (.Var level ty) _) := slot
        apply quoteNeutralSpine_contract (ih W1) hi stored (spine.mono hs)
          (by simpa only [hf.depth] using bound.2) (hg.usableVal hf original usable)
          (by simpa only [st.locals] using Inductive.localContextReads_mono localRead st.reading)
          (result e rfl _ _ .bound) ?_ call
        rw [debruijn, ← hf.depth]
        exact .rigid (by simpa only [hf.depth] using bound.1.1)

/-- An explicit local head reads back through its declaration index and stored spine. -/
theorem quote_continuation_local (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (ih : ∀ W, QuoteSpec W names fs)
    (gate : Inductive.Needs.NativeTermsFrame)
    {self v out G Δ id index ty value es context}
    (call : Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
      (Proof.Quote.body fs) v self = ok out)
    (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v (.neutral (.loc id index ty value) es))
    (bound : (CVal.neutral (.loc id index ty value) es).Below Δ.depth) (usable : G.UsableVal Δ v)
    (localRead : LocalContextReads self.t self.env self.locals.val context) :
    QuotePost W names G Δ self out (fun W' Δ' _ _ result => ∃ expr,
      ExprReads out.2.t out.2.env (localTypes context) result expr ∧
      CodeReadback W' out.2.t out.2.env (localTypes context) Δ' (.neutral (.loc id index ty value) es) expr) := by
  have original := read
  dsimp only [Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Quote.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨val, selected, call⟩ := bind_eq_ok call
  have raw := view_val_slot (names := names) viewed selected
  cases read with
  | neutral slot head spine =>
    rw [slot] at raw
    cases Option.some.inj raw
    cases head with
    | @loc lid info τ stored typed =>
      quote_reduce call
      simp only [lift, bind_ok] at call
      obtain ⟨actual, indexed, call⟩ := bind_eq_ok call
      have actualRead := vec_index indexed
      simp only [U32.cast_Usize_val_eq] at actualRead
      change self.s.locals.val[_]? = some info at stored
      rw [stored] at actualRead
      cases Option.some.inj actualRead
      obtain ⟨⟨e, terms⟩, constructed, call⟩ := bind_eq_ok call
      quote_reduce call
      change quoteNeutralSpine fs {self with t := terms} _ e = ok out at call
      obtain ⟨record, recordRead, recordBound⟩ := inv.termScopes.localHeads v lid _ slot usable
      change self.s.locals.val[_]? = some record at recordRead
      rw [stored] at recordRead
      cases Option.some.inj recordRead
      have inEngine : info.index.val < self.locals.val.length := by
        simpa only [inv.frame.termLocals] using recordBound
      have inContext : info.index.val < context.length := by
        rw [← localRead.1]; exact inEngine
      let decl := context[info.index.val]
      have assigned : localTypes context info.index = some decl.type := by
        simp only [localTypes, List.getElem?_eq_getElem inContext, Option.map_some]
        rfl
      obtain ⟨W1, wx, st, wf, si, G1, Δ1, hg, hf, hi, hs, result⟩ :=
        quote_node gate inv (by
          intro assignment covers valid
          obtain ⟨type, typed⟩ := Option.isSome_iff_exists.mp (covers info.index inEngine)
          exact ⟨.fvar info.index.val type, .free typed⟩) constructed
      apply QuotePost.trans wx st wf si hg hf hs
      have retained : (Rd.ofEngine names {self with t := terms}).slotVal v = some (.Neutral (.Local lid) _) := slot
      exact quoteNeutralSpine_contract (ih W1) hi retained (spine.mono hs)
        (by simpa only [hf.depth] using bound.2) (hg.usableVal hf original usable)
        (by simpa only [st.locals] using Inductive.localContextReads_mono localRead st.reading)
        (result e rfl _ _ (.free assigned)) (.local rfl assigned) call


end Kernel.Proof.Nbe
