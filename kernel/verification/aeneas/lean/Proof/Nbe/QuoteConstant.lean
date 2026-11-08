import Proof.Nbe.QuoteNeutral
import Proof.Nbe.QuoteConstantLevels
import Proof.Terms.UniverseCopy
import Proof.Terms.BlockPublic

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Exported universe handles admit structural readings with the original evaluator values. -/
theorem exportedLevels_read {en ids us} (read : List.Forall₂ (ExportedLevel en) ids us) :
    ∃ levels, List.Forall₂ (LevelReads en.env.name_keys en.t.u.levels) ids levels ∧
      List.Forall₂ (fun u level => ∀ φ, ConLeche.Level.eval φ level = u φ) us levels := by
  induction read with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons head tail ih =>
    obtain ⟨level, reading, same⟩ := head
    obtain ⟨levels, readings, values⟩ := ih
    exact ⟨level :: levels, .cons reading readings, .cons same values⟩

/-- A constant head exports its universe arguments, constructs its named syntax, and reads back its spine. -/
theorem quote_continuation_constant (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Quote.Functions) (ih : ∀ W, QuoteSpec W names fs)
    (gate : Inductive.Needs.NativeTermsFrame)
    {self v out G Δ n us cls es context}
    (call : Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
      (Proof.Quote.body fs) v self = ok out)
    (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v (.neutral (.const n us cls) es))
    (bound : (CVal.neutral (.const n us cls) es).Below Δ.depth) (usable : G.UsableVal Δ v)
    (localRead : LocalContextReads self.t self.env self.locals.val context) :
    QuotePost W names G Δ self out (fun W' Δ' _ _ result => ∃ expr,
      ExprReads out.2.t out.2.env (localTypes context) result expr ∧
      CodeReadback W' out.2.t out.2.env (localTypes context) Δ' (.neutral (.const n us cls) es) expr) := by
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
    | @const n l cls us nameRead levelsRead =>
      obtain ⟨cname, cnameRead⟩ := nameRead
      obtain ⟨ln, named, rfl⟩ := cnameRead
      quote_reduce call
      obtain ⟨source, collected, call1⟩ := bind_eq_ok call
      have viewEq := Result.ok_injective viewed
      subst view
      unfold nbe.View.levels at collected
      simp only [lift, bind_ok] at collected
      have sourceRead := vec_index collected
      simp only [U32.cast_Usize_val_eq] at sourceRead
      obtain ⟨source', stored, readings⟩ := levelsRead
      change self.s.lists.val[_]? = some source' at stored
      rw [stored] at sourceRead
      cases Option.some.inj sourceRead
      obtain ⟨levels, copied, call2⟩ := bind_eq_ok call1
      have copiedEq := Terms.handles_to_vec copied
      have sourceLength := readings.length_eq
      have levelsLength : levels.val.length = us.length := copiedEq ▸ readings.length_eq
      obtain ⟨⟨en1, exported⟩, looped, call3⟩ := bind_eq_ok call2
      have init : QuoteLevels names self 0 levels us := by
        refine ⟨levelsLength, ?_⟩
        intro i hi
        simp only [Nat.not_lt_zero, ite_false]
        rw [copiedEq, _root_.getElem!_pos source.val i (by omega), _root_.getElem!_pos us i hi]
        simpa only [List.get_eq_getElem] using readings.get (by omega : i < source.val.length) hi
      obtain ⟨W1, wx1, st1, wf1, si1, G1, Δ1, hg1, hf1, hi1, hs1, result1⟩ :=
        quote_constant_levels names gate _ _ _ _ _ _ _ _ _ _ _ _ _ _ looped W G Δ us inv
          (by simpa [alloc.vec.Vec.len] using levelsLength) init
      obtain ⟨levelsSyntax, structural, values⟩ := exportedLevels_read (result1 exported rfl)
      obtain ⟨⟨e, terms⟩, constructed, call4⟩ := bind_eq_ok call3
      unfold term.Terms.constant at constructed
      obtain ⟨args, wrapped, constructed⟩ := bind_eq_ok constructed
      have argsEq := Terms.universe_args_from_slice wrapped
      have structural' : List.Forall₂ (LevelReads en1.env.name_keys en1.t.u.levels)
          (universeIds args) levelsSyntax := by
        rw [argsEq]
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using structural
      have locals1 : en1.locals = self.locals := st1.locals
      have named' := named.mono st1.reading.names
      quote_reduce call4
      change quoteNeutralSpine fs {en1 with t := terms} _ e = ok out at call4
      obtain ⟨W2, wx2, st2, wf2, si2, G2, Δ2, hg2, hf2, hi2, hs2, result2⟩ :=
        quote_node gate hi1 (fun _ _ _ => ⟨.const (ConLeche.Name.ofLeanName ln) levelsSyntax,
          .const named' structural'⟩) constructed
      apply QuotePost.trans wx1 st1 wf1 si1 hg1 hf1 hs1
      apply QuotePost.trans wx2 st2 wf2 si2 hg2 hf2 hs2
      have stored2 := (hs1.trans hs2).vals _ _ slot
      have name2 : CNameReads {en1 with t := terms}.env n (ConLeche.Name.ofLeanName ln) :=
        CNameReads.mono ⟨ln, named, rfl⟩ (Terms.readingExtends_trans st1.reading st2.reading)
      exact quoteNeutralSpine_contract (ih W2) hi2 stored2 (spine.mono (hs1.trans hs2))
        (by simpa only [hf2.depth, hf1.depth] using bound.2)
        ((hg1.trans hg2 hs1).usableVal (hf1.trans hf2) original usable)
        (by simpa only [locals1] using
          Inductive.localContextReads_mono localRead (Terms.readingExtends_trans st1.reading st2.reading))
        (result2 e rfl _ _ (.const named' structural')) (.constant name2 values) call4


end Kernel.Proof.Nbe
