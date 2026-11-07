import Proof.Inductive.CheckedTypeConversion
import Proof.Inductive.SuppliedRuleRefinement

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

/-- A supplied recursor's signature and every rule have either their structural-equality flag or full typing and conversion evidence in the final world. -/
def SuppliedCheckedAt (world : World) (frame : Ctx) (σ : CEnv) (after : nbe.Engine)
    (locals : U32 → Option ConLeche.Expr) (tySame : Bool) (actual : U32) (expected : env.Decl)
    (entries : List ((U32 × env.Rule) × Bool)) : Prop :=
  (tySame = true ∨ CheckedTypeConversion world frame σ after.t after.env actual expected.ty) ∧
  List.Forall (fun entry => entry.2 = true ∨
    CheckedConversion world frame σ after.t after.env locals entry.1.1 entry.1.2.rhs) entries

/-- The supplied recursor protocol composes full sort inference, signature conversion and the ordered rule checks while preserving every earlier judgment through later term allocation. -/
theorem SuppliedRecursorChecks.refines {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names) (readback : Needs.Readback names)
    {before after tySame actual expected entries}
    (checks : SuppliedRecursorChecks tySame actual expected entries before after)
    {W G Δ σ context}
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeActual : Needs.TermScoping W Δ actual) (scopeExpected : Needs.TermScoping W Δ expected.ty)
    (scopeInput : ∀ entry ∈ entries, Needs.TermScoping W Δ entry.1.1 ∧
      Needs.TermScoping W Δ entry.1.2.rhs) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d _ _ _ => SuppliedCheckedAt world d σ after.en (localTypes context)
        tySame actual expected entries) := by
  cases checks with
  | same equal rules =>
    obtain ⟨world, wx, environment, locals, nodes, levels, wf,
      ghost, frame, hg, hf, invariant, hs, checked⟩ :=
      rules.refines core extension readback inv closed ambient hw telescope root below scopeInput
    exact ⟨world, wx, environment, locals, nodes, levels, wf,
      ghost, frame, hg, hf, invariant, hs, fun result positive => ⟨.inl equal, checked result positive⟩⟩
  | @checked middle next final level equal inference comparison rules =>
    obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, hw1,
      G1, Δ1, hg1, hf1, inv1, hx1, signature⟩ :=
      checker_checked_type_conversion core extension inference comparison inv closed hw root below scopeActual scopeExpected
    dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
    have head := signature () rfl
    have closed1 := wx1.closed closed hw1 inv1.world
    have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
    have growth1 : ReadingExtends before.en.t next.en.t before.en.env next.en.env := by
      refine ⟨arenaExtends_of_prefix nodes1, arenaExtends_of_prefix levels1, ?_⟩
      rw [env1]
      exact .refl _
    have telescope1 : LocalContextReads next.en.t next.en.env next.en.locals.val context := by
      rw [locals1]
      exact localContextReads_mono telescope growth1
    obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, hw2,
      G2, Δ2, hg2, hf2, inv2, hx2, checkedRules⟩ :=
      rules.refines core extension readback inv1 closed1 ambient hw1 telescope1 (root.mono hx1) below1
        (fun entry member => ⟨(scopeInput entry member).1.transport wx1.toWorldExtends closed hf1,
          (scopeInput entry member).2.transport wx1.toWorldExtends closed hf1⟩)
    dsimp only at wx2 env2 locals2 nodes2 levels2 hw2
    have growth2 : ReadingExtends next.en.t after.en.t next.en.env after.en.env := by
      refine ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, ?_⟩
      rw [env2]
      exact .refl _
    have wx2' : TermsWorldExtends W1 W2 next.en.t after.en.t before.en.env := by
      simpa only [env1] using wx2
    have growth2' : ReadingExtends next.en.t after.en.t before.en.env before.en.env :=
      ⟨growth2.nodes, growth2.levels, .refl _⟩
    refine ⟨W2, wx1.trans wx2' nodes1 levels1 growth2', env2.trans env1,
      locals2.trans locals1, nodes1.trans nodes2, levels1.trans levels2, hw2,
      G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, ?_⟩
    intro result positive
    exact ⟨.inr (head.transport wx2.toWorldExtends closed1 growth2 hf2), checkedRules result positive⟩

/-- The generated supplied-recursor checker establishes checked signature and rule conversions in its final extended world. -/
theorem check_supplied_recursor_refines {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names) (readback : Needs.Readback names)
    {before after tySame actual expected rhss generated same G Δ σ context}
    (h : inductive.check_supplied_recursor before tySame actual expected rhss generated same = ok (.Ok (), after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeActual : Needs.TermScoping W Δ actual) (scopeExpected : Needs.TermScoping W Δ expected.ty)
    (scopeInput : ∀ entry ∈ ((rhss.val.zip generated.val).zip same.val),
      Needs.TermScoping W Δ entry.1.1 ∧ Needs.TermScoping W Δ entry.1.2.rhs) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d _ _ _ => SuppliedCheckedAt world d σ after.en (localTypes context)
        tySame actual expected ((rhss.val.zip generated.val).zip same.val)) :=
  (check_supplied_recursor_spec h).refines core extension readback inv closed ambient hw telescope root below scopeActual scopeExpected scopeInput

end Kernel.Proof.Inductive
