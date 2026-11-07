import Proof.Inductive.CheckerSort
import Proof.Inductive.CheckingEvidence
import Proof.Nbe.LevelPrimitives

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- The generated sort-zero test classifies its actual weak-head code witness. Its negative verdict includes all non-sort codes and sorts whose level is nonzero at some valuation. Both directions for sort levels use the level package's exact zero-test premise. -/
theorem checker_is_sort_zero_spec {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names)
    (exactZero : ∀ world, Needs.ExactZeroTest world names)
    {before after : nbe.Engine} {handle verdict code G Δ locals}
    (h : nbe.Engine.is_sort_zero before handle = ok (.Ok verdict, after))
    (inv : Inv W G Δ names before) (closed : W.Closed)
    (hw : Terms.TermsWF before.t before.env locals)
    (reading : ReadsVal (Rd.ofEngine names before) handle code)
    (below : code.Below Δ.depth) (usable : G.UsableVal Δ handle) :
    CheckerPost W names G Δ before (.Ok verdict, after) locals
      (fun world current _ _ answer => ∃ normal,
        WhnfD world current code normal ∧ SortZeroWitness normal answer) := by
  unfold nbe.Engine.is_sort_zero at h
  obtain ⟨⟨result, normalized⟩, whnfCall, h⟩ := bind_eq_ok h
  have normalizedPost := Needs.whnf (core W) before handle _ whnfCall G Δ code inv reading below usable
  obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, hw1,
    G1, Δ1, hg1, hf1, inv1, hx1, normalCode⟩ :=
    extension.strengthen W G Δ before _ locals _ inv hw (.whnf whnfCall) normalizedPost
  dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
  cases result with
  | Err error => simp at h
  | Ok normalHandle =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨normal, normalRead, _, _, reduction⟩ := normalCode normalHandle rfl
    have whnf1 : WhnfD W1 Δ1 code normal :=
      wx1.toWorldExtends.derives closed (reduction.here inv1.current (hf1.usable usable))
    cases normalRead with
    | sort slot levelRead =>
      obtain ⟨view, viewCall, valueCall⟩ := engine_view_val slot
      rw [viewCall, bind_ok, valueCall, bind_ok] at h
      obtain ⟨⟨answer, equalized⟩, levelCall, h⟩ := bind_eq_ok h
      have zero := exactZero W1 normalized _ answer equalized G1 Δ1 _ inv1 levelRead levelCall
      have valuationZero {u : Lvl} : (∀ valuation, u valuation = 0) ↔ u = Lvl.zero := by
        simp only [funext_iff, Lvl.zero]
      have zeroEq := zero.trans valuationZero
      have state := level_eq_state levelCall
      have termsEq : equalized.t = normalized.t := by simpa only using congrArg nbe.Engine.t state
      have environmentEq : equalized.env = normalized.env := by simpa only using congrArg nbe.Engine.env state
      have localsEq : equalized.locals = normalized.locals := by simpa only using congrArg nbe.Engine.locals state
      obtain ⟨G2, Δ2, hg2, hf2, inv2, hx2, _⟩ := levelEq_spec inv1 levelRead
        ⟨.zero, inv1.store.universes.zero_reads, rfl⟩ levelCall
      have finalPost : CheckerPost W names G Δ before (.Ok answer, equalized) locals
          (fun world current _ _ answer => ∃ normal,
            WhnfD world current code normal ∧ SortZeroWitness normal answer) := by
        refine ⟨W1, ?_, environmentEq.trans env1, localsEq.trans locals1, ?_, ?_, ?_,
          G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, ?_⟩
        · simpa only [termsEq] using wx1
        · simpa only [termsEq] using nodes1
        · simpa only [termsEq] using levels1
        · simpa only [termsEq, environmentEq] using hw1
        · intro result success
          cases success
          exact ⟨_, whnf1.locals_mono hf2.extends_, zeroEq⟩
      cases answer <;> cases Result.ok_injective h <;> exact finalPost
    | neutral slot | lam slot | pi slot | lamType slot | nat slot | str slot | unused slot =>
      obtain ⟨view, viewCall, valueCall⟩ := engine_view_val slot
      rw [viewCall, bind_ok, valueCall, bind_ok] at h
      cases Result.ok_injective h
      exact ⟨W1, wx1, env1, locals1, nodes1, levels1, hw1,
        G1, Δ1, hg1, hf1, inv1, hx1, by intro result success; cases success; exact ⟨_, whnf1, rfl⟩⟩

/-- The term-level proposition checker retains infer-only typing and the actual weak-head witness for either verdict. Inference and normalization may append terms, and the final world and engine preserve the term-storage and evaluator invariants. -/
theorem checker_is_prop_spec {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names)
    (exactZero : ∀ world, Needs.ExactZeroTest world names)
    {before after : check.Checker} {e verdict G Δ σ locals}
    (h : check.Checker.is_prop before e = ok (.Ok verdict, after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (hw : Terms.TermsWF before.en.t before.en.env locals)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : Needs.TermScoping W Δ e) :
    CheckerPost W names G Δ before.en (.Ok verdict, after.en) locals
      (fun world current _ _ answer => ∃ inferred normal,
        InferD world current .io σ e inferred ∧ WhnfD world current inferred normal ∧
          SortZeroWitness normal answer) := by
  unfold check.Checker.is_prop at h
  obtain ⟨⟨result, inferred⟩, inferCall, h⟩ := bind_eq_ok h
  cases result with
  | Err error => simp at h
  | Ok handle =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨testResult, tested⟩, testCall, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, hw1,
      G1, Δ1, hg1, hf1, inv1, hx1, inferredCode⟩ :=
      checker_infer_term_terms (core W) extension inferCall inv hw root below scopeInput.bound
    dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
    obtain ⟨code, codeRead, codeScope, codeUsable, typing⟩ := inferredCode handle rfl
    have origin := hf1.usable (checker_term_origin inv e)
    have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
    have codeBelow : code.Below Δ1.depth := codeScope _ below1
    have usable : G1.UsableVal Δ1 handle := codeUsable _ origin
    have typing1 : InferD W1 Δ1 .io σ e code :=
      wx1.toWorldExtends.derives closed (typing.here inv1.current origin)
    have closed1 := wx1.closed closed hw1 inv1.world
    obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, hw2,
      G2, Δ2, hg2, hf2, inv2, hx2, testedCode⟩ :=
      checker_is_sort_zero_spec core extension exactZero testCall inv1 closed1 hw1 codeRead codeBelow usable
    dsimp only at wx2 env2 locals2 nodes2 levels2 hw2
    have wx2' : TermsWorldExtends W1 W2 inferred.t tested.t before.en.env := by
      simpa only [env1] using wx2
    have growth2 : ReadingExtends inferred.t tested.t before.en.env before.en.env :=
      ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, .refl _⟩
    refine ⟨W2, wx1.trans wx2' nodes1 levels1 growth2,
      env2.trans env1, locals2.trans locals1, nodes1.trans nodes2, levels1.trans levels2, hw2,
      G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, ?_⟩
    intro result success
    obtain ⟨normal, reduction, verdictTest⟩ := testedCode result success
    exact ⟨code, normal, wx2.toWorldExtends.derives closed1 (typing1.locals_mono hf2.extends_),
      reduction, verdictTest⟩

/-- A successful proposition check enters the mathematical checking phase directly from its actual inference and weak-head witness. Active-input scoping is a separate semantic premise; inactive retained locals use the total ambient assignment only for store preservation. -/
theorem checker_is_prop_interpretation {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names)
    (exactZero : ∀ world, Needs.ExactZeroTest world names)
    {before after : check.Checker} {e verdict G Δ context active expr}
    (h : check.Checker.is_prop before e = ok (.Ok verdict, after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT (.mk id []))
    (depth : Δ.depth = 0) (scopeInput : Needs.TermScoping W Δ e)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (activeTypes : ∀ binder ∈ active, context[binder.id]? = some ⟨binder.type, none⟩)
    (support : LocalSupport (active.map Local.id) expr)
    (reading : ExprReads before.en.t before.en.env (localTypes context) e expr) :
    (Checking.interpretation before.en.env Δ.params).isProp active expr verdict := by
  obtain ⟨W', growth, environment, locals, nodes, levels, hw',
    G', Δ', _, frame, invariant, _, checked⟩ :=
    checker_is_prop_spec core extension exactZero h inv closed hw root (by trivial) scopeInput
  dsimp only at growth environment locals nodes levels hw'
  have readings : ReadingExtends before.en.t after.en.t before.en.env after.en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  have telescope' : LocalContextReads after.en.t after.en.env after.en.locals.val context := by
    rw [locals]
    exact localContextReads_mono telescope readings
  let realization := CodeCheckingFrame.ofInv invariant (frame.depth.trans depth) rfl telescope' activeTypes
  obtain ⟨inferred, normal, typing, reduction, classification⟩ := checked verdict rfl
  have accepted := realization.isProp support (reading.mono readings) typing reduction classification
  simpa only [environment, frame.extends_.params] using accepted

end Kernel.Proof.Inductive
