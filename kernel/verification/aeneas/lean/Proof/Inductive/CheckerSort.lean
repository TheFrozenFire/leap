import Proof.Inductive.CheckerDefeq
import Proof.Inductive.ExportLevel

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- Universe export returns the exact structural input level and preserves the evaluator frame and both invariants. The universe-copy result is proved from the generated body; arena and evaluator preservation use the common evaluator supplement. -/
theorem checker_export_level {W names}
    (extension : Needs.EnginePostTermsExtend names)
    {before after : nbe.Engine} {level result value G Δ locals}
    (h : nbe.Engine.export_level before level = ok (result, after))
    (inv : Inv W G Δ names before) (hw : Terms.TermsWF before.t before.env locals)
    (reading : LevelReads before.env.name_keys before.s.u.levels level value) :
    CheckerPost W names G Δ before (.Ok result, after) locals
      (fun _ _ _ _ index => LevelReads after.env.name_keys after.t.u.levels index value) := by
  obtain ⟨frame, _, _, levelRead⟩ := export_level_terms_spec locals _ _ _ _ _ hw reading h
  have environment := congrArg nbe.Engine.env frame
  dsimp only at environment
  obtain ⟨world, wx, env, context, nodes, levels, wf,
    ghost, current, hg, hf, invariant, hs, _⟩ :=
    extension.frame W G Δ before (.Ok result, after) locals inv hw (.exportLevel h)
  refine ⟨world, wx, env, context, nodes, levels, wf,
    ghost, current, hg, hf, invariant, hs, ?_⟩
  intro index positive
  cases positive
  simpa only [environment] using levelRead

/-- Successful sort inference fully retains the requested inference grade, a weak-head derivation exposing its inferred sort, and the returned structural universe reading in the final world and frame. Each of inference, sort exposure and universe export may extend the term world. -/
theorem checker_infer_sort_spec {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names)
    {before after : check.Checker} {e checking result G Δ σ locals}
    (h : check.Checker.infer_sort before e checking = ok (.Ok result, after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (hw : Terms.TermsWF before.en.t before.en.env locals)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : Needs.TermScoping W Δ e) :
    CheckerPost W names G Δ before.en (.Ok result, after.en) locals
      (fun world d _ _ index => ∃ code level,
        InferD world d (if checking then .full else .io) σ e code ∧
        WhnfD world d code (.sort (fun φ => level.eval φ)) ∧
        LevelReads after.en.env.name_keys after.en.t.u.levels index level) := by
  unfold check.Checker.infer_sort at h
  obtain ⟨⟨inferredResult, inferred⟩, inferCall, h⟩ := bind_eq_ok h
  cases inferredResult with
  | Err error => simp at h
  | Ok handle =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨sortResult, sorted⟩, sortCall, h⟩ := bind_eq_ok h
    obtain ⟨mapped, mapCall, h⟩ := bind_eq_ok h
    cases sortResult with
    | Err error =>
      simp only [Aeneas.Std.core.result.Result.map_err] at mapCall
      obtain ⟨error', _, mapCall⟩ := bind_eq_ok mapCall
      cases Result.ok_injective mapCall
      simp at h
    | Ok storeLevel =>
      simp only [Aeneas.Std.core.result.Result.map_err, bind_ok] at mapCall
      cases Result.ok_injective mapCall
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨exportedResult, exported⟩, exportCall, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, hw1,
        G1, Δ1, hg1, hf1, inv1, hx1, inferredCode⟩ :=
        checker_infer_term_terms (core W) extension inferCall inv hw root below scopeInput.bound
      dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
      obtain ⟨code, codeRead, codeScope, usable, typing⟩ := inferredCode handle rfl
      have origin := hf1.usable (checker_term_origin inv e)
      have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
      have codeBelow : code.Below Δ1.depth := codeScope _ below1
      have codeUsable : G1.UsableVal Δ1 handle := usable _ origin
      have typing1 : InferD W1 Δ1 (if checking then .full else .io) σ e code :=
        wx1.toWorldExtends.derives closed (typing.here inv1.current origin)
      have closed1 := wx1.closed closed hw1 inv1.world
      have sortPost := Needs.sort_level (core W1) inferred handle _ sortCall
        G1 Δ1 code inv1 codeRead codeBelow codeUsable
      obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, hw2,
        G2, Δ2, hg2, hf2, inv2, hx2, sortLevel⟩ :=
        extension.strengthen W1 G1 Δ1 inferred _ locals _ inv1 hw1 (.sortLevel sortCall) sortPost
      dsimp only at wx2 env2 locals2 nodes2 levels2 hw2
      obtain ⟨value, levelRead, reduction⟩ := sortLevel storeLevel rfl
      obtain ⟨level, structuralRead, valueEq⟩ := levelRead
      have typing2 : InferD W2 Δ2 (if checking then .full else .io) σ e code :=
        wx2.toWorldExtends.derives closed1 (typing1.locals_mono hf2.extends_)
      have reduction2 : WhnfD W2 Δ2 code (.sort (fun φ => level.eval φ)) := by
        rw [← valueEq]
        exact wx2.toWorldExtends.derives closed1
          (reduction.here inv2.current (hf2.usable codeUsable))
      have closed2 := wx2.closed closed1 hw2 inv2.world
      obtain ⟨W3, wx3, env3, locals3, nodes3, levels3, hw3,
        G3, Δ3, hg3, hf3, inv3, hx3, exportedLevel⟩ :=
        checker_export_level extension exportCall inv2 hw2
          (by simpa only [inv2.world.nameKeys] using structuralRead)
      dsimp only at wx3 env3 locals3 nodes3 levels3 hw3
      have wx2' : TermsWorldExtends W1 W2 inferred.t sorted.t before.en.env := by
        simpa only [env1] using wx2
      have growth2 : ReadingExtends inferred.t sorted.t before.en.env before.en.env :=
        ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, .refl _⟩
      have both := wx1.trans wx2' nodes1 levels1 growth2
      have wx3' : TermsWorldExtends W2 W3 sorted.t exported.t before.en.env := by
        simpa only [env2, env1] using wx3
      have growth3 : ReadingExtends sorted.t exported.t before.en.env before.en.env :=
        ⟨arenaExtends_of_prefix nodes3, arenaExtends_of_prefix levels3, .refl _⟩
      refine ⟨W3, both.trans wx3' (nodes1.trans nodes2) (levels1.trans levels2) growth3,
        env3.trans (env2.trans env1), locals3.trans (locals2.trans locals1),
        (nodes1.trans nodes2).trans nodes3, (levels1.trans levels2).trans levels3, hw3,
        G3, Δ3, (hg1.trans hg2 hx1).trans hg3 (hx1.trans hx2),
        (hf1.trans hf2).trans hf3, inv3, (hx1.trans hx2).trans hx3, ?_⟩
      intro index positive
      exact ⟨code, level,
        wx3.toWorldExtends.derives closed2 (typing2.locals_mono hf3.extends_),
        wx3.toWorldExtends.derives closed2 (reduction2.locals_mono hf3.extends_),
        exportedLevel index positive⟩

end Kernel.Proof.Inductive
