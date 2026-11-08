import Proof.Inductive.CheckerInfer
import Proof.Inductive.CheckerSort
import Proof.Inductive.ReadbackTransport

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

/-- Full inference checks either an arbitrary term or a term required to be a type. -/
inductive CheckKind where
  | term
  | sort

/-- A successful generated checker call, retaining its returned type or universe handle. -/
inductive CheckCall : CheckKind → check.Checker → U32 → check.Checker → Prop
  | term {before after input type} : check.Checker.infer before input true = ok (.Ok type, after) →
      CheckCall .term before input after
  | sort {before after input level} : check.Checker.infer_sort before input true = ok (.Ok level, after) →
      CheckCall .sort before input after

/-- Full typing evidence, together with the exact inferred-type read-back or the exposed sort's structural universe. -/
def CheckEvidence (W : World) (Δ : Ctx) (σ : CEnv) (terms : term.Terms)
    (environment : env.Environment) (locals : U32 → Option ConLeche.Expr) : CheckKind × U32 → Prop
  | (.term, input) => ∃ code type expr,
      InferD W Δ .full σ input code ∧ ExprReads terms environment locals type expr ∧
      CodeReadback W terms environment locals Δ code expr
  | (.sort, input) => ∃ code level index,
      InferD W Δ .full σ input code ∧ WhnfD W Δ code (.sort (fun φ => level.eval φ)) ∧
      LevelReads environment.name_keys terms.u.levels index level

/-- Full checking evidence persists under term allocation and frame growth. -/
theorem CheckEvidence.transport {W W' Δ Δ' σ terms terms' environment environment' locals entry}
    (checked : CheckEvidence W Δ σ terms environment locals entry)
    (world : WorldExtends W W') (closed : W.Closed)
    (growth : ReadingExtends terms terms' environment environment') (frame : FrameGrows Δ Δ') :
    CheckEvidence W' Δ' σ terms' environment' locals entry := by
  rcases entry with ⟨kind, input⟩
  cases kind with
  | term =>
    obtain ⟨code, type, expr, typing, reading, reification⟩ := checked
    exact ⟨code, type, expr, world.derives closed (typing.locals_mono frame.extends_),
      reading.mono growth, reification.transport world closed growth frame⟩
  | sort =>
    obtain ⟨code, level, index, typing, reduction, reading⟩ := checked
    exact ⟨code, level, index, world.derives closed (typing.locals_mono frame.extends_),
      world.derives closed (reduction.locals_mono frame.extends_), reading.mono growth.names growth.levels⟩

/-- A single successful checker call establishes full evidence in its extended world and preserves the term telescope. -/
theorem CheckCall.refines {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (gate : Needs.NativeTermsFrame) (readback : Needs.Readback names)
    {kind before after input} (call : CheckCall kind before input after)
    {W G Δ σ context}
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : Needs.TermScoping W Δ input) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world frame _ _ _ => CheckEvidence world frame σ after.en.t after.en.env
        (localTypes context) (kind, input)) := by
  cases call with
  | @term _ _ _ type inference =>
    obtain ⟨world, wx, environment, locals, nodes, levels, carry, wf,
      ghost, frame, hg, hf, invariant, hs, checked⟩ :=
      checker_infer_spec core readback inference inv closed ambient hw telescope root below scopeInput
        type rfl
    obtain ⟨code, expr, typing, reading, reification⟩ := checked
    intro _ _
    exact ⟨world, wx, environment, locals, nodes, levels, carry, wf,
      ghost, frame, hg, hf, invariant, hs, ⟨code, type, expr, typing, reading, reification⟩⟩
  | @sort _ _ _ level inference =>
    obtain ⟨world, wx, environment, locals, nodes, levels, carry, wf,
      ghost, frame, hg, hf, invariant, hs, checked⟩ :=
      checker_infer_sort_spec core gate inference inv closed hw root below scopeInput level rfl
    obtain ⟨code, value, typing, reduction, reading⟩ := checked
    intro _ _
    exact ⟨world, wx, environment, locals, nodes, levels, carry, wf,
      ghost, frame, hg, hf, invariant, hs, ⟨code, value, level, typing, reduction, reading⟩⟩

/-- Ordered full term and sort checks, with each call consuming the preceding call's actual checker state. -/
inductive CheckSequence : check.Checker → List (CheckKind × U32) → check.Checker → Prop
  | nil {checker} : CheckSequence checker [] checker
  | cons {kind input before middle after rest} : CheckCall kind before input middle →
      CheckSequence middle rest after → CheckSequence before ((kind, input) :: rest) after

/-- A successful sequence establishes every requested check in the final world; earlier type read-backs and universes survive all subsequent calls. -/
theorem CheckSequence.refines {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (gate : Needs.NativeTermsFrame) (readback : Needs.Readback names)
    {before after entries} (checks : CheckSequence before entries after)
    {W G Δ σ context}
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : ∀ entry ∈ entries, Needs.TermScoping W Δ entry.2) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d _ _ _ => List.Forall
        (CheckEvidence world d σ after.en.t after.en.env (localTypes context)) entries) := by
  induction checks generalizing W G Δ with
  | nil =>
    intro _ _
    exact ⟨W, .refl _ _ _, rfl, rfl, List.prefix_refl _, List.prefix_refl _,
      Needs.StoreInvariantPreserved.of_storage rfl rfl, hw,
      G, Δ, .refl _ _, .refl _, inv, .refl _, trivial⟩
  | @cons kind input start middle final rest call tail ih =>
    obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, carry1, hw1,
      G1, Δ1, hg1, hf1, inv1, hx1, checked⟩ :=
      call.refines core gate readback inv closed ambient hw telescope root below
        (scopeInput (kind, input) (by simp)) () rfl
    dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
    have head := checked
    have closed1 := wx1.closed closed hw1 inv1.world
    have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
    have growth1 : ReadingExtends start.en.t middle.en.t start.en.env middle.en.env := by
      refine ⟨arenaExtends_of_prefix nodes1, arenaExtends_of_prefix levels1, ?_⟩
      rw [env1]
      exact .refl _
    have telescope1 : LocalContextReads middle.en.t middle.en.env middle.en.locals.val context := by
      rw [locals1]
      exact localContextReads_mono telescope growth1
    obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, carry2, hw2,
      G2, Δ2, hg2, hf2, inv2, hx2, checkedTail⟩ :=
      ih inv1 closed1 hw1 telescope1 (root.mono hx1) below1
        (fun entry member => (scopeInput entry (by simp [member])).transport wx1.toWorldExtends closed hf1)
        () rfl
    dsimp only at wx2 env2 locals2 nodes2 levels2 hw2
    have growth2 : ReadingExtends middle.en.t final.en.t middle.en.env final.en.env := by
      refine ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, ?_⟩
      rw [env2]
      exact .refl _
    have wx2' : TermsWorldExtends W1 W2 middle.en.t final.en.t start.en.env := by
      simpa only [env1] using wx2
    have growth2' : ReadingExtends middle.en.t final.en.t start.en.env start.en.env :=
      ⟨growth2.nodes, growth2.levels, .refl _⟩
    intro result positive
    refine ⟨W2, wx1.trans wx2' nodes1 levels1 growth2', env2.trans env1,
      locals2.trans locals1, nodes1.trans nodes2, levels1.trans levels2, carry1.trans carry2 locals1, hw2,
      G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, ?_⟩
    show List.Forall _ ((kind, input) :: rest)
    rw [List.forall_cons]
    exact ⟨head.transport wx2.toWorldExtends closed1 growth2 hf2, checkedTail⟩

end Kernel.Proof.Inductive
