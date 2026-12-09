import Layered.Session.Flush
import Layered.Check.InstallFrame

/-!
# The root flag and fingerprint caches across declaration checking

The checking passes inside `install` (dependency marking, string literal support, universe scope, uninterpreted expressions, the context capture) never write the root flag or the fingerprint caches; only `fingerprint_of` writes the caches, and keeps them valid. Each pass therefore carries the physical core (`CoreStep`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- `b` has the root flag and fingerprint caches of `a`. -/
def RootFp (b a : parse.Input) : Prop := b.root = a.root ∧ b.fingerprints = a.fingerprints

theorem RootFp.refl (a : parse.Input) : RootFp a a := ⟨rfl, rfl⟩

theorem RootFp.trans {a b c : parse.Input} (h₁ : RootFp c b) (h₂ : RootFp b a) : RootFp c a :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem string_literal_support_rootFp {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : RootFp self' self := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact RootFp.refl _)

theorem mark_dependency_rootFp {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self')) : RootFp self' self := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; exact RootFp.refl _)

theorem check_dependencies_loop_rootFp :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok res → RootFp res.2.1 self := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact RootFp.refl _ | exact string_literal_support_rootFp ‹_›)
    | (have h1 := ih _ _ _ h
       first
         | exact h1
         | exact h1.trans (string_literal_support_rootFp ‹_›))

theorem check_dependencies_for_loop_rootFp :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (owner : U32) (job : Bool) res,
      parse.Input.check_dependencies_for_loop_loop todo self owner job = Result.ok res → RootFp res.2.1 self := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self owner job res h
  unwind h using [string_literal_support_rootFp]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [RootFp, and_true])
    | (have h1 := ih _ _ _ _ _ h; clear_steps; simp_all only [RootFp, and_true])

theorem check_dependencies_loop_rootFp' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = Result.ok res) : RootFp res.2.1 self :=
  check_dependencies_loop_rootFp _ _ _ h

theorem check_dependencies_for_loop_rootFp' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {owner : U32} {job : Bool}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner job = Result.ok res) : RootFp res.2.1 self :=
  check_dependencies_for_loop_rootFp _ _ _ _ _ h

theorem check_dependencies_rootFp {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) : RootFp self' self := by
  unfold parse.Input.check_dependencies parse.Input.check_dependencies_for
    parse.Input.check_dependencies_loop parse.Input.check_dependencies_for_loop at h
  unwind h using [mark_dependency_rootFp, check_dependencies_loop_rootFp', check_dependencies_for_loop_rootFp']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [RootFp, and_true, not_true_eq_false])

theorem check_dependencies_for_rootFp {self self' : parse.Input} {e job_idx : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies_for self e job_idx = Result.ok (r, self')) : RootFp self' self := by
  unfold parse.Input.check_dependencies_for parse.Input.check_dependencies_for_loop at h
  unwind h using [check_dependencies_for_loop_rootFp']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [RootFp, and_true, not_true_eq_false])

theorem check_uninterpreted_expr_loop0_rootFp (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = Result.ok res →
      RootFp (litOut res) self := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h
  unwind h using [string_literal_support_rootFp, check_uninterpreted_expr_loop0_loop0_eq']
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [litOut, ueOut, RootFp, and_true])
    | (have h1 := ih _ _ _ _ h; clear_steps; simp_all only [litOut, ueOut, RootFp, and_true])

theorem check_uninterpreted_expr_rootFp {self self' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_uninterpreted_expr self root params scope rejects_unsafe = Result.ok (r, self')) :
    RootFp self' self := by
  unfold parse.Input.check_uninterpreted_expr at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact RootFp.refl _)
    | (cases Result.ok_injective h
       exact check_uninterpreted_expr_loop0_rootFp params scope root rejects_unsafe _ _ _ _ _ ‹_›)

theorem params_within_fast_rootFp {self self' : parse.Input} {root : U32}
    {params : Slice U32} {b : Bool}
    (h : parse.Input.params_within_fast self root params = Result.ok (b, self')) : RootFp self' self := by
  have hr := params_within_fast_frame h
  exact ⟨by rw [← hr]; rfl, by rw [← hr]; rfl⟩

theorem check_universe_scope_rootFp {self self' : parse.Input}
    {root : U32} {params : Slice U32} {nm : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_universe_scope self root params nm = Result.ok (r, self')) : RootFp self' self := by
  unfold parse.Input.check_universe_scope at h
  unwind h using [params_within_fast_rootFp, check_uninterpreted_expr_rootFp]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [RootFp, and_true])

theorem input_context_rootFp {inp out : parse.Input} {ctx : synthetic.Context}
    (h : parse.views.Input.context inp = Result.ok (ctx, out)) : RootFp out inp := by
  obtain ⟨shape, -⟩ := input_context_progress h
  exact ⟨by rw [shape], by rw [shape]⟩

/-! ### The core across a checking pass -/

/-- Every core of `a` carries over to `b` with the same rows and frames. -/
structure CoreStep (b a : parse.Input) : Prop where
  step : ∀ (rows : U32 → Option env.Decl) (k : Nat), InputCore a rows k → InputCore b rows k

theorem CoreStep.refl (a : parse.Input) : CoreStep a a := ⟨fun _ _ h => h⟩

theorem CoreStep.trans {a b c : parse.Input} (h₁ : CoreStep c b) (h₂ : CoreStep b a) : CoreStep c a :=
  ⟨fun rows k h => h₁.step rows k (h₂.step rows k h)⟩

/-- A pass that keeps the terms, environment, views, root flag and caches keeps the core. -/
theorem CoreStep.of_frames {a b : parse.Input} (hi : InputInstallCoreEq b a) (hr : RootFp b a) : CoreStep b a := by
  obtain ⟨ht, he, -, -, -, -, -, -, -, -, -, hv, -⟩ := hi
  exact ⟨fun _ _ hc => hc.congr he ht hv hr.1 hr.2⟩

theorem check_dependencies_coreStep {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) : CoreStep self' self :=
  .of_frames (check_dependencies_install_core h) (check_dependencies_rootFp h)

theorem check_dependencies_for_coreStep {self self' : parse.Input} {e job_idx : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies_for self e job_idx = Result.ok (r, self')) : CoreStep self' self :=
  .of_frames (check_dependencies_monotonic_install_core h) (check_dependencies_for_rootFp h)

theorem check_uninterpreted_expr_coreStep {self self' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_uninterpreted_expr self root params scope rejects_unsafe = Result.ok (r, self')) :
    CoreStep self' self :=
  .of_frames (check_uninterpreted_expr_install_core h) (check_uninterpreted_expr_rootFp h)

theorem check_universe_scope_coreStep {self self' : parse.Input}
    {root : U32} {params : Slice U32} {nm : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_universe_scope self root params nm = Result.ok (r, self')) : CoreStep self' self :=
  .of_frames (check_universe_scope_install_core h) (check_universe_scope_rootFp h)

/-- Computing a fingerprint writes only the caches, which stay valid. -/
theorem fingerprint_of_coreStep {self self' : parse.Input} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of self e = Result.ok (r, self')) : CoreStep self' self := by
  obtain ⟨hshape, hvalid⟩ := fingerprint_of_valid h
  refine ⟨fun rows k hc => ?_⟩
  have hfp := (hvalid hc.fingerprints).1
  have he : self'.env = self.env := by rw [hshape]
  have ht : self'.t = self.t := by rw [hshape]
  have hv : self'.views = self.views := by rw [hshape]
  have hr : self'.root = self.root := by rw [hshape]
  have hu : InputUnpacked self' := by
    have h7 := hc.unpacked
    unfold InputUnpacked at h7 ⊢
    rw [he, ht]
    exact h7
  obtain ⟨h1, h2, h3, h4, h5, h6, -, hvi, -⟩ := hc
  exact ⟨by rw [he]; exact h1, by rw [he]; exact h2, by rw [he]; exact h3, by rw [ht]; exact h4,
    by rw [ht]; exact h5, by rw [ht]; exact h6, hu, hvi.congr hv hr, hfp⟩

/-- Capturing the context writes only the cached context fields. -/
theorem input_context_coreStep {inp out : parse.Input} {ctx : synthetic.Context}
    (h : parse.views.Input.context inp = Result.ok (ctx, out)) : CoreStep out inp := by
  obtain ⟨ht, he, -, -, ho, -⟩ := input_context_frame h
  obtain ⟨-, -, -, -, hv, -⟩ := ho
  have hr := input_context_rootFp h
  exact ⟨fun _ _ hc => hc.congr he ht hv hr.1 hr.2⟩

theorem CoreStep.of_fields {a b : parse.Input} (he : b.env = a.env) (ht : b.t = a.t) (hv : b.views = a.views)
    (hr : b.root = a.root) (hf : b.fingerprints = a.fingerprints) : CoreStep b a :=
  ⟨fun _ _ hc => hc.congr he ht hv hr hf⟩

open Lean Meta in
/-- The input a record update starts from: for `{ x with … }`, elaborated as `parse.Input.mk` applied to the kept
fields `x.f`, the input `x`; otherwise the input itself. -/
partial def inputBase (e : Expr) : MetaM Expr := do
  let e ← whnfR (← instantiateMVars e).consumeMData
  if e.isAppOf ``parse.Input.mk then
    for arg in e.getAppArgs do
      match arg with
      | .proj ``parse.Input _ x => return ← inputBase x
      | _ =>
        if arg.getAppNumArgs == 1 then
          if let some n := arg.getAppFn.constName? then
            if n.getPrefix == ``parse.Input then return ← inputBase arg.appArg!
  return e

open Lean Meta in
/-- Whether two inputs agree up to reducible unfolding. -/
def sameInput (a b : Expr) : MetaM Bool := withReducible (isDefEq a b)

open Lean Meta in
/-- A core of `x` gives a core of `a` when the two inputs have the same core fields up to definitional unfolding. -/
def coreCongr? (a : Expr) (c : LocalDecl) : MetaM (Option Expr) := do
  let cty := (← instantiateMVars c.type).consumeMData
  let x := cty.getArg! 0
  let s ← saveState
  try
    let refl (f : Name) : MetaM Expr := mkEqRefl (mkApp (mkConst f) a)
    let pf ← mkAppOptM ``InputCore.congr #[some x, some a, some (cty.getArg! 1), some (cty.getArg! 2), some c.toExpr,
      some (← refl ``parse.Input.env), some (← refl ``parse.Input.t), some (← refl ``parse.Input.views),
      some (← refl ``parse.Input.root), some (← refl ``parse.Input.fingerprints)]
    return some pf
  catch _ =>
    s.restore
    return none

open Lean Elab Tactic Meta in
/-- Forward-chain the recorded `CoreStep b a` facts from the core hypotheses `InputCore a rows k`. When no core
hypothesis is about `a` itself, one about an input with the same base serves if the two agree on the core fields. -/
elab "core_chain" : tactic => do
  for _ in [0:32] do
    let found ← withMainContext do
      let lctx ← getLCtx
      let mut steps : Array LocalDecl := #[]
      let mut cores : Array LocalDecl := #[]
      for ld in lctx do
        if ld.isImplementationDetail then continue
        let ty := (← instantiateMVars ld.type).consumeMData
        if ty.isAppOfArity ``CoreStep 2 then steps := steps.push ld
        else if ty.isAppOfArity ``InputCore 3 then cores := cores.push ld
      let present (ty : Expr) : MetaM Bool := do
        for c2 in cores do
          if ← withReducible (isDefEq (← instantiateMVars c2.type).consumeMData ty) then return true
        return false
      let mut result : Option Expr := none
      for st in steps do
        if result.isSome then break
        let sty := (← instantiateMVars st.type).consumeMData
        for c in cores do
          if result.isSome then break
          let cty := (← instantiateMVars c.type).consumeMData
          if ← sameInput (cty.getArg! 0) (sty.getArg! 1) then
            let newTy := mkApp3 cty.getAppFn (sty.getArg! 0) (cty.getArg! 1) (cty.getArg! 2)
            unless ← present newTy do
              result := some (← mkAppM ``CoreStep.step #[st.toExpr, cty.getArg! 1, cty.getArg! 2, c.toExpr])
      for st in steps do
        if result.isSome then break
        let a := (← instantiateMVars st.type).consumeMData.getArg! 1
        let mut sourced := false
        for c in cores do
          if ← sameInput ((← instantiateMVars c.type).consumeMData.getArg! 0) a then sourced := true
        unless sourced do
          let b ← inputBase a
          for c in cores do
            if result.isSome then break
            let x := (← instantiateMVars c.type).consumeMData.getArg! 0
            if (← sameInput x b) || (← sameInput (← inputBase x) b) then
              if let some pf ← coreCongr? a c then
                unless ← present (← inferType pf) do result := some pf
      return result
    match found with
    | none => return
    | some pf =>
      let g ← getMainGoal
      let g ← g.assert `hcore (← inferType pf) pf
      let (_, g) ← g.intro1P
      replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- Close `∃ rows', InputCore X rows' k` from a core hypothesis whose input has the same core fields as `X`. -/
elab "core_close" : tactic => withMainContext do
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let ty := (← instantiateMVars ld.type).consumeMData
    if ty.isAppOfArity ``InputCore 3 then
      let s ← saveState
      try
        let hs ← Term.exprToSyntax ld.toExpr
        Term.withoutErrToSorry (evalTactic (← `(tactic| exact ⟨_, InputCore.congr $hs rfl rfl rfl rfl rfl⟩)))
        return
      catch _ => s.restore
  throwError "core_close: no core hypothesis matches the goal"

end Layered.Session
