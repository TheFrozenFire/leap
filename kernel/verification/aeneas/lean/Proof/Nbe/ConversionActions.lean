import Proof.Nbe.Cold

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem dispatchBind {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Aeneas.Std.bind x f = Aeneas.Std.bind x g :=
  congrArg (fun k => Aeneas.Std.bind x k) (funext h)

open Lean Meta in
private partial def dispatchWhnf (e : Expr) : MetaM Expr := do
  let e ← withReducible (whnf e)
  if e.isAppOf ``Aeneas.Std.uncurry then
    if let some e' ← unfoldDefinition? e true then return ← dispatchWhnf e'
  return e

open Lean Elab Tactic Meta in
elab "dispatch_bind_congr" : tactic => withMainContext do
  let ty ← getMainTarget
  let_expr Eq _ lhs rhs := ty | throwError "expected equality"
  let lhs ← dispatchWhnf lhs
  let rhs ← dispatchWhnf rhs
  let heads := [``Aeneas.Std.bind, ``Bind.bind]
  unless heads.contains lhs.getAppFn.constName! && heads.contains rhs.getAppFn.constName! do
    throwError "expected two binds"
  evalTactic (← `(tactic| apply dispatchBind))
  let (v, g) ← (← getMainGoal).intro1
  let rec splitData (fuel : Nat) (g : MVarId) (v : FVarId) : TacticM (List MVarId) := do
    let n + 1 := fuel | pure [g]
    let t ← g.withContext do whnf (← inferType (.fvar v))
    if [``Prod, ``Sum, ``Bool, ``Option, ``core.result.Result].contains t.getAppFn.constName! then
      let cs ← g.cases v
      cs.toList.flatMapM fun c =>
        c.fields.foldlM (fun gs field => gs.flatMapM fun g => splitData n g field.fvarId!) [c.mvarId]
    else pure [g]
  replaceMainGoal (← splitData 8 g v)

open Lean Elab Tactic Meta in
elab "abstract_dispatch_callbacks" "[" es:term,* "]" : tactic => withMainContext do
  let args ← es.getElems.mapM fun stx => do
    let e ← Term.elabTerm stx none
    let e ← withReducible (whnf e)
    pure ({ expr := e } : GeneralizeArg)
  let (_, g) ← (← getMainGoal).generalize args .reducible
  replaceMainGoal [g]

open Lean Meta in
private partial def dispatchHeadStep (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← dispatchWhnf e
  if e.isAppOfArity ``Aeneas.Std.bind 4 then
    let args := e.getAppArgs
    let x ← dispatchWhnf args[2]!
    let f := args[3]!
    if x.isAppOf ``Result.ok then
      let p ← mkAppM ``bind_ok #[x.getAppArgs.back!, f]
      let some (_, _, rhs) ← matchEq? (← inferType p) | return none
      return some (rhs, p)
    if x.isAppOfArity ``Aeneas.Std.bind 4 then
      let a := x.getAppArgs
      let p ← mkAppM ``Aeneas.Std.bind_assoc #[a[2]!, a[3]!, f]
      let some (_, _, rhs) ← matchEq? (← inferType p) | return none
      return some (rhs, p)
    if let some (_x', hx) ← dispatchHeadStep x then
      let tx ← inferType x
      let fn ← withLocalDeclD `z tx fun z => mkLambdaFVars #[z] (mkAppN e.getAppFn #[args[0]!, args[1]!, z, f])
      let p ← mkCongrArg fn hx
      let some (_, _, rhs) ← matchEq? (← inferType p) | return none
      return some (rhs, p)
  if e.isAppOf ``ite && e.getAppNumArgs ≥ 5 then
    let args := e.getAppArgs
    let d ← withTransparency .all (whnf args[2]!)
    let p? ← if d.isAppOfArity ``Decidable.intro 3 then do
        let verdict ← withTransparency .all (whnf d.getAppArgs[1]!)
        if verdict.isConstOf ``Bool.true then
          pure (some (← mkAppOptM ``ite_eq_left #[some args[1]!, some args[2]!, some d.getAppArgs.back!,
            some args[0]!, some args[3]!, some args[4]!]))
        else if verdict.isConstOf ``Bool.false then
          pure (some (← mkAppOptM ``ite_eq_right #[some args[1]!, some args[2]!, some d.getAppArgs.back!,
            some args[0]!, some args[3]!, some args[4]!]))
        else pure none
      else pure none
    if let some p := p? then
      let mut p := p
      for a in args[5:] do p ← mkCongrFun p a
      let some (_, lhs, rhs) ← matchEq? (← inferType p) | return none
      unless ← isDefEq lhs e do return none
      return some (← instantiateMVars rhs, ← instantiateMVars p)
  return none

open Lean Elab Tactic Meta in
elab "dispatch_head_step" : tactic => withMainContext do
  let g ← getMainGoal
  let_expr Eq _ lhs rhs := (← g.getType) | throwError "expected equality"
  let lhs' ← dispatchWhnf lhs
  let rhs' ← dispatchWhnf rhs
  let (lhs', lp) ← match ← dispatchHeadStep lhs' with
    | some r => pure r
    | none => pure (lhs', ← mkEqRefl lhs')
  let (rhs', rp) ← match ← dispatchHeadStep rhs' with
    | some r => pure r
    | none => pure (rhs', ← mkEqRefl rhs')
  if lhs' == lhs && rhs' == rhs then throwError "no head reduction"
  let next ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs' rhs')
  g.assign (← mkEqTrans lp (← mkEqTrans next (← mkEqSymm rp)))
  replaceMainGoal [next.mvarId!]

/-- A conversion action either continues with a grown engine or returns a certified step. -/
abbrev ConvAction := nbe.Engine → nbe.V → nbe.V →
  Result (Sum nbe.Engine (core.result.Result nbe.Step nbe.Failure × nbe.Engine))

def actionOut : Sum nbe.Engine (core.result.Result nbe.Step nbe.Failure × nbe.Engine) →
    core.result.Result nbe.Step nbe.Failure × nbe.Engine
  | .inl en => (.Ok (.Done false), en)
  | .inr out => out

/-- A continuing action preserves the original comparison's readings, scope and origin. -/
def ActionContract (W : World) (names : verified_arena.Arena env.NameKey) (f : ConvAction) : Prop :=
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y →
      EnginePost W names G Δ self (actionOut out)
        (ConvStepOut W (fun d => a.Below d ∧ b.Below d) (G.pairOrigin x y) a b)

/-- A dispatcher tries its next action after an inconclusive result. -/
noncomputable def afterAction (f : ConvAction)
    (next : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine))
    (self : nbe.Engine) (x y : nbe.V) := do
  let result ← f self x y
  match result with
  | .inl en => next en x y
  | .inr out => ok out

/-- A certified action composes with the remaining comparison dispatcher. -/
theorem afterAction_spec {W names f next}
    (hf : ActionContract W names f) (hn : ConvStepContract W names next) :
    ConvStepContract W names (afterAction f next) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold afterAction at hc
  obtain ⟨result, hcall, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hf self x y result hcall G Δ a b hi hx hy hba hbb hux huy
  cases result with
  | inr result =>
    cases Result.ok_injective hc
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩
  | inl en =>
    exact convStep_prepend hx hy hg1 hf1 hs1
      (hn en x y out hc G1 Δ1 a b hi1 (hx.mono hs1.toStoreExtends) (hy.mono hs1.toStoreExtends)
        (by rw [hf1.depth]; exact hba) (by rw [hf1.depth]; exact hbb)
        (hg1.usableVal hf1 hx hux) (hg1.usableVal hf1 hy huy))

/-- A conversion dispatcher under a persistent condition on its two input codes. -/
def ConvFor (W : World) (names : verified_arena.Arena env.NameKey) (P : CVal → CVal → Prop)
    (f : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → P a b →
      EnginePost W names G Δ self out
        (ConvStepOut W (fun d => a.Below d ∧ b.Below d) (G.pairOrigin x y) a b)

/-- An inconclusive conversion action under a persistent input-code condition. -/
def ActionFor (W : World) (names : verified_arena.Arena env.NameKey) (P : CVal → CVal → Prop)
    (f : ConvAction) : Prop :=
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → P a b →
      EnginePost W names G Δ self (actionOut out)
        (ConvStepOut W (fun d => a.Below d ∧ b.Below d) (G.pairOrigin x y) a b)

theorem ActionFor.of_contract {W names P f} (hf : ActionContract W names f) : ActionFor W names P f := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy _
  exact hf self x y out hc G Δ a b hi hx hy hba hbb hux huy

theorem ConvFor.of_contract {W names P f} (hf : ConvStepContract W names f) : ConvFor W names P f := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy _
  exact hf self x y out hc G Δ a b hi hx hy hba hbb hux huy

theorem afterAction_for_spec {W names P f next}
    (hf : ActionFor W names P f) (hn : ConvFor W names P next) :
    ConvFor W names P (afterAction f next) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy hP
  unfold afterAction at hc
  obtain ⟨result, hcall, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hf self x y result hcall G Δ a b hi hx hy hba hbb hux huy hP
  cases result with
  | inr result =>
    cases Result.ok_injective hc
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩
  | inl en =>
    exact convStep_prepend hx hy hg1 hf1 hs1
      (hn en x y out hc G1 Δ1 a b hi1 (hx.mono hs1.toStoreExtends) (hy.mono hs1.toStoreExtends)
        (by rw [hf1.depth]; exact hba) (by rw [hf1.depth]; exact hbb)
        (hg1.usableVal hf1 hx hux) (hg1.usableVal hf1 hy huy) hP)

/-- A no-op action leaves the original comparison available. -/
noncomputable def passAction : ConvAction := fun self _ _ => ok (.inl self)

theorem passAction_spec (W names) : ActionContract W names passAction := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  cases Result.ok_injective hc
  exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
    fun _ hr => by cases hr; intro ht; cases ht⟩

/-- A Boolean result may decide conversion immediately or continue after a negative verdict. -/
noncomputable def boolAction (f : nbe.Engine → nbe.V → nbe.V →
    Result (core.result.Result Bool nbe.Failure × nbe.Engine)) : ConvAction := fun self x y => do
  let (r, en) ← f self x y
  match r with
  | .Err err => ok (.inr (.Err err, en))
  | .Ok true => ok (.inr (.Ok (.Done true), en))
  | .Ok false => ok (.inl en)

theorem boolAction_spec {W names f} (hf : ConvContract W names f) :
    ActionContract W names (boolAction f) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold boolAction at hc
  obtain ⟨⟨result, en⟩, hcall, hc⟩ := bind_eq_ok hc
  have hp := hf self x y _ hcall G Δ a b hi hx hy hba hbb hux huy
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hp
  cases result with
  | Err err =>
    cases Result.ok_injective hc
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok verdict =>
    cases verdict <;> cases Result.ok_injective hc
    · exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr; intro ht; cases ht⟩
    · exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr; exact hq1 true rfl⟩

/-- One-sided reduction returns a successor comparison or continues when no reduction fires. -/
noncomputable def reduceAction (fs : Proof.Core.Functions) (left : Bool) : ConvAction := fun self x y => do
  let (r, en) ← Proof.Core.step fs self (if left then x else y)
  match r with
  | .Err err => ok (.inr (.Err err, en))
  | .Ok none => ok (.inl en)
  | .Ok (some v) => ok (.inr (.Ok (if left then .Next v y else .Next x v), en))

/-- A derived one-sided reduct transfers conversion back to the original pair. -/
theorem reduceAction_spec {W names fs} (ih : CoreSpec W names fs) (left : Bool) :
    ActionContract W names (reduceAction fs left) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold reduceAction at hc
  cases left
  all_goals
    simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true] at hc
    obtain ⟨⟨result, en⟩, hcall, hc⟩ := bind_eq_ok hc
  case false =>
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.step self y _ hcall G Δ b hi hy hbb huy
    cases result with
    | Err err =>
      cases Result.ok_injective hc
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
    | Ok next =>
      cases next with
      | none =>
        cases Result.ok_injective hc
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr; intro ht; cases ht⟩
      | some v =>
        cases Result.ok_injective hc
        obtain ⟨b', hv, hsc, hu, hd⟩ := hq1 _ rfl v rfl
        refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => ?_⟩
        cases hr
        refine ⟨a, b', hx.mono hs1.toStoreExtends, hv, fun _ hk => hk.1, fun _ hk => hsc _ hk.2, ?_,
          hu.trans (LocalOrigin.Refines.join_right hux huy), ?_⟩
        · obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
          rw [hg1.vals _ _ hslot]
          exact LocalOrigin.Refines.join_left _ _
        · intro T ht Δ' hcurrent ho hconv
          have step := (hd.evidence trivial).grow ht Δ' hcurrent
            ((LocalOrigin.Refines.join_right hux huy) _ ho)
          exact hconv.imp (Derives.convStepR step) (Derives.convStepL step)
  case true =>
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.step self x _ hcall G Δ a hi hx hba hux
    cases result with
    | Err err =>
      cases Result.ok_injective hc
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
    | Ok next =>
      cases next with
      | none =>
        cases Result.ok_injective hc
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr; intro ht; cases ht⟩
      | some v =>
        cases Result.ok_injective hc
        obtain ⟨a', hv, hsc, hu, hd⟩ := hq1 _ rfl v rfl
        refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => ?_⟩
        cases hr
        refine ⟨a', b, hv, hy.mono hs1.toStoreExtends, fun _ hk => hsc _ hk.1, fun _ hk => hk.2,
          hu.trans (LocalOrigin.Refines.join_left _ _), ?_, ?_⟩
        · obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
          rw [hg1.vals _ _ hslot]
          exact LocalOrigin.Refines.join_right hux huy
        · intro T ht Δ' hcurrent ho hconv
          have step := (hd.evidence trivial).grow ht Δ' hcurrent
            ((LocalOrigin.Refines.join_left _ _) _ ho)
          exact hconv.imp (Derives.convStepL step) (Derives.convStepR step)

/-- A read-only heuristic selects whether to try a certified action. -/
noncomputable def testAction (test : nbe.Engine → nbe.V → nbe.V → Result Bool)
    (f : ConvAction) : ConvAction := fun self x y => do
  let yes ← test self x y
  if yes then f self x y else passAction self x y

theorem testAction_spec {W names test f} (hf : ActionContract W names f) :
    ActionContract W names (testAction test f) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold testAction at hc
  obtain ⟨yes, _, hc⟩ := bind_eq_ok hc
  cases yes
  · exact passAction_spec W names self x y out hc G Δ a b hi hx hy hba hbb hux huy
  · exact hf self x y out hc G Δ a b hi hx hy hba hbb hux huy

/-- Proof irrelevance can decide conversion or leave the remaining dispatcher to continue. -/
noncomputable def proofAction (fs : Proof.Core.Functions) : ConvAction := fun self x y => do
  let (r, en) ← Proof.Core.proof_irrelevant fs self x y
  match r with
  | .Err err => ok (.inr (.Err err, en))
  | .Ok none => ok (.inl en)
  | .Ok (some b) => ok (.inr (.Ok (.Done b), en))

theorem proofAction_spec {W names fs} (ih : CoreSpec W names fs) :
    ActionContract W names (proofAction fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold proofAction at hc
  obtain ⟨⟨result, en⟩, hcall, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.proof_irrelevant self x y _ hcall G Δ a b hi hx hy hba hbb hux huy
  cases result with
  | Err err =>
    cases Result.ok_injective hc
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok result =>
    cases result with
    | none =>
      cases Result.ok_injective hc
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr; intro ht; cases ht⟩
    | some verdict =>
      cases Result.ok_injective hc
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr; intro ht; cases ht; exact (hq1 _ rfl rfl).mono fun _ hd => .inl hd⟩

end Kernel.Proof.Nbe
