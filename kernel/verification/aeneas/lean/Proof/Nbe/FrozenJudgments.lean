import Proof.Nbe.FrozenValues

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Dependencies observed before a judgment runs in a frozen declaration world. -/
def Form.FrozenInputs (W : World) : Form → Prop
  | .eval σ e _ | .infer _ σ e _ => FrozenTerm W e ∧ σ.FrozenOn W e
  | .apply f a _ | .inst f a _ => f.Frozen W ∧ a.Frozen W
  | .applyElims f es _ => f.Frozen W ∧ CElim.FrozenAll W es
  | .project s _ _ _ | .strCtor s _ | .stringType _ s _ | .asNat s _ | .whnf s _ | .step s _ => s.Frozen W
  | .iotaK _ _ _ m _ | .iotaEta _ m _ | .iotaLit m _ | .kCtor _ _ m _ | .structEta _ m _ => m.Frozen W
  | .iotaCheck _ _ _ pre m | .quotCheck _ _ pre m => FrozenArgs W pre ∧ m.Frozen W
  | .etaProp ty _ _ args => ty.Frozen W ∧ FrozenArgs W args
  | .etaFields m _ _ _ acc _ => m.Frozen W ∧ acc.Frozen W
  | .proofOnly _ _ args | .majorPremise _ _ args _ => FrozenArgs W args
  | .fieldsProofs T | .teleArg T _ _ | .dom T _ | .vtype _ T _ | .level T _ | .isProp T _ |
      .propGuard _ T | .projProp _ T _ => T.Frozen W
  | .instMany T args _ => T.Frozen W ∧ FrozenArgs W args
  | .sameFamily x y | .conv x y | .cong x y | .etaConv x y => x.Frozen W ∧ y.Frozen W
  | .convArgs xs ys => FrozenArgs W xs ∧ FrozenArgs W ys
  | .lamBodies x y v bx by' => x.Frozen W ∧ y.Frozen W ∧ v.Frozen W ∧ bx.Frozen W ∧ by'.Frozen W
  | .congElims xs ys => CElim.FrozenAll W xs ∧ CElim.FrozenAll W ys
  | .spines h xs ys => h.Frozen W ∧ CElim.FrozenAll W xs ∧ CElim.FrozenAll W ys
  | .etaConvFields x _ _ args => x.Frozen W ∧ FrozenArgs W args
  | .headTy _ h _ => h.Frozen W
  | .spine _ c T es _ => c.Frozen W ∧ T.Frozen W ∧ CElim.FrozenAll W es
  | .projType _ s st _ _ _ => s.Frozen W ∧ st.Frozen W
  | .projFields s _ _ _ _ T _ => s.Frozen W ∧ T.Frozen W
  | .strList .. | .sigArg .. | .constType .. => True

/-- Value results retain supported syntax after a judgment's execution. -/
def Form.FrozenOutputs (W : World) : Form → Prop
  | .eval _ _ v | .infer _ _ _ v | .apply _ _ v | .inst _ _ v | .applyElims _ _ v |
      .project _ _ _ v | .strList _ _ v | .strCtor _ v | .stringType _ _ v |
      .whnf _ v | .step _ v | .iotaK _ _ _ _ v | .iotaEta _ _ v | .iotaLit _ v |
      .kCtor _ _ _ v | .structEta _ _ v | .etaFields _ _ _ _ _ v | .instMany _ _ v |
      .majorPremise _ _ _ v | .dom _ v | .constType _ _ v | .headTy _ _ v |
      .vtype _ _ v | .spine _ _ _ _ v | .projType _ _ _ _ _ v | .projFields _ _ _ _ _ _ v => v.Frozen W
  | _ => True

/-- A judgment whose dependencies belong to the baseline replays there and keeps its value result supported. -/
def Form.FrozenRetraction (W : World) (frame : Ctx) (form : Form) : Prop :=
  form.FrozenInputs W → form.FrozenOutputs W ∧ Derives W frame form

/-- Frozen binder captures supply the annotation's support. -/
theorem CVal.Frozen.lam_domain {W d σ b} (value : (CVal.lam d σ b).Frozen W) :
    FrozenTerm W d ∧ σ.FrozenOn W d := by
  cases value with
  | lam domain _ cells => exact ⟨domain, fun i a mentioned found => cells i a (Or.inl mentioned) found⟩

/-- Frozen Π captures supply the annotation's support. -/
theorem CVal.Frozen.pi_domain {W d σ b} (value : (CVal.pi d σ b).Frozen W) :
    FrozenTerm W d ∧ σ.FrozenOn W d := by
  cases value with
  | pi domain _ cells => exact ⟨domain, fun i a mentioned found => cells i a (Or.inl mentioned) found⟩

/-- Frozen lambda captures supply the body under a frozen actual argument. -/
theorem CVal.Frozen.lam_body {W d σ b a} (value : (CVal.lam d σ b).Frozen W) (arg : CVal.Frozen W a) :
    FrozenTerm W b ∧ (σ.push a).FrozenOn W b := by
  cases value with
  | lam _ body cells =>
    refine ⟨body, ?_⟩
    intro i v mentioned found
    cases i with
    | zero => cases Option.some.inj found; exact arg
    | succ i => exact cells i v (Or.inr mentioned) found

/-- Frozen Π captures supply the body under a frozen actual argument. -/
theorem CVal.Frozen.pi_body {W d σ b a} (value : (CVal.pi d σ b).Frozen W) (arg : CVal.Frozen W a) :
    FrozenTerm W b ∧ (σ.push a).FrozenOn W b := by
  cases value with
  | pi _ body cells =>
    refine ⟨body, ?_⟩
    intro i v mentioned found
    cases i with
    | zero => cases Option.some.inj found; exact arg
    | succ i => exact cells i v (Or.inr mentioned) found

/-- Frozen suspended lambda-type inference observes the body under its actual argument. -/
theorem CVal.Frozen.lamType_body {W d σ b a} (value : (CVal.lamType d σ b).Frozen W) (arg : CVal.Frozen W a) :
    FrozenTerm W b ∧ (σ.push a).FrozenOn W b := by
  cases value with
  | lamType _ body cells =>
    refine ⟨body, ?_⟩
    intro i v mentioned found
    cases i with
    | zero => cases Option.some.inj found; exact arg
    | succ i => exact cells i v mentioned found

/-- Frozen string codes have an occupied source expression. -/
theorem CVal.Frozen.string_term {W e} (value : (CVal.str e).Frozen W) : FrozenTerm W e := by
  cases value
  assumption

theorem CHead.Frozen.rigid_type {W k ty} (head : CHead.Frozen W (.rigid k ty)) : ty.Frozen W := by
  cases head
  assumption

theorem CVal.Frozen.lamType_domain {W d σ b} (value : (CVal.lamType d σ b).Frozen W) : d.Frozen W := by
  cases value
  assumption

@[simp] theorem frozenArgs_nil (W : World) : FrozenArgs W [] := by simp [FrozenArgs]

@[simp] theorem frozenArgs_cons {W a args} : FrozenArgs W (a :: args) ↔ a.Frozen W ∧ FrozenArgs W args := by
  simp [FrozenArgs, List.mem_cons, forall_eq_or_imp]

@[simp] theorem frozenElims_nil (W : World) : CElim.FrozenAll W [] := by simp [CElim.FrozenAll]

@[simp] theorem frozenElims_app {W a es} :
    CElim.FrozenAll W (.app a :: es) ↔ a.Frozen W ∧ CElim.FrozenAll W es := by
  simp [CElim.FrozenAll, List.mem_cons, forall_eq_or_imp]

@[simp] theorem frozenElims_proj {W n i es} :
    CElim.FrozenAll W (.proj n i :: es) ↔ CElim.FrozenAll W es := by
  simp [CElim.FrozenAll, List.mem_cons]

@[simp] theorem frozenElims_append {W xs ys} :
    CElim.FrozenAll W (xs ++ ys) ↔ CElim.FrozenAll W xs ∧ CElim.FrozenAll W ys := by
  simp [CElim.FrozenAll, List.mem_append, or_imp, forall_and]

@[simp] theorem frozenArgs_append {W xs ys} :
    FrozenArgs W (xs ++ ys) ↔ FrozenArgs W xs ∧ FrozenArgs W ys := by
  simp [FrozenArgs, List.mem_append, or_imp, forall_and]

theorem FrozenArgs.take {W args} (good : FrozenArgs W args) (n : Nat) : FrozenArgs W (args.take n) :=
  fun a member => good a (List.mem_of_mem_take member)

theorem FrozenArgs.drop {W args} (good : FrozenArgs W args) (n : Nat) : FrozenArgs W (args.drop n) :=
  fun a member => good a (List.mem_of_mem_drop member)

theorem FrozenArgs.get {W : World} {args : List CVal} {a : CVal} {i : Nat} (good : FrozenArgs W args) (found : args[i]? = some a) : a.Frozen W :=
  good a (List.mem_of_getElem? found)

theorem CElim.FrozenAll.get {W : World} {es : List CElim} {a : CVal} {i : Nat} (good : CElim.FrozenAll W es) (found : es[i]? = some (.app a)) : a.Frozen W :=
  good a (List.mem_of_getElem? found)

theorem FrozenArgs.appElims {W args} (good : FrozenArgs W args) : CElim.FrozenAll W (appElims args) := by
  intro a member
  obtain ⟨b, member, equal⟩ := List.mem_map.mp member
  cases equal
  exact good a member

theorem CElim.FrozenAll.leadingRest {W es} (good : CElim.FrozenAll W es) :
    CElim.FrozenAll W (Nbe.leadingArgs es).2 := by
  induction es with
  | nil => simp [Nbe.leadingArgs]
  | cons elim es ih =>
    cases elim with
    | app a => exact ih (fun b member => good b (List.mem_cons_of_mem _ member))
    | proj n i => exact good

theorem World.Named.frozen_in {W n us value} (named : World.Named W n us value) (target : World) : value.Frozen target := by
  obtain ⟨c, _, rfl⟩ := named
  exact CVal.frozen_const _ _ _ _

theorem FrozenTerm.not_free {W e i} (term : FrozenTerm W e) (node : W.node e = some (.Free i)) : False := by
  cases term <;> simp_all

theorem FrozenTerm.sort_level {W e j} (term : FrozenTerm W e) (node : W.node e = some (.Sort j)) :
    (W.level j).isSome := by
  cases term <;> simp_all

theorem FrozenTerm.const_levels {W e n us} (term : FrozenTerm W e) (node : W.node e = some (.Const n us)) :
    (W.args us).isSome := by
  cases term <;> simp_all

theorem CVal.Frozen.to_lamType {W d σ b D} (lam : (CVal.lam d σ b).Frozen W) (domain : D.Frozen W) :
    (CVal.lamType D σ b).Frozen W := by
  cases lam with
  | lam _ body cells => exact .lamType domain body (fun i a h found => cells i a (.inr h) found)

theorem CVal.Frozen.snocApp {W : World} {f a : CVal} (fn : f.Frozen W) (arg : a.Frozen W) :
    (f.snoc (.app a)).Frozen W := fn.snoc (by intro b equal; cases equal; exact arg)

theorem CVal.Frozen.snocProj {W : World} {f : CVal} {n : U32} {i : Nat} (fn : f.Frozen W) :
    (f.snoc (.proj n i)).Frozen W := fn.snoc (by intro b equal; cases equal)

theorem natPred_frozen {W : World} {v p : CVal} (value : v.Frozen W) (pred : natPred W v = some p) : p.Frozen W := by
  unfold natPred at pred
  split at pred
  · cases pred; exact .nat
  · split at pred
    · cases pred; exact value.spine _ (by simp)
    · cases pred
  · cases pred

/-- Frozen neutral application preserves every stored argument. -/
theorem CVal.Frozen.neutral_app {W h es a} (fn : (CVal.neutral h es).Frozen W) (arg : a.Frozen W) :
    (CVal.neutral h (es ++ [.app a])).Frozen W := fn.snocApp arg

/-- A projection appends no captured values to a frozen neutral. -/
theorem CVal.Frozen.neutral_proj {W h es n i} (fn : (CVal.neutral h es).Frozen W) :
    (CVal.neutral h (es ++ [.proj n i])).Frozen W := fn.snocProj

/-- The predecessor of a frozen natural value is frozen in the baseline. -/
theorem WorldExtends.pred_frozen {W W' : World} (growth : WorldExtends W W') {v p}
    (value : v.Frozen W) (pred : natPred W' v = some p) : p.Frozen W :=
  natPred_frozen value (by simpa only [growth.natPred_eq] using pred)

theorem frozen_app_inputs {W : World} {σ : CEnv} {e f a}
    (inputs : FrozenTerm W e ∧ σ.FrozenOn W e) (node : W.node e = some (.App f a)) :
    (FrozenTerm W f ∧ σ.FrozenOn W f) ∧ (FrozenTerm W a ∧ σ.FrozenOn W a) :=
  ⟨⟨inputs.1.child node (by simp [nodeChildren]), inputs.2.sub (fun _ h => .appF node h)⟩,
   ⟨inputs.1.child node (by simp [nodeChildren]), inputs.2.sub (fun _ h => .appA node h)⟩⟩

theorem frozen_lam_inputs {W : World} {σ : CEnv} {e d b}
    (inputs : FrozenTerm W e ∧ σ.FrozenOn W e) (node : W.node e = some (.Lam d b)) :
    (FrozenTerm W d ∧ σ.FrozenOn W d) ∧ FrozenTerm W b ∧
      (∀ a, a.Frozen W → (σ.push a).FrozenOn W b) :=
  ⟨⟨inputs.1.child node (by simp [nodeChildren]), inputs.2.sub (fun _ h => .lamD node h)⟩,
    inputs.1.child node (by simp [nodeChildren]), fun a h => inputs.2.under (fun _ h => .lamB node h) h⟩

theorem frozen_pi_inputs {W : World} {σ : CEnv} {e d b}
    (inputs : FrozenTerm W e ∧ σ.FrozenOn W e) (node : W.node e = some (.Pi d b)) :
    (FrozenTerm W d ∧ σ.FrozenOn W d) ∧ FrozenTerm W b ∧
      (∀ a, a.Frozen W → (σ.push a).FrozenOn W b) :=
  ⟨⟨inputs.1.child node (by simp [nodeChildren]), inputs.2.sub (fun _ h => .piD node h)⟩,
    inputs.1.child node (by simp [nodeChildren]), fun a h => inputs.2.under (fun _ h => .piB node h) h⟩

theorem frozen_let_inputs {W : World} {σ : CEnv} {e t v b}
    (inputs : FrozenTerm W e ∧ σ.FrozenOn W e) (node : W.node e = some (.Let t v b)) :
    (FrozenTerm W t ∧ σ.FrozenOn W t) ∧ (FrozenTerm W v ∧ σ.FrozenOn W v) ∧ FrozenTerm W b ∧
      (∀ a, a.Frozen W → (σ.push a).FrozenOn W b) :=
  ⟨⟨inputs.1.child node (by simp [nodeChildren]), inputs.2.sub (fun _ h => .letT node h)⟩,
   ⟨inputs.1.child node (by simp [nodeChildren]), inputs.2.sub (fun _ h => .letV node h)⟩,
    inputs.1.child node (by simp [nodeChildren]), fun a h => inputs.2.under (fun _ h => .letB node h) h⟩

theorem frozen_proj_inputs {W : World} {σ : CEnv} {e n i a}
    (inputs : FrozenTerm W e ∧ σ.FrozenOn W e) (node : W.node e = some (.Proj n i a)) :
    FrozenTerm W a ∧ σ.FrozenOn W a :=
  ⟨inputs.1.child node (by simp [nodeChildren]), inputs.2.sub (fun _ h => .proj node h)⟩

/-- An installed definition's unfolding body belongs to its recorded baseline syntax. -/
theorem StructuralWorldMatches.frozen_definition {W names engine info value hints n}
    (matching : StructuralWorldMatches W names engine) (stored : W.SyntaxStored)
    (kind : info.kind = .Definition value hints) (declared : W.decl n = some info) : FrozenTerm W value :=
  (matching.frozen_declaration stored declared).2.1 value hints kind

/-- A recursor's selected computation rule belongs to its recorded baseline syntax. -/
theorem StructuralWorldMatches.frozen_recursor_rule {W names engine info np ni nm minors rules k parent n rule ctor}
    (matching : StructuralWorldMatches W names engine) (stored : W.SyntaxStored)
    (kind : info.kind = .Recursor np ni nm minors rules k parent) (declared : W.decl n = some info)
    (selected : rules.val.find? (·.ctor = ctor) = some rule) : FrozenTerm W rule.rhs :=
  (matching.frozen_declaration stored declared).2.2 np ni nm minors rules k parent kind rule
    (List.mem_of_find?_eq_some selected)

end Kernel.Proof.Nbe
