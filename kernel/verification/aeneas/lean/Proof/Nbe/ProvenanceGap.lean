import Proof.Nbe.Provenance
import Proof.Nbe.SemanticStorage

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.ProvenanceGap

/-! # Designated arguments need checking evidence

Compatibility of a designated argument only through the λs it reduces to is
vacuous for a neutral argument, whatever its type. Here the rigid variable
`r := k : P` is designated the rigid variable `a := j : Q`, with
`P := Prop → Prop` and `Q := Type → Prop` (domain terms 1 and 2). `a` reduces
to no λ (`lambda_vacuous`), yet infer-only inference of `Bound 0` under `[r]`
and under `[a]` gives `P` and `Q` (`infer_bound`), two Π codes with different
domain terms, so no Π correspondence can hold between them. With only that
compatibility, `rigidArg` and `sameInfer` would link them.

`rigidArg` records the argument's checking evidence instead (`ArgChecked`): a
type the argument was checked at, converted with the variable's type. `a`'s
only checked type is `Q` (`checked_type`), and no conversion relates `P` and
`Q`, nor their domains (`no_conv`), so the designation has no checking evidence
(`unchecked`) and its cell is not linked.

Checking evidence relates the variable's type and the argument's type by a
recorded conversion, not by one domain term. The rigid variable `a' := j : Q'`
with `Q' := Prop → Prop` at another domain term (4) is checked at `P`, and
`sameInfer` links `P` and `Q'`; no Π correspondence relates them, but their
recorded comparison does (`corr_too_strong`). The Π simulation therefore
concludes a join of correspondences and recorded comparisons (`PiJoinB`). -/

/-- `Bound 0`, then the sorts `Prop` and `Type` (the domains of `P` and `Q`),
then `Prop` (their body), then `Prop` (the domain of `Q'`), at terms 0 to 4. -/
def nodes : Nat → Option expr_ast.Node
  | 0 => some (.Bound 0#u32)
  | 1 => some (.Sort 0#u32)
  | 2 => some (.Sort 1#u32)
  | 3 => some (.Sort 0#u32)
  | 4 => some (.Sort 0#u32)
  | _ => none

def world : World where
  node e := nodes e.val
  level j := if j = 0#u32 then some Lvl.zero else if j = 1#u32 then some fun _ => 1 else none
  decl _ := none
  known := ⟨none, none, none, none, none, none, none, none, none, none, none, none⟩
  natOp _ := none
  authorized _ := False
  terms := Storage.terms [] [] (by simp) (by simp)
  environment := Storage.environment

def frame : Ctx where
  depth := 0
  params := []
  scope := 0
  locals _ := none
  context := 0
  termLocals := []

def σ0 : CEnv := .mk id []

/-- `Prop → Prop`. -/
def P : CVal := .pi 1#u32 σ0 3#u32

/-- `Type → Prop`. -/
def Q : CVal := .pi 2#u32 σ0 3#u32

/-- The designated argument: a rigid variable of type `Q`. -/
def a : CVal := .rigidVar 1 Q

/-- Rigid variable 0 of type `P` is designated `a`. -/
noncomputable def arg : Nat → CVal → Option CVal := fun k D => by
  classical exact if k = 0 ∧ D = P then some a else none

theorem node0 : world.node 0#u32 = some (.Bound 0#u32) := rfl

/-- A rigid variable does not reduce. -/
theorem whnf_rigid {k D r} (h : Derives world frame (.whnf (.rigidVar k D) r)) : r = .rigidVar k D := by
  cases h with
  | whnfRefl => rfl
  | whnfStep hs => cases hs

theorem valid : ProvValid world frame arg := by
  intro k D a' h
  simp only [arg] at h
  split_ifs at h with hk
  obtain ⟨rfl, rfl⟩ := hk
  cases h
  exact ⟨by simp [a, Q, σ0, CVal.rigidVar, CVal.Fresh, CHead.Fresh, CElim.FreshAll, CEnv.Fresh,
    CEnv.FreshCells], by simp [P, σ0, CVal.Fresh, CEnv.Fresh, CEnv.FreshCells]⟩

/-- `a` reduces to no λ. -/
theorem lambda_vacuous {a'} (hw : Derives world frame (.whnf a a') ) : ¬ IsLam a' := by
  rw [whnf_rigid hw]
  exact id

theorem reductionWF : ReductionWF world where
  boolCtor _ _ _ _ _ _ h := by rcases h with h | h <;> exact absurd h.1 (by simp [world])
  charNotSucc _ h := absurd h.1 (by simp [world])
  kLike _ _ _ _ _ _ _ _ hd := by simp [world] at hd
  ruleCtor _ _ _ _ _ _ _ _ _ _ hd := by simp [world] at hd

/-- The infer-only type of `Bound 0` under a cell holding a rigid variable is
the variable's type. -/
theorem infer_bound (k : Nat) (D : CVal) :
    DerivesS world frame (.infer .io (σ0.push (.rigidVar k D)) 0#u32 D) 4 :=
  .inferBound node0 rfl (.vNeutral .headRigid .spineNil)

/-- The stored nodes are `Bound 0` and two sorts. -/
theorem node_cases {e nd} (h : world.node e = some nd) :
    nd = .Bound 0#u32 ∨ nd = .Sort 0#u32 ∨ nd = .Sort 1#u32 := by
  simp only [world] at h
  unfold nodes at h
  split at h <;> simp_all

/-- A rigid variable's full value type is its type. -/
theorem vtype_rigid {Δ k D τ s} (h : DerivesS world Δ (.vtype .full (.rigidVar k D) τ) s) : τ = D := by
  cases VTypeD.headNil_inv (fun _ hh => hh.rigid_inv) h.derives
  rfl

/-- **`a`'s only checked type is `Q`**: by its value type, or by the inference of
a source occurrence that evaluates to it, the bound variable. -/
theorem checked_type {Δ ta} :
    (∃ s, DerivesS world Δ (.vtype .full a ta) s) ∨
    (∃ σ e se si, DerivesS world Δ (.eval σ e a) se ∧ DerivesS world Δ (.infer .full σ e ta) si) →
    ta = Q := by
  rintro (⟨s, h⟩ | ⟨σ, e, se, si, he, hi⟩)
  · exact vtype_rigid h
  · cases he with
    | bound hn hc =>
      cases hi with
      | inferBound hn' hc' hv =>
        rw [hn] at hn'; cases hn'
        rw [hc] at hc'; cases hc'
        exact vtype_rigid hv
      | _ => first | simp_all | (rcases node_cases ‹_› with h | h | h <;> simp_all)
    | _ => (try simp_all [a, CVal.rigidVar]) <;>
        (rcases node_cases ‹world.node _ = some _› with h | h | h <;> simp at h)


/-- An evaluation of a stored sort is that sort. -/
theorem eval_sort {Δ σ e j u v s} (hn : world.node e = some (.Sort j)) (hl : world.level j = some u)
    (h : DerivesS world Δ (.eval σ e v) s) : v = .sort (u.under σ) := by
  cases h <;> simp_all

/-- The domains of `P` and `Q` evaluate to `Prop` and `Type`. -/
theorem dom_P {Δ dx s} (h : DerivesS world Δ (.dom P dx) s) : dx = .sort (Lvl.zero.under σ0) := by
  cases h with
  | domPi he => exact eval_sort (j := 0#u32) rfl rfl he

theorem dom_Q {Δ dx s} (h : DerivesS world Δ (.dom Q dx) s) : dx = .sort (Lvl.under σ0 fun _ => 1) := by
  cases h with
  | domPi he => exact eval_sort (j := 1#u32) rfl rfl he

theorem sorts_ne : Lvl.zero.under σ0 ≠ Lvl.under σ0 fun _ => 1 := by
  intro h
  have := congrFun h (fun _ => 0)
  simp [Lvl.under, Lvl.zero] at this

/-- The pairs no conversion relates: `P` with `Q` in either orientation, and
two distinct sorts. -/
def Bad (x y : CVal) : Prop :=
  (x = P ∧ y = Q) ∨ (x = Q ∧ y = P) ∨ ∃ u v, x = .sort u ∧ y = .sort v ∧ u ≠ v

/-- **No conversion relates `P` and `Q`**, nor their domains. -/
theorem no_conv : ∀ s, (∀ Δ x y, DerivesS world Δ (.conv x y) s → Bad x y → False) ∧
    (∀ Δ x y, DerivesS world Δ (.cong x y) s → Bad x y → False) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  constructor
  · intro Δ x y h hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u, v, rfl, rfl, huv⟩
    · cases h with
      | @convPi _ _ _ _ _ _ _ _ dir _ _ _ _ _ _ _ _ _ _ _ hdx hdy hc hc' =>
        cases dir with
        | true =>
          have comparison := hc rfl
          rw [dom_P hdx, dom_Q hdy] at comparison
          exact (ih _ (by omega)).1 _ _ _ comparison (Or.inr (Or.inr ⟨_, _, rfl, rfl, sorts_ne⟩))
        | false =>
          have comparison := hc' rfl
          rw [dom_P hdx, dom_Q hdy] at comparison
          exact (ih _ (by omega)).1 _ _ _ comparison (Or.inr (Or.inr ⟨_, _, rfl, rfl, Ne.symm sorts_ne⟩))
      | convClosure hs =>
        obtain ⟨_, _, _, _, h, -⟩ := hs
        rcases h with ⟨h, -⟩ | ⟨h₁, h₂⟩
        · simp [P] at h
        · simp only [P, Q, CVal.pi.injEq] at h₁ h₂
          exact absurd (h₁.1.trans h₂.1.symm) (by decide)
      | convStepL hs => cases hs
      | convStepR hs => cases hs
      | convCong hc => exact (ih _ (by omega)).2 _ _ _ hc (Or.inl ⟨rfl, rfl⟩)
      | convProof hx => exact hx trivial
      | convNatSucc hp => simp [natPred, P] at hp
      | convNatZero hz => simp [NatZero, P] at hz
      | convStructEta he => cases he
      | convStructEtaR he => cases he
      | convUnit hx => exact hx trivial
    · cases h with
      | @convPi _ _ _ _ _ _ _ _ dir _ _ _ _ _ _ _ _ _ _ _ hdx hdy hc hc' =>
        cases dir with
        | true =>
          have comparison := hc rfl
          rw [dom_Q hdx, dom_P hdy] at comparison
          exact (ih _ (by omega)).1 _ _ _ comparison (Or.inr (Or.inr ⟨_, _, rfl, rfl, Ne.symm sorts_ne⟩))
        | false =>
          have comparison := hc' rfl
          rw [dom_Q hdx, dom_P hdy] at comparison
          exact (ih _ (by omega)).1 _ _ _ comparison (Or.inr (Or.inr ⟨_, _, rfl, rfl, sorts_ne⟩))
      | convClosure hs =>
        obtain ⟨_, _, _, _, h, -⟩ := hs
        rcases h with ⟨h, -⟩ | ⟨h₁, h₂⟩
        · simp [Q] at h
        · simp only [P, Q, CVal.pi.injEq] at h₁ h₂
          exact absurd (h₁.1.trans h₂.1.symm) (by decide)
      | convStepL hs => cases hs
      | convStepR hs => cases hs
      | convCong hc => exact (ih _ (by omega)).2 _ _ _ hc (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | convProof hx => exact hx trivial
      | convNatSucc hp => simp [natPred, Q] at hp
      | convNatZero hz => simp [NatZero, Q] at hz
      | convStructEta he => cases he
      | convStructEtaR he => cases he
      | convUnit hx => exact hx trivial
    · cases h with
      | convRefl => exact huv rfl
      | convClosure hs =>
        obtain ⟨_, _, _, _, h, -⟩ := hs
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
      | convStepL hs => cases hs
      | convStepR hs => cases hs
      | convCong hc => exact (ih _ (by omega)).2 _ _ _ hc (Or.inr (Or.inr ⟨_, _, rfl, rfl, huv⟩))
      | convProof hx => exact hx trivial
      | convNatSucc hp => simp [natPred] at hp
      | convNatZero hz => simp [NatZero] at hz
      | convStructEta he => cases he
      | convStructEtaR he => cases he
      | convUnit hx => exact hx trivial
      | convPi hx => exact hx
  · intro Δ x y h hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u, v, rfl, rfl, huv⟩
    · cases h with
      | congConv hc => exact (ih _ (by omega)).1 _ _ _ hc (Or.inl ⟨rfl, rfl⟩)
      | congClosure hs =>
        obtain ⟨_, _, _, _, h, -⟩ := hs
        rcases h with ⟨h, -⟩ | ⟨h₁, h₂⟩
        · simp [P] at h
        · simp only [P, Q, CVal.pi.injEq] at h₁ h₂
          exact absurd (h₁.1.trans h₂.1.symm) (by decide)
      | @congPi _ _ _ _ _ _ _ _ _ _ _ _ dir _ _ _ _ _ _ _ _ _ hdx hdy hc hc' =>
        cases dir with
        | true =>
          have comparison := hc rfl
          rw [dom_P hdx, dom_Q hdy] at comparison
          exact (ih _ (by omega)).2 _ _ _ comparison (Or.inr (Or.inr ⟨_, _, rfl, rfl, sorts_ne⟩))
        | false =>
          have comparison := hc' rfl
          rw [dom_P hdx, dom_Q hdy] at comparison
          exact (ih _ (by omega)).2 _ _ _ comparison (Or.inr (Or.inr ⟨_, _, rfl, rfl, sorts_ne.symm⟩))
    · cases h with
      | congConv hc => exact (ih _ (by omega)).1 _ _ _ hc (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | congClosure hs =>
        obtain ⟨_, _, _, _, h, -⟩ := hs
        rcases h with ⟨h, -⟩ | ⟨h₁, h₂⟩
        · simp [Q] at h
        · simp only [P, Q, CVal.pi.injEq] at h₁ h₂
          exact absurd (h₁.1.trans h₂.1.symm) (by decide)
      | @congPi _ _ _ _ _ _ _ _ _ _ _ _ dir _ _ _ _ _ _ _ _ _ hdx hdy hc hc' =>
        cases dir with
        | true =>
          have comparison := hc rfl
          rw [dom_Q hdx, dom_P hdy] at comparison
          exact (ih _ (by omega)).2 _ _ _ comparison (Or.inr (Or.inr ⟨_, _, rfl, rfl, sorts_ne.symm⟩))
        | false =>
          have comparison := hc' rfl
          rw [dom_Q hdx, dom_P hdy] at comparison
          exact (ih _ (by omega)).2 _ _ _ comparison (Or.inr (Or.inr ⟨_, _, rfl, rfl, sorts_ne⟩))
    · cases h with
      | congConv hc => exact (ih _ (by omega)).1 _ _ _ hc (Or.inr (Or.inr ⟨_, _, rfl, rfl, huv⟩))
      | congClosure hs =>
        obtain ⟨_, _, _, _, h, -⟩ := hs
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- **The designation has no checking evidence.** -/
theorem unchecked (n : Nat) : ¬ ArgChecked world frame P a n := by
  rintro ⟨ta, s₁, s₂, hty, hc, -⟩
  have hta : ta = Q := checked_type (hty.imp (fun h => ⟨_, h⟩)
    (fun ⟨σ, e, se, si, he, hi, _⟩ => ⟨σ, e, se, si, he, hi⟩))
  subst hta
  rcases hc with hc | hc
  · exact (no_conv s₂).1 _ _ _ hc (Or.inl ⟨rfl, rfl⟩)
  · exact (no_conv s₂).1 _ _ _ hc (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- `Prop → Prop` at domain term 4. -/
def Q' : CVal := .pi 4#u32 σ0 3#u32

/-- A rigid variable of type `Q'`. -/
def a' : CVal := .rigidVar 1 Q'

/-- Rigid variable 0 of type `P` is designated `a'`. -/
noncomputable def arg' : Nat → CVal → Option CVal := fun k D => by
  classical exact if k = 0 ∧ D = P then some a' else none

/-- `Prop`, the evaluation of terms 1 and 4. -/
def prop (σ : CEnv) : CVal := .sort (Lvl.zero.under σ)

theorem eval_prop (σ : CEnv) {e} (hn : world.node e = some (.Sort 0#u32)) :
    DerivesS world frame (.eval σ e (prop σ)) 1 := .sort hn rfl rfl

/-- The recorded conversion of `P` with `Q'`. -/
theorem conv_P_Q' : DerivesS world frame (.conv P Q') 11 :=
  .convPi (x := P) (y := Q') (k := 0) (dirD := true) (dirB := true) (s4 := 0) (s8 := 0) trivial trivial (.domPi (eval_prop σ0 (e := 1#u32) rfl))
    (.domPi (eval_prop σ0 (e := 4#u32) rfl)) (fun _ => .convRefl) (fun h => Bool.noConfusion h)
    (by simp [P, σ0, CVal.Below, CEnv.Below, CEnv.BelowCells])
    (by simp [Q', σ0, CVal.Below, CEnv.Below, CEnv.BelowCells]) trivial trivial
    (.instPi (eval_prop _ (e := 3#u32) rfl)) (.instPi (eval_prop _ (e := 3#u32) rfl))
    (fun _ => .convRefl) (fun h => Bool.noConfusion h)

/-- `a'` is checked at `P`. -/
theorem checked' : ArgChecked world frame P a' 14 :=
  ⟨Q', 3, 11, Or.inl (.vNeutral .headRigid .spineNil), Or.inl conv_P_Q', rfl⟩

theorem valid' : ProvValid world frame arg' := by
  intro k D x h
  simp only [arg'] at h
  split_ifs at h with hk
  obtain ⟨rfl, rfl⟩ := hk
  cases h
  exact ⟨by simp [a', Q', σ0, CVal.rigidVar, CVal.Fresh, CHead.Fresh, CElim.FreshAll, CEnv.Fresh,
    CEnv.FreshCells], by simp [P, σ0, CVal.Fresh, CEnv.Fresh, CEnv.FreshCells]⟩

/-- `P` and `Q'` are linked through the checked designation. -/
theorem link' : Prov world frame arg' P Q' 22 := by
  have := Prov.sameInfer (W := world) (Δ := frame) (arg := arg') (sz := fun _ => 14) (n := 14)
    (σ := σ0.push (.rigidVar 0 P)) (σ' := σ0.push a') (e := 0#u32) rfl
    (fun i _ => by cases i <;> simp [σ0, CEnv.cell, CEnv.cells, CEnv.push])
    (fun i c₀ c₀' _ h₀ h₀' => by
      cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at h₀ h₀'
        subst h₀ h₀'
        exact .rigidArg (by simp [arg']) checked'
      | succ i => simp only [CEnv.cell_push_succ] at h₀; simp [σ0, CEnv.cell, CEnv.cells] at h₀)
    (fun _ => Nat.le_refl _) (infer_bound 0 P) (infer_bound 1 Q')
  simpa using this

/-- **Correspondence is too strong for checked designations**: the designation
is valid and checked, `P` and `Q'` are linked, no Π correspondence relates
them, and their recorded comparison joins them. -/
theorem corr_too_strong : ProvValid world frame arg' ∧ ArgChecked world frame P a' 14 ∧
    Prov world frame arg' P Q' 22 ∧ (∀ B, ¬ PiCorrB world frame arg' P Q' B) ∧
    PiJoinB world frame arg' (fun _ => True) P Q' 11 := by
  refine ⟨valid', checked', link', fun B h => ?_, .conv trivial trivial conv_P_Q' (Nat.le_refl _)⟩
  rcases h with ⟨d, σ, σ', b, h₁, h₂, -⟩ | ⟨_, _, _, _, _, _, h₁, -⟩
  · simp only [P, Q', CVal.pi.injEq] at h₁ h₂
    exact absurd (h₁.1.trans h₂.1.symm) (by decide)
  · simp [P] at h₁

end Kernel.Proof.Nbe.ProvenanceGap
