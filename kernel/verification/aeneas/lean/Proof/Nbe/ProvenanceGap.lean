import Proof.Nbe.Provenance
import Proof.Nbe.SemanticStorage

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.ProvenanceGap

/-! # λ-only designated compatibility admits unrelated Π types

`DesignatedCompat` constrains a designated argument only through the λs it
reduces to. A designated argument that never reduces to a λ satisfies it
vacuously, whatever its type. Here the rigid variable `r := k : P` is
designated the rigid variable `a := j : Q`, with `P := Prop → Prop` and
`Q := Type → Prop` (domain terms 1 and 2). Infer-only inference of `Bound 0`
under `[r]` and under `[a]` gives `P` and `Q`, and `sameInfer` links them with
`rigidArg` on the cell. Both are Π codes, reached by reflexive reductions, but
their domain terms differ, so no Π correspondence holds: `ProvValid` and
`ReductionWF` do not make `PiSim` inhabitable (`provValid_gap`). -/

/-- `Bound 0`, then the sorts `Prop` and `Type` (the domains of `P` and `Q`),
then `Prop` (their body), at terms 0 to 3. -/
def nodes : Nat → Option expr_ast.Node
  | 0 => some (.Bound 0#u32)
  | 1 => some (.Sort 0#u32)
  | 2 => some (.Sort 1#u32)
  | 3 => some (.Sort 0#u32)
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
  refine ⟨by simp [a, Q, σ0, CVal.rigidVar, CVal.Fresh, CHead.Fresh, CElim.FreshAll, CEnv.Fresh,
    CEnv.FreshCells], by simp [P, σ0, CVal.Fresh, CEnv.Fresh, CEnv.FreshCells], fun a' hw hl => ?_⟩
  rw [whnf_rigid hw] at hl
  exact hl.elim

theorem reductionWF : ReductionWF world where
  boolCtor _ h := by rcases h with h | h <;> exact absurd h.1 (by simp [world])
  stringCtor _ h := absurd h.1 (by simp [world])
  charNotSucc _ h := absurd h.1 (by simp [world])
  kLike _ _ _ _ _ _ _ _ hd := by simp [world] at hd
  ruleCtor _ _ _ _ _ _ _ _ _ _ hd := by simp [world] at hd

/-- The infer-only type of `Bound 0` under a cell holding a rigid variable is
the variable's type. -/
theorem infer_bound (k : Nat) (D : CVal) :
    DerivesS world frame (.infer .io (σ0.push (.rigidVar k D)) 0#u32 D) 4 :=
  .inferBound node0 rfl (.vNeutral .headRigid .spineNil)

/-- `P` and `Q` are linked. -/
theorem link : Prov world frame arg P Q 8 := by
  have := Prov.sameInfer (W := world) (Δ := frame) (arg := arg) (sz := fun _ => 0) (n := 0)
    (σ := σ0.push (.rigidVar 0 P)) (σ' := σ0.push a) (e := 0#u32) rfl
    (fun i _ => by cases i <;> simp [σ0, CEnv.cell, CEnv.cells, CEnv.push])
    (fun i c₀ c₀' _ h₀ h₀' => by
      cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at h₀ h₀'
        subst h₀ h₀'
        exact .rigidArg (by simp [arg])
      | succ i => simp only [CEnv.cell_push_succ] at h₀; simp [σ0, CEnv.cell, CEnv.cells] at h₀)
    (fun _ => Nat.le_refl _) (infer_bound 0 P) (infer_bound 1 Q)
  simpa using this

/-- **The validity gap**: the designation is valid in the λ-only sense, the
world meets the reduction premises, `P` and `Q` are linked, and no Π
simulation above the link's measure holds. -/
theorem provValid_gap : ProvValid world frame arg ∧ ReductionWF world ∧
    Prov world frame arg P Q 8 ∧ ∀ N, 10 < N → ¬ PiSim world frame arg N := by
  refine ⟨valid, reductionWF, link, fun N hN hsim => ?_⟩
  rcases hsim P Q P Q 8 1 1 link .whnfRefl .whnfRefl trivial trivial (by omega) with
    ⟨d, σ, σ', b, h₁, h₂, -⟩ | ⟨_, _, _, _, _, _, h₁, -⟩
  · simp only [P, Q, CVal.pi.injEq] at h₁ h₂
    exact absurd (h₁.1.trans h₂.1.symm) (by decide)
  · simp [P] at h₁

end Kernel.Proof.Nbe.ProvenanceGap
