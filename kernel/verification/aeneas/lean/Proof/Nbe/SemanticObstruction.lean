import Proof.Nbe.SemanticSpec

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Infer-only grading does not survive evaluation

Con-leche's well-denotedness (`TermWD`) lets a λ that denotes the proof point
take any argument: the application slot of `pt` constrains nothing. Its
reduction motive (`RedSem`) reduces such a redex lazily, keeping the argument
term, whose reading is the point. Evaluation reduces it eagerly: the β step
binds the argument's value, which need not denote the point. A neutral applied
to that value then reads off its function's domain.

With locals `t : Prop` and `T : t → Type`, the term `T ((λ h : t, h) Prop)` is
well-denoted, infers at the infer-only grade and denotes `univ 0`, not the
point. It evaluates to the neutral `T Prop`, which is not graded: `Prop` lies
outside `T`'s domain `t`. So `EvalSound W M .io` fails, and so does its
`RedSem`-style restriction to subjects that are not the point. -/

universe v

variable {V : Type v} [SetTheory V]

/-! ## Inversions of the semantic judgments -/

theorem ValDenotes.loc_inv {W : World} {M : Model V} {Δ θ id i ty val x}
    (h : ValDenotes W M Δ θ (.neutral (.loc id i ty val) []) x) : x = θ.loc id := by
  generalize ha : (CVal.neutral (.loc id i ty val) [] : CVal) = a at h
  cases h with
  | loc => cases ha; rfl
  | rigid | const => cases ha
  | spineApp => simp at ha
  | spineProj => simp at ha
  | lam | pi | lamType | sort | nat | str => cases ha

theorem ValDenotes.sort_inv {W : World} {M : Model V} {Δ θ u x}
    (h : ValDenotes W M Δ θ (.sort u) x) : x = univ (u θ.φ) := by
  generalize ha : (CVal.sort u : CVal) = a at h
  cases h <;> cases ha; rfl

theorem TypeRealizes.sort_inv {W : World} {M : Model V} {Δ θ u T}
    (h : TypeRealizes W Δ M θ (.sort u) T) : T = .atom (univ (u θ.φ)) := by
  generalize ha : (CVal.sort u : CVal) = a at h
  cases h <;> cases ha; rfl

theorem TypeRealizes.neutral_inv {W : World} {M : Model V} {Δ θ h es T}
    (hr : TypeRealizes W Δ M θ (.neutral h es) T) :
    ∃ X, T = .atom X ∧ ValDenotes W M Δ θ (.neutral h es) X := by
  generalize ha : (CVal.neutral h es : CVal) = a at hr
  cases hr with
  | rNeutral hX => cases ha; exact ⟨_, rfl, hX⟩
  | _ => cases ha

namespace EvalObstruction

/-- `Prop`, `Type`, the locals `t` and `T`, the variable `h`, `λ h : t, h`,
`(λ h : t, h) Prop` and `T ((λ h : t, h) Prop)`, at terms 0 to 7. -/
def nodes : Nat → Option expr_ast.Node
  | 0 => some (.Sort 0#u32)
  | 1 => some (.Sort 1#u32)
  | 2 => some (.Free 0#u32)
  | 3 => some (.Free 1#u32)
  | 4 => some (.Bound 0#u32)
  | 5 => some (.Lam 2#u32 4#u32)
  | 6 => some (.App 5#u32 0#u32)
  | 7 => some (.App 3#u32 6#u32)
  | _ => none

def world : World where
  node e := nodes e.val
  level j := if j = 0#u32 then some Lvl.zero else if j = 1#u32 then some fun _ => 1 else none
  decl _ := none
  known := ⟨none, none, none, none, none, none, none, none, none, none, none, none⟩
  natOp _ := none
  authorized _ := False

theorem node0 : world.node 0#u32 = some (.Sort 0#u32) := rfl
theorem node1 : world.node 1#u32 = some (.Sort 1#u32) := rfl
theorem node2 : world.node 2#u32 = some (.Free 0#u32) := rfl
theorem node3 : world.node 3#u32 = some (.Free 1#u32) := rfl
theorem node4 : world.node 4#u32 = some (.Bound 0#u32) := rfl
theorem node5 : world.node 5#u32 = some (.Lam 2#u32 4#u32) := rfl
theorem node6 : world.node 6#u32 = some (.App 5#u32 0#u32) := rfl
theorem node7 : world.node 7#u32 = some (.App 3#u32 6#u32) := rfl

/-- The empty environment. -/
def σ0 : CEnv := .mk id []

/-- `t : Prop`. -/
def lt : LocalCode := ⟨0, .sort Lvl.zero, none⟩

/-- `T : t → Type`. -/
def lT : LocalCode := ⟨1, .pi 2#u32 σ0 1#u32, none⟩

def frame : Ctx where
  depth := 0
  params := []
  scope := 0
  locals i := if i = 0 then some lt else if i = 1 then some lT else none
  context := 0

/-- `T`'s value: the constant family `Prop` on the proofs of `t`. -/
noncomputable def tFam : V := lamV unitSet fun _ => univ 0

/-- `t` is true, and `T` is `tFam`. -/
noncomputable def val : Valuation V where
  φ _ := 0
  rigid _ _ := pt
  loc i := if i = 0 then unitSet else tFam

noncomputable def model : Model V := ⟨fun _ _ => pt, fun _ _ _ => pt, fun _ => pt, fun _ => pt⟩

/-- The value of `T Prop`. -/
def stuck : CVal := .neutral (.loc 1 1 lT.ty none) ([] ++ [.app (.sort (Lvl.under σ0 Lvl.zero))])

/-! ### Set facts -/

theorem unitSet_mem : (unitSet : V) ∈ˢ univZero := by
  have h := truthVal_mem_univZero (V := V) True
  rwa [truthVal_eq_unitSet trivial] at h

theorem unitSet_isTy : IsTy (unitSet : V) := Or.inl unitSet_mem

theorem univ0_ne_pt : (univ 0 : V) ≠ pt := (IsTy_univ 0).ne_pt

theorem propN_ne_zero : propN (unitSet : V) (fun _ => univ 1) ≠ 0 := fun h =>
  univ_not_mem_univZero 1 (propN_eq_zero.mp h pt pt_mem_unitSet)

theorem tFam_mem : (tFam : V) ∈ˢ piV unitSet fun _ => univ 1 :=
  lamV_mem (fun _ _ => univ_mem_univ 0) (fun _ _ => IsTy_univ 1)

theorem tFam_ne_pt : (tFam : V) ≠ pt :=
  lamV_ne_pt_of pt_mem_unitSet univ0_ne_pt

theorem lamId_eq_pt : lamV (unitSet : V) (fun x => x) = pt :=
  lamV_eq_pt fun _ hx => mem_unitSet_iff.mp hx

/-! ### The world has no declarations -/

theorem semWorld : SemWorld world (model (V := V)) where
  constTyped := by intro n d _ _ _ hd; cases hd
  natCtor := by
    intro k c _ _ _ hc
    cases k <;> simp [NatCtor, World.Known, world] at hc
  strCtor := by
    intro e r Δ θ x hd
    generalize hf : (Form.strCtor (.str e) r) = f at hd
    cases hd <;> cases hf
    exact absurd ‹world.Known world.known.string_of_list _› (by simp [World.Known, world])
  delta := by intro n d _ _ _ _ _ hd; cases hd
  native := by intro n d _ _ _ _ _ ha; exact ha.elim
  recursor := by intro n d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd; cases hd
  quotLift := by
    intro n _ _ _ _ _ _ _ _ _ _ hn
    simp [World.ClassIs, World.cls, classOf, world] at hn
  quotInd := by
    intro n _ _ _ _ _ _ _ _ _ hn
    simp [World.ClassIs, World.cls, classOf, world] at hn
  projCtor := by intro c d _ _ _ _ _ _ _ _ hd; cases hd
  structEta := by intro induct d _ _ _ _ _ _ _ _ _ _ _ _ hd; cases hd

/-! ### The frame is satisfied -/

theorem eval_free0 {Δ σ v} (hl : Δ.locals 0 = some lt) (h : EvalD world Δ σ 2#u32 v) :
    v = lt.code 0 := by
  cases h with
  | free hn hl' =>
    rw [node2] at hn
    cases hn
    change Δ.locals 0 = _ at hl'
    rw [hl] at hl'
    cases hl'
    rfl
  | _ => simp_all [world, nodes]

theorem eval_type {Δ σ v} (h : EvalD world Δ σ 1#u32 v) : v = .sort (Lvl.under σ (fun _ => 1)) := by
  cases h with
  | sort hn hl hv =>
    rw [node1] at hn
    cases hn
    simp [world] at hl
    subst hl
    exact hv
  | _ => simp_all [world, nodes]

theorem frameSat : FrameSat world (model (V := V)) frame val := by
  intro i l hl
  by_cases h0 : i = 0
  · subst h0
    simp only [frame, ↓reduceIte] at hl
    cases hl
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    rw [TypeRealizes.sort_inv hT]
    refine ⟨IsTy_univ 0, ?_⟩
    show (unitSet : V) ∈ˢ univ 0
    rw [univ_zero]
    exact unitSet_mem
  by_cases h1 : i = 1
  · subst h1
    simp only [frame, Nat.one_ne_zero, ↓reduceIte] at hl
    cases hl
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    cases hT with
    | @rPi _ _ _ _ _ dc D k β B hd hD _ _ hβ hB =>
      rw [eval_free0 rfl hd] at hD
      obtain ⟨X, rfl, hX⟩ := TypeRealizes.neutral_inv hD
      rw [ValDenotes.loc_inv hX] at hB ⊢
      rw [eval_type hβ] at hB
      have hB' : ∀ x, x ∈ˢ (unitSet : V) → B x = .atom (univ 1) := fun x hx =>
        TypeRealizes.sort_inv (hB x hx)
      refine ⟨⟨unitSet_isTy, fun x hx => by rw [hB' x hx]; exact IsTy_univ 1⟩, ?_⟩
      simp only [TypeShape.meaning]
      rw [piV_congr fun x hx => by rw [hB' x hx]]
      exact tFam_mem
  · simp [frame, h0, h1] at hl

/-! ### The subject -/

/-- `T ((λ h : t, h) Prop)` reads as `T` at the point. -/
theorem termDen {ρ} : TermDen world (model (V := V)) (σ0.subst (val (V := V)).φ) ((val (V := V)).free frame) ρ 7#u32
    (app tFam (app (lamV unitSet fun x => x) (univ 0))) :=
  .app node7 (.free node3) (.app node6
    (.lam node5 (.free node2) fun _ _ => .bound node4) (.sort node0 rfl))

theorem termDen_eq : app (tFam : V) (app (lamV unitSet fun x => x) (univ 0)) = univ 0 := by
  rw [lamId_eq_pt, app_pt, tFam, app_lamV pt_mem_unitSet]

theorem termWD {ρ} : TermWD world (model (V := V)) (σ0.subst (val (V := V)).φ) ((val (V := V)).free frame) ρ 7#u32 := by
  have hlam : TermWD world (model (V := V)) (σ0.subst (val (V := V)).φ) ((val (V := V)).free frame) ρ 5#u32 :=
    .lam node5 (.leaf node2 rfl) (.free node2) unitSet_isTy (fun _ _ => .leaf node4 rfl)
      ⟨fun _ => unitSet, fun x hx y hy => by
        cases hy with
        | bound hn => rw [node4] at hn; cases hn; exact hx
        | _ => simp_all [world, nodes],
       fun _ _ => unitSet_isTy⟩
  refine .app node7 (.leaf node3 rfl) (.app node6 hlam (.leaf node0 rfl)
    (.lam node5 (.free node2) fun _ _ => .bound node4) (.sort node0 rfl) ?_)
    (.free node3) (.app node6 (.lam node5 (.free node2) fun _ _ => .bound node4) (.sort node0 rfl)) ?_
  · refine ⟨0, univ 1, fun _ => unitSet, ?_, univ_mem_univ 0, fun _ _ _ => unitSet_mem, fun h => (h rfl).elim⟩
    show lamV (unitSet : V) (fun x => x) ∈ˢ _
    rw [lamId_eq_pt]
    exact pt_mem_piR_zero_of fun _ _ => pt_mem_unitSet
  · refine ⟨_, unitSet, fun _ => univ 1, tFam_mem, ?_, fun h => (propN_ne_zero h).elim,
      fun _ => unitSet_isTy⟩
    show app (lamV (unitSet : V) fun x => x) (univ 0) ∈ˢ unitSet
    rw [lamId_eq_pt, app_pt]
    exact pt_mem_unitSet

theorem capturesSat {ρ} : CapturesSat world (model (V := V)) frame val .io σ0 7#u32 ρ :=
  ⟨fun _ _ h => by simp [σ0, CEnv.cell, CEnv.cells] at h, fun _ _ _ h => by simp [σ0, CEnv.cell, CEnv.cells] at h,
   fun _ _ h => by simp [σ0, CEnv.cell, CEnv.cells] at h⟩

theorem frame_l1 : frame.locals 1 = some lT := rfl

/-- The subject infers at the infer-only grade: `T`'s codomain avoids its variable. -/
theorem infer : InferD world frame .io σ0 7#u32 (.sort (Lvl.under (σ0.push .unused) fun _ => 1)) :=
  .appIOAvoids node7 (.inferFree node3 frame_l1 (.vNeutral .headLoc .spineNil)) .whnfRefl trivial
    (.sort node1) (.instPi (.sort node1 rfl rfl))

/-- The subject evaluates to the neutral `T Prop`. -/
theorem eval : EvalD world frame σ0 7#u32 stuck :=
  .app node7 (.free node3 frame_l1)
    (.app node6 (.lam node5 ⟨rfl, fun _ _ => rfl⟩) (.sort node0 rfl rfl) (.beta (.bound node4 rfl)))
    (.neutralApp fun ⟨_, _, _, _, h, _⟩ => by cases h)

/-- `T Prop` is not graded: `Prop` is not in `T`'s domain. -/
theorem stuck_not_graded : ¬ ValGraded world (model (V := V)) frame val stuck := by
  intro h
  generalize hs : stuck = s at h
  cases h with
  | @gApp _ _ _ es a F X _ _ hF hX hslot =>
    simp only [stuck, CVal.neutral.injEq] at hs
    obtain ⟨rfl, hes⟩ := hs
    obtain ⟨rfl, hes⟩ := List.append_inj' hes rfl
    cases hes
    rw [ValDenotes.loc_inv hF] at hslot
    rw [ValDenotes.sort_inv hX] at hslot
    obtain ⟨u, A, B, hmem, hA, -, -⟩ := hslot
    have hu : u ≠ 0 := fun hu => tFam_ne_pt (eq_pt_of_mem_piR_zero (hu ▸ hmem))
    have hdom : unitSet = A := piR_dom_unique propN_ne_zero hu tFam_mem hmem
    exact univ0_ne_pt (mem_unitSet_iff.mp (hdom ▸ hA))
  | gProj =>
    simp only [stuck, CVal.neutral.injEq] at hs
    have h' := congrArg List.getLast? hs.2
    simp at h'
  | _ => simp [stuck] at hs

/-- **Infer-only evaluation soundness fails.** A well-denoted subject that
infers at the infer-only grade and does not denote the point evaluates to an
ungraded value. -/
theorem counterexample :
    let M := model (V := V); let θ := val (V := V); let ρ := fun _ => (pt : V)
    SemWorld world M ∧ FrameSat world M frame θ ∧ CapturesSat world M frame θ .io σ0 7#u32 ρ ∧
      InferD world frame .io σ0 7#u32 (.sort (Lvl.under (σ0.push .unused) fun _ => 1)) ∧
      TermDen world M (σ0.subst θ.φ) (θ.free frame) ρ 7#u32 (univ 0) ∧
      TermWD world M (σ0.subst θ.φ) (θ.free frame) ρ 7#u32 ∧ (univ 0 : V) ≠ pt ∧
      EvalD world frame σ0 7#u32 stuck ∧ ¬ ValGraded world M frame θ stuck :=
  ⟨semWorld, frameSat, capturesSat, infer, termDen_eq (V := V) ▸ termDen, termWD, univ0_ne_pt,
   eval, stuck_not_graded⟩

theorem not_evalSound_io : ¬ EvalSound world (model (V := V)) .io := by
  intro h
  obtain ⟨hw, hf, hc, hi, hd, hwd, -, he, hng⟩ := counterexample (V := V)
  exact hng (h _ _ _ _ _ _ _ _ hw hf hc hi hd (fun _ => hwd) he).2.1

end EvalObstruction

end Kernel.Proof.Nbe
