import Proof.Nbe.SemanticSpec
import Proof.Nbe.SemanticStorage
import Proof.Nbe.SemanticAgree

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
outside `T`'s domain `t`. So `EvalSound W R .io` fails, and so does its
`RedSem`-style restriction to subjects that are not the point. -/

universe v

variable {V : Type v} [SetTheory V]

/-! ## Inversions of the semantic judgments -/

theorem ValDenotes.loc_inv {W : World} {R : Reading V} {Δ θ id i ty val x}
    (h : ValDenotes W R Δ θ (.neutral (.loc id i ty val) []) x) : x = θ.loc id := by
  generalize ha : (CVal.neutral (.loc id i ty val) [] : CVal) = a at h
  cases h with
  | loc => cases ha; rfl
  | rigid | const => cases ha
  | spineApp => simp at ha
  | spineProj => simp at ha
  | lam | pi | lamType | sort | nat | str => cases ha

theorem ValDenotes.sort_inv {W : World} {R : Reading V} {Δ θ u x}
    (h : ValDenotes W R Δ θ (.sort u) x) : x = univ (u θ.φ) := by
  generalize ha : (CVal.sort u : CVal) = a at h
  cases h <;> cases ha; rfl

theorem TypeRealizes.sort_inv {W : World} {R : Reading V} {Δ θ u T}
    (h : TypeRealizes W Δ R θ (.sort u) T) : T = .atom (univ (u θ.φ)) := by
  generalize ha : (CVal.sort u : CVal) = a at h
  cases h <;> cases ha; rfl

theorem TypeRealizes.neutral_inv {W : World} {R : Reading V} {Δ θ h es T}
    (hr : TypeRealizes W Δ R θ (.neutral h es) T) :
    ∃ X, T = .atom X ∧ ValDenotes W R Δ θ (.neutral h es) X := by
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

def nodeList : List expr_ast.Node :=
  [.Sort 0#u32, .Sort 1#u32, .Free 0#u32, .Free 1#u32, .Bound 0#u32, .Lam 2#u32 4#u32,
   .App 5#u32 0#u32, .App 3#u32 6#u32]

theorem nodes_eq (n : Nat) : nodes n = nodeList[n]? := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp [nodes, nodeList]

def world : World where
  node e := nodes e.val
  level j := if j = 0#u32 then some Lvl.zero else if j = 1#u32 then some fun _ => 1 else none
  decl _ := none
  known := ⟨none, none, none, none, none, none, none, none, none, none, none, none⟩
  natOp _ := none
  authorized _ := False
  terms := Storage.terms [] [] (by simp) (by simp)
  environment := Storage.environment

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
  termLocals := []

/-- `T`'s value: the constant family `Prop` on the proofs of `t`. -/
noncomputable def tFam : V := lamV unitSet fun _ => univ 0

/-- `t` is true, and `T` is `tFam`. -/
noncomputable def val : Valuation V where
  φ _ := 0
  rigid _ _ := pt
  loc i := if i = 0 then unitSet else tFam

/-- The reading of `world`: its nodes, the levels `0` and `1`, no declarations,
and the locals' types `Prop` and `t → Type`. -/
noncomputable def reading : Reading V where
  t := Storage.terms nodeList [.Zero, .Succ 0#u32] (by decide) (by decide)
  env := Storage.environment
  image := ConLeche.Env.empty
  cval _ _ := pt
  locals j := if j = 0#u32 then some (.sort .zero)
    else if j = 1#u32 then some (.forallE (.fvar 0 (.sort .zero)) (.sort (.succ .zero))) else none

theorem reading_nodes : Spec.arenaData (reading (V := V)).t.scope.nodes = nodeList :=
  Storage.terms_nodes _ _ _ _

theorem reading_levels : Spec.arenaData (reading (V := V)).t.u.levels = [.Zero, .Succ 0#u32] :=
  Storage.terms_levels _ _ _ _

theorem reads : ReadingMatches world (reading (V := V)) where
  nodes e := by rw [reading_nodes]; exact nodes_eq e.val
  levels j u h := by
    by_cases h0 : j = 0#u32
    · subst h0
      simp only [world, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨.zero, .zero (by simp [reading_levels]), rfl⟩
    · by_cases h1 : j = 1#u32
      · subst h1
        simp only [world, h0, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨.succ .zero, .succ (j := 0#u32) (by simp [reading_levels]) (.zero ?_), ?_⟩
        · simp [reading_levels]
        · funext φ; simp [Level.eval]
      · simp [world, h0, h1] at h
  decls n d h := by cases h
  known p hp n hn := by
    simp only [knownNames, world, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hn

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

theorem semWorld {history : Spec.DeclHistory} : SemWorld history world (reading (V := V)) where
  reads := reads
  constTyped := by intros; simp_all [world]
  delta := by intros; simp_all [world]
  native := by intros; simp_all [world]
  recursor := by intros; simp_all [world]
  recursorPositive := by intros; simp_all [world]
  quotLiftPositive := by intros; simp_all [world, World.ClassIs, World.cls, classOf]
  quotIndPositive := by intros; simp_all [world, World.ClassIs, World.cls, classOf]
  quotLift := by intros; simp_all [world, World.ClassIs, World.cls, classOf]
  quotInd := by intros; simp_all [world, World.ClassIs, World.cls, classOf]
  projCtor := by intros; simp_all [world]
  structEta := by intros; simp_all [world]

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

/-- The frame's local types have no heads. -/
theorem frame_types_headless : ∀ i l, frame.locals i = some l → ∀ h, ¬ HeadIn world h l.ty := by
  intro i l hl h hin
  by_cases h0 : i = 0
  · subst h0; simp only [frame, ↓reduceIte] at hl; cases hl; cases hin
  by_cases h1 : i = 1
  · subst h1; simp only [frame, Nat.one_ne_zero, ↓reduceIte] at hl; cases hl
    cases hin with | pi _ hc _ => simp [σ0, CEnv.cell, CEnv.cells] at hc
  · simp [frame, h0, h1] at hl

theorem ready_lt : ∃ u, ReadyVal world frame lt.ty ⟨.code (.sort u) .atom, []⟩ :=
  ⟨_, .inst (ps := []) (sc := 0) (w := 0) .nil (.vSortFull fun _ _ _ => rfl) (.atom fun h => h)
    (.same fun _ h => by simp [instLevels] at h)⟩

theorem ready_lT : ∃ u, ReadyVal world frame lT.ty ⟨.code (.sort u) .atom, []⟩ := by
  have hl : world.level 1#u32 = some fun _ => 1 := by simp [world]
  have hfr : (σ0 : CEnv).Fresh 0 := by simp [σ0, CEnv.Fresh, CEnv.FreshCells]
  have hdf : (lt.code 0).Fresh 0 := by
    simp [lt, LocalCode.code, CVal.Fresh, CHead.Fresh, CElim.FreshAll]
  exact ⟨_, .inst (ps := []) (sc := 0) .nil
    (.vPiFull (.inferFree node2 rfl (.vNeutral .headLoc .spineNil)) .whnfRefl (.domPi (.free node2 rfl))
      hfr hdf (.inferSort node1 hl (fun _ _ _ _ => rfl) rfl) .whnfRefl) (w := 0) (.atom fun h => h)
    (.same fun _ h => by simp [instLevels] at h)⟩

theorem graded_lT : ValGraded world (reading (V := V)) frame val lT.ty := by
  have hn : ∀ i : Nat, (Spec.arenaData (reading (V := V)).t.scope.nodes)[i]? = nodeList[i]? := by
    simp [reading_nodes]
  refine .gPi (ρ := fun _ => pt) (fun _ _ _ h => by simp [σ0, CEnv.cell, CEnv.cells] at h)
    (fun _ _ _ h => by simp [σ0, CEnv.cell, CEnv.cells] at h)
    ⟨_, .free (j := 0#u32) (hn 2) rfl, .fvar⟩ fun D hD => ?_
  have hD' := TermDen.free_inv reads node2 hD
  have hD1 : D = unitSet := hD'
  subst hD1
  have hs : ∀ x, TermWD (reading (V := V)) (σ0.subst (val (V := V)).φ) ((val (V := V)).free frame)
      (push x fun _ => pt) 1#u32 := fun x =>
    ⟨_, .sort (j := 1#u32) (hn 1) (.succ (j := 0#u32) (by simp [reading_levels])
      (.zero (by simp [reading_levels]))), .sort⟩
  refine ⟨unitSet_isTy, fun x _ => hs x, fun x _ y hy => ?_⟩
  have hl : world.level 1#u32 = some fun _ => 1 := by simp [world]
  have hy' := TermDen.sort_inv reads node1 hl hy
  subst hy'
  exact IsTy_univ _

theorem frameSat : FrameSat world (reading (V := V)) frame val := by
  intro i l hl
  by_cases h0 : i = 0
  · subst h0
    simp only [frame, ↓reduceIte] at hl
    cases hl
    refine ⟨trivial, fun h hin => absurd hin (frame_types_headless 0 lt rfl h), ⟨ready_lt.elim fun u h => ⟨u, [], ⟨h, fun _ h => by cases h⟩, fun _ h => by cases h⟩, .gSort⟩,
      fun T hT => ?_, fun _ h => by cases h⟩
    rw [TypeRealizes.sort_inv hT]
    show (unitSet : V) ∈ˢ univ 0
    rw [univ_zero]
    exact unitSet_mem
  by_cases h1 : i = 1
  · subst h1
    simp only [frame, Nat.one_ne_zero, ↓reduceIte] at hl
    cases hl
    refine ⟨trivial, fun h hin => absurd hin (frame_types_headless 1 lT rfl h), ⟨ready_lT.elim fun u h => ⟨u, [], ⟨h, fun _ h => by cases h⟩, fun _ h => by cases h⟩, graded_lT⟩,
      fun T hT => ?_, fun _ h => by cases h⟩
    cases hT with
    | @rPi _ _ _ _ _ dc D β Bk B hd hD hβ hB he =>
      obtain rfl := eval_free0 rfl hd
      obtain ⟨X, rfl, hX⟩ := TypeRealizes.neutral_inv hD
      rw [ValDenotes.loc_inv hX] at hB he ⊢
      have h0 : σ0.Fresh 0 := by simp [σ0, CEnv.Fresh, CEnv.FreshCells]
      have hs : (lt.code 0).Fresh 0 := by
        simp [lt, LocalCode.code, CVal.Fresh, CHead.Fresh, CElim.FreshAll]
      have hB' : ∀ x, x ∈ˢ (unitSet : V) → B x = .atom (univ 1) := fun x hx => by
        have h1 := hB 0 h0 hs x hx
        rw [eval_type (hβ 0 h0 hs)] at h1
        have h2 := he 0 h0 hs x hx
        rw [TypeRealizes.sort_inv h1] at h2
        exact h2.atom_left
      simp only [TypeShape.meaning]
      rw [piV_congr fun x hx => by rw [hB' x hx]]
      exact tFam_mem
  · simp [frame, h0, h1] at hl

/-! ### The subject -/

/-- The reading of `T ((λ h : t, h) Prop)`. -/
def subject : ConLeche.Expr :=
  .app (.fvar 1 (.forallE (.fvar 0 (.sort .zero)) (.sort (.succ .zero))))
    (.app (.lam (.fvar 0 (.sort .zero)) (.bvar 0)) (.sort .zero))

theorem subject_reads : Spec.ExprReads (reading (V := V)).t (reading (V := V)).env
    (reading (V := V)).locals 7#u32 subject := by
  have hn : ∀ i : Nat, (Spec.arenaData (reading (V := V)).t.scope.nodes)[i]? = nodeList[i]? := by
    simp [reading_nodes]
  have h1 : (reading (V := V)).locals 1#u32 =
      some (.forallE (.fvar 0 (.sort .zero)) (.sort (.succ .zero))) := rfl
  have h0 : (reading (V := V)).locals 0#u32 = some (.sort .zero) := rfl
  exact .app (hn 7) (.free (j := 1#u32) (hn 3) h1)
    (.app (hn 6) (.lam (hn 5) (.free (j := 0#u32) (hn 2) h0) (.bound (j := 0#u32) (hn 4)))
      (.sort (j := 0#u32) (hn 0) (.zero (by simp [reading_levels]))))

/-- `T ((λ h : t, h) Prop)` reads as `T` at the point. -/
theorem termDen {ρ} : TermDen (reading (V := V)) (σ0.subst (val (V := V)).φ) ((val (V := V)).free frame) ρ 7#u32
    (app tFam (app (lamV unitSet fun x => x) (univ 0))) :=
  ⟨_, subject_reads, .app .fvar (.app (.lam .fvar fun _ _ => .bvar) .sort)⟩

theorem termDen_eq : app (tFam : V) (app (lamV unitSet fun x => x) (univ 0)) = univ 0 := by
  rw [lamId_eq_pt, app_pt, tFam, app_lamV pt_mem_unitSet]

theorem termWD {ρ} : TermWD (reading (V := V)) (σ0.subst (val (V := V)).φ) ((val (V := V)).free frame) ρ 7#u32 := by
  refine ⟨_, subject_reads, ?_⟩
  have hlam : ExprWD (reading (V := V)) (σ0.subst (val (V := V)).φ) ((val (V := V)).free frame) ρ
      (.lam (.fvar 0 (.sort .zero)) (.bvar 0)) :=
    .lam .fvar .fvar unitSet_isTy (fun _ _ => .bvar)
      ⟨fun _ => unitSet, fun x hx y hy => by cases hy; exact hx, fun _ _ => unitSet_isTy⟩
  refine .app .fvar (.app hlam .sort (.lam .fvar fun _ _ => .bvar) .sort ?_)
    .fvar (.app (.lam .fvar fun _ _ => .bvar) .sort) ?_
  · refine ⟨0, univ 1, fun _ => unitSet, ?_, univ_mem_univ 0, fun _ _ _ => unitSet_mem, fun h => (h rfl).elim⟩
    show lamV (unitSet : V) (fun x => x) ∈ˢ _
    rw [lamId_eq_pt]
    exact pt_mem_piR_zero_of fun _ _ => pt_mem_unitSet
  · refine ⟨_, unitSet, fun _ => univ 1, tFam_mem, ?_, fun h => (propN_ne_zero h).elim,
      fun _ => unitSet_isTy⟩
    show app (lamV (unitSet : V) fun x => x) (univ 0) ∈ˢ unitSet
    rw [lamId_eq_pt, app_pt]
    exact pt_mem_unitSet

theorem capturesSat {ρ} : CapturesSat world (reading (V := V)) frame val .io σ0 7#u32 ρ :=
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
theorem stuck_not_graded : ¬ ValGraded world (reading (V := V)) frame val stuck := by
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
    let R := reading (V := V); let θ := val (V := V); let ρ := fun _ => (pt : V)
    SemWorld [] world R ∧ FrameSat world R frame θ ∧ CapturesSat world R frame θ .io σ0 7#u32 ρ ∧
      InferD world frame .io σ0 7#u32 (.sort (Lvl.under (σ0.push .unused) fun _ => 1)) ∧
      TermDen R (σ0.subst θ.φ) (θ.free frame) ρ 7#u32 (univ 0) ∧
      TermWD R (σ0.subst θ.φ) (θ.free frame) ρ 7#u32 ∧ (univ 0 : V) ≠ pt ∧
      EvalD world frame σ0 7#u32 stuck ∧ ¬ ValGraded world R frame θ stuck :=
  ⟨semWorld, frameSat, capturesSat, infer, termDen_eq (V := V) ▸ termDen, termWD, univ0_ne_pt,
   eval, stuck_not_graded⟩

/-- **The infer-only premise does not license evaluation**: infer-only typing,
infer-only captures and con-leche's grading do not make the value of a term
graded. -/
theorem inferOnly_eval_unsound :
    ¬ ∀ Δ (θ : Valuation V) σ e v τ ρ y, SemWorld [] world (reading (V := V)) → FrameSat world reading Δ θ →
      CapturesSat world reading Δ θ .io σ e ρ → InferD world Δ .io σ e τ →
      TermDen reading (σ.subst θ.φ) (θ.free Δ) ρ e y → TermWD reading (σ.subst θ.φ) (θ.free Δ) ρ e →
      EvalD world Δ σ e v → ValGraded world reading Δ θ v := by
  intro h
  obtain ⟨hw, hf, hc, hi, hd, hwd, -, he, hng⟩ := counterexample (V := V)
  exact hng (h _ _ _ _ _ _ _ _ hw hf hc hi hd hwd he)

/-! ### β past the domain -/

/-- `λ h : t, h` denotes the proof point. -/
theorem lam_denotes : ValDenotes world (reading (V := V)) frame val (.lam 2#u32 σ0 4#u32) pt := by
  rw [← lamId_eq_pt]
  refine .lam (ρ := fun _ => pt) (fun _ _ _ h => by simp [σ0, CEnv.cell, CEnv.cells] at h)
    ⟨_, .free (j := 0#u32) (by simp [reading_nodes, nodeList]) rfl, .fvar⟩ fun x _ =>
      ⟨_, .bound (j := 0#u32) (by simp [reading_nodes, nodeList]), .bvar⟩

/-- `Prop` as a value. -/
def propV : CVal := .sort (Lvl.under σ0 Lvl.zero)

theorem prop_denotes : ValDenotes world (reading (V := V)) frame val propV (univ 0) := .sort

/-- **β outside the domain.** Applying `λ h : t, h`, which denotes the proof
point, to `Prop`, which lies outside its domain `t`, β-reduces to `Prop`, whose
denotation is not the application's. -/
theorem beta_off_domain :
    Derives world frame (.apply (.lam 2#u32 σ0 4#u32) propV propV) ∧
      ValDenotes world (reading (V := V)) frame val (.lam 2#u32 σ0 4#u32) pt ∧
      ValDenotes world (reading (V := V)) frame val propV (univ 0) ∧
      ¬ (univ 0 : V) ∈ˢ unitSet ∧ app (pt : V) (univ 0) ≠ univ 0 :=
  ⟨.beta (.bound node4 rfl), lam_denotes, prop_denotes,
   fun h => univ0_ne_pt (mem_unitSet_iff.mp h), by rw [app_pt]; exact univ0_ne_pt.symm⟩

/-! ### Evaluation does not keep every captured leaf satisfied -/

/-- `λ h : t, h` mentions no captured cell. -/
theorem lam_mentions_none (i : Nat) : ¬ Mentions world 5#u32 i := by
  intro h
  cases h with
  | lamD hn hd => rw [node5] at hn; cases hn; cases hd <;> simp_all [world, nodes]
  | lamB hn hb =>
    rw [node5] at hn; cases hn
    generalize hj : i + 1 = j at hb
    cases hb with
    | bound hn' => rw [node4] at hn'; cases hn'; simp at hj
    | _ => simp_all [world, nodes]
  | _ => simp_all [world, nodes]

/-- A captured variable of type `Prop` whose value is not a proposition. -/
def junk : CEnv := σ0.push (.rigidVar 0 (.sort Lvl.zero))

noncomputable def junkVal : Valuation V := { val with rigid := fun _ _ => univ 0 }

theorem junk_frameSat : FrameSat world (reading (V := V)) frame junkVal := by
  intro i l hl
  obtain ⟨hb, hls, ⟨-, hg⟩, hm, hv⟩ := frameSat (V := V) i l hl
  have back : ∀ {τ T}, τ.Below 0 → TypeRealizes world frame (reading (V := V)) junkVal τ T →
      TypeRealizes world frame reading val τ T := fun hτ hT =>
    hT.agree (fun i l hl => (frameSat (V := V) i l hl).1) (val (V := V)).rigid
      fun _ _ ho => absurd ho (Occ.not_below_zero hτ)
  have hrj : ReadyLocalType world (reading (V := V)) frame junkVal l.ty := by
    have hl' : l = lt ∨ l = lT := by
      simp only [frame] at hl
      split_ifs at hl <;> simp_all
    rcases hl' with rfl | rfl
    · exact ready_lt.elim fun u h => ⟨u, [], ⟨h, fun _ h => by cases h⟩, fun _ h => by cases h⟩
    · exact ready_lT.elim fun u h => ⟨u, [], ⟨h, fun _ h => by cases h⟩, fun _ h => by cases h⟩
  refine ⟨hb, fun h hin => absurd hin (frame_types_headless i l hl h), ⟨hrj, ?_⟩,
    fun T hT => hm T (back hb hT), hv⟩
  exact hg.agree (fun i l hl => (frameSat (V := V) i l hl).1) (junkVal (V := V)).rigid
    fun _ _ ho => absurd ho (Occ.not_below_zero hb)

/-- **Evaluation may capture unsatisfied cells it does not mention.** In a
satisfied frame, under an environment without cells, `λ h : t, h` evaluates to a
closure that captures, in a cell its terms do not mention, a variable of type
`Prop` whose value is not a proposition. Leaf satisfaction therefore reads only
the cells a closure's terms mention. -/
theorem eval_unmentioned_leaf :
    FrameSat world (reading (V := V)) frame junkVal ∧
      EvalD world frame σ0 5#u32 (.lam 2#u32 junk 4#u32) ∧
      junk.cell 0 = some (.rigidVar 0 (.sort Lvl.zero)) ∧
      ¬ LeafSat world (reading (V := V)) frame junkVal (.rigidVar 0 (.sort Lvl.zero)) := by
  refine ⟨junk_frameSat, .lam node5 ⟨rfl, fun i hi => absurd hi (lam_mentions_none i)⟩, rfl,
    fun h => ?_⟩
  have hs := h (.rigid 0 (.sort Lvl.zero)) .head
  have hm := hs (.atom (univ 0)) .rSort
  have hn := univ_not_mem_univZero (V := V) 0
  rw [← univ_zero] at hn
  exact hn hm

/-- Satisfaction of every captured cell is not preserved by evaluation. -/
theorem not_leafSatPreserved :
    ¬ ∀ Δ (θ : Valuation V) σ e d σ' b, FrameSat world reading Δ θ →
      (∀ i c, σ.cell i = some c → LeafSat world reading Δ θ c) →
      EvalD world Δ σ e (.lam d σ' b) → ∀ i c, σ'.cell i = some c → LeafSat world reading Δ θ c := by
  intro h
  obtain ⟨hFS, hev, hc, hng⟩ := eval_unmentioned_leaf (V := V)
  exact hng (h frame junkVal σ0 _ _ _ _ hFS (fun _ _ hc => by simp [σ0, CEnv.cell, CEnv.cells] at hc)
    hev 0 _ hc)

/-! ### An instantiation certificate's view is not the instantiated type's denotation -/

/-- The type of `λ x : Prop, x`. -/
def idPropType : CVal := .lamType propV σ0 4#u32

/-- A neutral type `T`, and an argument `a : T`. -/
def nType : CVal := .rigidVar 7 propV
def nArg : CVal := .rigidVar 8 nType

/-- The certificate of `idPropType`'s view: its domain `Prop`, at level `0`. -/
def idPropCert : ViewCert := .pi propV 0 propV propV .atom .atom

/-- The certificate of `idPropType` instantiated at `a`. -/
def nCert : ViewCert := .inst idPropType idPropCert nArg

/-- Every rigid variable denotes the proposition `unitSet`. -/
noncomputable def rigidVal : Valuation V := { val with rigid := fun _ _ => unitSet }

/-- **An instantiation certificate's view need not mean the instantiated
type's denotation.** Instantiating the type of `λ x : Prop, x` at an argument
`a : T`, for a neutral type `T`, infers `T`; the certificate records the
instantiation, not the argument's typing, so it fits `T`. Where `a` denotes a
proposition, the view, the fibre `Prop`, means `univ 0`, while `T` denotes only
`unitSet`. -/
theorem inst_view_not_denotation :
    (∃ w, ViewCert.OK world frame nCert nType w) ∧
      Interp world (reading (V := V)) frame nCert rigidVal nType (univ 0) ∧
      (∀ y, ValDenotes world (reading (V := V)) frame rigidVal nType y → y = unitSet) ∧
      (univ 0 : V) ≠ unitSet := by
  have hcell : ∀ c, (σ0.push c).cell (0#u32 : Std.U32).val = some c := fun c => rfl
  have hinst : ∀ c τ, DerivesS world frame (.vtype .io c τ) 3 →
      DerivesS world frame (.inst idPropType c τ) 5 := fun c τ h =>
    .instLamType (.inferBound node4 (hcell c) h)
  have hokP : ViewCert.OK world frame idPropCert idPropType 7 :=
    .pi (P := idPropType) (D := propV) (k := 0) (A := propV) (β := propV) (dc := .atom) (bc := .atom)
      trivial .domLamType ⟨trivial, trivial⟩ trivial
      (hinst _ _ (.vNeutral .headRigid .spineNil)) (.atom fun h => h) (.atom fun h => h)
  refine ⟨⟨_, .inst trivial hokP (fun h => h) (fun _ _ _ h => by cases h)
    (hinst nArg nType (.vNeutral .headRigid .spineNil))⟩, ?_, ?_, ?_⟩
  · have hP : ViewDen world (reading (V := V)) frame idPropCert rigidVal idPropType
        (.pi idPropType (univ 0) fun _ => .atom (univ 0)) :=
      .pi (DV := .atom (univ 0)) (.atom .sort) fun _ _ => .atom .sort
    have hx : ValDenotes world (reading (V := V)) frame rigidVal nArg unitSet := .rigid
    have hxD : (unitSet : V) ∈ˢ univ 0 := univ_zero (V := V) ▸ unitSet_mem
    exact ⟨_, .instView hP hx hxD, rfl⟩
  · intro y h
    unfold ValDenotes at h
    generalize ha : SForm.val frame rigidVal nType y = f at h
    cases h with
    | rigid =>
      simp only [nType, CVal.rigidVar, SForm.val.injEq] at ha
      obtain ⟨-, rfl, -, h⟩ := ha
      exact h
    | _ => simp [nType, CVal.rigidVar] at ha
  · intro h
    have hm := unitSet_mem (V := V)
    rw [← h] at hm
    exact univ_not_mem_univZero 0 hm

end EvalObstruction

end Kernel.Proof.Nbe
