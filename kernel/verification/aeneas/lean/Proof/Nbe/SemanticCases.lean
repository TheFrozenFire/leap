import Proof.Nbe.SemanticSpecViews
import Proof.Nbe.Milestone
import Proof.Nbe.SemanticStorage

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

variable {history : Spec.DeclHistory}

/-! # Acceptance cases of the semantic theorems

The rigid-head case of `VTypeSound`, at both grades, and the ordinary-Π
instantiation of `∀ A : Type, A` at a Π-shaped type: the structural agreement
of type views the previous statement concluded fails there, and the semantic
equality `InstSound` concludes holds. -/

universe v

variable {V : Type v} [SetTheory V]

/-- A rigid variable with an empty spine denotes its valuation's value. -/
theorem ValDenotes.rigid_inv {W : World} {R : Reading V} {Δ θ k ty x}
    (h : ValDenotes W R Δ θ (.neutral (.rigid k ty) []) x) : x = θ.rigid k ty := by
  generalize ha : (CVal.neutral (.rigid k ty) [] : CVal) = a at h
  cases h with
  | rigid => cases ha; rfl
  | loc => cases ha
  | const => cases ha
  | spineApp => simp at ha
  | spineProj => simp at ha
  | lam | pi | lamType | sort | nat | str => cases ha

/-- **The rigid-head case of `VTypeSound`**, for a graded type that is not a
λ type. A rigid variable's derived type is its recorded type; its value lies
in a denotation of that type by leaf satisfaction, a directly witnessed
selected view is a realization, which means that denotation, and the selected
views of the ready type are graded, so it satisfies the membership and
infer-only clauses, at either grade. -/
theorem vtypeSound_rigid {W : World} {R : Reading V} (hGV : ReadyViewsGraded W R) (hRD : RealizesDenote W R)
    {g : Grade} {Δ θ k ty τ x κ w T} (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ)
    (hΔc : FrameComplete W Δ) (hgty : ValGraded W R Δ θ ty) (hlty : ¬ ty.IsLamType)
    (hc : CVal.Complete W (.neutral (.rigid k ty) []))
    (hleaf : LeafSat W R Δ θ (.neutral (.rigid k ty) []))
    (ht : VTypeD W Δ g (.neutral (.rigid k ty) []) τ)
    (hx : ValDenotes W R Δ θ (.neutral (.rigid k ty) []) x) (hτ : ReadyTypeSat W R Δ θ τ)
    (hok : ViewCert.OK W Δ κ τ w) (hd : κ.Direct τ) (hT : ViewDen W R Δ κ θ τ T) :
    (g = .full → ValGraded W R Δ θ (.neutral (.rigid k ty) []) ∧ IOMem T x) ∧
      IORelN (CVal.neutral (.rigid k ty) []).IsNeutral T x := by
  rw [vtype_rigid_inv ht] at hT hτ hok hd
  rw [hx.rigid_inv]
  have hty : LeafSat W R Δ θ ty := fun h hin => hleaf h (.headTy (.rigid hin))
  have htyC : CVal.Complete W ty := by cases hc with | rigid hty _ _ => exact hty
  obtain ⟨X, hX, hxX⟩ := hleaf.head
  have hTX := hRD Δ θ ty T X hSW hFS hty hgty hτ hlty (hT.realizes (fun i l hl => (hFS i l hl).1) hok hd) hX
  have hm : IOMem T (θ.rigid k ty) := ⟨hGV Δ θ ty κ w T hSW hFS hΔc htyC hty hτ hok hd hT, hTX ▸ hxX⟩
  exact ⟨fun _ => ⟨.gHead, hm⟩, IORelN.of_mem hm⟩

/-- `VTypeSound` holds on every rigid variable of a graded type that is not a
λ type, at either grade, given the graded-views lemma and realization meeting
denotation. -/
theorem vtypeSound_rigid_case (W : World) (R : Reading V) (hGV : ReadyViewsGraded W R)
    (hRD : RealizesDenote W R) (g : Grade) :
    ∀ Δ θ k ty τ x κ w T, SemWorld history W R → FrameSat W R Δ θ → FrameComplete W Δ →
      ValGraded W R Δ θ ty → ¬ ty.IsLamType →
      CVal.Complete W (.neutral (.rigid k ty) []) →
      LeafSat W R Δ θ (.neutral (.rigid k ty) []) → VTypeD W Δ g (.neutral (.rigid k ty) []) τ →
      ValDenotes W R Δ θ (.neutral (.rigid k ty) []) x →
      (g = .io → ∃ A, ReadyVal W Δ (.neutral (.rigid k ty) []) A) → ReadyTypeSat W R Δ θ τ →
      ViewCert.OK W Δ κ τ w → κ.Direct τ → ViewDen W R Δ κ θ τ T →
      (g = .full → ValGraded W R Δ θ (.neutral (.rigid k ty) []) ∧ IOMem T x) ∧
        IORelN (CVal.neutral (.rigid k ty) []).IsNeutral T x :=
  fun _ _ _ _ _ _ _ _ _ hSW hFS hΔc hgty hlty hc hl ht hx _ hτ hok hd hT =>
    vtypeSound_rigid hGV hRD hSW hFS hΔc hgty hlty hc hl ht hx hτ hok hd hT

/-! ## Instantiating `∀ A : Type, A` at a Π type -/

namespace InstCounterexample

/-- `Type` at term 0 and the bound variable at term 1. -/
def world : World where
  node e := if e = 0#u32 then some (.Sort 0#u32) else if e = 1#u32 then some (.Bound 0#u32) else none
  level j := if j = 0#u32 then some fun _ => 1 else none
  decl _ := none
  known := ⟨none, none, none, none, none, none, none, none, none, none, none, none⟩
  natOp _ := none
  authorized _ := False
  terms := Storage.terms [] [] (by simp) (by simp)
  environment := Storage.environment

def root : CEnv := .mk id []

/-- `∀ A : Type, A`. -/
def piAll : CVal := .pi 0#u32 root 1#u32

/-- `Type → Type`, a Π-shaped argument. -/
def arg : CVal := .pi 0#u32 root 0#u32

theorem sort_node : world.node 0#u32 = some (.Sort 0#u32) := by simp [world]
theorem bound_node : world.node 1#u32 = some (.Bound 0#u32) := by simp [world]
theorem type_level : world.level 0#u32 = some fun _ => 1 := by simp [world]

/-- The world's reading at constant valuation `cval`: its nodes, the level
`1` and no declarations. -/
def reading (cval : ConLeche.Name → (ConLeche.Name → Nat) → V) : Reading V where
  t := Storage.terms [.Sort 0#u32, .Bound 0#u32] [.Succ 1#u32, .Zero] (by decide) (by decide)
  env := Storage.environment
  image := ConLeche.Env.empty
  cval := cval
  locals _ := none

/-- The world has a reading at every constant valuation. -/
theorem reads (cval : ConLeche.Name → (ConLeche.Name → Nat) → V) :
    ReadingMatches world (reading cval) where
  nodes e := by
    simp only [reading, Storage.terms_nodes]
    by_cases h0 : e = 0#u32
    · subst h0; simp [world]
    · by_cases h1 : e = 1#u32
      · subst h1; simp [world]
      · have h0' : e.val ≠ 0 := fun h => h0 ((UScalar.eq_equiv _ _).mpr (by simpa using h))
        have h1' : e.val ≠ 1 := fun h => h1 ((UScalar.eq_equiv _ _).mpr (by simpa using h))
        simp only [world, h0, h1, ↓reduceIte]
        rw [List.getElem?_eq_none (by simp; omega)]
  levels j u h := by
    by_cases hj : j = 0#u32
    · subst hj
      simp only [world, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨.succ .zero, .succ (j := 1#u32) (by simp [reading, Storage.terms_levels]) (.zero ?_), ?_⟩
      · simp [reading, Storage.terms_levels]
      · funext φ; simp [Level.eval]
    · simp [world, hj] at h
  decls n d h := by cases h
  known p hp n hn := by
    simp only [knownNames, world, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hn

/-- Evaluating `Type` gives the sort of level one. -/
theorem eval_sort {Δ σ v} (h : EvalD world Δ σ 0#u32 v) : v = .sort fun _ => 1 := by
  cases h with
  | sort hn hl hv =>
    simp [world] at hn
    subst hn
    simp [world] at hl
    subst hl
    rw [hv]; rfl
  | _ => simp_all [world]

/-- Evaluating the bound variable gives the innermost cell. -/
theorem eval_bound {Δ σ v} (h : EvalD world Δ σ 1#u32 v) : σ.cell 0 = some v := by
  cases h with
  | bound hn hc =>
    simp [world] at hn
    subst hn
    simpa using hc
  | _ => simp_all [world]

/-- The instantiation is the argument itself. -/
theorem inst_arg (Δ : Ctx) : InstD world Δ piAll arg arg :=
  .instPi (.bound bound_node rfl)

/-- A Π code realizes only Π views. -/
theorem realizes_pi_shape {R : Reading V} {Δ θ d σ b T}
    (h : TypeRealizes world Δ R θ (.pi d σ b) T) : ∃ code A B', T = .pi code A B' := by
  cases h with
  | rPi => exact ⟨_, _, _, rfl⟩

/-- A neutral code realizes only atoms. -/
theorem realizes_neutral_atom {R : Reading V} {Δ θ h es T}
    (hr : TypeRealizes world Δ R θ (.neutral h es) T) : ∃ X, T = .atom X ∧ ValDenotes world R Δ θ (.neutral h es) X := by
  cases hr with
  | rNeutral hX => exact ⟨_, rfl, hX⟩

/-- The fibre of `∀ A : Type, A` at every argument is an atom: its body
evaluates to the fresh variable. -/
theorem fibre_atom {R : Reading V} {Δ θ code D B}
    (hp : TypeRealizes world Δ R θ piAll (.pi code D B)) :
    ∀ x, x ∈ˢ D → B x = .atom x := by
  cases hp with
  | @rPi _ _ _ _ _ dc D0 K β Bk _ hd _ _ _ hβ hB he =>
    intro x hx
    obtain rfl := eval_sort hd
    have hcell := eval_bound (hβ K le_rfl)
    simp only [CEnv.cell_push_zero, Option.some.injEq] at hcell
    have hb := hB K le_rfl x hx
    rw [← hcell] at hb
    obtain ⟨X, hX, hden⟩ := realizes_neutral_atom hb
    have he' := he K le_rfl x hx
    rw [hX, show X = x from by
      rw [ValDenotes.rigid_inv hden]; simp [Valuation.bind]] at he'
    exact he'.atom_left

/-- **The previous `InstSound` conclusion fails.** Instantiating
`∀ A : Type, A` at `Type → Type` returns a Π-shaped type, whose every view is a
Π, while the generic fibre's view is an atom; no structural agreement relates
them. -/
theorem inst_views_differ (R : Reading V) (Δ : Ctx) (θ : Valuation V) {code D B T}
    (hp : TypeRealizes world Δ R θ piAll (.pi code D B)) (hT : TypeRealizes world Δ R θ arg T) :
    InstD world Δ piAll arg arg ∧ ∀ x, x ∈ˢ D → ¬ T.Equivalent (B x) := by
  refine ⟨inst_arg Δ, fun x hx he => ?_⟩
  have hB := fibre_atom hp
  obtain ⟨c, A, B', rfl⟩ := realizes_pi_shape hT
  rw [hB x hx] at he
  cases he

/-- The universe `Type` is what both the term and the code of `Type` mean. -/
theorem sort_realizes {R : Reading V} {Δ θ T}
    (h : TypeRealizes world Δ R θ (.sort fun _ => 1) T) : T = .atom (univ 1) := by
  cases h with
  | rSort => rfl

theorem termDen_sort {R : Reading V} (hR : ReadingMatches world R) {φ loc ρ y}
    (h : TermDen R φ loc ρ 0#u32 y) : y = univ 1 :=
  TermDen.sort_inv hR sort_node type_level h

/-- The meaning of `Type → Type` as a type view. -/
theorem arg_meaning {R : Reading V} {Δ θ T} (hT : TypeRealizes world Δ R θ arg T) :
    T.meaning = piV (univ 1) fun _ => univ 1 := by
  cases hT with
  | @rPi _ _ _ _ _ dc D K β Bk B hd hD _ _ hβ hB he =>
    obtain rfl := eval_sort hd
    have hDe := sort_realizes hD
    subst hDe
    have hB' : ∀ y, y ∈ˢ (univ 1 : V) → B y = .atom (univ 1) := fun y hy => by
      have h1 := hB K le_rfl y hy
      rw [eval_sort (hβ K le_rfl)] at h1
      have h2 := he K le_rfl y hy
      rw [sort_realizes h1] at h2
      exact h2.atom_left
    simp only [TypeShape.meaning]
    exact piV_congr fun y hy => by rw [hB' y hy]; rfl

/-- The denotation of `Type → Type`. -/
theorem arg_denotes {R : Reading V} (hR : ReadingMatches world R) {Δ θ x}
    (hx : ValDenotes world R Δ θ arg x) :
    x = piV (univ 1) fun _ => univ 1 := by
  cases hx with
  | @pi _ _ _ _ _ ρ D B _ hd hb =>
    obtain rfl := termDen_sort hR hd
    exact piV_congr fun y hy => termDen_sort hR (hb y hy)

/-- **The restated `InstSound` conclusion holds** on this instantiation: the
instantiated type's view means the generic fibre's at the argument's
denotation, under every reading of the world (`reads`). -/
theorem inst_meaning_agrees {R : Reading V} (hR : ReadingMatches world R) (Δ : Ctx)
    (θ : Valuation V) {code D B T x}
    (hp : TypeRealizes world Δ R θ piAll (.pi code D B)) (hx : ValDenotes world R Δ θ arg x)
    (hxD : x ∈ˢ D) (hT : TypeRealizes world Δ R θ arg T) : T.meaning = (B x).meaning := by
  have hB := fibre_atom hp
  rw [hB x hxD, arg_meaning hT, arg_denotes hR hx]
  rfl

end InstCounterexample

/-! ## Typed β application -/

/-- A closure applies by β. -/
theorem apply_lam_inv {W : World} {Δ d σ b a r} (h : Derives W Δ (.apply (.lam d σ b) a r)) :
    EvalD W Δ (σ.push a) b r := by
  cases h with
  | beta h => exact h

/-- **Typed β application.** A closure applied to an argument whose
denotation lies in the closure's domain denotes the application when its body's
evaluation under the argument denotes the body's reading there. This holds also
when the closure denotes the proof point: the domain membership the typed
relation supplies (`ReadyVal.app`'s argument ready at the domain) is what the
β step needs, and an argument outside the domain refutes it
(`EvalObstruction.beta_off_domain`). -/
theorem typed_beta {W : World} {R : Reading V} {Δ θ d σ b f a X r}
    (hf : ValDenotes W R Δ θ (.lam d σ b) f)
    (hdom : ∀ ρ D, (∀ i a, ClosureMentions W d b i → σ.cell i = some a →
      ValDenotes W R Δ θ a (ρ i)) →
      TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D → X ∈ˢ D)
    (hbody : ∀ ρ y, (∀ i a, ClosureMentions W d b i → σ.cell i = some a →
      ValDenotes W R Δ θ a (ρ i)) →
      TermDen R (σ.subst θ.φ) (θ.free Δ) (push X ρ) b y → EvalD W Δ (σ.push a) b r →
      ValDenotes W R Δ θ r y)
    (hr : Derives W Δ (.apply (.lam d σ b) a r)) : ValDenotes W R Δ θ r (app f X) := by
  obtain ⟨ρ, D, F, hc, hD, hF, rfl⟩ := hf.lam_inv
  have hX := hdom ρ D hc hD
  rw [app_lamV hX]
  exact hbody ρ (F X) hc (hF X hX) (apply_lam_inv hr)

/-- The typed relation places a value in its descriptor type's meaning. -/
theorem TypedRel.mem {W : World} {R : Reading V} {Δ θ A a X θ' Y}
    (h : TypedRel W R Δ θ A a X) (hi : InstVal W R Δ θ A.inst θ')
    (hY : A.ty.Den W R Δ θ' Y) : X ∈ˢ Y :=
  h.2.2.2 θ' hi Y hY

end Kernel.Proof.Nbe
