import Proof.Nbe.SemanticSpec
import Proof.Nbe.SemanticFresh

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

variable {history : Spec.DeclHistory}

/-! # Lemmas of the semantic interface -/

universe v

theorem CEnv.FreshCells.cell {k : Nat} {c : CVal} :
    ∀ {cs : List (Option CVal)} {i : Nat}, CEnv.FreshCells k cs → (cs[i]?).join = some c →
      c.Fresh k := by
  intro cs
  induction cs with
  | nil => intro i _ hc; simp at hc
  | cons o cs ih =>
    intro i h hc
    cases o with
    | none =>
      cases i with
      | zero => simp at hc
      | succ i => exact ih (i := i) (by simpa [CEnv.FreshCells] using h) (by simpa using hc)
    | some a =>
      simp only [CEnv.FreshCells] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.join_some, Option.some.injEq] at hc
        subst hc; exact h.1
      | succ i => exact ih (i := i) h.2 (by simpa using hc)

/-- The cells of an environment fresh for a level are fresh for it. -/
theorem CEnv.Fresh.cell {σ : CEnv} {k i c} (h : σ.Fresh k) (hc : σ.cell i = some c) : c.Fresh k := by
  cases σ with
  | mk s cs => exact CEnv.FreshCells.cell h hc

/-- Readiness carries its instantiation's readiness. -/
theorem ReadyVal.readyInst {W : World} {Δ : Ctx} : ∀ {v A}, ReadyVal W Δ v A → ReadyInst W Δ A.inst
  | _, _, .inst hι _ _ _ => hι
  | _, _, .code h _ => h.readyInst
  | _, _, .app hf _ _ _ _ _ _ _ _ => hf.readyInst
  | _, _, .proj hs _ _ _ _ _ => hs.readyInst
  | _, _, .conv h _ _ _ => h.readyInst

/-- A weak head normal form is convertible to its source. -/
theorem whnf_conv {W : World} {Δ v r} (h : WhnfD W Δ v r) : ConvD W Δ v r := by
  change Derives W Δ (.whnf v r) at h
  generalize hf : Form.whnf v r = f at h
  induction h generalizing v r with
  | whnfRefl => cases hf; exact .convRefl
  | whnfStep hs _ _ ih => cases hf; exact .convStepL hs (ih rfl)
  | _ => cases hf

/-- A value ready at a code reducing to a sort is a ready type. -/
theorem ReadySat.type {V : Type v} [SetTheory V] {W : World} {R : Reading V} {Δ θ τ S u ι}
    {κ : ViewCert} (h : ReadySat W R Δ θ τ ⟨.code S κ, ι⟩) (hS : WhnfD W Δ S (.sort u)) :
    ReadyTypeSat W R Δ θ τ :=
  ⟨u, ι, .conv (w := 0) h.1 rfl (.inl (whnf_conv hS)) (.atom fun h => h), h.2⟩

variable {V : Type v} [SetTheory V]

/-- A rigid variable whose head and type are satisfied is satisfied. -/
theorem LeafSat.rigidVar {W : World} {R : Reading V} {Δ θ k d} (hh : HeadSat W R Δ θ (.rigid k d))
    (hd : LeafSat W R Δ θ d) : LeafSat W R Δ θ (.rigidVar k d) := by
  intro h hin
  cases hin with
  | head => exact hh
  | headTy hh' => cases hh' with | rigid hin => exact hd _ hin
  | arg hm => simp at hm

theorem LeafSat.pi_cell {W : World} {R : Reading V} {Δ θ d σ b i c}
    (h : LeafSat W R Δ θ (.pi d σ b)) (hi : ClosureMentions W d b i) (hc : σ.cell i = some c) :
    LeafSat W R Δ θ c :=
  fun hd hin => h hd (.pi hi hc hin)

theorem LeafSat.lamType_cell {W : World} {R : Reading V} {Δ θ d σ b i c}
    (h : LeafSat W R Δ θ (.lamType d σ b)) (hi : Mentions W b (i + 1)) (hc : σ.cell i = some c) :
    LeafSat W R Δ θ c :=
  fun hd hin => h hd (.lamTypeEnv hi hc hin)

theorem LeafSat.lamType_dom {W : World} {R : Reading V} {Δ θ d σ b}
    (h : LeafSat W R Δ θ (.lamType d σ b)) : LeafSat W R Δ θ d :=
  fun hd hin => h hd (.lamTypeDom hin)

omit [SetTheory V] in
theorem Valuation.bind_rigid (θ : Valuation V) (k : Nat) (d : CVal) (x : V) :
    (θ.bind k d x).rigid k d = x := by simp [Valuation.bind]

/-- Binding a level keeps the frame satisfied: its local types and their
readiness instantiations mention no rigid variable. -/
theorem FrameSat.bind {W : World} {R : Reading V} (hFI : FreshInvariant W R) {Δ θ}
    (h : FrameSat W R Δ θ) (k : Nat) (d : CVal) (x : V) : FrameSat W R Δ (θ.bind k d x) := by
  intro i l hl
  have hrf : ∀ i l, Δ.locals i = some l → l.ty.Below 0 := fun i l hl => (h i l hl).1
  obtain ⟨hb, hls, ⟨⟨u, ι, ⟨hr, hent⟩, hι⟩, hg⟩, hm, hv⟩ := h i l hl
  have hfi := hFI Δ θ k d x l.ty hrf (hb.fresh (Nat.zero_le k))
  refine ⟨hb, hfi.2.2.2.mp hls, ⟨⟨u, ι, ⟨hr, fun e he => ?_⟩, hι⟩, hfi.2.2.1.mp hg⟩,
    ?_, hv⟩
  · exact ((hFI Δ θ k d x e.val hrf ((hι e he).fresh (Nat.zero_le k))).2.2.2).mp (hent e he)
  · obtain ⟨X, hX, hXt, hx⟩ := hm
    exact ⟨X, (hfi.1 X).mp hX, hXt, hx⟩

/-- A satisfied instantiation has a valuation. -/
theorem InstVal.exists {W : World} {R : Reading V} (hRS : ReadySound W R) {Δ θ}
    (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ) :
    ∀ {ι}, ReadyInst W Δ ι → (∀ e ∈ ι, LeafSat W R Δ θ e.val) → ∃ θ', InstVal W R Δ θ ι θ'
  | [], _, _ => ⟨θ, .nil⟩
  | e :: ι, h, hl => by
    cases h with
    | cons hι _ _ hv =>
      have hl' : ∀ e' ∈ ι, LeafSat W R Δ θ e'.val := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
      obtain ⟨θ', h'⟩ := InstVal.exists hRS hSW hFS hι hl'
      obtain ⟨⟨x, hx⟩, -⟩ := hRS Δ θ e.val ⟨e.ty, ι⟩ hSW hFS ⟨hv, hl'⟩ (hl e List.mem_cons_self)
      exact ⟨_, .cons h' hx⟩

end Kernel.Proof.Nbe
