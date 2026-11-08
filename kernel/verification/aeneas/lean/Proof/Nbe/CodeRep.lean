import Proof.Nbe.DeclInversion
import Proof.Nbe.Realize

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Representing runtime codes by declarative expressions

`CodeRep W ξ Θ c e A`: the runtime code `c` represents the expression `e : A`
in the target telescope `Θ`. The derivation is the code's provenance: a rigid
variable is the telescope variable the correspondence `ξ` assigns it, at its
recorded type; a spine applies its head's representation to its argument's at
the head's Π type; a λ or Π closure is its source expression substituted by
its captured cells' representations, typed by the closure's source typing
certificate; a lambda's delayed type is the Π of its domain and of the type the
source certificate gives its body, never an infer-only run. Captured cells the
closure's terms do not mention need no representation.

The evaluation bridge: evaluating a represented term under a represented
environment, and applying a represented function to a represented argument,
gives a represented result equal to the substituted term. At β the argument
must have the closure's own domain: the bridge takes injectivity of Π types in
the target telescope as a hypothesis (`PiInjective`). -/

open SExpr

/-- A stored term read as a source expression of the declarative layer, its
sorts' levels under the universe substitution `us`. -/
inductive TermRep (W : World) (us : Assign → Assign) : Std.U32 → SExpr → Prop
  | bound {e i} : W.node e = some (.Bound i) → TermRep W us e (.var i.val)
  | sort {e j u} : W.node e = some (.Sort j) → W.level j = some u →
      TermRep W us e (.sort fun φ => u (us φ))
  | app {e f a F A} : W.node e = some (.App f a) → TermRep W us f F → TermRep W us a A →
      TermRep W us e (.app F A)
  | lam {e d b D B} : W.node e = some (.Lam d b) → TermRep W us d D → TermRep W us b B →
      TermRep W us e (.lam D B)
  | pi {e d b D B} : W.node e = some (.Pi d b) → TermRep W us d D → TermRep W us b B →
      TermRep W us e (.pi D B)


namespace TermRep

variable {W : World} {us : Assign → Assign} {e : Std.U32} {E : SExpr}

theorem bound_inv {i} (hn : W.node e = some (.Bound i)) (h : TermRep W us e E) :
    E = .var i.val := by
  cases h <;> simp_all

theorem sort_inv {j u} (hn : W.node e = some (.Sort j)) (hl : W.level j = some u)
    (h : TermRep W us e E) : E = .sort fun φ => u (us φ) := by
  cases h <;> simp_all

theorem app_inv {f a} (hn : W.node e = some (.App f a)) (h : TermRep W us e E) :
    ∃ F A, E = .app F A ∧ TermRep W us f F ∧ TermRep W us a A := by
  cases h <;> simp_all

theorem lam_inv {d b} (hn : W.node e = some (.Lam d b)) (h : TermRep W us e E) :
    ∃ D B, E = .lam D B ∧ TermRep W us d D ∧ TermRep W us b B := by
  cases h <;> simp_all

theorem pi_inv {d b} (hn : W.node e = some (.Pi d b)) (h : TermRep W us e E) :
    ∃ D B, E = .pi D B ∧ TermRep W us d D ∧ TermRep W us b B := by
  cases h <;> simp_all

/-- Only variables, sorts, applications, λ and Π are read. -/
theorem node_cases (h : TermRep W us e E) :
    (∃ i, W.node e = some (.Bound i)) ∨ (∃ j, W.node e = some (.Sort j)) ∨
      (∃ f a, W.node e = some (.App f a)) ∨ (∃ d b, W.node e = some (.Lam d b)) ∨
      ∃ d b, W.node e = some (.Pi d b) := by
  cases h <;> simp_all

end TermRep

/-- The correspondence of rigid variables to telescope variables. -/
abbrev RigidMap := Nat → CVal → Option Nat

/-- **Representation of runtime codes.** -/
inductive CodeRep (W : World) (ξ : RigidMap) (Θ : Tele) : CVal → SExpr → SExpr → Prop
  | rigid {k D i A A' u} : ξ k D = some i → Θ.lookup i = some A → CodeRep W ξ Θ D A' (.sort u) →
      TyEq Θ A' A u → CodeRep W ξ Θ (.neutral (.rigid k D) []) (.var i) A
  | spine {h es a f a' A B u v} : Formed Θ A u → Formed (A :: Θ) B v →
      CodeRep W ξ Θ (.neutral h es) f (.pi A B) → CodeRep W ξ Θ a a' A →
      CodeRep W ξ Θ (.neutral h (es ++ [.app a])) (.app f a') (B.inst1 a')
  | sort {u} : DJ (.ctx Θ) → CodeRep W ξ Θ (.sort u) (.sort u) (.sort u.succ)
  | conv {c e A B u} : CodeRep W ξ Θ c e A → TyEq Θ A B u → CodeRep W ξ Θ c e B
  | lam {d σ b Γ s D Bb T} : SubOK Θ Γ s →
      (∀ i A, ClosureMentions W d b i → Γ.lookup i = some A → (σ.cell i).isSome) →
      (∀ i A c, ClosureMentions W d b i → Γ.lookup i = some A → σ.cell i = some c →
        CodeRep W ξ Θ c (s i) (A.subst s)) →
      TermRep W σ.subst d D → TermRep W σ.subst b Bb → Typed Γ (.lam D Bb) T →
      CodeRep W ξ Θ (.lam d σ b) ((SExpr.lam D Bb).subst s) (T.subst s)
  | pi {d σ b Γ s D Bb T} : SubOK Θ Γ s →
      (∀ i A, ClosureMentions W d b i → Γ.lookup i = some A → (σ.cell i).isSome) →
      (∀ i A c, ClosureMentions W d b i → Γ.lookup i = some A → σ.cell i = some c →
        CodeRep W ξ Θ c (s i) (A.subst s)) →
      TermRep W σ.subst d D → TermRep W σ.subst b Bb → Typed Γ (.pi D Bb) T →
      CodeRep W ξ Θ (.pi d σ b) ((SExpr.pi D Bb).subst s) (T.subst s)
  | lamType {d σ b Γ s Dt Bb C u v} : SubOK Θ Γ s →
      (∀ i A, Mentions W b (i + 1) → Γ.lookup i = some A → (σ.cell i).isSome) →
      (∀ i A c, Mentions W b (i + 1) → Γ.lookup i = some A → σ.cell i = some c →
        CodeRep W ξ Θ c (s i) (A.subst s)) →
      Formed Γ Dt u → CodeRep W ξ Θ d (Dt.subst s) (.sort u) → TermRep W σ.subst b Bb →
      Typed (Dt :: Γ) Bb C → Formed (Dt :: Γ) C v →
      CodeRep W ξ Θ (.lamType d σ b) ((SExpr.pi Dt C).subst s) (.sort (u.imax v))

namespace CodeRep

variable {W : World} {ξ : RigidMap} {Θ : Tele}

/-- **Representations are typed.** -/
theorem typed {c e A} (h : CodeRep W ξ Θ c e A) : Typed Θ e A := by
  induction h with
  | rigid _ hl _ _ ihD => exact .var (DJ.valid ihD) hl
  | spine hA hB _ _ ihf iha => exact .app hA hB ihf iha
  | sort hc => exact .sort hc
  | conv _ hAB ih => exact .conv ih hAB
  | lam hS _ _ _ _ hT => exact Typed.subst hT hS
  | pi hS _ _ _ _ hT => exact Typed.subst hT hS
  | lamType hS _ _ hDt _ _ _ hC => exact Typed.subst (DJ.pi hDt hC) hS

/-- Representation transports along a chain of type equalities. -/
theorem convs {c e A B} (h : CodeRep W ξ Θ c e A) (hc : TyConv Θ A B) : CodeRep W ξ Θ c e B := by
  induction hc with
  | refl => exact h
  | step _ hs ih => exact .conv ih hs

/-- Only rigid-headed neutrals are represented. -/
theorem neutral_rigid {c e A} (h : CodeRep W ξ Θ c e A) :
    ∀ {hd es}, c = .neutral hd es → ∃ k D, hd = .rigid k D := by
  induction h with
  | rigid => intro _ _ hc; cases hc; exact ⟨_, _, rfl⟩
  | spine _ _ _ _ ih =>
    intro _ _ hc
    cases hc
    exact ih rfl
  | conv _ _ ih => exact ih
  | _ => intro _ _ hc; cases hc

/-- The representation of a λ closure: its source expression substituted by
its cells' representations, at a type its source typing converts to. -/
theorem lam_inv {d σ b e P} (h : CodeRep W ξ Θ (.lam d σ b) e P) :
    ∃ Γ s D Bb T, SubOK Θ Γ s ∧
      (∀ i A, ClosureMentions W d b i → Γ.lookup i = some A → (σ.cell i).isSome) ∧
      (∀ i A c, ClosureMentions W d b i → Γ.lookup i = some A → σ.cell i = some c →
        CodeRep W ξ Θ c (s i) (A.subst s)) ∧
      TermRep W σ.subst d D ∧ TermRep W σ.subst b Bb ∧ Typed Γ (.lam D Bb) T ∧
      e = (SExpr.lam D Bb).subst s ∧ TyConv Θ (T.subst s) P := by
  generalize hc : CVal.lam d σ b = c at h
  induction h with
  | conv _ hAB ih =>
    obtain ⟨Γ, s, D, Bb, T, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hc
    exact ⟨Γ, s, D, Bb, T, h1, h2, h3, h4, h5, h6, h7, .step h8 hAB⟩
  | lam hS hsome hrep hd hb hT =>
    cases hc
    exact ⟨_, _, _, _, _, hS, hsome, hrep, hd, hb, hT, rfl, .refl⟩
  | _ => cases hc

/-- The representation of a Π closure: its source expression substituted by
its cells' representations, at a type its source typing converts to. -/
theorem pi_inv {d σ b e P} (h : CodeRep W ξ Θ (.pi d σ b) e P) :
    ∃ Γ s D Bb T, SubOK Θ Γ s ∧
      (∀ i A, ClosureMentions W d b i → Γ.lookup i = some A → (σ.cell i).isSome) ∧
      (∀ i A c, ClosureMentions W d b i → Γ.lookup i = some A → σ.cell i = some c →
        CodeRep W ξ Θ c (s i) (A.subst s)) ∧
      TermRep W σ.subst d D ∧ TermRep W σ.subst b Bb ∧ Typed Γ (.pi D Bb) T ∧
      e = (SExpr.pi D Bb).subst s ∧ TyConv Θ (T.subst s) P := by
  generalize hc : CVal.pi d σ b = c at h
  induction h with
  | conv _ hAB ih =>
    obtain ⟨Γ, s, D, Bb, T, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hc
    exact ⟨Γ, s, D, Bb, T, h1, h2, h3, h4, h5, h6, h7, .step h8 hAB⟩
  | pi hS hsome hrep hd hb hT =>
    cases hc
    exact ⟨_, _, _, _, _, hS, hsome, hrep, hd, hb, hT, rfl, .refl⟩
  | _ => cases hc

end CodeRep

/-- **Injectivity of Π types**, the one hypothesis of the declarative layer: in
every telescope, a chain of type equalities between two Π types gives chains
between their domains and between their codomains. For Lean's type theory
with definitional proof irrelevance this is an open conjecture, equivalent to
unique typing (Carneiro, "Lean4Lean: Verifying a Typechecker for Lean, in
Lean", arXiv:2403.14064, §2, Conjecture 2.7, "injectivity of ∀"). The bridges
use it only at β, to give a function's argument the domain of the closure the
function evaluated to. -/
def PiInjective : Prop :=
  ∀ (Θ : Tele) X Y X' Y', TyConv Θ (.pi X Y) (.pi X' Y') → TyConv Θ X X' ∧ TyConv (X :: Θ) Y Y'

/-- A represented environment for term `e`: a substitution from the source
telescope into the target, and every cell `e` mentions represents its
substitute at its substituted type. -/
def EnvCodeRep (W : World) (ξ : RigidMap) (Θ : Tele) (e : Std.U32) (σ : CEnv) (Γ : Tele)
    (s : Nat → SExpr) : Prop :=
  SubOK Θ Γ s ∧ (∀ i A, Mentions W e i → Γ.lookup i = some A → (σ.cell i).isSome) ∧
    ∀ i A c, Mentions W e i → Γ.lookup i = some A → σ.cell i = some c →
      CodeRep W ξ Θ c (s i) (A.subst s)

theorem EnvCodeRep.mono {W ξ Θ e e' σ Γ s} (h : EnvCodeRep W ξ Θ e σ Γ s)
    (hm : ∀ i, Mentions W e' i → Mentions W e i) : EnvCodeRep W ξ Θ e' σ Γ s :=
  ⟨h.1, fun i A hi => h.2.1 i A (hm i hi), fun i A c hi => h.2.2 i A c (hm i hi)⟩

/-- What the evaluation bridge establishes for each judgment. -/
def Form.Bridge (W : World) (ξ : RigidMap) (Θ : Tele) : Form → Prop
  | .eval σ e v => ∀ Γ s E T, EnvCodeRep W ξ Θ e σ Γ s → TermRep W σ.subst e E → Typed Γ E T →
      ∃ e', CodeRep W ξ Θ v e' (T.subst s) ∧ TmEq Θ e' (E.subst s) (T.subst s)
  | .apply F A R => ∀ f a X Y u v, Formed Θ X u → Formed (X :: Θ) Y v →
      CodeRep W ξ Θ F f (.pi X Y) → CodeRep W ξ Θ A a X →
      ∃ r, CodeRep W ξ Θ R r (Y.inst1 a) ∧ TmEq Θ r (.app f a) (Y.inst1 a)
  | _ => True

/-- **The evaluation bridge** on variables, sorts, λ, Π and application,
given injectivity of Π types in the target telescope. -/
theorem Derives.bridge {W : World} {ξ : RigidMap} {Θ : Tele} (hinj : PiInjective) {Δ f}
    (h : Derives W Δ f) : f.Bridge W ξ Θ := by
  induction h with
  | bound hn hc =>
    intro Γ s E T hE hR hT
    obtain rfl := hR.bound_inv hn
    obtain ⟨A, hl, hconv⟩ := hT.var_inv
    have hrep := hE.2.2 _ A _ (.bound hn) hl hc
    have hrep' := hrep.convs (hconv.subst hE.1)
    exact ⟨_, hrep', .refl hrep'.typed⟩
  | sort hn hl hv =>
    intro Γ s E T hE hR hT
    obtain rfl := hR.sort_inv hn hl
    subst hv
    have hc := hE.1.1
    have h' := (CodeRep.sort (W := W) (ξ := ξ) hc).convs (hT.sort_inv.subst hE.1)
    exact ⟨_, h', .refl h'.typed⟩
  | @lam Δ σ σ' e d b hn hA =>
    intro Γ s E T hE hR hT
    obtain ⟨D, Bb, rfl, hd, hb⟩ := hR.lam_inv hn
    have hm : ∀ i, ClosureMentions W d b i → Mentions W e i := fun i hi =>
      hi.elim (fun h => .lamD hn h) (fun h => .lamB hn h)
    have hsub : σ'.subst = σ.subst := hA.1.symm
    have hrep : CodeRep W ξ Θ (.lam d σ' b) ((SExpr.lam D Bb).subst s) (T.subst s) :=
      .lam hE.1 (fun i A hi hl => by rw [← hA.2 i (hm i hi)]; exact hE.2.1 i A (hm i hi) hl)
        (fun i A c hi hl hc => hE.2.2 i A c (hm i hi) hl (by rw [hA.2 i (hm i hi)]; exact hc))
        (hsub ▸ hd) (hsub ▸ hb) hT
    exact ⟨_, hrep, .refl hrep.typed⟩
  | @pi Δ σ σ' e d b hn hA =>
    intro Γ s E T hE hR hT
    obtain ⟨D, Bb, rfl, hd, hb⟩ := hR.pi_inv hn
    have hm : ∀ i, ClosureMentions W d b i → Mentions W e i := fun i hi =>
      hi.elim (fun h => .piD hn h) (fun h => .piB hn h)
    have hsub : σ'.subst = σ.subst := hA.1.symm
    have hrep : CodeRep W ξ Θ (.pi d σ' b) ((SExpr.pi D Bb).subst s) (T.subst s) :=
      .pi hE.1 (fun i A hi hl => by rw [← hA.2 i (hm i hi)]; exact hE.2.1 i A (hm i hi) hl)
        (fun i A c hi hl hc => hE.2.2 i A c (hm i hi) hl (by rw [hA.2 i (hm i hi)]; exact hc))
        (hsub ▸ hd) (hsub ▸ hb) hT
    exact ⟨_, hrep, .refl hrep.typed⟩
  | @app Δ σ e f a F A R hn _ _ _ ihf iha ihapp =>
    intro Γ s E T hE hR hT
    obtain ⟨Fe, Ae, rfl, hf, ha⟩ := hR.app_inv hn
    obtain ⟨Ad, B, u, v, hAd, hB, hFt, hAt, hconv⟩ := hT.app_inv
    obtain ⟨ef, hrf, hef⟩ := ihf Γ s Fe (.pi Ad B) (hE.mono fun i h => .appF hn h) hf hFt
    obtain ⟨ea, hra, hea⟩ := iha Γ s Ae Ad (hE.mono fun i h => .appA hn h) ha hAt
    have hAd' := Typed.subst hAd hE.1
    have hB' := Typed.subst hB (hE.1.up hAd')
    obtain ⟨r, hrr, hr⟩ := ihapp ef ea _ _ _ _ hAd' hB' hrf hra
    have hty : TyEq Θ ((B.subst (upSub s)).inst1 ea) ((B.subst (upSub s)).inst1 (Ae.subst s)) _ :=
      Formed.inst1_eq hB' hra.typed hea
    have hconv' : TyConv Θ ((B.subst (upSub s)).inst1 ea) (T.subst s) := by
      have := hconv.subst hE.1
      rw [inst1_subst] at this
      exact TyConv.head hty this
    refine ⟨r, hrr.convs hconv', hconv'.tmEq (.trans hr ?_)⟩
    exact .appCong hAd' hB' hef hea
  | @beta Δ d σ b A R _ ihb =>
    intro f a X Y u v hX hY hF hA
    obtain ⟨Γ, s, D, Bb, T, hS, hsome, hrep, hd, hb, hT, rfl, hconv⟩ := hF.lam_inv
    obtain ⟨C, uD, vC, hD, hC, hBb, hTc⟩ := hT.lam_inv
    have hPi : TyConv Θ (.pi (D.subst s) (C.subst (upSub s))) (.pi X Y) :=
      (hTc.subst hS).trans hconv
    obtain ⟨hDX, hCY⟩ := hinj Θ _ _ _ _ hPi
    have hA' : CodeRep W ξ Θ A a (D.subst s) := hA.convs hDX.symm
    have hD' := Typed.subst hD hS
    have hE : EnvCodeRep W ξ Θ b (σ.push A) (D :: Γ) (scons a s) := by
      refine ⟨SubOK.cons hS hA'.typed, fun i B hi hl => ?_, fun i B c hi hl hc => ?_⟩
      · cases i with
        | zero => rfl
        | succ i =>
          simp only [Tele.lookup, Option.map_eq_some_iff] at hl
          obtain ⟨B', hB', rfl⟩ := hl
          exact hsome i B' (Or.inr hi) hB'
      · cases i with
        | zero =>
          simp only [Tele.lookup, Option.some.injEq, CEnv.cell_push_zero] at hl hc
          subst hl hc
          rw [subst_rename]; exact hA'
        | succ i =>
          simp only [Tele.lookup, Option.map_eq_some_iff, CEnv.cell_push_succ] at hl hc
          obtain ⟨B', hB', rfl⟩ := hl
          rw [subst_rename]; exact hrep i B' c (Or.inr hi) hB' hc
    obtain ⟨eR, hrR, heR⟩ := ihb (D :: Γ) (scons a s) Bb C hE (by simpa using hb) hBb
    have hC' := Typed.subst hC (hS.up hD')
    have hBb' := Typed.subst hBb (hS.up hD')
    have hCY' : TyConv Θ ((C.subst (upSub s)).inst1 a) (Y.inst1 a) :=
      hCY.subst (SubOK.scons hD'.valid hA'.typed)
    rw [← inst1_upSub] at hrR heR
    rw [← inst1_upSub] at heR
    refine ⟨eR, hrR.convs hCY', hCY'.tmEq (.trans heR (.symm ?_))⟩
    exact .beta hD' hC' hBb' hA'.typed
  | free hn _ => intro Γ s E T hE hR hT; rcases hR.node_cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp_all
  | const hn => intro Γ s E T hE hR hT; rcases hR.node_cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp_all
  | nat hn => intro Γ s E T hE hR hT; rcases hR.node_cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp_all
  | str hn => intro Γ s E T hE hR hT; rcases hR.node_cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp_all
  | letE hn => intro Γ s E T hE hR hT; rcases hR.node_cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp_all
  | proj hn => intro Γ s E T hE hR hT; rcases hR.node_cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp_all
  | succLit =>
    intro f a X Y u v _ _ hF _
    obtain ⟨k, D, hk⟩ := hF.neutral_rigid rfl
    cases hk
  | neutralApp =>
    intro f a X Y u v hX hY hF hA
    have h := CodeRep.spine hX hY hF hA
    exact ⟨_, h, .refl h.typed⟩
  | _ => trivial

/-- **Instantiation of an ordinary Π**: instantiating a represented Π closure,
represented as `Π X, Y`, at an argument represented at `X` gives a type
represented by an expression equal to `Y` at the argument. The argument has
the closure's own domain, so this case needs no injectivity of Π types beyond
the evaluation bridge's. -/
theorem CodeRep.pi_inst {W : World} {ξ : RigidMap} {Θ : Tele} (hinj : PiInjective)
    {Δ d σ b X Y S a a' τ} (hP : CodeRep W ξ Θ (.pi d σ b) (.pi X Y) S)
    (ha : CodeRep W ξ Θ a a' X) (hi : Derives W Δ (.inst (.pi d σ b) a τ)) :
    ∃ t v, CodeRep W ξ Θ τ t (.sort v) ∧ TyEq Θ t (Y.inst1 a') v := by
  obtain ⟨Γ, s, D, Bb, T, hS, hsome, hrep, _, hb, hT, he, _⟩ := hP.pi_inv
  obtain ⟨u, v, hD, hBb, _⟩ := hT.pi_inv
  simp only [SExpr.subst, SExpr.pi.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  cases hi with
  | instPi hev =>
    have hE : EnvCodeRep W ξ Θ b (σ.push a) (D :: Γ) (SExpr.scons a' s) := by
      refine ⟨SubOK.cons hS ha.typed, fun i B hi hl => ?_, fun i B c hi hl hc => ?_⟩
      · cases i with
        | zero => rfl
        | succ i =>
          simp only [Tele.lookup, Option.map_eq_some_iff] at hl
          obtain ⟨B', hB', rfl⟩ := hl
          exact hsome i B' (Or.inr hi) hB'
      · cases i with
        | zero =>
          simp only [Tele.lookup, Option.some.injEq, CEnv.cell_push_zero] at hl hc
          subst hl hc
          rw [SExpr.subst_rename]; exact ha
        | succ i =>
          simp only [Tele.lookup, Option.map_eq_some_iff, CEnv.cell_push_succ] at hl hc
          obtain ⟨B', hB', rfl⟩ := hl
          rw [SExpr.subst_rename]; exact hrep i B' c (Or.inr hi) hB' hc
    obtain ⟨t, ht, htt⟩ := hev.bridge (ξ := ξ) (Θ := Θ) hinj (D :: Γ) (SExpr.scons a' s) Bb _ hE
      (by simpa using hb) hBb
    rw [← SExpr.inst1_upSub] at htt
    exact ⟨t, v, ht, htt⟩

end Kernel.Proof.Nbe
