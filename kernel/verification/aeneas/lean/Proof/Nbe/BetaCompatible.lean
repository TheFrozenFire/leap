import Proof.Nbe.SemanticCases
import Proof.Nbe.SemanticSpecViews

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

variable {history : Spec.DeclHistory}

/-! # β by execution-specific compatibility

The β step of evaluation applies an actual closure to an actual argument. It is
sound when the argument lies in the closure's *own* domain and the closure's
body meets its contract there (`BetaCompatible`), also when the closure denotes
the proof point. No injectivity of Π types is involved.

The own-domain membership comes from the kernel's recorded checks: every
comparison the kernel makes between two Π-like codes compares their domains,
or the codes have one domain term under agreeing environments
(`Derives.piCompare`). Domains are types, never the proof point, so conversion
soundness turns each such comparison into an equality of domain sets, whatever
the closures denote. -/

universe v

variable {V : Type v} [SetTheory V]

/-- A value with a denotation and satisfied leaves. -/
def ValueSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (a : CVal) (z : V) : Prop :=
  ValDenotes W R Δ θ a z ∧ LeafSat W R Δ θ a

/-- `z` lies in the closure's own domain, under every reading of its cells. -/
def OwnDomain (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (d : Std.U32) (σ : CEnv)
    (b : Std.U32) (z : V) : Prop :=
  ∀ ρ D, (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) →
    TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D → z ∈ˢ D

/-- The closure's body contract at `z`: evaluating the body under any value of
denotation `z` gives the body's reading there. -/
def ClosureBody (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (d : Std.U32) (σ : CEnv)
    (b : Std.U32) (z : V) : Prop :=
  ∀ ρ y, (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) →
    TermDen R (σ.subst θ.φ) (θ.free Δ) (push z ρ) b y →
    ∀ a r, ValueSat W R Δ θ a z → EvalD W Δ (σ.push a) b r → ValDenotes W R Δ θ r y

/-- **β compatibility** of an actual function and argument: when the function
is a closure, the argument satisfies some `z` in the closure's own domain at
which the body meets its contract. -/
def BetaCompatible (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (F a : CVal) : Prop :=
  ∀ d σ b, F = .lam d σ b → ∃ z, ValueSat W R Δ θ a z ∧ OwnDomain W R Δ θ d σ b z ∧
    ClosureBody W R Δ θ d σ b z

/-- **β is sound under compatibility**, including for a closure denoting the
proof point. -/
theorem BetaCompatible.sound {W : World} {R : Reading V} {Δ θ d σ b a r f}
    (hc : BetaCompatible W R Δ θ (.lam d σ b) a) (hf : ValDenotes W R Δ θ (.lam d σ b) f)
    (hr : Derives W Δ (.apply (.lam d σ b) a r)) :
    ∃ z, ValueSat W R Δ θ a z ∧ ValDenotes W R Δ θ r (app f z) := by
  obtain ⟨z, hz, hdom, hbody⟩ := hc d σ b rfl
  exact ⟨z, hz, typed_beta hf (fun ρ D hρ hD => hdom ρ D hρ hD)
    (fun ρ y hρ hy hev => hbody ρ y hρ hy a r hz hev) hr⟩

/-! ## The kernel compares Π types by their domains -/

/-- Only neutrals step. -/
theorem Derives.step_neutral {W : World} {Δ v r} (h : Derives W Δ (.step v r)) : v.IsNeutral := by
  cases h <;> trivial

/-- What a comparison of two Π-like codes relates: one code, two closures of
one domain term under agreeing environments, or their domains by conversion. -/
def PiLinked (W : World) (Δ : Ctx) (x y : CVal) : Prop :=
  x = y ∨ SameClosure W x y ∨
    ∃ dx dy, Derives W Δ (.dom x dx) ∧ Derives W Δ (.dom y dy) ∧ (ConvD W Δ dx dy ∨ ConvD W Δ dy dx)

/-- The motive: conversion and congruence of Π-like codes are linked. -/
def Form.PiCompare (W : World) (Δ : Ctx) : Form → Prop
  | .conv x y => IsPi x → IsPi y → PiLinked W Δ x y
  | .cong x y => IsPi x → IsPi y → PiLinked W Δ x y
  | _ => True

/-- **Every kernel comparison of two Π-like codes compares their domains**, or
the codes share one domain term: no conversion rule identifies two Π types
any other way. -/
theorem Derives.piCompare {W : World} {Δ f} (h : Derives W Δ f) : f.PiCompare W Δ := by
  induction h with
  | convRefl => exact fun _ _ => Or.inl rfl
  | convClosure hs => exact fun _ _ => Or.inr (Or.inl hs)
  | convPi _ _ hx hy hc hc' => exact fun _ _ => Or.inr (Or.inr ⟨_, _, hx, hy, ConvD.of_oriented hc hc'⟩)
  | convCong _ ih => exact ih
  | congConv _ ih => exact ih
  | congClosure hs => exact fun _ _ => Or.inr (Or.inl hs)
  | congPi hx hy hc hc' => exact fun _ _ => Or.inr (Or.inr ⟨_, _, hx, hy,
      (Derives.cong_of_oriented hc hc').imp Derives.convCong Derives.convCong⟩)
  | @convStepL _ x _ _ hs =>
    intro hx; have := hs.step_neutral; cases x <;> simp_all [IsPi, CVal.IsNeutral]
  | @convStepR _ _ y _ hs =>
    intro _ hy; have := hs.step_neutral; cases y <;> simp_all [IsPi, CVal.IsNeutral]
  | @convProof _ x _ _ _ _ hx =>
    intro hp; cases x <;> simp_all [IsPi, IsTypeOrLit]
  | @convUnit _ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx =>
    intro hp; cases x <;> simp_all [IsPi, IsTypeV]
  | @convNatSucc _ x _ _ _ hx =>
    intro hp; cases x <;> simp_all [IsPi, natPred, NatZero]
  | @convNatZero _ x _ hx =>
    intro hp; cases x <;> simp_all [IsPi, natPred, NatZero]
  | convStructEta h => intro _ hy; cases h; simp [IsPi] at hy
  | convStructEtaR h => intro hx; cases h; simp [IsPi] at hx
  | _ => first
    | trivial
    | exact fun h _ => by simp [IsPi] at h
    | exact fun _ h => by simp [IsPi] at h

/-! ## Own-domain membership from the recorded checks -/

/-- The semantic facts the joint induction supplies for the domains of a Π-like
code `P`: every evaluation of `P`'s domain is graded with satisfied leaves, is
not a λ type, and denotes a set other than the proof point. -/
def DomainSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (P : CVal) : Prop :=
  ∀ dP, Derives W Δ (.dom P dP) → ValGraded W R Δ θ dP ∧ LeafSat W R Δ θ dP ∧ ¬ dP.IsLamType ∧
    ∃ Y, ValDenotes W R Δ θ dP Y ∧ Y ≠ pt

/-- **Own-domain membership from a recorded comparison.** The kernel compared
the closure's type `lamType Dc σ b` with a Π-like code `P` (in either
orientation), and the argument lies in the meaning of every evaluation of `P`'s
domain. Then it lies in the closure's own domain. The proof uses conversion
soundness on the domains only, which are types: what the closure denotes,
the proof point included, plays no part. -/
theorem ownDomain_of_check {W : World} {R : Reading V} (hCS : ConvSound W R) {Δ θ d σ b Dc P z}
    (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ)
    (hown : ∀ ρ D, (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) →
      TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D → ValDenotes W R Δ θ Dc D ∧ D ≠ pt)
    (hDc : ValGraded W R Δ θ Dc ∧ LeafSat W R Δ θ Dc) (hDcL : ¬ Dc.IsLamType)
    (hP : IsPi P) (hPd : DomainSat W R Δ θ P)
    (hlink : ConvD W Δ (.lamType Dc σ b) P ∨ ConvD W Δ P (.lamType Dc σ b))
    (hz : ∀ dP S, Derives W Δ (.dom P dP) → ValDenotes W R Δ θ dP S → z ∈ˢ S) :
    OwnDomain W R Δ θ d σ b z := by
  intro ρ D hρ hD
  obtain ⟨hDcD, hDpt⟩ := hown ρ D hρ hD
  -- Equality of the closure's domain with one evaluation of `P`'s domain.
  have key : ∀ dP Y, Derives W Δ (.dom P dP) → ConvD W Δ Dc dP ∨ ConvD W Δ dP Dc →
      ValDenotes W R Δ θ dP Y → Y ≠ pt → D ≠ pt → D = Y := by
    intro dP Y hdP hc hY hYpt _
    obtain ⟨hg, hl, hL, -⟩ := hPd dP hdP
    rcases hc with hc | hc
    · exact hCS.denotes hSW hFS hDc.2 hl hDc.1 hg hDcL hL hDcD hY hc hDpt hYpt
    · exact (hCS.denotes hSW hFS hl hDc.2 hg hDc.1 hL hDcL hY hDcD hc hYpt hDpt).symm
  have hlinked : PiLinked W Δ (.lamType Dc σ b) P ∨ PiLinked W Δ P (.lamType Dc σ b) := by
    rcases hlink with h | h
    · exact Or.inl (h.piCompare trivial hP)
    · exact Or.inr (h.piCompare hP trivial)
  -- The domain of `P` that is linked to the closure's.
  have hpick : ∃ dP, Derives W Δ (.dom P dP) ∧ (dP = Dc ∨ ConvD W Δ Dc dP ∨ ConvD W Δ dP Dc) := by
    rcases hlinked with h | h
    · rcases h with rfl | ⟨_, _, _, _, (⟨h, -⟩ | ⟨h, -⟩), -⟩ | ⟨dx, dy, hx, hy, hc⟩
      · exact ⟨Dc, .domLamType, Or.inl rfl⟩
      · cases h
      · cases h
      · cases hx; exact ⟨dy, hy, Or.inr hc⟩
    · rcases h with rfl | ⟨_, _, _, _, (⟨-, h⟩ | ⟨-, h⟩), -⟩ | ⟨dx, dy, hx, hy, hc⟩
      · exact ⟨Dc, .domLamType, Or.inl rfl⟩
      · cases h
      · cases h
      · cases hy; exact ⟨dx, hx, Or.inr hc.symm⟩
  obtain ⟨dP, hdP, hrel⟩ := hpick
  obtain ⟨-, -, -, Y, hY, hYpt⟩ := hPd dP hdP
  have hzY := hz dP Y hdP hY
  rcases hrel with rfl | hc
  · -- `P` is the closure's own type: its domain is the closure's domain code.
    exact hz _ D hdP hDcD
  · rw [key dP Y hdP hc hY hYpt hDpt]; exact hzY

/-- **A closure exposed by β or δ**: a closure whose own type is the Π-like
code it is used at needs no comparison; its domain code is its own. -/
theorem ownDomain_of_own_type {W : World} {R : Reading V} (hCS : ConvSound W R)
    {Δ θ d σ b Dc z} (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ)
    (hown : ∀ ρ D, (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) →
      TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D → ValDenotes W R Δ θ Dc D ∧ D ≠ pt)
    (hDc : ValGraded W R Δ θ Dc ∧ LeafSat W R Δ θ Dc) (hDcL : ¬ Dc.IsLamType)
    (hPd : DomainSat W R Δ θ (.lamType Dc σ b))
    (hz : ∀ S, ValDenotes W R Δ θ Dc S → z ∈ˢ S) :
    OwnDomain W R Δ θ d σ b z :=
  ownDomain_of_check (P := .lamType Dc σ b) hCS hSW hFS hown hDc hDcL (by simp [IsPi]) hPd (Or.inl .convRefl) fun dP S h hS => by
    cases h; exact hz S hS

/-- **Own-domain membership survives substitution.** A check made on a source
closure at the source valuation `θ'` (its rigid variables bound to the actual
values' denotations) gives own-domain membership for an actual closure of the
same terms whose mentioned cells denote what the source cells denote: the
membership reads only the domain term and the cells' denotations. -/
theorem OwnDomain.transfer {W : World} {R : Reading V} {Δ θ θ' d σ₀ σ b z}
    (h : OwnDomain W R Δ θ' d σ₀ b z) (hs : σ₀.subst = σ.subst) (hφ : θ'.φ = θ.φ)
    (hloc : θ'.loc = θ.loc)
    (hcells : ∀ i a₀, ClosureMentions W d b i → σ₀.cell i = some a₀ →
      ∃ a, σ.cell i = some a ∧ ∀ y, ValDenotes W R Δ θ a y → ValDenotes W R Δ θ' a₀ y) :
    OwnDomain W R Δ θ d σ b z := by
  intro ρ D hρ hD
  refine h ρ D (fun i a₀ hm ha₀ => ?_) ?_
  · obtain ⟨a, ha, hden⟩ := hcells i a₀ hm ha₀
    exact hden _ (hρ i a hm ha)
  · have hfree : θ'.free Δ = θ.free Δ := by
      funext i; simp only [Valuation.free, hloc]
    rw [hs, hφ, hfree]; exact hD

end Kernel.Proof.Nbe
