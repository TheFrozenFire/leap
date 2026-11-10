import Proof.Nbe.BetaCompatible

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Callable compatibility from recorded evidence

`Compat W Δ v τ`: value `v` may be used at type code `τ`. A closure is
compatible with its own type, and compatibility moves only along conversions
the kernel recorded, in either orientation. Values that are not closures carry
no domain. Denotations play no part: two types of one denotation are not
thereby compatible (`True → True` and `False → False` both denote the true
proposition, and `λ h : False, h` is not compatible with the first).

`Compat.domainLinked` reads the evidence back: a closure compatible with `τ`
has its own type joined to a Π-like weak head reduct of `τ` by recorded
comparisons that compare domains (`Derives.piCompare`), possibly after
reduction steps of the intermediate types. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **Compatibility** of a value with a type code, by recorded evidence. -/
inductive Compat (W : World) (Δ : Ctx) : CVal → CVal → Prop
  /-- A closure has its own type: an evaluation of its domain term under an
  environment that agrees with its own on what the closure mentions. -/
  | own {d σ σ' b D} : σ.subst = σ'.subst → (∀ i, ClosureMentions W d b i → σ.cell i = σ'.cell i) →
      EvalD W Δ σ' d D → Compat W Δ (.lam d σ b) (.lamType D σ' b)
  /-- A recorded conversion, in either orientation. -/
  | conv {v τ τ'} : Compat W Δ v τ → (ConvD W Δ τ τ' ∨ ConvD W Δ τ' τ) → Compat W Δ v τ'
  /-- A recorded reduction of the type. -/
  | whnf {v τ τ'} : Compat W Δ v τ → WhnfD W Δ τ τ' → Compat W Δ v τ'
  /-- A value that is no closure: its uses never enter a body. -/
  | data {v τ} : ¬ IsLam v → Compat W Δ v τ

/-- A recorded comparison of a Π-like code with any code: the other side
reduces by recorded steps to a Π-like code with linked domains. -/
def Form.PiReach (W : World) (Δ : Ctx) : Form → Prop
  | .conv x y => (IsPi x → ∃ y', WhnfD W Δ y y' ∧ IsPi y' ∧ PiLinked W Δ x y') ∧
      (IsPi y → ∃ x', WhnfD W Δ x x' ∧ IsPi x' ∧ PiLinked W Δ x' y)
  | .cong x y => (IsPi x → ∃ y', WhnfD W Δ y y' ∧ IsPi y' ∧ PiLinked W Δ x y') ∧
      (IsPi y → ∃ x', WhnfD W Δ x x' ∧ IsPi x' ∧ PiLinked W Δ x' y)
  | _ => True

set_option maxHeartbeats 2000000 in
theorem Derives.piReach {W : World} {Δ f} (h : Derives W Δ f) : f.PiReach W Δ := by
  induction h with
  | convRefl => exact ⟨fun _ => ⟨_, .whnfRefl, ‹_›, Or.inl rfl⟩, fun _ => ⟨_, .whnfRefl, ‹_›, Or.inl rfl⟩⟩
  | convClosure hs =>
    refine ⟨fun hx => ?_, fun hy => ?_⟩
    · obtain ⟨d, b, σ, σ', hxy, -⟩ := id hs
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hx (by simp [IsPi])
      · exact ⟨_, .whnfRefl, trivial, Or.inr (Or.inl hs)⟩
    · obtain ⟨d, b, σ, σ', hxy, -⟩ := id hs
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hy (by simp [IsPi])
      · exact ⟨_, .whnfRefl, trivial, Or.inr (Or.inl hs)⟩
  | convPi hx hy hdx hdy hc hc' =>
    have hc := ConvD.of_oriented hc hc'
    exact ⟨fun _ => ⟨_, .whnfRefl, hy, Or.inr (Or.inr ⟨_, _, hdx, hdy, hc⟩)⟩,
      fun _ => ⟨_, .whnfRefl, hx, Or.inr (Or.inr ⟨_, _, hdx, hdy, hc⟩)⟩⟩
  | convCong _ ih => exact ih
  | congConv _ ih => exact ih
  | congClosure hs =>
    refine ⟨fun hx => ?_, fun hy => ?_⟩
    · obtain ⟨d, b, σ, σ', hxy, -⟩ := id hs
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hx (by simp [IsPi])
      · exact ⟨_, .whnfRefl, trivial, Or.inr (Or.inl hs)⟩
    · obtain ⟨d, b, σ, σ', hxy, -⟩ := id hs
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hy (by simp [IsPi])
      · exact ⟨_, .whnfRefl, trivial, Or.inr (Or.inl hs)⟩
  | congPi hdx hdy hc hc' =>
    have hc := (Derives.cong_of_oriented hc hc').imp Derives.convCong Derives.convCong
    exact ⟨fun _ => ⟨_, .whnfRefl, trivial, Or.inr (Or.inr ⟨_, _, hdx, hdy, hc⟩)⟩,
      fun _ => ⟨_, .whnfRefl, trivial, Or.inr (Or.inr ⟨_, _, hdx, hdy, hc⟩)⟩⟩
  | @convStepL _ x x' y hs _ _ ih =>
    refine ⟨fun hx => absurd hs.step_neutral (by cases x <;> simp_all [IsPi, CVal.IsNeutral]), fun hy => ?_⟩
    obtain ⟨x'', hw, hp, hl⟩ := ih.2 hy
    exact ⟨x'', .whnfStep hs hw, hp, hl⟩
  | @convStepR _ x y y' hs _ _ ih =>
    refine ⟨fun hx => ?_, fun hy => absurd hs.step_neutral (by cases y <;> simp_all [IsPi, CVal.IsNeutral])⟩
    obtain ⟨y'', hw, hp, hl⟩ := ih.1 hx
    exact ⟨y'', .whnfStep hs hw, hp, hl⟩
  | @convProof _ x y _ _ _ hx hy =>
    exact ⟨fun hp => absurd (by cases x <;> simp_all [IsPi, IsTypeOrLit]) hx,
      fun hp => absurd (by cases y <;> simp_all [IsPi, IsTypeOrLit]) hy⟩
  | @convUnit _ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy =>
    exact ⟨fun hp => absurd (by cases x <;> simp_all [IsPi, IsTypeV]) hx,
      fun hp => absurd (by cases y <;> simp_all [IsPi, IsTypeV]) hy⟩
  | @convNatSucc _ x y _ _ hx hy =>
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · cases x <;> simp_all [IsPi, natPred]
    · cases y <;> simp_all [IsPi, natPred]
  | @convNatZero _ x y hx hy =>
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · cases x <;> simp_all [IsPi, NatZero]
    · cases y <;> simp_all [IsPi, NatZero]
  | @convStructEta _ x y h =>
    cases h with
    | etaConv hx =>
      refine ⟨fun hp => absurd (by cases x <;> simp_all [IsPi, IsTypeV]) hx, fun hp => ?_⟩
      simp [IsPi] at hp
  | @convStructEtaR _ x y h =>
    cases h with
    | etaConv hy =>
      refine ⟨fun hp => ?_, fun hp => absurd (by cases y <;> simp_all [IsPi, IsTypeV]) hy⟩
      simp [IsPi] at hp
  | _ => first
    | trivial
    | exact ⟨fun h => by simp [IsPi] at h, fun h => by simp [IsPi] at h⟩

end Kernel.Proof.Nbe
