module

public import ModuleTheory.StepTransport
import Mathlib.Tactic.FinCases

/-!
# Transporting a quotient step (X2)

A quotient member step at the home binds one role of its family's head; along a world morphism the
receiver binds the mapped role of the mapped head at the placed occurrence, reading the signature
at the placed capture and the quotient prerequisites at the placed operands. The head
specifications move with the head (their only environment dependence is the family's `Eq`).
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The head specification of a quotient role along a head renaming. -/
theorem quotHeadSpec_mapHead {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {r : HeadRen ζ₁ ζ₂}
    (hE : EnvMap E₁ E₂ r) {η : Head ζ₁ .quot} {k : KQuotKind} {ℓ : Nat} {ls : List (Level ℓ)}
    {H : HeadSpec ζ₁ ℓ} (h : quotHeadSpec E₁ η k ls = some H) :
    ∃ H', quotHeadSpec E₂ (r.apply η) k ls = some H' ∧ H'.type = H.type.mapHead r := by
  cases k <;> rcases ls with _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩ <;>
    simp only [quotHeadSpec, Option.some.injEq, reduceCtorEq] at h ⊢ <;> subst h <;>
    refine ⟨_, rfl, ?_⟩ <;>
    simp [HeadSpec.type, Expr.mapHead, Quot.relType, Quot.compatType, Quot.motiveType,
      Quot.minorType, hE.get_eqHead η]
  all_goals constructor <;> (funext i; fin_cases i <;> rfl)

/-- The level-parameter instance of a quotient role's specification at a renamed arity. -/
theorem quotSpec_arity {ζ : Sigs} {E : Env ζ} {η : Head ζ .quot} {k : KQuotKind} {n n' : Nat}
    (h : n = n') {A : Expr ζ n 0} {H : HeadSpec ζ n}
    (spec : quotHeadSpec E η k ((List.finRange n).map Level.param) = some H)
    (conv : E[.nil] ⊢ A ≡ H.type typ) :
    ∃ H', quotHeadSpec E η k ((List.finRange n').map Level.param) = some H' ∧
      (E[.nil] ⊢ arityExpr h A ≡ H'.type typ) := by
  subst h
  exact ⟨H, spec, conv⟩

/-- The quotient prerequisites of a placed site: each handle relocated. -/
def QuotOperands.reloc (ρ : Reloc) (ops : QuotOperands) : QuotOperands :=
  ⟨ρ.decl ops.eqFormer, ρ.decl ops.eqCtor, ops.family.map ρ.decl, ops.mkHandle.map ρ.decl⟩

theorem QuotOperands.bind_placed {φ : Placement → Placement} {ρ : Reloc} {c c' : Capture Nat}
    (refs : ∀ n p, resolveAt c n = some p → resolveAt c' (ρ.decl n) = some (φ p))
    {ops : QuotOperands} {q : QuotCapture} (h : ops.Bind c q) : (ops.reloc ρ).Bind c' (q.map φ) := by
  obtain ⟨hf, hc, hfam, hmk⟩ := h
  refine ⟨refs _ _ hf, refs _ _ hc, ?_, ?_⟩
  · rcases hfam with ⟨h₁, h₂⟩ | ⟨n, p, h₁, h₂, h₃⟩
    · exact .inl ⟨by simp [QuotOperands.reloc, h₁], by simp [QuotCapture.map, h₂]⟩
    · exact .inr ⟨ρ.decl n, φ p, by simp [QuotOperands.reloc, h₁], by simp [QuotCapture.map, h₂],
        refs _ _ h₃⟩
  · rcases hmk with ⟨h₁, h₂⟩ | ⟨n, p, h₁, h₂, h₃⟩
    · exact .inl ⟨by simp [QuotOperands.reloc, h₁], by simp [QuotCapture.map, h₂]⟩
    · exact .inr ⟨ρ.decl n, φ p, by simp [QuotOperands.reloc, h₁], by simp [QuotCapture.map, h₂],
        refs _ _ h₃⟩

theorem eqRole_map {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ) {q : QuotCapture}
    {η : Head Ws.ζ (.inductive Eq.sig)} (h : eqRole q Ws η) : eqRole (q.map φ) Wt (m.ρ.apply η) := by
  obtain ⟨hf, hc, hb⟩ := h
  exact ⟨m.coord _ _ hf, m.coord _ _ hc, by rw [EnvMap.get_block m.env η, hb, eq_block_mapHead]⟩

theorem quotRole_map {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) (k : KQuotKind) (η : Head ζ₁ .quot) :
    (quotRole k η).map p = quotRole k (η.map p) := by
  cases k <;> rfl

/-- X2 for a quotient member: the receiver binds the mapped role of the mapped family. -/
theorem quotMember_transported {C : CaptureData Nat} {s₀ t₀ : ModuleCut Nat} {Ws₀ Ws₁ Wt₀ : TWorld}
    {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ) (wf : EnvWF Wt₀.E)
    {o : Placement} {sigS sigT : ReadSite Nat} {sig : SignatureView Nat} {kind : KQuotKind}
    (src : StepQuotMemberAt C s₀ o sigS sig kind Ws₀ Ws₁)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacant : Wt₀.coord (φ o) = none)
    (vacantRole : ∀ (ηQ : Head Ws₀.ζ .quot) (family : Placement),
      (C.quotient o).family = some family → Ws₀.coord family = some (.quotTy ηQ) →
      ∀ p, Wt₀.coord p ≠ some (quotRole kind (m.ρ.apply ηQ)))
    {ρ : Reloc} (nd' : (sig.params.map ρ.name).Nodup)
    (tree : TreePlaced (capAt id C s₀ o sigS).cells (capAt id C t₀ (φ o) sigT).cells ρ sig.ty)
    (refs : TreeRefsPlaced φ ρ (capAt id C s₀ o sigS) (capAt id C t₀ (φ o) sigT) sig.ty)
    (capPlaced : CapturePlaced C φ o (φ o))
    (opsRefs : ∀ n p, resolveAt (capAt id C s₀ o sigS) n = some p →
      resolveAt (capAt id C t₀ (φ o) sigT) (ρ.decl n) = some (φ p)) :
    ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
      StepQuotMemberAt C t₀ (φ o) sigT (SignatureView.reloc ρ sig) kind Wt₀ Wt₁ := by
  obtain ⟨_, ηQ, family, A, u, Hspec, ops, hrow, hkind, hne, hbind, hfam, hcoord, heq, hif, hspec,
    hread, hconv, hζ, hE, ext, hb'⟩ := src
  have same := bindings_members hb hb'
  have hb'' := bindingsExtend_congr same hb
  obtain ⟨Wt₁, ⟨extt, m₁, stepExt⟩, hwf, hζt, hEt⟩ := ext_exists_bindRole m hζ hE hb'' reflect
    (fun rc' hrc' => by
      rw [eq_of_heq (hrc'.symm.trans (roleCoord_map_self hζ ext.sigs _)), quotRole_mapHead]
      exact vacantRole ηQ family hfam hcoord) vacant wf
  have len : sig.params.length = (sig.params.map ρ.name).length := (List.length_map _).symm
  obtain ⟨H₁, hH₁, hty₁⟩ := quotHeadSpec_mapHead m.env hspec
  have conv₁ : Wt₀.E[.nil] ⊢ A.mapHead m.ρ ≡ H₁.type typ := by
    rw [hty₁]; exact typeEq_mapHead m.env hconv
  obtain ⟨H₂, hH₂, conv₂⟩ := quotSpec_arity len hH₁ conv₁
  have hq' : C.quotient (φ o) = (C.quotient o).map φ := capPlaced
  refine ⟨Wt₁, ext_congr (fun p => (same p).symm) ⟨extt, m₁, stepExt⟩, hwf, nd', m.ρ.apply ηQ, φ family,
    arityExpr len (A.mapHead m.ρ), arityLevel len u, H₂, ops.reloc ρ, ?_, ?_, hne, ?_, ?_,
    m.coord _ _ hcoord, ?_, ?_, hH₂, ?_, conv₂, hζt, hEt, extt, ?_⟩
  · rw [hq']; simp [QuotCapture.map, hrow]
  · rw [hq']; simp [QuotCapture.map, hkind]
  · rw [hq']; exact QuotOperands.bind_placed opsRefs hbind
  · rw [hq']; simp [QuotCapture.map, hfam]
  · rw [hq', EnvMap.get_eqHead m.env ηQ]; exact eqRole_map m heq
  · rw [hq']
    split
    · rename_i hk; rw [if_pos hk] at hif; simp [QuotCapture.map, hif]
    · rename_i hk
      rw [if_neg hk] at hif
      obtain ⟨mk, hmk, hmkc⟩ := hif
      exact ⟨φ mk, by simp [QuotCapture.map, hmk], m.coord _ _ hmkc⟩
  · have := ClosedReadAt.placed m wf tree refs nd' hread
    dsimp only at this
    rw [show (Expr.sort u : Expr Ws₀.ζ sig.params.length 0).mapHead m.ρ = .sort u from rfl,
      sort_arity] at this
    exact this
  · refine bindingsExtend_congr ?_ stepExt.2.1
    intro p
    have hrc : roleCoordMapHead m₁.ρ ((quotRole kind ηQ).map ext.sigs) =
        (quotRole kind (m.ρ.apply ηQ)).map extt.sigs := by
      rw [quotRole_map, quotRole_mapHead, quotRole_map, envPrefix_eq ext exts, stepExt.1 ηQ]
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_singleton] at hq
      subst hq
      rw [List.mem_singleton]
      exact congrArg (Prod.mk (φ o)) hrc
    · intro hp
      rw [List.mem_singleton] at hp
      subst hp
      rw [← hrc]
      exact List.mem_map_of_mem (f := fun (p : Placement × RoleCoord (ζ := Ws₁.ζ)) =>
        (φ p.1, roleCoordMapHead m₁.ρ p.2)) (List.mem_singleton_self _)

end Leap.ModuleTheory
