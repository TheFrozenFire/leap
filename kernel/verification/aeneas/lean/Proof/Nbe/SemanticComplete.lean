import Proof.Nbe.Realize
import Proof.Nbe.SemanticLocality
import Proof.Nbe.SemanticLiterals
import Proof.Nbe.SemanticCert

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Capture completeness and determinacy

`ValDenotes` is a relation: a closure whose terms read a captured cell absent
from its environment denotes once per assignment of that cell. A code is
**capture-complete** (`CVal.Complete`) when every closure in it, and every
λ type's body, has the cells its terms mention, recursively through cells,
spines and head types. Under a reading that is the world's, a complete code
is determinate (`CVal.Complete.determinate`): its denotation is fixed by its
captured cells' denotations (`TermDen.local`), for every code shape except λ
types, whose realization chooses an inferred body type per level and is
taken as a hypothesis here. -/

universe v

variable {V : Type v} [SetTheory V]

/-- A code has at most one denotation at a valuation. -/
def Determinate (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (c : CVal) : Prop :=
  ∀ X Y, ValDenotes W R Δ θ c X → ValDenotes W R Δ θ c Y → X = Y

/-- **Capture completeness**: every closure and λ-type body has the cells
its terms mention, and those cells, spine arguments and head types are
complete; the values among them (cells, spine arguments, a λ type's domain)
and the head types are not λ types; a let-bound local's value term mentions
no index. -/
inductive CVal.Complete (W : World) : CVal → Prop
  | rigid {k ty es} : CVal.Complete W ty → ¬ ty.IsLamType → (∀ a, CElim.app a ∈ es → CVal.Complete W a) →
      (∀ a, CElim.app a ∈ es → ¬ a.IsLamType) → CVal.Complete W (.neutral (.rigid k ty) es)
  | loc {id i ty v es} : CVal.Complete W ty → ¬ ty.IsLamType → (∀ t, v = some t → ∀ j, ¬ Mentions W t j) →
      (∀ a, CElim.app a ∈ es → CVal.Complete W a) → (∀ a, CElim.app a ∈ es → ¬ a.IsLamType) →
      CVal.Complete W (.neutral (.loc id i ty v) es)
  | const {n us c es} : (∀ a, CElim.app a ∈ es → CVal.Complete W a) →
      (∀ a, CElim.app a ∈ es → ¬ a.IsLamType) → CVal.Complete W (.neutral (.const n us c) es)
  | lam {d σ b} : (∀ i, ClosureMentions W d b i → (σ.cell i).isSome) →
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → CVal.Complete W a) →
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ¬ a.IsLamType) →
      CVal.Complete W (.lam d σ b)
  | pi {d σ b} : (∀ i, ClosureMentions W d b i → (σ.cell i).isSome) →
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → CVal.Complete W a) →
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ¬ a.IsLamType) →
      CVal.Complete W (.pi d σ b)
  | lamType {d σ b} : CVal.Complete W d → ¬ d.IsLamType → (∀ i, Mentions W b (i + 1) → (σ.cell i).isSome) →
      (∀ i a, Mentions W b (i + 1) → σ.cell i = some a → CVal.Complete W a) →
      (∀ i a, Mentions W b (i + 1) → σ.cell i = some a → ¬ a.IsLamType) →
      CVal.Complete W (.lamType d σ b)
  | sort {u} : CVal.Complete W (.sort u)
  | nat {k} : CVal.Complete W (.nat k)
  | str {e} : CVal.Complete W (.str e)
  | unused : CVal.Complete W .unused

section Inversion

variable {W : World} {R : Reading V} {Δ : Ctx} {θ : Valuation V}

/-- A neutral code with a nonempty spine denotes through its last
eliminator. -/
theorem ValDenotes.snoc_inv {h : CHead} {es : List CElim} {e : CElim} {X : V}
    (hX : ValDenotes W R Δ θ (.neutral h (es ++ [e])) X) :
    (∃ a F A, e = .app a ∧ ValDenotes W R Δ θ (.neutral h es) F ∧ ValDenotes W R Δ θ a A ∧ X = app F A) ∨
      ∃ n i S, e = .proj n i ∧ ValDenotes W R Δ θ (.neutral h es) S ∧ X = field (i + 1) S := by
  unfold ValDenotes at hX
  generalize hf : SForm.val Δ θ (.neutral h (es ++ [e])) X = f at hX
  cases hX with
  | spineApp hF hA =>
    simp only [SForm.val.injEq, CVal.neutral.injEq] at hf
    obtain ⟨rfl, rfl, ⟨rfl, hes⟩, rfl⟩ := hf
    obtain ⟨rfl, he⟩ := List.append_inj' hes rfl
    simp only [List.cons.injEq, and_true] at he
    exact Or.inl ⟨_, _, _, he, hF, hA, rfl⟩
  | spineProj hS _ =>
    simp only [SForm.val.injEq, CVal.neutral.injEq] at hf
    obtain ⟨rfl, rfl, ⟨rfl, hes⟩, rfl⟩ := hf
    obtain ⟨rfl, he⟩ := List.append_inj' hes rfl
    simp only [List.cons.injEq, and_true] at he
    exact Or.inr ⟨_, _, _, he, hS, rfl⟩
  | _ => simp at hf

/-- A head without eliminators denotes by its head rule. -/
theorem ValDenotes.head_inv {h : CHead} {X : V} (hX : ValDenotes W R Δ θ (.neutral h []) X) :
    (∃ k ty, h = .rigid k ty ∧ X = θ.rigid k ty) ∨ (∃ id i ty v, h = .loc id i ty v ∧ X = θ.loc id) ∨
      ∃ n us c, h = .const n us c ∧ R.ConstDen n us θ.φ X := by
  unfold ValDenotes at hX
  generalize hf : SForm.val Δ θ (.neutral h []) X = f at hX
  cases hX with
  | rigid =>
    simp only [SForm.val.injEq, CVal.neutral.injEq] at hf
    obtain ⟨rfl, rfl, ⟨rfl, -⟩, rfl⟩ := hf
    exact Or.inl ⟨_, _, rfl, rfl⟩
  | loc =>
    simp only [SForm.val.injEq, CVal.neutral.injEq] at hf
    obtain ⟨rfl, rfl, ⟨rfl, -⟩, rfl⟩ := hf
    exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl⟩)
  | const hc =>
    simp only [SForm.val.injEq, CVal.neutral.injEq] at hf
    obtain ⟨rfl, rfl, ⟨rfl, -⟩, rfl⟩ := hf
    exact Or.inr (Or.inr ⟨_, _, _, rfl, hc⟩)
  | _ => simp at hf

/-- A closure denotes through its captured cells' denotations. -/
theorem ValDenotes.lam_inv {d : Std.U32} {σ : CEnv} {b : Std.U32} {X : V}
    (hX : ValDenotes W R Δ θ (.lam d σ b) X) :
    ∃ ρ D F, (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) ∧
      TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D ∧
      (∀ x, x ∈ˢ D → TermDen R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b (F x)) ∧ X = lamV D F := by
  unfold ValDenotes at hX
  generalize hf : SForm.val Δ θ (.lam d σ b) X = f at hX
  cases hX with
  | lam hc hD hF =>
    simp only [SForm.val.injEq, CVal.lam.injEq] at hf
    obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := hf
    exact ⟨_, _, _, hc, hD, hF, rfl⟩
  | _ => simp at hf

/-- A Π closure denotes through its captured cells' denotations. -/
theorem ValDenotes.pi_inv {d : Std.U32} {σ : CEnv} {b : Std.U32} {X : V}
    (hX : ValDenotes W R Δ θ (.pi d σ b) X) :
    ∃ ρ D B, (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) ∧
      TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D ∧
      (∀ x, x ∈ˢ D → TermDen R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b (B x)) ∧ X = piV D B := by
  unfold ValDenotes at hX
  generalize hf : SForm.val Δ θ (.pi d σ b) X = f at hX
  cases hX with
  | pi hc hD hB =>
    simp only [SForm.val.injEq, CVal.pi.injEq] at hf
    obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := hf
    exact ⟨_, _, _, hc, hD, hB, rfl⟩
  | _ => simp at hf

theorem ValDenotes.sort_inv {u : Lvl} {X : V} (hX : ValDenotes W R Δ θ (.sort u) X) :
    X = univ (u θ.φ) := by
  unfold ValDenotes at hX
  generalize hf : SForm.val Δ θ (.sort u) X = f at hX
  cases hX with
  | sort =>
    simp only [SForm.val.injEq, CVal.sort.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
    rfl
  | _ => simp at hf

theorem ValDenotes.str_inv {e : Std.U32} {X : V} (hX : ValDenotes W R Δ θ (.str e) X) :
    TermDen R θ.φ (θ.free Δ) (fun _ => pt) e X := by
  unfold ValDenotes at hX
  generalize hf : SForm.val Δ θ (.str e) X = f at hX
  cases hX with
  | str h =>
    simp only [SForm.val.injEq, CVal.str.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
    exact h
  | _ => simp at hf

theorem ValDenotes.unused_inv {X : V} (hX : ValDenotes W R Δ θ .unused X) : False := by
  unfold ValDenotes at hX
  generalize hf : SForm.val Δ θ .unused X = f at hX
  cases hX <;> simp at hf

/-- A head denotes once: rigid and local heads by the valuation, constants
by the reading. -/
theorem head_determinate (h : CHead) : Determinate W R Δ θ (.neutral h []) := by
  intro X Y hX hY
  rcases hX.head_inv with ⟨k, ty, rfl, rfl⟩ | ⟨id, i, ty, v, rfl, rfl⟩ | ⟨n, us, c, rfl, hc⟩ <;>
    rcases hY.head_inv with ⟨k', ty', he, rfl⟩ | ⟨id', i', ty', v', he, rfl⟩ | ⟨n', us', c', he, hc'⟩ <;>
    simp only [CHead.rigid.injEq, CHead.loc.injEq, CHead.const.injEq, reduceCtorEq] at he
  · obtain ⟨rfl, rfl⟩ := he; rfl
  · obtain ⟨rfl, -⟩ := he; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨nm, ci, hn, hci, -, rfl⟩ := hc
    obtain ⟨nm', ci', hn', hci', -, rfl⟩ := hc'
    obtain rfl := Spec.CNameReads.functional hn hn'
    rw [hci] at hci'; cases hci'
    rfl

/-- A neutral code is determinate when its spine arguments are. -/
theorem spine_determinate (h : CHead) :
    ∀ es : List CElim, (∀ a, CElim.app a ∈ es → Determinate W R Δ θ a) → Determinate W R Δ θ (.neutral h es) := by
  intro es
  induction es using List.reverseRecOn with
  | nil => exact fun _ => head_determinate h
  | append_singleton es e ih =>
    intro hes X Y hX hY
    have ih' := ih fun a ha => hes a (List.mem_append_left _ ha)
    rcases hX.snoc_inv with ⟨a, F, A, rfl, hF, hA, rfl⟩ | ⟨n, i, S, rfl, hS, rfl⟩
    · rcases hY.snoc_inv with ⟨a', F', A', he, hF', hA', rfl⟩ | ⟨_, _, _, he, _, _⟩
      · cases he
        rw [ih' _ _ hF hF', hes a (by simp) _ _ hA hA']
      · cases he
    · rcases hY.snoc_inv with ⟨_, _, _, he, _, _, _⟩ | ⟨n', i', S', he, hS', rfl⟩
      · cases he
      · cases he
        rw [ih' _ _ hS hS']

end Inversion

/-- **Complete codes are determinate**, under a reading that is the world's,
given determinate complete λ types. -/
theorem CVal.Complete.determinate {W : World} {R : Reading V} (hR : ReadingMatches W R) {Δ θ}
    (hLT : ∀ d σ b, CVal.Complete W (.lamType d σ b) → Determinate W R Δ θ (.lamType d σ b)) {c : CVal}
    (hc : CVal.Complete W c) : Determinate W R Δ θ c := by
  induction hc with
  | rigid _ _ _ _ _ ih => exact spine_determinate _ _ ih
  | loc _ _ _ _ _ _ ih => exact spine_determinate _ _ ih
  | const _ _ ih => exact spine_determinate _ _ ih
  | lamType hd hdl hs hcells hcl => exact hLT _ _ _ (.lamType hd hdl hs hcells hcl)
  | sort => intro X Y hX hY; rw [hX.sort_inv, hY.sort_inv]
  | nat =>
    intro X Y hX hY
    exact Denotes_functional (ValDenotes.nat_inv hX) (ValDenotes.nat_inv hY)
  | str => intro X Y hX hY; exact hX.str_inv.functional hY.str_inv
  | unused => intro X Y hX; exact hX.unused_inv.elim
  | @lam d σ b hs _ _ ih =>
    intro X Y hX hY
    obtain ⟨ρ, D, F, hc, hD, hF, rfl⟩ := hX.lam_inv
    obtain ⟨ρ', D', F', hc', hD', hF', rfl⟩ := hY.lam_inv
    have hρ : ∀ i, ClosureMentions W d b i → ρ i = ρ' i := by
      intro i hm
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs i hm)
      exact ih i a hm ha _ _ (hc i a hm ha) (hc' i a hm ha)
    obtain rfl : D = D' := (hD.local hR fun i hm => hρ i (Or.inl hm)).functional hD'
    exact lamV_congr fun x hx => ((hF x hx).local hR
      (push_agree (P := Mentions W b) fun i hm => hρ i (Or.inr hm))).functional (hF' x hx)
  | @pi d σ b hs _ _ ih =>
    intro X Y hX hY
    obtain ⟨ρ, D, B, hc, hD, hB, rfl⟩ := hX.pi_inv
    obtain ⟨ρ', D', B', hc', hD', hB', rfl⟩ := hY.pi_inv
    have hρ : ∀ i, ClosureMentions W d b i → ρ i = ρ' i := by
      intro i hm
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs i hm)
      exact ih i a hm ha _ _ (hc i a hm ha) (hc' i a hm ha)
    obtain rfl : D = D' := (hD.local hR fun i hm => hρ i (Or.inl hm)).functional hD'
    exact piV_congr fun x hx => ((hB x hx).local hR
      (push_agree (P := Mentions W b) fun i hm => hρ i (Or.inr hm))).functional (hB' x hx)

end Kernel.Proof.Nbe
