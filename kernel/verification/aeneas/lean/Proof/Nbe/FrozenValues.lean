import Proof.Nbe.FrozenTerms
import Proof.Nbe.TagVariantSupport

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

mutual
/-- A value observes only supported baseline syntax. Captures outside the terms' support impose no condition. -/
inductive CVal.Frozen (W : World) : CVal → Prop
  | neutral {h es} : CHead.Frozen W h → (∀ a, CElim.app a ∈ es → CVal.Frozen W a) →
      CVal.Frozen W (.neutral h es)
  | lam {d σ b} : FrozenTerm W d → FrozenTerm W b →
      (∀ i a, (Mentions W d i ∨ Mentions W b (i + 1)) → σ.cell i = some a → CVal.Frozen W a) →
      CVal.Frozen W (.lam d σ b)
  | pi {d σ b} : FrozenTerm W d → FrozenTerm W b →
      (∀ i a, (Mentions W d i ∨ Mentions W b (i + 1)) → σ.cell i = some a → CVal.Frozen W a) →
      CVal.Frozen W (.pi d σ b)
  | lamType {d σ b} : CVal.Frozen W d → FrozenTerm W b →
      (∀ i a, Mentions W b (i + 1) → σ.cell i = some a → CVal.Frozen W a) →
      CVal.Frozen W (.lamType d σ b)
  | sort {u} : CVal.Frozen W (.sort u)
  | nat {n} : CVal.Frozen W (.nat n)
  | str {e} : FrozenTerm W e → CVal.Frozen W (.str e)
  | unused : CVal.Frozen W .unused
/-- Observable neutral heads contain only frozen types; declaration evaluation introduces no term-level local heads. -/
inductive CHead.Frozen (W : World) : CHead → Prop
  | rigid {k ty} : CVal.Frozen W ty → CHead.Frozen W (.rigid k ty)
  | const {n us c} : CHead.Frozen W (.const n us c)
end

/-- Class-tag variation preserves the syntax and captures observed by frozen values. -/
theorem CVal.Frozen.tagVariant {W c c' fits} (h : CVal.Frozen W c)
    (variant : TagVariant fits c c') : CVal.Frozen W c' := by
  induction h using CVal.Frozen.rec
    (motive_2 := fun head _ => ∀ head', CHead.TagVariant fits head head' → CHead.Frozen W head')
    generalizing c' with
  | neutral head _ headIH args =>
    obtain ⟨h', _, rfl, heads, spine⟩ := variant.neutral_inv
    refine .neutral ?_ fun a' member => ?_
    · exact headIH _ heads
    · obtain ⟨a, member, related⟩ := CElim.TagVariants.app_rev spine a' member
      exact args a member related
  | lam dom body _ cells =>
    cases variant with
    | lam env =>
      refine .lam dom body fun i a' used found => ?_
      obtain ⟨a, found, related⟩ := CEnv.TagVariant.cell_rev env found
      exact cells i a used found related
  | pi dom body _ cells =>
    cases variant with
    | pi env =>
      refine .pi dom body fun i a' used found => ?_
      obtain ⟨a, found, related⟩ := CEnv.TagVariant.cell_rev env found
      exact cells i a used found related
  | lamType dom body _ domain cells =>
    cases variant with
    | lamType related env =>
      refine .lamType (domain related) body fun i a' used found => ?_
      obtain ⟨a, found, related⟩ := CEnv.TagVariant.cell_rev env found
      exact cells i a used found related
  | sort => rw [variant.sort_inv]; exact .sort
  | nat => rw [variant.nat_inv]; exact .nat
  | str term => rw [variant.str_inv]; exact .str term
  | unused => cases variant; exact .unused
  | rigid type ih => rename_i head related; cases related; exact .rigid type
  | const => rename_i head related; cases related; exact .const

/-- The values captured at indices observable by one term are frozen. -/
def CEnv.FrozenOn (W : World) (σ : CEnv) (e : U32) : Prop :=
  ∀ i a, Mentions W e i → σ.cell i = some a → a.Frozen W

/-- The application arguments in an elimination list are frozen. -/
def CElim.FrozenAll (W : World) (es : List CElim) : Prop :=
  ∀ a, CElim.app a ∈ es → a.Frozen W

/-- Every value in an argument list is frozen. -/
def FrozenArgs (W : World) (xs : List CVal) : Prop := ∀ a ∈ xs, a.Frozen W

/-- A cell-free root has no captured source dependencies. -/
theorem CEnv.frozen_root (W : World) (ps us e) : (CEnv.root ps us).FrozenOn W e := by
  intro i a _ found
  simp [CEnv.root, CEnv.cell, CEnv.cells] at found

/-- Frozen captures restrict to direct same-binder subterms. -/
theorem CEnv.FrozenOn.sub {W : World} {σ : CEnv} {e child : U32} (env : σ.FrozenOn W e)
    (mentions : ∀ i, Mentions W child i → Mentions W e i) : σ.FrozenOn W child :=
  fun i a occurrence cell => env i a (mentions i occurrence) cell

/-- Pushing a frozen value supplies the new innermost dependency of a binder body. -/
theorem CEnv.FrozenOn.under {W : World} {σ : CEnv} {e body : U32} {a : CVal} (env : σ.FrozenOn W e)
    (mentions : ∀ i, Mentions W body (i + 1) → Mentions W e i)
    (value : a.Frozen W) : (σ.push a).FrozenOn W body := by
  intro i b occurrence cell
  cases i with
  | zero => cases Option.some.inj cell; exact value
  | succ i => exact env i b (mentions i occurrence) cell

/-- Agreement transports the observed frozen cells without inspecting unused captures. -/
theorem CEnv.FrozenOn.agree {W e σ σ'} (env : σ.FrozenOn W e) (agreement : Agree W e σ σ') :
    σ'.FrozenOn W e := by
  intro i a mentioned found
  exact env i a mentioned ((agreement.2 i mentioned).trans found)

/-- A rigid binder variable has a frozen type. -/
theorem CVal.Frozen.rigidVar {W k d} (domain : d.Frozen W) : (CVal.rigidVar k d).Frozen W :=
  .neutral (.rigid domain) (by simp)

/-- The neutral head of a frozen value is frozen. -/
theorem CVal.Frozen.head {W h es} (value : (CVal.neutral h es).Frozen W) : h.Frozen W := by
  cases value
  assumption

/-- Every stored application argument of a frozen neutral is frozen. -/
theorem CVal.Frozen.spine {W h es} (value : (CVal.neutral h es).Frozen W) : CElim.FrozenAll W es := by
  cases value
  assumption

/-- An exact constant head with no arguments has no syntax references. -/
theorem CVal.frozen_const (W : World) (n us c) : (CVal.neutral (.const n us c) []).Frozen W :=
  .neutral .const (by simp)

/-- A named constant is frozen independently of its fitting class. -/
theorem World.Named.frozen {W : World} {n : U32} {us : List Lvl} {value : CVal} (named : W.Named n us value) : value.Frozen W := by
  obtain ⟨c, _, rfl⟩ := named
  exact CVal.frozen_const _ _ _ _

/-- Frozen eliminations retain their arguments under concatenation. -/
theorem CElim.FrozenAll.append {W xs ys} (left : CElim.FrozenAll W xs) (right : CElim.FrozenAll W ys) :
    CElim.FrozenAll W (xs ++ ys) := by
  intro a member
  rcases List.mem_append.mp member with member | member
  · exact left a member
  · exact right a member

/-- A frozen value retains its support when extended by a frozen elimination. -/
theorem CVal.Frozen.snoc {W : World} {value : CVal} {elim : CElim} (frozen : value.Frozen W)
    (arg : ∀ a, elim = .app a → a.Frozen W) : (value.snoc elim).Frozen W := by
  cases frozen with
  | neutral head spine =>
    exact .neutral head (CElim.FrozenAll.append spine (by
      intro a member
      simp only [List.mem_singleton] at member
      exact arg a member.symm))
  | lam d b cells => exact .lam d b cells
  | pi d b cells => exact .pi d b cells
  | lamType d b cells => exact .lamType d b cells
  | sort => exact .sort
  | nat => exact .nat
  | str e => exact .str e
  | unused => exact .unused

/-- Every leading application argument of a frozen spine is frozen. -/
theorem CElim.FrozenAll.leadingArgs {W es} (frozen : CElim.FrozenAll W es) :
    FrozenArgs W (Nbe.leadingArgs es).1 := by
  induction es with
  | nil => simp [Nbe.leadingArgs, FrozenArgs]
  | cons elim es ih =>
    cases elim with
    | app a =>
      intro b member
      simp only [Nbe.leadingArgs, List.mem_cons] at member
      rcases member with rfl | member
      · exact frozen b (by simp)
      · exact ih (fun b hb => frozen b (List.mem_cons_of_mem _ hb)) b member
    | proj n i => simp [Nbe.leadingArgs, FrozenArgs]

/-- Every argument in an exact application-only spine is frozen. -/
theorem CElim.FrozenAll.appArgs {W es args} (frozen : CElim.FrozenAll W es)
    (read : Nbe.appArgs es = some args) : FrozenArgs W args := by
  induction es generalizing args with
  | nil => cases read; simp [FrozenArgs]
  | cons elim es ih =>
    cases elim with
    | proj n i => cases read
    | app a =>
      simp only [Nbe.appArgs, Option.map_eq_some_iff] at read
      obtain ⟨rest, found, rfl⟩ := read
      intro b member
      rcases List.mem_cons.mp member with rfl | member
      · exact frozen b (by simp)
      · exact ih (fun b hb => frozen b (List.mem_cons_of_mem _ hb)) found b member

end Kernel.Proof.Nbe
