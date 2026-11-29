/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Builtin.Eq
public import Metalean.SetSemantics.Consistency.Inductive
public import Metalean.SetSemantics.Consistency.NestedModel

public section

universe u

namespace Metalean

open ZFSet

variable {ζ ζ₁ ζ₂ : Sigs}

noncomputable def Env.Model.addQuotient {pre : Env ζ}
    {ηeq : Head ζ (.inductive Eq.sig)} (m : Env.Model.{u} pre) (hwf : EntryWF pre (.quot ηeq)) :
    Env.Model.{u} (pre.snoc (.quot ηeq)) := by
  have heq : Eq.Sem m.atoms ηeq :=
    have .quot hblock := hwf
    Eq.Sem.of_model m hblock
  let equality : Level 0 → ZFSet → ZFSet → ZFSet → ZFSet :=
    fun l α x y => m.atoms (.ind ηeq ⟨0, by decide⟩ (fun _ => l) ![α, x] ![y])
  let fresh : Atom (.snoc ζ .quot) 0 → ZFSet.{u}
    | .quot .here l a r => quotientCarrier (l.eval ![]) a r
    | .quotMk .here l a r x => quotientMk (l.eval ![]) a r x
    | .quotLift .here l₁ l₂ _ _ _ fn _ c =>
      quotientLiftResult (l₁.eval ![]) (l₂.eval ![]) fn c
    | .quotInd .here _ _ _ _ _ _ => proof
    | _ => ∅
  have hatoms := atomBelow.map m.atoms fresh
  have hseparates (l) : EqualitySeparates (l.eval ![]) (equality l) := by
    simpa [equality] using heq.separates l
  have hequality (u b x y) : atomBelow m.atoms fresh
        (.ind (pre.snoc (.quot ηeq) |>.get .here).eqHead
          ⟨0, by decide⟩ (fun _ => u) ![b, x] ![y])
      = equality u b x y :=
    congrFun hatoms (.ind ηeq ⟨0, by decide⟩ (fun _ => u) ![b, x] ![y])
  refine m.snoc fresh (.quot (Quot.RulesSound.ofValues .here equality
    hseparates hequality ?_ ?_ ?_ ?_))
  all_goals intros
  all_goals simp! [atomBelow, fresh, Head.unstep]

inductive IsAxiom : {ζ : Sigs} → {sig : Sig} → Entry ζ sig → Prop
  | intro {ζ : Sigs} {ℓ : Nat} (t : Expr ζ ℓ 0) : IsAxiom (.axiom t)

/-- Model-support predicate for a single environment entry at its declaring predecessor `E`.

Scope:
- Non-inductive entries (`.def`, `.opaque`, `.quot`, and `.axiom`) satisfy `True` here;
  axiom-freedom (`¬ IsAxiom entry`) is required separately by `Env.Model.extend` and `Con`.
- An ordinary inductive block (`ι.nnested = 0`) requires `I.SetSmall E`.
- A genuinely nested inductive block (`ι.nnested ≠ 0`) requires `I.NestedSupported E`, which
  demands `1 ≤ I.level` under every valuation; nothing is claimed for nested blocks that can
  live at level zero (e.g. `Prop` or `Sort u`). -/
@[expose] def Entry.SetSupported {ζ : Sigs} {sig : Sig} (E : Env ζ) : Entry ζ sig → Prop
  | .inductive (ι := ι) I => I.SetSmall E ∨ (ι.nnested ≠ 0 ∧ I.NestedSupported E)
  | _ => True

inductive Env.Prefix.ForallEnv (p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop) :
    {ζ₁ ζ₂ : Sigs} → {E₁ : Env ζ₁} → {E₂ : Env ζ₂} → Env.Prefix E₁ E₂ → Prop
  | refl {ζ : Sigs} {E : Env ζ} : ForallEnv p (Env.Prefix.refl : Env.Prefix E E)
  | step {ζ₁ ζ₂ : Sigs} {sig : Sig} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {entry : Entry ζ₂ sig} {pre : Env.Prefix E₁ E₂} :
    ForallEnv p pre → p E₂ entry → ForallEnv p (pre.step : Env.Prefix E₁ (E₂.snoc entry))

noncomputable def Env.Model.extend {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as)
    (h : Env.Prefix.ForallEnv (fun E entry => ¬ IsAxiom entry ∧ entry.SetSupported E) pre)
    (hE : EnvWF E₂)
    (m : Model E₁) :
    Model E₂ := by
  induction pre with
  | refl => exact m
  | @step ζ₂ sig E₁ E₂ entry pre ih =>
    have hwf : EntryWF E₂ entry :=
      have .snoc _ hwf := hE
      hwf
    have hprefix : Env.Prefix.ForallEnv (fun E entry => ¬ IsAxiom entry ∧ entry.SetSupported E) pre :=
      have .step hprefix _ := h
      hprefix
    have hentry : ¬ IsAxiom entry ∧ entry.SetSupported E₂ :=
      have .step _ hentry := h
      hentry
    have hpre : EnvWF E₂ := hE.comap (.step .refl)
    let m := ih hprefix hpre m
    cases entry with
    | «axiom» type => exact (hentry.1 (.intro type)).elim
    | «opaque» => exact m.addOpaque hpre hwf
    | «def» => exact m.addDef hpre hwf
    | «inductive» I =>
      open Classical in
      if hsmall : I.SetSmall E₂ then
        exact m.addInductive hpre hwf hsmall
      else
        have hnest := hentry.2.resolve_left hsmall
        exact m.addNestedInductive hpre hwf hnest.1 hnest.2
    | quot => exact m.addQuotient hwf

end Metalean
