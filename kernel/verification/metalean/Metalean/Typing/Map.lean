/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
public import Metalean.Syntax.Weakening
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {K₁ : HeadRuleSet ζ₁} {K₂ : HeadRuleSet ζ₂}
  {ℓ n m : Nat} {Γ : Ctx ζ₁ ℓ 0 n} {e₁ e₂ t : Expr ζ₁ ℓ n}

theorem DefeqR.map (pre : E₁.as ⟶ E₂.as) (hK : K₁.MapsTo pre.sigs K₂) :
    E₁[Γ] ⊢[K₁] e₁ ≡ e₂ : t →
    E₂[Γ.map pre.sigs] ⊢[K₂] e₁.map pre.sigs ≡ e₂.map pre.sigs : t.map pre.sigs := by
  intro h
  induction h with simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, -Sum.forall] at *
  | var _ ih =>
    rw [← Ctx.get_map] at ih ⊢
    exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ hr ihtype =>
    rw [← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply, ← Env.get_map pre] at *
    exact .constDF ihtype (hK _ _ hr)
  | indDF _ _ hr ihps ihis =>
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre] at ihps ihis
    have d := DefeqR.indDF ihps ihis (hK _ _ hr)
    simpa [Env.get_map, Inductive.map] using d
  | ctorDF _ _ _ _ _ _ hr ihps ihfields ihrecFields
      ihfieldTypes ihrecFieldTypes ihtype =>
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre] at ihps
    have d := DefeqR.ctorDF ihps
      (by simpa [Env.get_map, Inductive.map, Ctor.map, Field.map] using ihfields)
      (by simpa [Env.get_map, Inductive.map, Ctor.map] using ihrecFields)
      (by simpa [Env.get_map, Inductive.map] using ihfieldTypes)
      (by simpa [Env.get_map, Inductive.map] using ihrecFieldTypes)
      (by simpa [Env.get_map, Inductive.map] using ihtype)
      (hK _ _ hr)
    simpa [Env.get_map, Inductive.map] using d
  | recrDF hallowed _ _ _ _ _ _ hr ihps ihms ihmins
      ihis ihmaj ihresult =>
    have hallowed' := (Inductive.recAllowed_map _ pre.sigs _ _).mpr hallowed
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre] at hallowed'
    have hps := by simpa [-Sum.forall] using ihps
    have hms := by simpa [-Sum.forall] using ihms
    have hmins := by simpa [-Sum.forall] using ihmins
    have his := by simpa [-Sum.forall] using ihis
    have hmaj := by simpa [Env.get_map] using ihmaj
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre] at hps hmaj
    simpa [-Sum.forall] using
      DefeqR.recrDF hallowed' hps hms hmins his hmaj ihresult (hK _ _ hr)
  | appDF _ _ _ _ _ iht iht' ihf ihe ihtype =>
    exact .appDF iht iht' ihf ihe ihtype
  | lamDF _ _ _ _ _ iht iht' iht₂' ihbody ihbody' =>
    exact .lamDF iht iht' iht₂' ihbody ihbody'
  | forallEDF _ _ _ iht ihbody ihbody' =>
    exact .forallEDF iht ihbody ihbody'
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihbody ihe ihtype ihresult =>
    exact .beta iht iht' ihbody ihe ihtype ihresult
  | zeta _ _ _ _ iht ihv ihr ihbody =>
    exact .zeta iht ihv ihr (by simpa using ihbody)
  | eta _ _ _ _ _ iht iht' ihtwk ihewk ihe =>
    exact .eta iht iht' ihtwk ihewk ihe
  | @etaStruct _ _ _ η _ _ _ _ _ _ h _ _ _ hr ihps ihmaj ihrebuild =>
    have hblock : (E₂.get (η.map pre.sigs)).block =
        (E₁.get η).block.map pre.sigs := by simp [Env.get_map]
    generalize h.map pre.sigs = hs at ihrebuild ⊢
    generalize hB : (E₁.get η).block.map pre.sigs = B at hs ihps ihrebuild ⊢
    obtain rfl := hblock.trans hB
    exact .etaStruct hs ihps ihmaj ihrebuild (hK _ _ hr)
  | proofIrrel _ _ _ ihp ihh ihh' => exact .proofIrrel ihp ihh ihh'
  | iota hallowed _ _ _ _ _ _ _ _ hr ihps ihms ihmins ihfields ihrecFields
      ihtype ihlhs ihrhs =>
    have hallowed' := (Inductive.recAllowed_map _ pre.sigs _ _).mpr hallowed
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre] at hallowed'
    have hps := by simpa [-Sum.forall] using ihps
    have hms := by simpa [-Sum.forall] using ihms
    have hmins := by simpa [-Sum.forall] using ihmins
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre]
      at hps ihtype ihlhs ihrhs
    simpa [Env.get_map, -Sum.forall] using
      DefeqR.iota hallowed' hps hms hmins
        (by simpa [Env.get_map, Inductive.map, Ctor.map, Field.map] using ihfields)
        (by simpa [Env.get_map, Inductive.map, Ctor.map] using ihrecFields)
        ihtype ihlhs ihrhs (hK _ _ hr)
  | @auxIota n Γ ι η a c ls u ps ms mins fds recFds hallowed _ _ _ _ _ _ _ _ hr
      ihps ihms ihmins ihfields ihrecFields ihtype ihlhs ihrhs =>
    have hallowed' := (Inductive.recAllowed_map _ pre.sigs _ _).mpr hallowed
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre] at hallowed'
    have hps : ∀ p, E₂[Γ.map pre.sigs] ⊢[K₂] (ps p).map pre.sigs :
        (E₂.get (η.map pre.sigs)).block.paramType ls (fun p => (ps p).map pre.sigs) p := by
      intro p
      simpa [Env.get_map] using ihps p
    have hms : ∀ t, E₂[Γ.map pre.sigs] ⊢[K₂] (ms t).map pre.sigs :
        E₂.allMotiveType (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs) u t := by
      intro t
      simpa using ihms t
    have hmins : ∀ t c₁, E₂[Γ.map pre.sigs] ⊢[K₂] (mins t c₁).map pre.sigs :
        E₂.allCaseFnType (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs)
          (fun t => (ms t).map pre.sigs) t c₁ := by
      intro t c₁
      simpa using ihmins t c₁
    have hfields : ∀ f : Fin (ι.auxCtors a c).ctorNfields,
        E₂[Γ.map pre.sigs] ⊢[K₂] (fds f).map pre.sigs :
          let I := (E₂.get (η.map pre.sigs)).block
          let aux := I.auxSorts a
          let I_a := (E₂.get aux.head).block
          let c' := c.cast aux.nctors_eq.symm
          ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
            (Fin.append (I.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
              fun previous : Fin f.val => (fds (previous.castLE f.isLt.le)).map pre.sigs) := by
      intro f
      have hf := ihfields f
      dsimp only at hf ⊢
      suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = (E₁.get η).block.map pre.sigs →
          E₂[Γ.map pre.sigs] ⊢[K₂] (fds f).map pre.sigs :
            let aux := I₂.auxSorts a
            let I_a := (E₂.get aux.head).block
            let c' := c.cast aux.nctors_eq.symm
            ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I₂.auxLevels a ls}.subst
              (Fin.append (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
                fun previous : Fin f.val => (fds (previous.castLE f.isLt.le)).map pre.sigs) from
        this _ (by simp [Env.get_map])
      rintro _ rfl
      suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
          I_a₂ = (E₁.get ((E₁.get η).block.auxSorts a).head).block.map pre.sigs →
          E₂[Γ.map pre.sigs] ⊢[K₂] (fds f).map pre.sigs :
            let aux := (E₁.get η).block.auxSorts a
            let c' := c.cast aux.nctors_eq.symm
            ((I_a₂.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{
                (E₁.get η).block.auxLevels a ls}.subst
              (Fin.append (((E₁.get η).block.map pre.sigs).auxParams (η.map pre.sigs) a ls
                  (fun p => (ps p).map pre.sigs))
                fun previous : Fin f.val => (fds (previous.castLE f.isLt.le)).map pre.sigs) from
        this _ (by
          change (E₂.get (((E₁.get η).block.auxSorts a).head.map pre.sigs)).block = _
          simp [Env.get_map])
      rintro _ rfl
      exact hf
    have hrecFields : ∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
        E₂[Γ.map pre.sigs] ⊢[K₂] (recFds f).map pre.sigs :
          let I := (E₂.get (η.map pre.sigs)).block
          let aux := I.auxSorts a
          let I_a := (E₂.get aux.head).block
          let c' := c.cast aux.nctors_eq.symm
          ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
            I_a aux.head (I.auxLevels a ls) (I.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
            (Fin.append (I.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
              fun g => (fds (g.cast (aux.ctorArity_eq c).1)).map pre.sigs) := by
      intro f
      have hf := ihrecFields f
      dsimp only at hf ⊢
      suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = (E₁.get η).block.map pre.sigs →
          E₂[Γ.map pre.sigs] ⊢[K₂] (recFds f).map pre.sigs :
            let aux := I₂.auxSorts a
            let I_a := (E₂.get aux.head).block
            let c' := c.cast aux.nctors_eq.symm
            ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
              I_a aux.head (I₂.auxLevels a ls) (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
              (Fin.append (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
                fun g => (fds (g.cast (aux.ctorArity_eq c).1)).map pre.sigs) from
        this _ (by simp [Env.get_map])
      rintro _ rfl
      suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
          I_a₂ = (E₁.get ((E₁.get η).block.auxSorts a).head).block.map pre.sigs →
          E₂[Γ.map pre.sigs] ⊢[K₂] (recFds f).map pre.sigs :
            let aux := (E₁.get η).block.auxSorts a
            let c' := c.cast aux.nctors_eq.symm
            ((I_a₂.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
              I_a₂ (aux.head.map pre.sigs) ((E₁.get η).block.auxLevels a ls)
              (((E₁.get η).block.map pre.sigs).auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
              (Fin.append (((E₁.get η).block.map pre.sigs).auxParams (η.map pre.sigs) a ls
                  (fun p => (ps p).map pre.sigs))
                fun g => (fds (g.cast (aux.ctorArity_eq c).1)).map pre.sigs) from
        this _ (by
          change (E₂.get (((E₁.get η).block.auxSorts a).head.map pre.sigs)).block = _
          simp [Env.get_map])
      rintro _ rfl
      exact hf
    have htype : E₂[Γ.map pre.sigs] ⊢[K₂]
        E₂.auxIotaType (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs)
          (fun t => (ms t).map pre.sigs) a c (fun f => (fds f).map pre.sigs)
          (fun f => (recFds f).map pre.sigs) : .sort u := by
      simpa using ihtype
    have hlhs : E₂[Γ.map pre.sigs] ⊢[K₂]
        E₂.auxIotaLhs (η.map pre.sigs) ls u (fun p => (ps p).map pre.sigs)
          (fun t => (ms t).map pre.sigs) (fun t c₁ => (mins t c₁).map pre.sigs) a c
          (fun f => (fds f).map pre.sigs) (fun f => (recFds f).map pre.sigs) :
        E₂.auxIotaType (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs)
          (fun t => (ms t).map pre.sigs) a c (fun f => (fds f).map pre.sigs)
          (fun f => (recFds f).map pre.sigs) := by
      simpa using ihlhs
    have hrhs : E₂[Γ.map pre.sigs] ⊢[K₂]
        (E₂.get (η.map pre.sigs)).block.auxIotaRhs (η.map pre.sigs) ls u
          (fun p => (ps p).map pre.sigs) (fun t => (ms t).map pre.sigs)
          (fun t c₁ => (mins t c₁).map pre.sigs) a c
          (fun f => (fds f).map pre.sigs) (fun f => (recFds f).map pre.sigs) :
        E₂.auxIotaType (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs)
          (fun t => (ms t).map pre.sigs) a c (fun f => (fds f).map pre.sigs)
          (fun f => (recFds f).map pre.sigs) := by
      simpa [Env.get_map] using ihrhs
    simpa [Env.get_map] using
      DefeqR.auxIota hallowed' hps hms hmins hfields hrecFields htype hlhs hrhs (hK _ _ hr)
  | quotDF _ _ hr ihα ihr => exact .quotDF ihα ihr (hK _ _ hr)
  | quotMkDF _ _ _ hr ihα ihr iha => exact .quotMkDF ihα ihr iha (hK _ _ hr)
  | quotLiftDF _ _ _ _ _ _ hr ihα ihr ihβ ihf ihh iha =>
    rw [← dsimp% Entry.eqHeadNatTrans.naturality_apply, ← Env.get_map pre] at ihh
    exact .quotLiftDF ihα ihr ihβ ihf ihh iha (hK _ _ hr)
  | quotIndDF _ _ _ _ _ _ hr ihα ihr ihβ ihf iha ihresult =>
    exact .quotIndDF ihα ihr ihβ ihf iha ihresult (hK _ _ hr)
  | quotIota _ _ _ _ _ _ _ _ hr ihα ihr ihβ ihf ihh iha ihlhs ihrhs =>
    rw [← dsimp% Entry.eqHeadNatTrans.naturality_apply, ← Env.get_map pre] at ihh
    exact .quotIota ihα ihr ihβ ihf ihh iha ihlhs ihrhs (hK _ _ hr)
  | delta _ _ hr ihtype ihvalue =>
    rw [← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply, ← Env.get_map pre] at ihtype
    rw [← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply,
      ← dsimp% (Entry.defValueNatTrans _).naturality_apply, ← Env.get_map pre] at ihvalue ⊢
    exact .delta ihtype ihvalue (hK _ _ hr)

theorem Defeq.map (pre : E₁.as ⟶ E₂.as) :
    E₁[Γ] ⊢ e₁ ≡ e₂ : t →
    E₂[Γ.map pre.sigs] ⊢ e₁.map pre.sigs ≡ e₂.map pre.sigs : t.map pre.sigs :=
  DefeqR.map pre (HeadRuleSet.MapsTo.all_right pre.sigs .all)

theorem DefeqNoRec.map {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (pre : (E₀.snoc (.inductive I)).as ⟶ E₂.as) :
    DefeqNoRec E₀ I Γ e₁ e₂ t →
    E₂[Γ.map pre.sigs] ⊢ e₁.map pre.sigs ≡ e₂.map pre.sigs : t.map pre.sigs :=
  DefeqR.map pre (HeadRuleSet.MapsTo.all_right pre.sigs .noRec)

theorem TypeEqR.map (pre : E₁.as ⟶ E₂.as) (hK : K₁.MapsTo pre.sigs K₂)
    {t₁ t₂ : Expr ζ₁ ℓ n} :
    TypeEqR E₁ K₁ Γ t₁ t₂ →
    TypeEqR E₂ K₂ (Γ.map pre.sigs) (t₁.map pre.sigs) (t₂.map pre.sigs) := by
  intro h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨u, h⟩ := h
    exact .single ⟨u, by simpa using h.map pre hK⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem TypeEqNoRec.map {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {t₁ t₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (pre : (E₀.snoc (.inductive I)).as ⟶ E₂.as) :
    TypeEqNoRec E₀ I Γ t₁ t₂ →
    E₂[Γ.map pre.sigs] ⊢ t₁.map pre.sigs ≡ t₂.map pre.sigs typ :=
  TypeEqR.map pre (HeadRuleSet.MapsTo.all_right pre.sigs .noRec)

theorem TeleWFR.map (pre : E₁.as ⟶ E₂.as) (hK : K₁.MapsTo pre.sigs K₂)
    {P : Level ℓ → Prop} {T : Ctx ζ₁ ℓ n m} (h : TeleWFR E₁ K₁ P Γ T) :
    TeleWFR E₂ K₂ P (Γ.map pre.sigs) (T.map pre.sigs) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, hu, ht⟩ := ht
    exact .snoc ih ⟨u, hu, by simpa using ht.map pre hK⟩

theorem TeleWF.map (pre : E₁.as ⟶ E₂.as) {P : Level ℓ → Prop} {T : Ctx ζ₁ ℓ n m}
    (h : TeleWF E₁ P Γ T) :
    TeleWF E₂ P (Γ.map pre.sigs) (T.map pre.sigs) :=
  TeleWFR.map pre (HeadRuleSet.MapsTo.all_right pre.sigs .all) h

theorem TeleWFNoRec.map {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {P : Level ℓ → Prop} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {T : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (pre : (E₀.snoc (.inductive I)).as ⟶ E₂.as)
    (h : TeleWFNoRec E₀ I P Γ T) :
    TeleWF E₂ P (Γ.map pre.sigs) (T.map pre.sigs) :=
  TeleWFR.map pre (HeadRuleSet.MapsTo.all_right pre.sigs .noRec) h

theorem CtxWFR.map (pre : E₁.as ⟶ E₂.as) (hK : K₁.MapsTo pre.sigs K₂) :
    CtxWFR E₁ K₁ Γ →
    CtxWFR E₂ K₂ (Γ.map pre.sigs) := by
  intro h
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, ht⟩ := ht
    exact .snoc ih ⟨u, ht.map pre hK⟩

theorem CtxWF.map (pre : E₁.as ⟶ E₂.as) :
    E₁[Γ] ⊢ ok →
    E₂[Γ.map pre.sigs] ⊢ ok :=
  CtxWFR.map pre (HeadRuleSet.MapsTo.all_right pre.sigs .all)

end Metalean
