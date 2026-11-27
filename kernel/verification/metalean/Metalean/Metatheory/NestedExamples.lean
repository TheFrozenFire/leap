/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.Syntax.Structure
public import Metalean.Metatheory.SubjectReduction
import Metalean.Typing.Substitution

@[expose] public section

/-!
# Certified Nested Inductive Examples

Well-formed environments (`EnvWF`) exercising the certified nested inductive calculus `(M1)`–`(M10)`
and `IsStructure.projectable`:

1. `treeEnv`: `List` and `Tree` with `node : List Tree → Tree`.
2. `boxWrapEnv`: universe-polymorphic one-field structure `Box.{u} (A : Sort u) : Sort u`
   (certified via `IsStructure.projectable`) and nested `Wrap.{u}` with `wrap : Box.{u} Wrap → Wrap`.
3. `forestEnv`: `List`, parameterized nested `PTree (A : Type) : Type`, and `Forest` nested
   through the nested container `PTree` (with two mutually recursive auxiliary views
   `PTree Forest` and `List (PTree Forest)`).
4. Edge examples from `ideas/nested-inductive-metatheory.md`:
   - `bigIxEnv`: `BigIx : Type 1 → Type` (unrestricted index universe `(M2)`);
   - `rgTreeEnv`: `RGBox.{u}` and `RGTree.{u}` with `node : (Prop → RGBox.{u} RGTree) → RGTree`
     (unrestricted recursive-field binder universe `(M4)`);
   - `propTEnv`: `PropBox (P : Prop) : Type` and `PropT : Prop` with `node : PropBox PropT → PropT`
     (unequal outer and container result levels permitted by `(M6)`);
   - `voidBEnv`: empty `Prop` container `VoidP (X : Type) : Prop` inside `VoidB : Type`
     (vacuous `(M6)` when `auxNctors = 0`).
5. `negEnv`: `False`, `Neg (X : Type) : Type | mk : (X → False) → Neg X`, and
   `NegB : Type | node : Neg NegB → NegB` with zero IH slots, showing the negative-container
   example satisfies `(M1)`–`(M10)`.
-/

namespace Metalean.NestedExamples

open CategoryTheory

noncomputable section

/-! ### Helper constructors -/

abbrev fin1 {α : Sort _} (x : α) : Fin 1 → α := fun _ => x

abbrev fin2 {α : Sort _} (x y : α) : Fin 2 → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

theorem noSelf_ind_here {ζ : Sigs} {ι : IndSig} {ℓ n : Nat}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr (ζ.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι.nindices s) → Expr (ζ.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, (ps p).NoSelfCtorRecr) (his : ∀ i, (is i).NoSelfCtorRecr) :
    (Expr.ind Head.here s ls ps is).NoSelfCtorRecr :=
  ⟨hps, his⟩

theorem noSelf_ind_there {ζ : Sigs} {ι ι' : IndSig} {ℓ n : Nat}
    {η : Head ζ (.inductive ι')} {s : Fin ι'.nsorts} {ls : Fin ι'.nlevels → Level ℓ}
    {ps : Fin ι'.nparams → Expr (ζ.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι'.nindices s) → Expr (ζ.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, (ps p).NoSelfCtorRecr) (his : ∀ i, (is i).NoSelfCtorRecr) :
    (Expr.ind (.there η) s ls ps is).NoSelfCtorRecr :=
  ⟨hps, his⟩

theorem teleNil {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 n} :
    TeleWFR E K P Γ (Tele.nil : Ctx ζ ℓ n n) :=
  Tele.Forall.nil

theorem teleSnoc {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n m : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m} {t : Expr ζ ℓ m}
    (hΔ : TeleWFR E K P Γ Δ) (u : Level ℓ) (hP : P u)
    (ht : E[Γ ++ Δ] ⊢[K] t : .sort u) :
    TeleWFR E K P Γ (Tele.snoc Δ t) :=
  Tele.Forall.snoc hΔ ⟨u, hP, ht⟩

theorem idxZero {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin ι.nsorts} (h0 : ι.nindices s = 0)
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} :
    I.IdxWF E Γ s ls ps is :=
  fun i => Fin.elim0 (i.cast h0)

theorem level_one_le_imax_one {ℓ m : Nat} {ls : Fin m → Level ℓ} :
    (Level.one : Level ℓ) ≤ Level.one.imax ((Level.one : Level m){ls}) :=
  Level.le_imax_iff.mpr fun ν h => by simp [Level.eval_inst] at h

theorem level_param0_le_imax_self :
    (Level.param (0 : Param 1)) ≤
      (Level.param (0 : Param 1)).imax ((Level.param (0 : Param 1)){fin1 (Level.param (0 : Param 1))}) :=
  Level.le_imax_iff.mpr fun ν h => by simpa [Level.eval_inst, fin1] using h

theorem env_get_here {ζ : Sigs} {sig : Sig} (E : Env ζ) (e : Entry ζ sig) :
    (E.snoc e).get .here = e.map (.step .refl) := rfl

theorem env_get_there {ζ : Sigs} {sig sig' : Sig} (E : Env ζ) (e : Entry ζ sig')
    (η : Head ζ sig) :
    (E.snoc e).get (.there η) = (E.get η).map (.step .refl) := rfl

theorem indHere {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, DefeqNoRec E₀ I Γ (ps p) (ps p)
      (((E₀.snoc (.inductive I)).get .here).block.paramType ls ps p))
    (his : ∀ i, DefeqNoRec E₀ I Γ (is i) (is i)
      (((E₀.snoc (.inductive I)).get .here).block.indexType ls s ps is i)) :
    DefeqNoRec E₀ I Γ (.ind .here s ls ps is) (.ind .here s ls ps is)
      (.sort I.level{ls}) :=
  DefeqR.indDF (η := .here) hps his rfl

theorem indThere {ζ₀ : Sigs} {ι ι' : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {η : Head ζ₀ (.inductive ι')} {s : Fin ι'.nsorts} {ls : Fin ι'.nlevels → Level ℓ}
    {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, DefeqNoRec E₀ I Γ (ps p) (ps p)
      (((E₀.snoc (.inductive I)).get (.there η)).block.paramType ls ps p))
    (his : ∀ i, DefeqNoRec E₀ I Γ (is i) (is i)
      (((E₀.snoc (.inductive I)).get (.there η)).block.indexType ls s ps is i)) :
    DefeqNoRec E₀ I Γ (.ind (.there η) s ls ps is) (.ind (.there η) s ls ps is)
      (.sort (E₀.get η).block.level{ls}) := by
  simpa [env_get_there, Entry.block_map, Inductive.map] using
    DefeqR.indDF (η := .there η) hps his trivial

theorem entry_block_inductive {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) :
    (Entry.inductive I).block = I := rfl

theorem entry_map_inductive {ζ₁ ζ₂ : Sigs} {ι : IndSig} (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι) :
    (Entry.inductive I).map pre = Entry.inductive (I.map pre) := rfl

theorem inductive_map_ctors {ζ₁ ζ₂ : Sigs} {ι : IndSig} (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.map pre).ctors s c = (I.ctors s c).map pre := rfl

theorem inductive_map_auxSorts {ζ₁ ζ₂ : Sigs} {ι : IndSig} (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι)
    (a : Fin ι.nnested) :
    (I.map pre).auxSorts a = (I.auxSorts a).map pre := rfl

theorem head_map_refl {ζ : Sigs} {sig : Sig} (η : Head ζ sig) : η.map .refl = η := rfl

theorem head_map_step {ζ₁ ζ₂ : Sigs} {sig sig' : Sig} (pre : ζ₁ ⟶ ζ₂) (η : Head ζ₁ sig) :
    η.map (.step (sig := sig') pre) = .there (η.map pre) := rfl

theorem ctx_instL_nil {ζ : Sigs} {ℓ ℓ' a : Nat} (ls : Param ℓ → Level ℓ') :
    ((Tele.nil : Ctx ζ ℓ a a){ls}) = Tele.nil := rfl

theorem ctx_instL_snoc {ζ : Sigs} {ℓ ℓ' a b : Nat} (ls : Param ℓ → Level ℓ')
    (Δ : Ctx ζ ℓ a b) (t : Expr ζ ℓ b) :
    ((Tele.snoc Δ t){ls}) = Tele.snoc (Δ{ls}) (t{ls}) := rfl

theorem ctx_substN_succ {ζ : Sigs} {ℓ m n k : Nat} (σ : Subst ζ ℓ m n)
    (Δ : Ctx ζ ℓ m (m + k)) (t : Expr ζ ℓ (m + k)) :
    Ctx.substN σ (k + 1) (Tele.snoc Δ t) = Tele.snoc (Ctx.substN σ k Δ) (t.subst (σ.liftN k)) := rfl

theorem auxLevels_here {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) :
    ((E₀.snoc (.inductive I)).get .here).block.auxLevels a Level.param =
      (I.auxSorts a).levels := by
  funext k
  simp [Inductive.auxLevels, env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map]

theorem auxParams_here_ps {ζ₀ : Sigs} {ι : IndSig} {n : Nat} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
    ((E₀.snoc (.inductive I)).get .here).block.auxParams .here a Level.param ps =
      fun q => ((I.auxSorts a).params q).subst ps := by
  funext q
  simp only [Inductive.auxParams, env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map, Expr.instL_param]
  have h := Expr.instSelf_prefix_liftSelf (pre₀ := .refl) ((I.auxSorts a).params q)
  simp only [Sigs.Prefix.trans, head_map_refl, Expr.map_eq_mapHead] at h
  rw [h]
  have hid : (Sigs.Prefix.refl (ζ := ζ₀.snoc (.inductive ι))).toHeadRen = HeadRen.id := by
    ext sig h; rfl
  rw [hid, Expr.mapHead_id]

theorem auxParams_here {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) :
    ((E₀.snoc (.inductive I)).get .here).block.auxParams .here a Level.param .var =
      (I.auxSorts a).params := by
  rw [auxParams_here_ps]
  funext q
  exact Expr.subst_id _

theorem allFieldTele_here_aux {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c =
      ((((E₀.get (I.auxSorts a).head).block.map (.step .refl)).ctors (I.auxSorts a).sort
          (c.cast (I.auxSorts a).nctors_eq.symm)).fieldTele
        ((E₀.get (I.auxSorts a).head).block.map (.step .refl))
        (.there (I.auxSorts a).head) (I.auxSorts a).levels (I.auxSorts a).params).castEnd
        (by
          have h := (I.auxSorts a).ctorArity_eq c
          dsimp only at h
          dsimp only [IndSig.allCtorNfields, IndSig.allCtorNrecFields]
          rw [h.1, h.2]) := by
  dsimp only [Env.allFieldTele]
  rw [auxLevels_here, auxParams_here]
  simp only [env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map, env_get_there, Entry.block_map,
    head_map_step, head_map_refl]

theorem sortType_here_inl {ζ₀ : Sigs} {ι : IndSig} {n : Nat} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (s₀ : Fin ι.nsorts) (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)
    (is : Fin (ι.nindices s₀) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
    ((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inl s₀) Level.param ps is =
      .ind .here s₀ Level.param ps is := rfl

theorem sortType_here_inr {ζ₀ : Sigs} {ι : IndSig} {n : Nat} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)
    (is : Fin (ι.auxNindices a) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
    ((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) Level.param ps is =
      .ind (.there (I.auxSorts a).head) (I.auxSorts a).sort (I.auxSorts a).levels
        (fun q => ((I.auxSorts a).params q).subst ps)
        (fun i => is (i.cast (I.auxSorts a).nindices_eq)) := by
  dsimp only [Inductive.sortType]
  rw [auxLevels_here, auxParams_here_ps]
  simp only [env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map, head_map_step, head_map_refl]

theorem typeEq_of_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} (u : Level ℓ)
    (heq : t₁ = t₂) (h : E[Γ] ⊢[K] t₂ : .sort u) :
    TypeEqR E K Γ t₁ t₂ :=
  heq.symm ▸ .single ⟨u, h⟩

theorem fin1_eq {α : Sort _} (f g : Fin 1 → α) (h0 : f 0 = g 0) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0

theorem var0_3 {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat}
    (u : Level ℓ) (A : Expr ζ ℓ 1) (B : Expr ζ ℓ 2) :
    E[((Tele.nil.snoc (.sort u)).snoc A).snoc B] ⊢[K] .var ⟨0, by decide⟩ : .sort u := by
  have h : E[((Tele.nil.snoc (.sort u)).snoc A).snoc B] ⊢[K]
      .var ⟨0, by decide⟩ : Ctx.get ⟨0, by decide⟩ (((Tele.nil.snoc (.sort u)).snoc A).snoc B) :=
    DefeqR.var (by simpa [Ctx.get, Expr.wk, Expr.wkFrom] using DefeqR.sortDF)
  simpa [Ctx.get, Expr.wk, Expr.wkFrom] using h

local macro "simp_ih" : tactic =>
  `(tactic| (
    dsimp
    rw [allFieldTele_here_aux]
    try rw [sortType_here_inl]
    try rw [sortType_here_inr]
    simp [Ctor.fieldTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
      Ctor.recursiveFieldTeleAux, Ctor.ordinaryTele, Ctor.ordinaryTeleAux,
      RecField.instantiatedType, RecField.instantiatedTelescope, RecField.instantiatedIndices,
      Inductive.sortType, Inductive.auxLevels, Inductive.auxParams,
      env_get_here, env_get_there,
      entry_map_inductive, entry_block_inductive, Entry.block_map,
      inductive_map_ctors, inductive_map_auxSorts,
      head_map_refl, head_map_step, ctx_instL_nil, ctx_instL_snoc, ctx_substN_succ,
      AuxSort.map, Ctor.map, Field.map, RecField.map,
      Sigs.Prefix.toHeadRen, HeadRen.liftSelf, Ctx.get, Ctx.substN, Ctx.ofTypes,
      Expr.wk, Expr.wkFrom, Expr.rename, Expr.wkN_eq_rename, Subst.liftN]))

local macro "close_ind_eq" : tactic =>
  `(tactic| (
    simp_ih
    try simp [IndSig.allCtorNfields, IndSig.allCtorNrecFields, fin1, fin2]
    repeat (first
      | exact rfl
      | exact funext (fun x => Fin.elim0 x)
      | apply And.intro
      | (apply fin1_eq; simp [fin1]))))

/-! ### 1. `List (A : Type) : Type` and `Tree : Type | node : List Tree → Tree` -/

abbrev listSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 2
  ctors := fin1 (fin2
    ⟨0, 0, Fin.elim0, Fin.elim0⟩
    ⟨1, 1, fin1 0, fin1 (.inl 0)⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev listBlock {ζ : Sigs} : Inductive ζ listSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩
    | ⟨0, _⟩, ⟨1, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [listSig]; omega⟩, .one⟩,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

theorem listBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveBlockWF E (listBlock (ζ := ζ)) where
  params := teleSnoc teleNil (.succ .one) trivial .sortDF
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, idxZero rfl⟩
    | ⟨0, _⟩, ⟨1, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts := fun a => Fin.elim0 a

abbrev listEnv : Env (Sigs.nil.snoc (.inductive listSig)) :=
  Env.nil.snoc (.inductive listBlock)

theorem listEnv_wf : EnvWF listEnv :=
  .snoc .nil (.inductive (listBlock_wf .nil))

abbrev treeSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 2
  auxCtors := fin1 (fin2
    ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
    ⟨1, 1, 2, fin2 ⟨0, by decide⟩ ⟨1, by decide⟩, fin2 0 0, fin2 (.inl 0) (.inr 0)⟩)

abbrev treeBlock : Inductive (Sigs.nil.snoc (.inductive listSig)) treeSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := listSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq
          | ⟨0, _⟩ => ⟨rfl, rfl⟩
          | ⟨1, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
              fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => ⟨fun | ⟨0, _⟩ => Tele.nil | ⟨1, _⟩ => Tele.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i,
              fun | ⟨0, _⟩ => Tele.Forall.nil | ⟨1, _⟩ => Tele.Forall.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i⟩
      }

theorem treeBlock_wf : InductiveBlockWF listEnv treeBlock where
  params := teleNil
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts
    | ⟨0, _⟩ => {
        relevance := fun _ => level_one_le_imax_one
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
                | ⟨1, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
                | ⟨1, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih; exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                | ⟨1, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
            }
      }

abbrev treeEnv := listEnv.snoc (.inductive treeBlock)

theorem treeEnv_wf : EnvWF treeEnv :=
  .snoc listEnv_wf (.inductive treeBlock_wf)

/-! ### 2. Structure-with-eta container `Box.{u} (A : Sort u) : Sort u` and `Wrap.{u}` -/

abbrev boxSig : IndSig where
  nlevels := 1
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 0, Fin.elim0, Fin.elim0⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev boxBlock {ζ : Sigs} : Inductive ζ boxSig where
  level := Level.param 0
  params := Tele.snoc Tele.nil (.sort (Level.param 0))
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [boxSig]; omega⟩, Level.param 0⟩,
         fun f => Fin.elim0 f,
         fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

theorem boxBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveBlockWF E (boxBlock (ζ := ζ)) where
  params := teleSnoc teleNil (.succ (Level.param 0)) trivial .sortDF
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
         fun f => Fin.elim0 f,
         idxZero rfl⟩
  auxSorts := fun a => Fin.elim0 a

/-- Universe-polymorphic `Box.{u} (A : Sort u) : Sort u` is a structure under `IsStructure.projectable`. -/
theorem boxBlock_isStructure {ζ : Sigs} : (boxBlock (ζ := ζ)).IsStructure 0 0 where
  sort_unique := fun ⟨0, _⟩ => rfl
  ctor_unique := fun ⟨0, _⟩ => rfl
  no_nested := rfl
  no_indices := inferInstanceAs (IsEmpty (Fin 0))
  no_recursive := inferInstanceAs (IsEmpty (Fin 0))
  projectable
    | ⟨0, _⟩ => Level.le_imax_iff.mpr fun _ h => h

abbrev boxEnv : Env (Sigs.nil.snoc (.inductive boxSig)) :=
  Env.nil.snoc (.inductive boxBlock)

theorem boxEnv_wf : EnvWF boxEnv :=
  .snoc .nil (.inductive (boxBlock_wf .nil))

abbrev wrapSig : IndSig where
  nlevels := 1
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 1
  auxCtors := fin1 (fin1 ⟨1, 0, 1, fin1 ⟨0, by decide⟩, fin1 0, fin1 (.inl 0)⟩)

abbrev wrapBlock : Inductive (Sigs.nil.snoc (.inductive boxSig)) wrapSig where
  level := Level.param 0
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := boxSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := fin1 (Level.param 0)
        params := fin1 (.ind .here 0 (fin1 (Level.param 0)) Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ =>
              ⟨fun _ => Tele.nil, fun _ => fun i => Fin.elim0 i,
               fun _ => Tele.Forall.nil, fun _ => fun i => Fin.elim0 i⟩
      }

theorem wrapBlock_wf : InductiveBlockWF boxEnv wrapBlock where
  params := teleNil
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts
    | ⟨0, _⟩ => {
        relevance := fun _ => level_param0_le_imax_self
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              simp
              exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
        ctors
          | ⟨0, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq (Level.param 0) (by close_ind_eq) ?_
                    simp_ih
                    exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
            }
      }

abbrev boxWrapEnv := boxEnv.snoc (.inductive wrapBlock)

theorem boxWrapEnv_wf : EnvWF boxWrapEnv :=
  .snoc boxEnv_wf (.inductive wrapBlock_wf)

/-! ### 3. Nested container that is itself nested: `PTree (A : Type) : Type` and `Forest : Type` -/

abbrev ptreeSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 2
  auxCtors := fin1 (fin2
    ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
    ⟨1, 1, 2, fin2 ⟨0, by decide⟩ ⟨1, by decide⟩, fin2 0 0, fin2 (.inl 0) (.inr 0)⟩)

abbrev ptreeBlock : Inductive (Sigs.nil.snoc (.inductive listSig)) ptreeSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [ptreeSig]; omega⟩, .one⟩,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := listSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq
          | ⟨0, _⟩ => ⟨rfl, rfl⟩
          | ⟨1, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 (fin1 (.var ⟨0, by decide⟩)) (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here
          (fun _ => by trivial) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
              fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => ⟨fun | ⟨0, _⟩ => Tele.nil | ⟨1, _⟩ => Tele.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i,
              fun | ⟨0, _⟩ => Tele.Forall.nil | ⟨1, _⟩ => Tele.Forall.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i⟩
      }

theorem ptreeBlock_wf : InductiveBlockWF listEnv ptreeBlock where
  params := teleSnoc teleNil (.succ .one) trivial .sortDF
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts
    | ⟨0, _⟩ => {
        relevance := fun _ => level_one_le_imax_one
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              refine indHere (ι := ptreeSig) (fun p => ?_) (fun i => Fin.elim0 i)
              match p with
              | ⟨0, _⟩ => exact .var (v := ⟨0, by decide⟩) .sortDF
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
                | ⟨1, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
                | ⟨1, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indHere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    simpa [Inductive.paramType, env_get_here, entry_map_inductive,
                      entry_block_inductive, Inductive.map, Level.one] using var0_3 .one _ _
                | ⟨1, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    refine indHere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    simpa [Inductive.paramType, env_get_here, entry_map_inductive,
                      entry_block_inductive, Inductive.map, Level.one] using var0_3 .one _ _
            }
      }

abbrev ptreeEnv := listEnv.snoc (.inductive ptreeBlock)

theorem ptreeEnv_wf : EnvWF ptreeEnv :=
  .snoc listEnv_wf (.inductive ptreeBlock_wf)

/-- `Forest : Type | mk : PTree Forest → Forest` has two mutually recursive auxiliary views:
    view 0 is `PTree Forest` (container `PTree`, itself nested!) and view 1 is `List (PTree Forest)`. -/
abbrev forestSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 2
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr ⟨0, by decide⟩)⟩)
  auxNindices := fin2 0 0
  auxNctors := fin2 1 2
  auxCtors
    | ⟨0, _⟩ => fin1 ⟨1, 1, 2, fin2 ⟨0, by decide⟩ ⟨1, by decide⟩, fin2 0 0,
        fin2 (.inl 0) (.inr ⟨1, by decide⟩)⟩
    | ⟨1, _⟩ => fin2
        ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
        ⟨1, 1, 2, fin2 ⟨0, by decide⟩ ⟨1, by decide⟩, fin2 0 0,
          fin2 (.inr ⟨0, by decide⟩) (.inr ⟨1, by decide⟩)⟩

abbrev forestBlock :
    Inductive ((Sigs.nil.snoc (.inductive listSig)).snoc (.inductive ptreeSig)) forestSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := ptreeSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun | ⟨0, _⟩ => Tele.nil | ⟨1, _⟩ => Tele.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i,
              fun | ⟨0, _⟩ => Tele.Forall.nil | ⟨1, _⟩ => Tele.Forall.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i⟩
      }
    | ⟨1, _⟩ => {
        containerSig := listSig
        head := .there .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq
          | ⟨0, _⟩ => ⟨rfl, rfl⟩
          | ⟨1, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind (.there .here) 0 Fin.elim0
          (fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_there
          (fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))
          (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
              fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => ⟨fun | ⟨0, _⟩ => Tele.nil | ⟨1, _⟩ => Tele.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i,
              fun | ⟨0, _⟩ => Tele.Forall.nil | ⟨1, _⟩ => Tele.Forall.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i⟩
      }

theorem forestBlock_wf : InductiveBlockWF ptreeEnv forestBlock where
  params := teleNil
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts
    | ⟨0, _⟩ => {
        relevance := fun _ => level_one_le_imax_one
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
        ctors
          | ⟨0, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
                | ⟨1, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
                | ⟨1, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih; exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                | ⟨1, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
            }
      }
    | ⟨1, _⟩ => {
        relevance := fun _ => level_one_le_imax_one
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
              exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
                | ⟨1, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
                | ⟨1, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                | ⟨1, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
            }
      }

abbrev forestEnv := ptreeEnv.snoc (.inductive forestBlock)

theorem forestEnv_wf : EnvWF forestEnv :=
  .snoc ptreeEnv_wf (.inductive forestBlock_wf)

/-! ### 4a. Edge Example: `BigIx : Type 1 → Type` (unrestricted index universe `(M2)`) -/

abbrev bigIxSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fin1 1
  nctors := fin1 0
  ctors := fun _ c => Fin.elim0 c
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev bigIxBlock : Inductive .nil bigIxSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.snoc Tele.nil (.sort (.succ .one))
  ctors := fun _ c => Fin.elim0 c
  auxSorts := fun a => Fin.elim0 a

abbrev bigIxEnv := Env.nil.snoc (.inductive bigIxBlock)

theorem bigIxEnv_wf : EnvWF bigIxEnv :=
  .snoc .nil (.inductive {
    params := teleNil
    indices | ⟨0, _⟩ => teleSnoc teleNil (.succ (.succ .one)) trivial .sortDF
    ctors := fun _ c => Fin.elim0 c
    auxSorts := fun a => Fin.elim0 a
  })

/-! ### 4b. Edge Example: `RGTree.{u} : Sort u | node : (Prop → RGBox.{u} RGTree) → RGTree` (`(M4)`) -/

abbrev rgTreeSig : IndSig where
  nlevels := 1
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 1, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 1
  auxCtors := fin1 (fin1 ⟨1, 0, 1, fin1 ⟨0, by decide⟩, fin1 0, fin1 (.inl 0)⟩)

abbrev rgTreeBlock : Inductive (Sigs.nil.snoc (.inductive boxSig)) rgTreeSig where
  level := Level.param 0
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.snoc Tele.nil (.sort .zero), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := boxSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := fin1 (Level.param 0)
        params := fin1 (.ind .here 0 (fin1 (Level.param 0)) Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ =>
              ⟨fun _ => Tele.nil, fun _ => fun i => Fin.elim0 i,
               fun _ => Tele.Forall.nil, fun _ => fun i => Fin.elim0 i⟩
      }

abbrev rgTreeEnv := boxEnv.snoc (.inductive rgTreeBlock)

theorem rgTreeEnv_wf : EnvWF rgTreeEnv :=
  .snoc boxEnv_wf (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleSnoc teleNil .one trivial .sortDF, fun i => Fin.elim0 i⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun _ => level_param0_le_imax_self
          params
            | ⟨0, _⟩ => by
                dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
                simp
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
          ctors
            | ⟨0, _⟩ => {
                ihTele
                  | ⟨0, _⟩ => teleNil
                ihIndices
                  | ⟨0, _⟩ => fun i => Fin.elim0 i
                ihConv
                  | ⟨0, _⟩ => by
                      refine typeEq_of_eq (Level.param 0) (by close_ind_eq) ?_
                      simp_ih
                      exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
              }
        }
  })

/-! ### 4c. Edge Example: `PropBox (P : Prop) : Type` and `PropT : Prop | node : PropBox PropT → PropT` (`(M6)`) -/

abbrev propBoxSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 0, Fin.elim0, Fin.elim0⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev propBoxBlock : Inductive .nil propBoxSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .zero)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [propBoxSig]; omega⟩, .zero⟩,
         fun f => Fin.elim0 f,
         fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

abbrev propBoxEnv := Env.nil.snoc (.inductive propBoxBlock)

theorem propBoxEnv_wf : EnvWF propBoxEnv :=
  .snoc .nil (.inductive {
    params := teleSnoc teleNil .one trivial .sortDF
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
           fun f => Fin.elim0 f,
           idxZero rfl⟩
    auxSorts := fun a => Fin.elim0 a
  })

abbrev propTSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 1
  auxCtors := fin1 (fin1 ⟨1, 0, 1, fin1 ⟨0, by decide⟩, fin1 0, fin1 (.inl 0)⟩)

abbrev propTBlock : Inductive (Sigs.nil.snoc (.inductive propBoxSig)) propTSig where
  level := .zero
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := propBoxSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ =>
              ⟨fun _ => Tele.nil, fun _ => fun i => Fin.elim0 i,
               fun _ => Tele.Forall.nil, fun _ => fun i => Fin.elim0 i⟩
      }

abbrev propTEnv := propBoxEnv.snoc (.inductive propTBlock)

theorem propTEnv_wf : EnvWF propTEnv :=
  .snoc propBoxEnv_wf (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun _ _ => Nat.zero_le _
          params
            | ⟨0, _⟩ => by
                dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
          ctors
            | ⟨0, _⟩ => {
                ihTele
                  | ⟨0, _⟩ => teleNil
                ihIndices
                  | ⟨0, _⟩ => fun i => Fin.elim0 i
                ihConv
                  | ⟨0, _⟩ => by
                      refine typeEq_of_eq .zero (by close_ind_eq) ?_
                      simp_ih; exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
              }
        }
  })

/-! ### 4d. Edge Example: Empty `Prop` container `VoidP (X : Type) : Prop` inside `VoidB : Type` -/

abbrev voidPSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 0
  ctors := fun _ c => Fin.elim0 c
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev voidPBlock : Inductive .nil voidPSig where
  level := .zero
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fun _ => Tele.nil
  ctors := fun _ c => Fin.elim0 c
  auxSorts := fun a => Fin.elim0 a

abbrev voidPEnv := Env.nil.snoc (.inductive voidPBlock)

theorem voidPEnv_wf : EnvWF voidPEnv :=
  .snoc .nil (.inductive {
    params := teleSnoc teleNil (.succ .one) trivial .sortDF
    indices := fun _ => teleNil
    ctors := fun _ c => Fin.elim0 c
    auxSorts := fun a => Fin.elim0 a
  })

abbrev voidBSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 0
  auxCtors := fun _ c => Fin.elim0 c

abbrev voidBBlock : Inductive (Sigs.nil.snoc (.inductive voidPSig)) voidBSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := voidPSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq := fun c => Fin.elim0 c
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors := fun c => Fin.elim0 c
      }

abbrev voidBEnv := voidPEnv.snoc (.inductive voidBBlock)

theorem voidBEnv_wf : EnvWF voidBEnv :=
  .snoc voidPEnv_wf (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun h => absurd h (Nat.lt_irrefl 0)
          params
            | ⟨0, _⟩ => by
                dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
          ctors := fun c => Fin.elim0 c
        }
  })

/-! ### 5. Negative-container example `Neg (X : Type) : Type` and `NegB : Type` -/

abbrev falseSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 0
  ctors := fun _ c => Fin.elim0 c
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev falseBlock : Inductive .nil falseSig where
  level := .zero
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors := fun _ c => Fin.elim0 c
  auxSorts := fun a => Fin.elim0 a

abbrev falseEnv := Env.nil.snoc (.inductive falseBlock)

theorem falseEnv_wf : EnvWF falseEnv :=
  .snoc .nil (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors := fun _ c => Fin.elim0 c
    auxSorts := fun a => Fin.elim0 a
  })

abbrev negSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 0, Fin.elim0, Fin.elim0⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev negBlock : Inductive (Sigs.nil.snoc (.inductive falseSig)) negSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.forallE (.var ⟨0, by dsimp [negSig]; omega⟩)
          (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)), .zero⟩,
         fun f => Fin.elim0 f,
         fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

abbrev negContainerEnv := falseEnv.snoc (.inductive negBlock)

theorem negContainerEnv_wf : EnvWF negContainerEnv :=
  .snoc falseEnv_wf (.inductive {
    params := teleSnoc teleNil (.succ .one) trivial .sortDF
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ => {
          ordinary
            | ⟨0, _⟩ => by
                have hX : falseEnv[Tele.snoc Tele.nil (.sort (.one : Level 0))] ⊢
                    .var ⟨0, by decide⟩ : .sort .one := by
                  simpa [Ctx.get, Expr.wk] using Defeq.var (E := falseEnv)
                    (Γ := Tele.snoc Tele.nil (.sort (.one : Level 0)))
                    (v := ⟨0, by decide⟩) .sortDF
                have hF : falseEnv[Tele.snoc (Tele.snoc Tele.nil (.sort (.one : Level 0))) (.var ⟨0, by decide⟩)] ⊢
                    .ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) : .sort .zero :=
                  Defeq.indDF (η := .here) (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                exact ⟨by simpa [Ctor.ordinaryTeleAux, Level.imax_zero] using Defeq.forallEDF hX hF hF⟩
          recursive := fun f => Fin.elim0 f
          targetIndices := idxZero rfl
        }
    auxSorts := fun a => Fin.elim0 a
  })

abbrev negBSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 1
  auxCtors := fin1 (fin1 ⟨1, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩)

abbrev negBBlock :
    Inductive ((Sigs.nil.snoc (.inductive falseSig)).snoc (.inductive negSig)) negBSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := negSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
              fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
      }

abbrev negEnv := negContainerEnv.snoc (.inductive negBBlock)

/-- The negative-container block `Neg`/`NegB` satisfies `(M1)`–`(M10)` (`EnvWF`), so all
    Result A theorems (`Defeq.ind_inj`, `Defeq.uniqTy`, `WHRed.defeq`, etc.) apply to `negEnv`. -/
theorem negEnv_wf : EnvWF negEnv :=
  .snoc negContainerEnv_wf (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun _ => level_one_le_imax_one
          params
            | ⟨0, _⟩ => by
                dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
          ctors
            | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
        }
  })

end

end Metalean.NestedExamples
