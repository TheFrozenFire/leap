/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Recursor.Cases
public import Metalean.SetSemantics.Environment.Inductive.Recursor.Arguments
public import Metalean.Syntax.Inductive.Recursor.Substitution
import Metalean.Grind
import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Syntax.Inductive.Recursor
import Metalean.Syntax.Substitution

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}
  (model : StrongInductiveModel E₁ ε₁ I ls)
  (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂)
  (hblock : (E₂.get η).block = I.map pre.sigs)
  (hsorts : ∀ s vps vis, ε₂ (.ind η s ls vps vis) = model.toModel.sortValue s vps vis)
  (hctors : ∀ s c vps vfds vrecFds,
    ε₂ (.ctor η s c ls vps vfds vrecFds) = model.ctorResult s c vps vfds vrecFds)
  (s : Fin ι.nsorts) (l : Level 0) (γ : RecSlots.{u} ι (.inl s))

namespace StrongInductiveModel

noncomputable def recrPrefixSem :
    SemTele 0 ι.casesEnd :=
  model.paramsSem ++ model.recrMotivesSem l ++ model.recrAuxMotivesSem ++
    model.recrCasesSem ++ model.recrAuxCasesSem

noncomputable def recrIndicesSem :
    SemTele ι.casesEnd (ι.casesEnd + ι.nindices s) :=
  (model.indicesSem s).pull
    (fun γ p => γ (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))) (ι.nindices s)

noncomputable def recrMajorDomain :
    Dom (ι.casesEnd + ι.nindices s) :=
  fun γ => model.toModel.sortValue s
    (fun param : Fin ι.nparams =>
      γ (param.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)))
    (fun i => γ (Fin.natAdd ι.casesEnd i))

noncomputable def recrTeleSem :
    SemTele 0 (ι.recrEnd (.inl s)) :=
  (model.recrPrefixSem l ++ model.recrIndicesSem s).snoc (model.recrMajorDomain s)

include hatoms hblock hsorts hctors in
theorem recrPrefixRealizes :
    Realizes ε₂ ![] ⊤
      ((E₂.get η).block.params{ls} ++ E₂.primaryMotiveBinders η ls l ++
        E₂.auxMotiveBinders η ls l ++ E₂.primaryCaseBinders η ls ++ E₂.auxCaseBinders η ls)
      (model.recrPrefixSem l) := by
  have hparams : Realizes ε₂ ![] ⊤ (E₂.get η).block.params{ls} model.paramsSem := by
    rw [hblock]
    exact model.params.realizes.mapInst pre hatoms
  have h1 := hparams.append (model.recrMotivesRealizes pre hatoms hblock hsorts l)
  have h2 := h1.append ((model.recrAuxMotivesRealizes (E₂ := E₂) (ε₂ := ε₂) (η := η) l).monoReach
    fun _ => Reachable.of_append)
  have h3 := h2.append ((model.recrCasesRealizes pre hatoms hblock hsorts hctors l).monoReach
    fun _ h => Reachable.mono (Reachable.of_append h) fun _ => Reachable.of_append)
  exact h3.append ((model.recrAuxCasesRealizes (E₂ := E₂) (ε₂ := ε₂) (η := η) l).monoReach
    fun _ h => Reachable.mono (Reachable.of_append h) fun _ h' =>
      Reachable.mono (Reachable.of_append h') fun _ => Reachable.of_append)

include hatoms hblock in
theorem recrIndicesRealizes :
    Realizes ε₂ ![] (Reachable ⊤ (model.recrPrefixSem l))
      (E₂.allIndexTele η ls (.inl s) fun param =>
        .var (param.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)))
      (model.recrIndicesSem s) := by
  have his := ((model.indices s).realizes.mapInst pre hatoms).pull
    (reach₁ := Reachable ⊤ (model.recrPrefixSem l))
    (fun param => .var (param.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)))
    (fun γ p => γ (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)))
    (fun _ hγ =>
      (Reachable.base (Reachable.of_append
        (Reachable.base (Reachable.of_append
          (Reachable.base (Reachable.of_append
            (Reachable.base (Reachable.of_append hγ))))))) :))
    fun γ _ param => rfl
  rw [Env.allIndexTele_inl, hblock]
  simpa [Inductive.map, recrIndicesSem, indicesSem, Inductive.indexTele] using his

include hatoms hblock hsorts hctors in
theorem recrTeleRealizes :
    Realizes ε₂ ![] ⊤ (E₂.allRecrTele η (.inl s) ls l)
      (model.recrTeleSem s l) := by
  refine .snoc ((model.recrPrefixRealizes pre hatoms hblock hsorts hctors l).append
    (model.recrIndicesRealizes pre hatoms hblock s l)) fun γ _ => ?_
  simp only [Inductive.sortType, Expr.denote, Expr.var_wkN]
  exact hsorts s
    (fun p => γ (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega)))
    (fun i => γ (Fin.natAdd ι.casesEnd i))

include hatoms hblock hsorts hctors in
theorem recrArgs_reachable {n : Nat} {γ : Slots n} {s : Fin ι.nsorts}
    {ps : Fin ι.nparams → Expr ζ₂ 0 n} {ms : ι.SortIdx → Expr ζ₂ 0 n}
    {mins : (target : ι.SortIdx) → Fin (ι.allNctors target) → Expr ζ₂ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ₂ 0 n} {maj : Expr ζ₂ 0 n}
    (hps : ∀ param, ε₂[γ]⟦ps param⟧ ∈ ε₂[γ]⟦(E₂.get η).block.paramType ls ps param⟧)
    (hms : ∀ target, ε₂[γ]⟦ms target⟧ ∈ ε₂[γ]⟦E₂.allMotiveType η ls ps l target⟧)
    (hmins : ∀ target ctor, ε₂[γ]⟦mins target ctor⟧ ∈
      ε₂[γ]⟦E₂.allCaseFnType η ls ps ms target ctor⟧)
    (his : ∀ index, ε₂[γ]⟦is index⟧ ∈ ε₂[γ]⟦E₂.allIndexType η ls (.inl s) ps is index⟧)
    (hmaj : ε₂[γ]⟦maj⟧ ∈ ε₂[γ]⟦.ind η s ls ps is⟧) :
    Reachable ⊤ (model.recrTeleSem s l)
      (RecSlots.mk (s := .inl s) (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦ms ·⟧) (ε₂[γ]⟦mins · ·⟧) (ε₂[γ]⟦is ·⟧) ε₂[γ]⟦maj⟧).valuation :=
  RecSlots.denote_recrSubst (s := .inl s) ε₂ ![] γ ps ms mins is maj ▸
    SemDefeq.reachable (model.recrTeleRealizes pre hatoms hblock hsorts hctors s l)
      (E₂.forall_recrSubst (s := .inl s) (motive := fun _ e₁ e₂ t => ε₂[γ] ⊨ e₁ ≡ e₂ : t)
        (fun param => ⟨rfl, hps param⟩) (fun target => ⟨rfl, hms target⟩)
        (fun target ctor => ⟨rfl, hmins target ctor⟩) (fun index => ⟨rfl, his index⟩)
        ⟨rfl, hmaj⟩)

noncomputable def recrMajorOf : ZFSet :=
  propGet model.toModel.level (fibreOp (model.toModel.block (RecSlots.params γ))
    (sortKey s.val (encode (RecSlots.indices γ)))) (RecSlots.major γ)

noncomputable def recrState : ZFSet :=
  [zf|($(sortKey s.val (encode (RecSlots.indices γ))), $(model.recrMajorOf s γ))]

noncomputable def recrGraph : ZFSet :=
  recGraph model.toModel.codes model.toModel.bound
    (model.recrCaseMotive γ.params (fun t => γ.motives (.inl t))) model.toModel.level
    (fun t c => γ.cases (.inl t) c) γ.params

private theorem prefixValues_castLE_param {ι : IndSig} {t : ι.SortIdx} (γ : RecSlots.{u} ι t)
    (p : Fin ι.nparams) (h : ι.nparams ≤ ι.casesEnd) :
    γ.prefixValues (p.castLE h) = γ.params p := by
  have hcast : p.castLE h =
      ((((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)).castAdd
        (Fin.sum ι.auxNctors)) := rfl
  rw [hcast]
  simp [RecSlots.prefixValues]

private theorem append_prefixValues_castLE_param {ι : IndSig} {t : ι.SortIdx} {k : Nat}
    (γ : RecSlots.{u} ι t) (is : Slots k)
    (p : Fin ι.nparams) (h : ι.nparams ≤ ι.casesEnd + k) :
    Fin.append γ.prefixValues is (p.castLE h) = γ.params p := by
  have hcast : p.castLE h =
      (((((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)).castAdd
        (Fin.sum ι.auxNctors)).castAdd k) := rfl
  rw [hcast]
  simp [RecSlots.prefixValues]

private theorem append_prefixValues_castLE_motive {ι : IndSig} {t : ι.SortIdx} {k : Nat}
    (γ : RecSlots.{u} ι t) (is : Slots k)
    (s₁ : Fin ι.nsorts) (h : ι.nparams + ι.nsorts ≤ ι.casesEnd + k) :
    Fin.append γ.prefixValues is ((Fin.natAdd ι.nparams s₁).castLE h) = γ.motives (.inl s₁) := by
  have hcast : (Fin.natAdd ι.nparams s₁).castLE h =
      (((((Fin.natAdd ι.nparams s₁).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)).castAdd
        (Fin.sum ι.auxNctors)).castAdd k) := rfl
  rw [hcast]
  simp [RecSlots.prefixValues]

variable (hγ : Reachable ⊤ (model.recrTeleSem s l) γ.valuation)

include hγ

theorem recrSortReachable :
    Reachable ⊤ (model.sortSem s) (Fin.append (RecSlots.params γ) (RecSlots.indices γ)) := by
  apply Reachable.append
  have h := Reachable.pull (Reachable.of_append (Reachable.init hγ))
    (fun _ hbase =>
      (Reachable.base (Reachable.of_append
        (Reachable.base (Reachable.of_append
          (Reachable.base (Reachable.of_append
            (Reachable.base (Reachable.of_append hbase))))))) :))
  simpa [RecSlots.valuation, Slots.pull, prefixValues_castLE_param] using h

@[reachability →] theorem recrParamsReachable :
    Reachable ⊤ model.paramsSem (RecSlots.params γ) := by
  simpa using
    Reachable.base (Reachable.of_append (model.recrSortReachable s l γ hγ))

theorem recrChildReachable {s₁ : Fin ι.nsorts} (indices : Slots (ι.nindices s₁))
    (his : Reachable (Reachable ⊤ model.paramsSem) (model.indicesSem s₁)
      (Fin.append γ.params indices))
    (major : ZFSet) (hmaj : major ∈ model.toModel.sortValue s₁ γ.params indices) :
    Reachable ⊤ (model.recrTeleSem s₁ l)
      (RecSlots.mk (s := .inl s₁) γ.params γ.motives γ.cases indices major).valuation := by
  have hprefix : Reachable ⊤ (model.recrPrefixSem l) γ.prefixValues := by
    simpa [RecSlots.valuation] using Reachable.base (Reachable.of_append (Reachable.init hγ))
  have hindices : Reachable (Reachable ⊤ (model.recrPrefixSem l)) (model.recrIndicesSem s₁)
      (Fin.append γ.prefixValues indices) :=
    Reachable.of_pull (by simpa [Slots.pull_append, prefixValues_castLE_param] using his) (by simpa using hprefix)
  change Reachable ⊤ (model.recrTeleSem s₁ l) (Fin.snoc (Fin.append γ.prefixValues indices) major :
      Slots (ι.recrEnd (.inl s₁)))
  refine Reachable.snoc (by simpa using Reachable.append hindices) ?_
  simpa [recrMajorDomain, append_prefixValues_castLE_param] using hmaj

theorem recrMajorOf_erased : RecSlots.major γ ∈ propSet model.toModel.level
    (fibreOp (model.toModel.block (RecSlots.params γ))
      (sortKey s.val (encode (RecSlots.indices γ)))) :=
  by simpa [RecSlots.valuation, recrMajorDomain, InductiveModel.sortValue,
    append_prefixValues_castLE_param] using Reachable.last hγ

theorem recrState_mem : model.recrState s γ ∈ model.toModel.block (RecSlots.params γ) :=
  mem_fibre.mp (propGet_mem (model.recrMajorOf_erased s l γ hγ))

theorem propVal_recrMajorOf :
    propVal model.toModel.level (model.recrMajorOf s γ) = RecSlots.major γ :=
  propVal_propGet (model.recrMajorOf_erased s l γ hγ)

theorem fibre_motive_recrState :
    fibreOp (model.recrCaseMotive (RecSlots.params γ) (fun t => RecSlots.motives γ (.inl t)))
      (model.recrState s γ) =
        [zf|$(RecSlots.motives γ (.inl s)) $(RecSlots.indices γ)...
          $(RecSlots.major γ)] := by
  rw [recrCaseMotive, fibre_bundleMotive_propVal (model.recrState_mem s l γ hγ), recrState,
    snd_pair, model.propVal_recrMajorOf s l γ hγ]
  simpa using
    fibre_bundleMotive_typed s (RecSlots.indices γ) (model.recrMajorOf_erased s l γ hγ)

theorem recrMotiveResult_mem_sort :
    [zf|$(RecSlots.motives γ (.inl s)) $(RecSlots.indices γ)... $(RecSlots.major γ)] ∈
      S_ (l.eval ![]) := by
  have hprefix := Reachable.base (Reachable.of_append (Reachable.init hγ))
  rw [recrPrefixSem] at hprefix
  let final : Slots (ι.nparams + ι.nindices s + 1) :=
    Fin.snoc (Fin.append (RecSlots.params γ) (RecSlots.indices γ))
      (RecSlots.major γ)
  have hmaj : RecSlots.major γ ∈
      model.toModel.sortValue s (RecSlots.params γ) (RecSlots.indices γ) := by
    simpa [InductiveModel.sortValue] using
      model.recrMajorOf_erased s l γ hγ
  have hfinal :
      Reachable (Reachable ⊤ model.paramsSem) (model.recrMotiveTele s) final :=
    .snoc (by simpa [final] using Reachable.of_append (model.recrSortReachable s l γ hγ))
      (by simpa [final] using hmaj)
  have hsuffix : (fun f : Fin (ι.nindices s + 1) => final (Fin.natAdd ι.nparams f)) =
      Fin.snoc (RecSlots.indices γ) (RecSlots.major γ) := by
    simpa [Function.comp_def] using Fin.snoc_comp_natAdd (Fin.append (RecSlots.params γ) (RecSlots.indices γ))
      (RecSlots.major γ)
  have hmotive : RecSlots.motives γ (.inl s) ∈ model.recrMotiveValue s l (RecSlots.params γ) := by
    have hm := Reachable.ofDoms_mem
      (Reachable.of_append (Reachable.base (Reachable.of_append
        (Reachable.base (Reachable.of_append
          (Reachable.base (Reachable.of_append hprefix))))))) s
    have hcastp (base : Fin ι.nparams) :
        (Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) (Fin.castAdd ι.nsorts base) :
          Fin (ι.casesEnd + ι.nindices s)) =
        base.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) := rfl
    simpa [RecSlots.valuation, hcastp, append_prefixValues_castLE_motive,
      append_prefixValues_castLE_param] using hm
  simpa [hsuffix] using
    Reachable.apps_mem_of_base (k := ι.nindices s + 1) hfinal (by simp [final]) hmotive

theorem recrBody_denotes :
    ε₂[γ]⟦ι.recrBody (.inl s)⟧ = propSet (l.eval ![])
      (fibreOp (model.recrCaseMotive (RecSlots.params γ) (fun t => RecSlots.motives γ (.inl t)))
        (model.recrState s γ)) := by
  rw [model.fibre_motive_recrState s l γ hγ,
    propSet_eq_self_of_mem_sort (model.recrMotiveResult_mem_sort s l γ hγ)]
  simp! [IndSig.recrBody, IndSig.RecrBinder.resolve, Inductive.motiveResult,
    RecSlots.valuation, RecSlots.prefixValues, IndSig.casesEnd, IndSig.motivesEnd,
    Fin.natAdd_castSucc, -Fin.castSucc_natAdd]

theorem recrStepSound :
    StepSound model.toModel.codes (model.toModel.block (RecSlots.params γ))
      (model.recrCaseMotive γ.params (fun t => γ.motives (.inl t))) model.toModel.level
      (fun t c => γ.cases (.inl t) c) γ.params := by
  have hprefix : Reachable ⊤ (model.recrPrefixSem l) γ.prefixValues := by
    simpa [RecSlots.valuation] using Reachable.base (Reachable.of_append (Reachable.init hγ))
  rw [recrPrefixSem] at hprefix
  have hbase := Reachable.base (Reachable.of_append hprefix)
  have hcaseReach : Reachable (Reachable (Reachable (Reachable ⊤ model.paramsSem)
        (model.recrMotivesSem l)) model.recrAuxMotivesSem) model.recrCasesSem
      (fun v => γ.prefixValues (v.castAdd (Fin.sum ι.auxNctors))) :=
    Reachable.mono (Reachable.of_append hbase) fun _ h1 =>
      Reachable.mono (Reachable.of_append h1) fun _ h2 =>
        Reachable.of_append h2
  intro approximation happroximation graph hgraph s₁ c vargs hargs
  have hminor := model.recrCasesSem_mem l _ hcaseReach s₁ c
  simp only [RecSlots.prefixValues, Fin.append_left, Fin.append_right] at hminor
  rw [Fin.decodeSigma_encodeSigma] at hminor
  exact model.recrCase_applyMinor_mem s₁ c _ _ _ _ hminor approximation happroximation graph hgraph vargs hargs

end StrongInductiveModel

end Metalean
