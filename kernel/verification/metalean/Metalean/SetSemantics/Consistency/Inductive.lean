/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Environment
public import Metalean.SetSemantics.Environment.Inductive.Rules.EtaStruct
public import Metalean.SetSemantics.Environment.Inductive.Rules.Iota
import Metalean.Typing.Map

universe u

namespace Metalean

open CategoryTheory ZFSet

variable {ζ : Sigs}

public noncomputable def Env.Model.addInductive {pre : Env ζ} {ι : IndSig}
    {I : Inductive ζ ι} (m : Env.Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.inductive I)) (hsmall : I.SetSmall pre) :
    Env.Model.{u} (pre.snoc (.inductive I)) := by
  have hblock : InductiveBlockWF pre I :=
    have .inductive hblock := hwf
    hblock
  let model (ls) : StrongInductiveModel pre m.atoms I ls :=
    Classical.choice (hblock.model m.semDecls m.semDeclRules hE hsmall)
  let fresh : Atom (.snoc ζ (.inductive ι)) 0 → ZFSet.{u}
    | .ind .here s ls vps vis => (model ls).toModel.sortValue s vps vis
    | .ctor .here s c ls vps vfds vrecFds => (model ls).ctorResult s c vps vfds vrecFds
    | .recr .here (.inl s) ls l vps vms vmins vis vmaj =>
      (model ls).recLeaf s l (RecSlots.mk (s := .inl s) vps vms vmins vis vmaj)
    | .recr .here (.inr a) _ _ _ _ _ _ _ => Fin.elim0 (a.cast hsmall.choose)
    | _ => ∅
  let step : pre.as ⟶ (pre.snoc (.inductive I)).as := .step .refl
  have hatoms : AtomsMap step.sigs m.atoms (atomBelow m.atoms fresh) :=
    atomBelow.map m.atoms fresh
  refine m.snoc fresh (.inductive (fun ls => ?_) (fun ls => ?_))
  · let current := model ls
    have hatomsAt {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
        (suffix : (pre.snoc (.inductive I)).as ⟶ E₂.as)
        (hatoms₁ : AtomsMap suffix.sigs (atomBelow m.atoms fresh) ε₂) :
        AtomsMap (step ≫ suffix).sigs m.atoms ε₂ := by
      simpa [dsimp% Env.forget.map_comp step suffix] using hatoms.trans hatoms₁
    have hblockAt {ζ₂ : Sigs} {E₂ : Env ζ₂}
        (suffix : (pre.snoc (.inductive I)).as ⟶ E₂.as) :
        (E₂.get (Head.map suffix.sigs .here)).block = I.map (step ≫ suffix).sigs := by
      simpa [dsimp% (Env.lookup _).naturality_apply suffix .here,
        show ((pre.snoc (.inductive I)).get .here).block = I.map step.sigs from rfl] using
        ((Env.forget ⋙ Inductive.functor ι).map_comp_apply step suffix I).symm
    exact ⟨current.toModel,
      { block_eq := rfl
        realizes := current.realizes step hatoms
        sortAtom := fun _ _ _ => rfl
        rules := fun {ζ₂ E₂ ε₂} suffix hatoms₁ =>
        have hsortsAt (s vps vis) :
            ε₂ (.ind (Head.map suffix.sigs .here) s ls vps vis) = current.toModel.sortValue s vps vis :=
          congrFun hatoms₁ (.ind .here s ls vps vis)
        have hctorsAt (s c vps vfds vrecFds) :
            ε₂ (.ctor (Head.map suffix.sigs .here) s c ls vps vfds vrecFds) =
              current.ctorResult s c vps vfds vrecFds :=
          congrFun hatoms₁ (.ctor .here s c ls vps vfds vrecFds)
        have hrecrAt (s l vps vms vmins vis vmaj) :
            ε₂ (.recr (Head.map suffix.sigs .here) (.inl s) ls l vps vms vmins vis vmaj) =
              current.recLeaf s l (RecSlots.mk (s := .inl s) vps vms vmins vis vmaj) :=
          congrFun hatoms₁ (.recr .here (.inl s) ls l vps vms vmins vis vmaj)
        { ind :=
            current.indRuleSound (step ≫ suffix) (hblockAt suffix)
              hsortsAt
          ctor :=
            current.ctorRuleSound (step ≫ suffix) (hatomsAt suffix hatoms₁) (hblockAt suffix)
              hsortsAt
              hctorsAt
          recr := fun {n ρ s u ps₁ ps₂ ms₁ ms₂ cases cases' is₁ is₂ maj₁ maj₂} hallowed hps hms hmins his hmaj => by
            cases s with
            | inl s₀ =>
              exact SemDefeq.recr (E := E₂) (ε := ε₂)
                (current.recrTeleRealizes (step ≫ suffix) (hatomsAt suffix hatoms₁)
                  (hblockAt suffix) hsortsAt hctorsAt s₀ u)
                (current.recLeaf_mem s₀ u) (hrecrAt s₀ u) hps hms hmins his hmaj
            | inr a => exact Fin.elim0 (a.cast current.noNested)
          iota := fun {n ρ u ps ms mins s c fds recFds}
              hallowed hps hms hmins hfields hrecFields =>
            current.iotaRuleSound m.semDecls m.semDeclRules hblock
              (step ≫ suffix) (hatomsAt suffix hatoms₁) (hblockAt suffix)
              hsortsAt
              hctorsAt
              hrecrAt
              hallowed hE hps hms hmins hfields hrecFields
          auxIota := fun {n ρ u ps ms mins a} => Fin.elim0 (a.cast current.noNested)
          etaStruct := fun {n γ s c ps is maj} hstruct =>
            current.etaStructRuleSound m.semDecls m.semDeclRules hblock
              (step ≫ suffix) (hatomsAt suffix hatoms₁) (hblockAt suffix)
              hsortsAt
              hctorsAt
              hrecrAt
              hstruct hE } }⟩
  · let current := model ls
    let E' := pre.snoc (.inductive I)
    have hatomsAt {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
        (suffix : E'.as ⟶ E₂.as) (hatoms₁ : AtomsMap suffix.sigs (atomBelow m.atoms fresh) ε₂) :
        AtomsMap (step ≫ suffix).sigs m.atoms ε₂ := by
      simpa [dsimp% Env.forget.map_comp step suffix] using hatoms.trans hatoms₁
    have hblockAt {ζ₂ : Sigs} {E₂ : Env ζ₂} (suffix : E'.as ⟶ E₂.as) :
        (E₂.get (Head.map suffix.sigs .here)).block = I.map (step ≫ suffix).sigs := by
      simpa [dsimp% (Env.lookup _).naturality_apply suffix .here,
        show (E'.get .here).block = I.map step.sigs from rfl] using
        ((Env.forget ⋙ Inductive.functor ι).map_comp_apply step suffix I).symm
    have hsortsHere (s vps vis) :
        atomBelow m.atoms fresh (.ind .here s ls vps vis) = current.toModel.sortValue s vps vis := rfl
    have hrecDen (s c r) (vps : Slots ι.nparams) (vfds : Slots (ι.ctors s c).nfields)
        (hfields : Reachable (· = vps) (current.ctors s c).source.ordinary.sem (Fin.append vps vfds))
        (hps : Reachable ⊤ current.paramsSem vps) :
        (atomBelow m.atoms fresh)[Fin.append vps vfds]⟦
          (((E'.get .here).block.ctors s c).recursive r).instantiatedType
            (E'.get .here).block .here ls (fun p => .var (p.castAdd _)) Subst.id⟧ =
        typedRecFieldSet ((current.codeOf s c).recursive r).tele ((current.codeOf s c).recursive r).index
          (current.toModel.block vps) current.toModel.level (Fin.append vps vfds) := by
      have hdom := StrongRecursiveFieldSource.type_denotes ((I.ctors s c).recursive r)
        ((current.ctors s c).source.recursive r) step hatoms
        (η := .here) (block := fun _ => current.toModel.block vps) (level := current.toModel.level)
        (σ := Subst.id) (Fin.append vps vfds) (Fin.append vps vfds)
        (Reachable.append (Reachable.mono hfields fun _ h => h ▸ hps))
        (by funext v; rfl) (hsortsHere _)
        (fun δ hδ => by
          have hpsEq : (fun param : Fin ι.nparams => δ (param.castLE (by omega))) = vps := by
            funext param
            have h := congrFun (Reachable.base (reach := (· = _)) hδ) (param.castAdd (ι.ctors s c).nfields)
            rw [Fin.append_left] at h
            exact h
          rw [← hpsEq]
          exact current.recursiveField_apply s c r δ)
      exact hdom
    have hpropSetNe {k : Nat} (hk : k ≠ 0) (X : ZFSet.{u}) : propSet k X = X := by
      cases k with
      | zero => exact (hk rfl).elim
      | succ _ => rfl
    refine
      { rules := fun {ζ₂ E₂ ε₂} suffix hatoms₁ =>
          have hsortsAt (s vps vis) :
              ε₂ (.ind (Head.map suffix.sigs .here) s ls vps vis) = current.toModel.sortValue s vps vis :=
            congrFun hatoms₁ (.ind .here s ls vps vis)
          have hctorsAt (s c vps vfds vrecFds) :
              ε₂ (.ctor (Head.map suffix.sigs .here) s c ls vps vfds vrecFds) =
                current.ctorResult s c vps vfds vrecFds :=
            congrFun hatoms₁ (.ctor .here s c ls vps vfds vrecFds)
          have hrecrAt (s l vps vms vmins vis vmaj) :
              ε₂ (.recr (Head.map suffix.sigs .here) (.inl s) ls l vps vms vmins vis vmaj) =
                current.recLeaf s l (RecSlots.mk (s := .inl s) vps vms vmins vis vmaj) :=
            congrFun hatoms₁ (.recr .here (.inl s) ls l vps vms vmins vis vmaj)
          { ind := current.indRuleSound (step ≫ suffix) (hblockAt suffix) hsortsAt
            ctor := current.ctorRuleSound (step ≫ suffix) (hatomsAt suffix hatoms₁) (hblockAt suffix) hsortsAt hctorsAt
            recr := fun {n ρ s u ps₁ ps₂ ms₁ ms₂ cases cases' is₁ is₂ maj₁ maj₂} hallowed hps hms hmins his hmaj => by
              cases s with
              | inl s₀ =>
                exact SemDefeq.recr (E := E₂) (ε := ε₂)
                  (current.recrTeleRealizes (step ≫ suffix) (hatomsAt suffix hatoms₁)
                    (hblockAt suffix) hsortsAt hctorsAt s₀ u)
                  (current.recLeaf_mem s₀ u) (hrecrAt s₀ u) hps hms hmins his hmaj
              | inr a => exact Fin.elim0 (a.cast current.noNested)
            iota := fun {n ρ u ps ms mins s c fds recFds} hallowed hps hms hmins hfields hrecFields =>
              current.iotaRuleSound m.semDecls m.semDeclRules hblock
                (step ≫ suffix) (hatomsAt suffix hatoms₁) (hblockAt suffix)
                hsortsAt hctorsAt hrecrAt hallowed hE hps hms hmins hfields hrecFields
            auxIota := fun {n ρ u ps ms mins a} => Fin.elim0 (a.cast current.noNested)
            etaStruct := fun {n γ s c ps is maj} hstruct =>
              current.etaStructRuleSound m.semDecls m.semDeclRules hblock
                (step ≫ suffix) (hatomsAt suffix hatoms₁) (hblockAt suffix)
                hsortsAt hctorsAt hrecrAt hstruct hE }
        ordSmall := fun s c f => hsmall.2.1 s c f
        recSmall := fun s c r => by
          have h' := TeleWF.map step (hsmall.2.2 s c r).1
          rw [Ctx.map_append, ← Ctor.ordinaryTele_map] at h'
          exact h'
        emptySort := fun s h0 vps vis => by
          change propSet current.toModel.level (fibreOp (current.toModel.block vps) (sortKey s.val (encode vis))) = ∅
          have hfib : fibreOp (current.toModel.block vps) (sortKey s.val (encode vis)) = ∅ := by
            ext v
            simp only [notMem_empty, iff_false]
            intro hv
            have hentry := mem_fibre.mp hv
            rw [InductiveModel.block, ← indSet_unfold (current.mapsTo vps)] at hentry
            obtain ⟨s₁, c₁, vargs, _, heq⟩ := mem_indOp.mp hentry
            have hkey : (current.codeOf s₁ c₁).targetIndex vps vargs = sortKey s.val (encode vis) := by
              simpa [entry_eq] using congrArg fst heq
            rw [current.codeOf_targetIndex] at hkey
            obtain rfl : s₁ = s := Fin.ext (congrArg Prod.fst (sortKey_injective hkey))
            exact Fin.elim0 (c₁.cast h0)
          rw [hfib]
          cases current.toModel.level with
          | zero => simp [propSet]
          | succ _ => simp [propSet]
        ctorPack := fun s c vps vfds vrecFds hnz hctx hrec => by
          have hnz' : current.toModel.level ≠ 0 := hnz
          have hallReal := (current.params.append (current.ctors s c).source.ordinary).realizes.map step hatoms
          have hallReach : Reachable ⊤ (current.params.append (current.ctors s c).source.ordinary).sem
              (Fin.append vps vfds) := by
            apply hallReal.reachable_of_semCtx (Γ := #t[]) (Fin.append vps vfds) _ trivial
            rw [Tele.nil_append, Ctx.map_append, Ctx.map_instL, Ctx.map_instL,
              ← Ctor.ordinaryTele_map, ← Ctx.instL_append]
            exact hctx
          have hpsReach : Reachable ⊤ current.paramsSem vps := by
            have h := Reachable.base (Reachable.of_append hallReach)
            have hfun : (fun base : Fin ι.nparams =>
                Fin.append vps vfds (base.castLE (current.ctors s c).source.ordinary.sem.le)) = vps := by
              funext p; exact Fin.append_left vps vfds p
            simpa only [hfun, StrongInductiveModel.paramsSem] using h
          have hfieldsReach : Reachable (· = vps) (current.ctors s c).source.ordinary.sem (Fin.append vps vfds) := by
            have hord := (current.ctors s c).source.ordinary.realizes.mapInst step hatoms
            apply (hord.monoReach (reach₂ := (· = vps)) fun _ h => h ▸ hpsReach).reachable_of_semCtx
              (Γ := (E'.get .here).block.params{ls}) (Fin.append vps vfds)
            · rw [← Ctor.ordinaryTele_map, ← Ctx.instL_append]
              exact hctx
            · funext p; simp
          change current.ctorResult s c vps vfds vrecFds = _
          rw [StrongInductiveModel.ctorResult, propVal_of_ne_zero hnz',
            StrongInductiveModel.ctorArgs, CtorCode.pack,
            SemTele.pack_eq_packFin]
          congr 2
          congr 1
          funext r
          have hrMem := hrec r
          rw [hrecDen s c r vps vfds hfieldsReach hpsReach] at hrMem
          have hrRaw : vrecFds r ∈ recFieldSet ((current.codeOf s c).recursive r).tele
              ((current.codeOf s c).recursive r).index (current.toModel.block vps) (Fin.append vps vfds) := by
            simpa [typedRecFieldSet, recFieldSet, hpropSetNe hnz'] using hrMem
          exact recoverRecField_of_ne_zero hnz' _ _ _ _ _ hrRaw
        posDecode := fun s vps vis v hnz hps hv => by
          have hnz' : current.toModel.level ≠ 0 := hnz
          have hpsReach : Reachable ⊤ current.paramsSem vps :=
            (current.realizes step hatoms).params.reachable_of_semCtx (Γ := #t[]) vps
              (by rw [Tele.nil_append]; exact hps) trivial
          have hv' : v ∈ fibreOp (current.toModel.block vps) (sortKey s.val (encode vis)) := by
            rw [hsortsHere, InductiveModel.sortValue, hpropSetNe hnz'] at hv
            exact hv
          have hentry := mem_fibre.mp hv'
          rw [InductiveModel.block, ← indSet_unfold (current.mapsTo vps)] at hentry
          obtain ⟨s₁, c, vargs, hargs, heq⟩ := mem_indOp.mp hentry
          have hkeyEq : (current.codeOf s₁ c).targetIndex vps vargs = sortKey s.val (encode vis) := by
            simpa [entry_eq] using congrArg fst heq
          have hvEq : entryValue (tagOf s₁ c) vargs = v := by
            simpa [entry_eq] using congrArg snd heq
          rw [current.codeOf_targetIndex] at hkeyEq
          obtain rfl : s = s₁ := (Fin.ext (congrArg Prod.fst (sortKey_injective hkeyEq))).symm
          have hvisEq : current.targetValues s c (current.ordinaryOf s c vps vargs) = vis :=
            Encode.injective (congrArg Prod.snd (sortKey_injective hkeyEq))
          obtain ⟨hordReach, htail, hpack⟩ := SemTele.mem_sigma.mp hargs
          obtain ⟨hrecMems, htupEq⟩ := mem_tupleSet.mp htail
          let vfds : Slots (ι.ctors s c).nfields :=
            fun f => (current.codeOf s c).ordinary.values vps vargs (Fin.natAdd ι.nparams f)
          let vrecFds : Slots (ι.ctors s c).nrecFields :=
            tupleValues (ι.ctors s c).nrecFields ((current.codeOf s c).ordinary.tail vargs)
          have hvalsEq : current.ordinaryOf s c vps vargs = Fin.append vps vfds :=
            (current.codeOf s c).ordinary.values_eq_append vps vargs
          have hfieldsReach : Reachable (· = vps) (current.ctors s c).source.ordinary.sem (Fin.append vps vfds) := by
            rw [StrongInductiveModel.ordinaryOf] at hvalsEq
            rwa [hvalsEq] at hordReach
          have hctxReal : (atomBelow m.atoms fresh)[![]] ⊨ Fin.append vps vfds :
              ((E'.get .here).block.params ++ ((E'.get .here).block.ctors s c).ordinaryTele){ls} := by
            have hf := (current.realizes step hatoms).fieldsRealize s c vps hpsReach vargs hargs
            change (atomBelow m.atoms fresh)[![]] ⊨ current.ordinaryOf s c vps vargs : _ at hf
            rw [hvalsEq] at hf
            exact hf
          refine ⟨c, vfds, vrecFds, hctxReal, ?_, ?_, ?_⟩
          · intro r
            rw [hrecDen s c r vps vfds hfieldsReach hpsReach]
            have hr := hrecMems r
            rw [show (current.codeOf s c).ordinary.values vps vargs = Fin.append vps vfds from hvalsEq] at hr
            simp only [typedRecFieldSet, hpropSetNe hnz']
            exact hr
          · intro i
            have ht := (current.realizes step hatoms).targetRealizes s c vps hpsReach vargs hargs i
            change (atomBelow m.atoms fresh)[current.ordinaryOf s c vps vargs]⟦_⟧ =
              current.targetValues s c (current.ordinaryOf s c vps vargs) i at ht
            rw [hvalsEq] at ht
            have hvis' : current.targetValues s c (Fin.append vps vfds) = vis := by
              rwa [← hvalsEq]
            exact ht.trans (congrFun hvis' i)
          · rw [← hvEq, ← hpack, ← htupEq]
            change entryValue (tagOf s c) ((current.codeOf s c).ordinary.pack _ _) = _
            rw [show (current.codeOf s c).ordinary.values vps vargs = Fin.append vps vfds from hvalsEq,
              SemTele.pack_eq_packFin] }

public theorem Env.Model.atomsMap_addInductive {pre : Env ζ} {ι : IndSig}
    {I : Inductive ζ ι} (m : Env.Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.inductive I)) (hsmall : I.SetSmall pre) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc (.inductive ι)) m.atoms
      (m.addInductive hE hwf hsmall).atoms := by
  unfold Env.Model.addInductive
  exact atomBelow.map m.atoms _

end Metalean
