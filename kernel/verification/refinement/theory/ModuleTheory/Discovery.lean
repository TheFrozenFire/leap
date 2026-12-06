module

public import ModuleTheory.RuleWitnesses
public import SessionTheory.Discover

/-! # Nested discovery keyed by resolved occurrences -/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory
open Leap.EndStatement (RawUniv)

/-- A discovery operand is a resolved declaration or an allocated private family. -/
inductive ResolvedHead where
  | occurrence (o : Placement)
  | privateFamily (ordinal : Nat)
  deriving DecidableEq

def ResolvedHead.map (φ : Placement → Placement) : ResolvedHead → ResolvedHead
  | .occurrence o => .occurrence (φ o)
  | .privateFamily i => .privateFamily i

theorem ResolvedHead.map_injective {φ : Placement → Placement} (injective : Function.Injective φ) :
    Function.Injective (ResolvedHead.map φ) := by
  intro x y eq
  cases x <;> cases y <;> simp only [ResolvedHead.map, ResolvedHead.occurrence.injEq,
    ResolvedHead.privateFamily.injEq, reduceCtorEq] at eq
  · exact congrArg ResolvedHead.occurrence (injective eq)
  · exact congrArg ResolvedHead.privateFamily eq


variable {Hd He : Type}

theorem _root_.Leap.SessionTheory.DExpr.peelPis_mapHead (f : Hd → He) (n : Nat) (e : DExpr Hd) :
    (e.mapHead f).peelPis n = (e.peelPis n).map (DExpr.mapHead f) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => cases e <;> simp only [DExpr.mapHead, DExpr.peelPis, ih, Option.map_none]

theorem _root_.Leap.SessionTheory.DExpr.abstractParam_mapHead (f : Hd → He) (e : DExpr Hd)
    (np cb ib : Nat) :
    DExpr.abstractParam np cb ib (e.mapHead f) =
      (DExpr.abstractParam np cb ib e).map (DExpr.mapHead f) := by
  induction e generalizing ib with
  | bound i =>
    simp only [DExpr.mapHead, DExpr.abstractParam]
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  | app a b iha ihb =>
    simp only [DExpr.mapHead, DExpr.abstractParam, iha, ihb]
    cases DExpr.abstractParam np cb ib a <;> cases DExpr.abstractParam np cb ib b <;> rfl
  | lam ty b iht ihb | pi ty b iht ihb =>
    simp only [DExpr.mapHead, DExpr.abstractParam, iht, ihb]
    cases DExpr.abstractParam np cb ib ty <;> cases DExpr.abstractParam np cb (ib + 1) b <;> rfl
  | letE ty v b iht ihv ihb =>
    simp only [DExpr.mapHead, DExpr.abstractParam, iht, ihv, ihb]
    cases DExpr.abstractParam np cb ib ty <;> cases DExpr.abstractParam np cb ib v <;>
      cases DExpr.abstractParam np cb (ib + 1) b <;> rfl
  | proj _ _ receiver ih =>
    simp only [DExpr.mapHead, DExpr.abstractParam, ih]
    cases DExpr.abstractParam np cb ib receiver <;> rfl
  | sort _ | const _ _ | natLit _ | strLit _ => rfl

theorem _root_.Leap.SessionTheory.DExpr.copyLevels_mapHead (f : Hd → He)
    (ps : List Lean.Name) (ls : List RawUniv) (e : DExpr Hd) :
    (e.mapHead f).copyLevels ps ls = (e.copyLevels ps ls).map (DExpr.mapHead f) := by
  induction e with
  | sort u =>
    simp only [DExpr.mapHead, DExpr.copyLevels]
    cases univCopy ps ls u with
    | none => rfl
    | some v => cases v; rfl
  | const h us =>
    simp only [DExpr.mapHead, DExpr.copyLevels]
    cases us.mapM (fun u => (univCopy ps ls u).map (·.1)) <;> rfl
  | app a b iha ihb | lam a b iha ihb | pi a b iha ihb =>
    simp only [DExpr.mapHead, DExpr.copyLevels, iha, ihb]
    cases a.copyLevels ps ls <;> cases b.copyLevels ps ls <;> rfl
  | letE a b c iha ihb ihc =>
    simp only [DExpr.mapHead, DExpr.copyLevels, iha, ihb, ihc]
    cases a.copyLevels ps ls <;> cases b.copyLevels ps ls <;> cases c.copyLevels ps ls <;> rfl
  | proj h i receiver ih =>
    simp only [DExpr.mapHead, DExpr.copyLevels, ih]
    cases receiver.copyLevels ps ls <;> rfl
  | bound _ | natLit _ | strLit _ => rfl

theorem _root_.Leap.SessionTheory.DExpr.instTerms_mapHead (f : Hd → He)
    (args : List (DExpr Hd)) (depth : Nat) (e : DExpr Hd) :
    (DExpr.instTerms args depth e).mapHead f =
      DExpr.instTerms (args.map (DExpr.mapHead f)) depth (e.mapHead f) := by
  induction e generalizing depth with
  | bound i =>
    simp only [DExpr.instTerms, DExpr.mapHead, List.length_map]
    split
    · rfl
    · split
      · rw [DExpr.mapHead_lift, List.getElem_map]
      · rfl
  | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app a b iha ihb | lam a b iha ihb | pi a b iha ihb =>
    simp only [DExpr.instTerms, DExpr.mapHead, iha, ihb]
  | letE a b c iha ihb ihc => simp only [DExpr.instTerms, DExpr.mapHead, iha, ihb, ihc]
  | proj _ _ _ ih => simp only [DExpr.instTerms, DExpr.mapHead, ih]

/-- Relocate a catalogue entry's former and sibling placements, and rename
the declaration labels in the sibling constructor trees. -/
def _root_.Leap.SessionTheory.ContainerAt.mapHead (φ : Placement → Placement) (f : Hd → He)
    (ci : ContainerAt Hd Placement) : ContainerAt He Placement where
  occ := φ ci.occ
  sortIdx := ci.sortIdx
  nsorts := ci.nsorts
  nlevels := ci.nlevels
  nparams := ci.nparams
  siblingOccs := ci.siblingOccs.map φ
  levelParams := ci.levelParams
  siblingCtors := ci.siblingCtors.map (List.map (DExpr.mapHead f))

def _root_.Leap.SessionTheory.AuxKeyAt.mapHead (φ : Placement → Placement) (f : Hd → He)
    (key : AuxKeyAt Hd Placement) : AuxKeyAt He Placement where
  containerOcc := φ key.containerOcc
  containerSort := key.containerSort
  rawLevels := key.rawLevels
  abstractedParams := key.abstractedParams.map (DExpr.mapHead f)

def _root_.Leap.SessionTheory.AuxEntryAt.mapHead (φ : Placement → Placement) (f : Hd → He)
    (entry : AuxEntryAt Hd Placement) : AuxEntryAt He Placement where
  key := entry.key.mapHead φ f
  specializedCtorBodies := entry.specializedCtorBodies.map (DExpr.mapHead f)

private theorem forall₂_map {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop}
    {as : List α} {bs : List β} (f : α → γ) (g : β → δ)
    (move : ∀ a b, P a b → Q (f a) (g b)) (related : List.Forall₂ P as bs) :
    List.Forall₂ Q (as.map f) (bs.map g) := by
  induction related with
  | nil => exact .nil
  | cons h _ ih => exact .cons (move _ _ h) ih

/-- Sibling constructor specialization commutes with the declaration placement
and retains the structural universe copy at the same parameters. -/
theorem siblings_mapHead (φ : Placement → Placement) (f : Hd → He) {ls : List RawUniv}
    {ci : ContainerAt Hd Placement} {args : List (DExpr Hd)} {entries : List (AuxEntryAt Hd Placement)}
    (source : SiblingsAt ls ci args entries) :
    SiblingsAt ls (ci.mapHead φ f) (args.map (DExpr.mapHead f)) (entries.map (AuxEntryAt.mapHead φ f)) := by
  obtain ⟨siblings, constructors, count, source⟩ := source
  refine ⟨by simpa only [ContainerAt.mapHead, List.length_map] using siblings,
    by simpa only [ContainerAt.mapHead, List.length_map] using constructors,
    by simpa only [ContainerAt.mapHead, List.length_map] using count, ?_⟩
  intro j
  obtain ⟨key, bodies⟩ := source j
  simp only [ContainerAt.mapHead, List.getElem_map, AuxEntryAt.mapHead]
  refine ⟨?_, ?_⟩
  · rw [key]
    rfl
  · refine forall₂_map _ _ ?_ bodies
    rintro ctor specBody ⟨peeled, copied, peel, copy, rfl⟩
    refine ⟨peeled.mapHead f, copied.mapHead f, ?_, ?_, DExpr.instTerms_mapHead f args 0 copied⟩
    · rw [DExpr.peelPis_mapHead, peel]
      rfl
    · rw [DExpr.copyLevels_mapHead, copy]
      rfl

/-- The occurrence guard only sees explicit declaration heads and the two
literal support tests, which are observations of the guard's raw name map. -/
theorem _root_.Leap.SessionTheory.DExpr.Mentions.mapHead_iff (f : Hd → He)
    {active : Hd → Prop} {active' : He → Prop} {lit : Bool → Hd → Prop} {lit' : Bool → He → Prop}
    (heads : ∀ h, active' (f h) ↔ active h)
    (literals : ∀ tag, (∃ h, lit' tag h ∧ active' h) ↔ (∃ h, lit tag h ∧ active h))
    (tree : DExpr Hd) : (tree.mapHead f).Mentions active' lit' ↔ tree.Mentions active lit := by
  induction tree with
  | natLit => exact literals true
  | strLit => exact literals false
  | const h _ => exact heads h
  | bound | sort => rfl
  | proj h _ e ih => exact or_congr (heads h) ih
  | app _ _ ihf iha | pi _ _ ihf iha | lam _ _ ihf iha => exact or_congr ihf iha
  | letE _ _ _ iht ihv ihb => exact or_congr iht (or_congr ihv ihb)

/-- Transport a discovery test at the actual read head. The option equation
also transports an absent container. The guard equations preserve both hits
and misses on the tested arguments. -/
theorem containerHit_mapHead_iff (φ : Placement → Placement) (f : Hd → He)
    {containers : Hd → Option (ContainerAt Hd Placement)} {containers' : He → Option (ContainerAt He Placement)}
    {primary : List Hd} {primary' : List He} {privAt : Nat → Hd} {privAt' : Nat → He}
    {lit : Bool → Hd → Prop} {lit' : Bool → He → Prop}
    {reg : List (AuxEntryAt Hd Placement)} {e : DExpr Hd} {hd : Hd} {ls : List RawUniv}
    {args : List (DExpr Hd)} {ci : ContainerAt Hd Placement} (spine : e.spine = (.const hd ls, args))
    (catalogue : containers' (f hd) = (containers hd).map (ContainerAt.mapHead φ f))
    (guardAgreement : ∀ d ∈ args.take ci.nparams,
      (d.mapHead f).Mentions
        (fun h => h ∈ primary' ∨ ∃ a, a < reg.length ∧ privAt' a = h) lit' ↔
      d.Mentions (fun h => h ∈ primary ∨ ∃ a, a < reg.length ∧ privAt a = h) lit)
    (reflect : ∀ c, ContainerAt.mapHead φ f c = ci.mapHead φ f → c = ci) :
    ContainerHit containers' primary' privAt' lit' (reg.map (AuxEntryAt.mapHead φ f)) (e.mapHead f)
      (f hd) ls (args.map (DExpr.mapHead f)) (ci.mapHead φ f) ↔
    ContainerHit containers primary privAt lit reg e hd ls args ci := by
  have mappedSpine : (e.mapHead f).spine = (.const (f hd) ls, args.map (DExpr.mapHead f)) := by
    rw [DExpr.spine_mapHead, spine]
    rfl
  simp only [ContainerHit, spine, mappedSpine, true_and, List.length_map, catalogue,
    show (ci.mapHead φ f).nparams = ci.nparams from rfl,
    show (ci.mapHead φ f).nlevels = ci.nlevels from rfl, ← List.map_take, List.mem_map]
  have sameContainer :
      (containers hd).map (ContainerAt.mapHead φ f) = some (ci.mapHead φ f) ↔
        containers hd = some ci := by
    constructor
    · intro seen
      obtain ⟨entry, source, same⟩ := Option.map_eq_some_iff.mp seen
      rw [source, reflect entry same]
    · intro seen
      rw [seen]
      rfl
  rw [sameContainer]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨d', ⟨d, kept, rfl⟩, mentioned⟩
    exact ⟨d, kept, (guardAgreement d kept).mp mentioned⟩
  · rintro ⟨d, kept, mentioned⟩
    exact ⟨d.mapHead f, ⟨d, kept, rfl⟩, (guardAgreement d kept).mpr mentioned⟩

private theorem abstractParams_mapHead (f : Hd → He) (np cb : Nat) (args : List (DExpr Hd)) :
    (args.map (DExpr.mapHead f)).mapM (DExpr.abstractParam np cb 0) =
      (args.mapM (DExpr.abstractParam np cb 0)).map (List.map (DExpr.mapHead f)) := by
  induction args with
  | nil => rfl
  | cons arg args ih =>
    simp only [List.map_cons, List.mapM_cons, DExpr.abstractParam_mapHead, ih]
    cases arg.abstractParam np cb 0 <;> cases args.mapM (DExpr.abstractParam np cb 0) <;> rfl

private theorem privApp_mapHead (f : Hd → He) (privAt : Nat → Hd) (privAt' : Nat → He)
    (privateEq : ∀ a, f (privAt a) = privAt' a)
    (np : Nat) (lsB : List RawUniv) (cb a : Nat) (tail : List (DExpr Hd)) :
    (privApp privAt np lsB cb a tail).mapHead f =
      privApp privAt' np lsB cb a (tail.map (DExpr.mapHead f)) := by
  simp only [privApp, DExpr.mapHead_foldl_app, DExpr.mapHead, privateEq, List.map_append,
    List.map_ofFn, Function.comp_def]

/-- Correspondence for the tests performed by replacement. Hit and miss use
the catalogue and guard observations. Equality of registry keys is reflected
on the tested keys. -/
structure ReplacementTests (φ : Placement → Placement) (f : Hd → He)
    (containers : Hd → Option (ContainerAt Hd Placement)) (containers' : He → Option (ContainerAt He Placement))
    (primary : List Hd) (primary' : List He)
    (privAt : Nat → Hd) (privAt' : Nat → He) (lit : Bool → Hd → Prop) (lit' : Bool → He → Prop) (np : Nat) : Prop where
  privateEq : ∀ a, f (privAt a) = privAt' a
  hit : ∀ {reg e hd ls args ci}, ContainerHit containers primary privAt lit reg e hd ls args ci →
    ContainerHit containers' primary' privAt' lit' (reg.map (AuxEntryAt.mapHead φ f))
      (e.mapHead f) (f hd) ls (args.map (DExpr.mapHead f)) (ci.mapHead φ f)
  miss : ∀ {reg e}, (¬ ∃ hd ls args ci, ContainerHit containers primary privAt lit reg e hd ls args ci) →
    ¬ ∃ hd ls args ci, ContainerHit containers' primary' privAt' lit' (reg.map (AuxEntryAt.mapHead φ f))
      (e.mapHead f) hd ls args ci
  fresh : ∀ {reg e hd ls args ci ds cb}, ContainerHit containers primary privAt lit reg e hd ls args ci →
    (args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some ds →
    ∀ ent ∈ reg, ent.key ≠ ⟨ci.occ, ci.sortIdx, ls, ds⟩ →
      ent.key.mapHead φ f ≠ (⟨ci.occ, ci.sortIdx, ls, ds⟩ : AuxKeyAt Hd Placement).mapHead φ f

def placeRunState (φ : Placement → Placement) (f : Hd → He) (σ : RunState Hd Placement) : RunState He Placement :=
  (σ.1.map (AuxEntryAt.mapHead φ f), σ.2.map (List.map (DExpr.mapHead f)))

variable {φ : Placement → Placement} {f : Hd → He}
  {containers : Hd → Option (ContainerAt Hd Placement)} {containers' : He → Option (ContainerAt He Placement)}
  {primary : List Hd} {primary' : List He} {privAt : Nat → Hd} {privAt' : Nat → He}
  {lit : Bool → Hd → Prop} {lit' : Bool → He → Prop} {np : Nat} {lsB : List RawUniv}

/-- Relocate replacement of a single constructor tree, retaining the exact
registry index on a hit and the exact sibling insertion on allocation. -/
theorem replaceBody_mapHead (tests : ReplacementTests φ f containers containers' primary primary'
    privAt privAt' lit lit' np) {cb e σ out τ}
    (source : ReplaceBodyAt containers primary privAt lit np lsB cb e σ out τ) :
    ReplaceBodyAt containers' primary' privAt' lit' np lsB cb (e.mapHead f) (placeRunState φ f σ)
      (out.mapHead f) (placeRunState φ f τ) := by
  have moveAbstract {args : List (DExpr Hd)} {n cb : Nat} {ds : List (DExpr Hd)}
      (h : (args.take n).mapM (DExpr.abstractParam np cb 0) = some ds) :
      ((args.map (DExpr.mapHead f)).take n).mapM (DExpr.abstractParam np cb 0) =
        some (ds.map (DExpr.mapHead f)) := by
    rw [← List.map_take, abstractParams_mapHead, h]
    rfl
  induction source with
  | @existing cb e hd ls args ci ds σ hit abstracted ordinal key =>
    let slot : Fin ((placeRunState φ f σ).1.length) :=
      ⟨ordinal.val, by simpa only [placeRunState, List.length_map] using ordinal.isLt⟩
    rw [privApp_mapHead f privAt privAt' tests.privateEq, List.map_drop]
    refine ReplaceBodyAt.existing (lsB := lsB) (tests.hit hit) (moveAbstract abstracted) slot ?_
    have bound : ordinal.val < (σ.1.map (AuxEntryAt.mapHead φ f)).length := by
      simpa only [List.length_map] using ordinal.isLt
    change ((σ.1.map (AuxEntryAt.mapHead φ f))[ordinal.val]'bound).key = _
    rw [List.getElem_map]
    change (σ.1[ordinal.val]).key.mapHead φ f = _
    exact congrArg (AuxKeyAt.mapHead φ f) key
  | @allocate cb e hd ls args ci ds σ entries hit abstracted fresh siblings valid =>
    have absent : ∀ ent ∈ (placeRunState φ f σ).1, ent.key ≠
        ⟨(ci.mapHead φ f).occ, (ci.mapHead φ f).sortIdx, ls, ds.map (DExpr.mapHead f)⟩ := by
      rintro ent mem
      obtain ⟨old, inReg, rfl⟩ := List.mem_map.mp mem
      exact tests.fresh hit abstracted old inReg (fresh old inReg)
    have h := ReplaceBodyAt.allocate (lsB := lsB) (tests.hit hit) (moveAbstract abstracted) absent
      (siblings_mapHead φ f siblings) (by simpa only [ContainerAt.mapHead, List.length_map] using valid)
    rw [privApp_mapHead f privAt privAt' tests.privateEq, List.map_drop]
    simpa only [placeRunState, List.map_append, List.map_map, List.length_map,
      ContainerAt.mapHead, AuxEntryAt.mapHead, Function.comp_def] using h
  | app miss _ _ ihf iha => exact .app (tests.miss miss) ihf iha
  | pi _ _ iht ihb => exact .pi iht ihb
  | lam _ _ iht ihb => exact .lam iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | proj _ ih => exact .proj ih
  | @leaf _ e _ leaf => exact .leaf (by cases e <;> exact leaf)

private theorem replaceCtors_mapHead (tests : ReplacementTests φ f containers containers' primary primary'
    privAt privAt' lit lit' np) {cs σ outs τ}
    (source : ReplaceCtorsAt containers primary privAt lit np lsB cs σ outs τ) :
    ReplaceCtorsAt containers' primary' privAt' lit' np lsB (cs.map (DExpr.mapHead f)) (placeRunState φ f σ)
      (outs.map (DExpr.mapHead f)) (placeRunState φ f τ) := by
  induction source with
  | nil => exact .nil
  | cons h _ ih => exact .cons (replaceBody_mapHead tests h) ih

/-- A placed discovery run processes the same FIFO work items and produces
the relocated expanded bodies and final registry in their original orders. -/
theorem replaceQueue_mapHead (tests : ReplacementTests φ f containers containers' primary primary'
    privAt privAt' lit lit' np) {reg queue outss regF}
    (source : ReplaceQueueAt containers primary privAt lit np lsB reg queue outss regF) :
    ReplaceQueueAt containers' primary' privAt' lit' np lsB (reg.map (AuxEntryAt.mapHead φ f))
      (queue.map (List.map (DExpr.mapHead f))) (outss.map (List.map (DExpr.mapHead f)))
      (regF.map (AuxEntryAt.mapHead φ f)) := by
  induction source with
  | done => exact .done
  | step h _ ih => exact .step (replaceCtors_mapHead tests h) ih

end Leap.ModuleTheory
