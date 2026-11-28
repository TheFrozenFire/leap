/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Soundness
public import Metalean.Typing.Inversion
import Metalean.Typing.Map
import Metalean.Typing.TypeEq
import Metalean.Typing.Substitution
import Metalean.Typing.InstLevel
import Metalean.Typing.Env

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Part 1: Signature lookup, prefix weakening of denotations, and `DefeqNoRec` header invariance -/

theorem sigs_lookup_snoc_self (ζ : Sigs) (sig : Sig) :
    (ζ.snoc sig).lookup ζ.length = some ⟨sig, .here⟩ := by
  simp [Sigs.lookup]

theorem sigs_lookup_snoc_of_lt (ζ : Sigs) (sig : Sig) {p : Nat} (h : p < ζ.length) :
    (ζ.snoc sig).lookup p = (ζ.lookup p).map fun ⟨s, η⟩ => ⟨s, .there η⟩ := by
  have hne : p ≠ ζ.length := Nat.ne_of_lt h
  simp [Sigs.lookup, hne]

theorem KExpr.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ k : Nat} {e : KExpr} {e' : Expr ζ₁ ℓ k}
    (h : KExpr.Denotes E₁ ℓ k e e') :
    KExpr.Denotes E₂ ℓ k e (e'.map pre.sigs) := by
  induction h with
  | bvar hlt => exact .bvar hlt
  | sort hl => exact .sort hl
  | const hlu hsz hls =>
    exact .const (Env.lookup_map pre hlu) hsz hls
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    exact .ind hs (Env.lookup_map pre hlu) hls hdls hps ihps his ihis
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    exact .ctor hs hc (Env.lookup_map pre hlu) hls hdls hps ihps hfds ihfds hrec ihrec
  | recr hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    exact .recr (Env.lookup_map pre hlu) hs hls hdls hdl hps ihps hms ihms hmins ihmins his ihis ihmaj
  | quot hlu hl _ _ ihα ihr =>
    exact .quot (Env.lookup_map pre hlu) hl ihα ihr
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    exact .quotMk (Env.lookup_map pre hlu) hl ihα ihr iha
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLift (Env.lookup_map pre hlu) hl₁ hl₂ ihα ihr ihβ ihf ihh iha
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact .quotInd (Env.lookup_map pre hlu) hl ihα ihr ihβ ihf iha
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb

theorem ctx_entry_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ a b p : Nat}
    (Δ : Ctx ζ₁ ℓ a b) (hb : a ≤ p) (hp : p < b) :
    (Δ.map pre).entry hb hp = (Δ.entry hb hp).map pre := by
  induction Δ with
  | nil => omega
  | @snoc c Δ t ih =>
    by_cases hpc : p = c
    · subst hpc
      simp [Ctx.map, Ctx.entry_snoc_self]
    · have hlt : p < c := by omega
      simp [Ctx.map, Ctx.entry_snoc_of_lt _ _ _ _ hlt, ih hlt]

theorem KTele.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ a b : Nat} {kt : Array KExpr} {Δ : Ctx ζ₁ ℓ a b}
    (h : KTele.Denotes E₁ ℓ a b kt Δ) :
    KTele.Denotes E₂ ℓ a b kt (Δ.map pre.sigs) where
  size := h.size
  entries j hj := by
    rw [ctx_entry_map pre.sigs Δ]
    exact (h.entries j hj).map pre

theorem KField.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {nfields : Nat} {kf : KField} {fd : Field ζ₁ ι nfields}
    (h : KField.Denotes E₁ kf fd) :
    KField.Denotes E₂ kf (fd.map pre.sigs) where
  type := h.type.map pre
  level := h.level

theorem KRecField.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {nfields arity : Nat} {target : ι.SortIdx}
    {krf : KRecField} {rf : RecField ζ₁ ι nfields arity target}
    (h : KRecField.Denotes E₁ η krf rf) :
    KRecField.Denotes E₂ (η.map pre.sigs) krf (rf.map pre.sigs) where
  targetEq := h.targetEq
  tele := h.tele.map pre
  indicesSize := h.indicesSize
  indices i := by
    change KExpr.Denotes E₂ _ _ _ (((rf.indices i).mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf (η.map pre.sigs))
    rw [← Expr.map_instSelf pre.sigs η (rf.indices i)]
    exact (h.indices i).map pre

theorem KCtor.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts ι.nnested}
    {kc : KCtor} {ctor : Ctor ζ₁ ι s csig}
    (h : KCtor.Denotes E₁ η kc ctor) :
    KCtor.Denotes E₂ (η.map pre.sigs) kc (ctor.map pre.sigs) where
  ordinarySize := h.ordinarySize
  ordinary f := (h.ordinary f).map pre
  recursiveSize := h.recursiveSize
  recursive f := (h.recursive f).map pre
  targetSize := h.targetSize
  targetIndices i := (h.targetIndices i).map pre

theorem ctx_instSelf_map {ζ₁ ζ₂ : Sigs} {sig₀ : Sig} (pre : ζ₁ ⟶ ζ₂) (η₁ : Head ζ₁ sig₀)
    {ℓ a b : Nat} (Δ : Ctx (ζ₁.snoc sig₀) ℓ a b) :
    (Δ.instSelf η₁).map pre = (Δ.mapHead (pre.toHeadRen.liftSelf sig₀)).instSelf (η₁.map pre) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    simp [Ctx.instSelf, Ctx.mapHead, Ctx.map, ih, Expr.map_instSelf]

theorem KAuxCtor.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}
    {kac : KAuxCtor} {ac : AuxCtor ζ₁ ι a asig}
    (h : KAuxCtor.Denotes E₁ η kac ac) :
    KAuxCtor.Denotes E₂ (η.map pre.sigs) kac (ac.map pre.sigs) where
  ctorNfieldsEq := h.ctorNfieldsEq
  ctorNrecFieldsEq := h.ctorNrecFieldsEq
  ihFieldPosSize := h.ihFieldPosSize
  ihFieldPos := h.ihFieldPos
  ihTargetSize := h.ihTargetSize
  ihTarget := h.ihTarget
  ihTeleSize := h.ihTeleSize
  ihTele f := by
    change KTele.Denotes E₂ _ _ _ _ (((ac.ihTele f).mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf (η.map pre.sigs))
    rw [← ctx_instSelf_map pre.sigs η (ac.ihTele f)]
    exact (h.ihTele f).map pre
  ihIndicesSize := h.ihIndicesSize
  ihIndicesRow := h.ihIndicesRow
  ihIndices f i := by
    change KExpr.Denotes E₂ _ _ _ (((ac.ihIndices f i).mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf (η.map pre.sigs))
    rw [← Expr.map_instSelf pre.sigs η (ac.ihIndices f i)]
    exact (h.ihIndices f i).map pre

theorem KAuxSort.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {a : Fin ι.nnested} {kaux : KAuxSort} {aux : AuxSort ζ₁ ι a}
    (h : KAuxSort.Denotes E₁ η kaux aux) :
    KAuxSort.Denotes E₂ (η.map pre.sigs) kaux (aux.map pre.sigs) where
  containerLookup := Env.lookup_map pre h.containerLookup
  sortEq := h.sortEq
  nindicesEq := h.nindicesEq
  levelsSize := h.levelsSize
  levels := h.levels
  paramsSize := h.paramsSize
  params q := by
    change KExpr.Denotes E₂ _ _ _ (((aux.params q).mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf (η.map pre.sigs))
    rw [← Expr.map_instSelf pre.sigs η (aux.params q)]
    exact (h.params q).map pre
  ctorsSize := h.ctorsSize
  ctors c := (h.ctors c).map pre

theorem KInductive.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {kI : KInductive} {I : Inductive ζ₁ ι}
    (h : KInductive.Denotes E₁ η kI I) :
    KInductive.Denotes E₂ (η.map pre.sigs) kI (I.map pre.sigs) where
  nlevelsEq := h.nlevelsEq
  params := h.params.map pre
  indicesSize := h.indicesSize
  indices s := (h.indices s).map pre
  level := h.level
  ctorsSize := h.ctorsSize
  ctorsRow := h.ctorsRow
  ctors s c := (h.ctors s c).map pre
  auxSize := h.auxSize
  auxSorts a := (h.auxSorts a).map pre

theorem KEntry.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {pos : Nat} {ke : KEntry}
    (h : KEntry.Denotes E₁ pos ke) :
    KEntry.Denotes E₂ pos ke := by
  cases h with
  | @«axiom» _ _ η hlu ht =>
    have hget := Env.get_map pre η
    have hct : (E₂.get (η.map pre.sigs)).constType = (E₁.get η).constType.map pre.sigs := by
      rw [hget]; rfl
    exact .axiom (Env.lookup_map pre hlu) (hct ▸ ht.map pre)
  | @«opaque» _ _ η hlu ht =>
    have hget := Env.get_map pre η
    have hct : (E₂.get (η.map pre.sigs)).constType = (E₁.get η).constType.map pre.sigs := by
      rw [hget]; rfl
    exact .opaque (Env.lookup_map pre hlu) (hct ▸ ht.map pre)
  | @«def» _ _ _ _ η hlu ht hv =>
    have hget := Env.get_map pre η
    have hct : (E₂.get (η.map pre.sigs)).constType = (E₁.get η).constType.map pre.sigs := by
      rw [hget]; rfl
    have hdv : (E₂.get (η.map pre.sigs)).defValue = (E₁.get η).defValue.map pre.sigs := by
      rw [hget]; rfl
    exact .def (Env.lookup_map pre hlu) (hct ▸ ht.map pre) (hdv ▸ hv.map pre)
  | @«inductive» ι _ η hlu hden =>
    have hget := Env.get_map pre η
    have hb : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
      rw [hget]; rfl
    exact .inductive (Env.lookup_map pre hlu) (hb ▸ hden.map pre)
  | @quot eqPos η hlu heq =>
    have hget := Env.get_map pre η
    have heq' : (E₂.get (η.map pre.sigs)).eqHead = (E₁.get η).eqHead.map pre.sigs := by
      rw [hget]; rfl
    exact .quot (Env.lookup_map pre hlu) (heq' ▸ Env.lookup_map pre heq)

theorem KEnv.Denotes.snoc {ζ : Sigs} {E : Env ζ} {sig : Sig} {entry : Entry ζ sig}
    {kE : KEnv} {ke : KEntry}
    (hkE : KEnv.Denotes kE E)
    (hnew : KEntry.Denotes (E.snoc entry) kE.size ke) :
    KEnv.Denotes (kE.push ke) (E.snoc entry) where
  size := by simp [hkE.size, Sigs.length]
  entries pos hpos := by
    simp only [Array.size_push] at hpos
    by_cases hlt : pos < kE.size
    · rw [Array.getElem_push_lt hlt]
      exact (hkE.entries pos hlt).map (.step .refl)
    · have heq : pos = kE.size := by omega
      subst heq
      rw [Array.getElem_push_eq]
      exact hnew

/-! ### `KExpr.noSelfCtorRecr` and `DefeqNoRec.of_header_eq` -/

mutual
/-- Pure check that `e` contains neither `.ctor selfPos` nor `.recr selfPos`. -/
def KExpr.noSelfCtorRecr (selfPos : Nat) : KExpr → Bool
  | .bvar _ => true
  | .sort _ => true
  | .const _ _ => true
  | .ind _ _ _ ps is => KExpr.noSelfCtorRecrArr selfPos ps && KExpr.noSelfCtorRecrArr selfPos is
  | .ctor pos _ _ _ ps fds recFds =>
    pos != selfPos &&
      KExpr.noSelfCtorRecrArr selfPos ps &&
      KExpr.noSelfCtorRecrArr selfPos fds &&
      KExpr.noSelfCtorRecrArr selfPos recFds
  | .recr pos _ _ _ ps ms mins is maj =>
    pos != selfPos &&
      KExpr.noSelfCtorRecrArr selfPos ps &&
      KExpr.noSelfCtorRecrArr selfPos ms &&
      KExpr.noSelfCtorRecrArr selfPos mins &&
      KExpr.noSelfCtorRecrArr selfPos is &&
      KExpr.noSelfCtorRecr selfPos maj
  | .quot _ _ α r => KExpr.noSelfCtorRecr selfPos α && KExpr.noSelfCtorRecr selfPos r
  | .quotMk _ _ α r a =>
    KExpr.noSelfCtorRecr selfPos α && KExpr.noSelfCtorRecr selfPos r && KExpr.noSelfCtorRecr selfPos a
  | .quotLift _ _ _ α r β f h a =>
    KExpr.noSelfCtorRecr selfPos α && KExpr.noSelfCtorRecr selfPos r &&
    KExpr.noSelfCtorRecr selfPos β && KExpr.noSelfCtorRecr selfPos f &&
    KExpr.noSelfCtorRecr selfPos h && KExpr.noSelfCtorRecr selfPos a
  | .quotInd _ _ α r β f a =>
    KExpr.noSelfCtorRecr selfPos α && KExpr.noSelfCtorRecr selfPos r &&
    KExpr.noSelfCtorRecr selfPos β && KExpr.noSelfCtorRecr selfPos f &&
    KExpr.noSelfCtorRecr selfPos a
  | .app f a => KExpr.noSelfCtorRecr selfPos f && KExpr.noSelfCtorRecr selfPos a
  | .lam t b => KExpr.noSelfCtorRecr selfPos t && KExpr.noSelfCtorRecr selfPos b
  | .forallE t b => KExpr.noSelfCtorRecr selfPos t && KExpr.noSelfCtorRecr selfPos b
  | .letE t v b =>
    KExpr.noSelfCtorRecr selfPos t && KExpr.noSelfCtorRecr selfPos v && KExpr.noSelfCtorRecr selfPos b

def KExpr.noSelfCtorRecrList (selfPos : Nat) : List KExpr → Bool
  | [] => true
  | x :: xs => KExpr.noSelfCtorRecr selfPos x && KExpr.noSelfCtorRecrList selfPos xs

def KExpr.noSelfCtorRecrArr (selfPos : Nat) (xs : Array KExpr) : Bool :=
  KExpr.noSelfCtorRecrList selfPos xs.toList
end

private theorem noSelfCtorRecrArr_get {selfPos : Nat} {xs : Array KExpr}
    (h : KExpr.noSelfCtorRecrArr selfPos xs = true) (i : Nat) (hi : i < xs.size) :
    KExpr.noSelfCtorRecr selfPos xs[i] = true := by
  unfold KExpr.noSelfCtorRecrArr at h
  have hmem : xs[i] ∈ xs.toList := by simp
  induction xs.toList with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [KExpr.noSelfCtorRecrList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact ih h.2 hmem'

private theorem lookup_ne_here {ζ : Sigs} {ι : IndSig} {pos : Nat} {sig : Sig}
    {η : Head (ζ.snoc (.inductive ι)) sig}
    (hlu : (ζ.snoc (.inductive ι)).lookup pos = some ⟨sig, η⟩)
    (hne : pos ≠ ζ.length) :
    ∀ {ι' : IndSig} (h : sig = .inductive ι'), η ≠ h ▸ Head.here := by
  intro ι' h
  subst h
  simp only [Sigs.lookup, hne, ↓reduceIte] at hlu
  cases h0 : ζ.lookup pos with
  | none => simp [h0] at hlu
  | some p =>
    rcases p with ⟨s₀, η₀⟩
    simp only [h0, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hlu
    obtain ⟨rfl, hη⟩ := hlu
    have hη' : η = .there η₀ := eq_of_heq hη.symm
    rw [hη']
    intro hc; cases hc

theorem KExpr.noSelfCtorRecr_sound {ζ : Sigs} {ι : IndSig} {E : Env (ζ.snoc (.inductive ι))}
    {ℓ k : Nat} {e : KExpr} {e' : Expr (ζ.snoc (.inductive ι)) ℓ k}
    (hd : KExpr.Denotes E ℓ k e e')
    (hns : KExpr.noSelfCtorRecr ζ.length e = true) :
    e'.NoSelfCtorRecr := by
  induction hd with
  | bvar => trivial
  | sort => trivial
  | const => trivial
  | ind _ _ _ _ _ _ _ _ ihps ihis =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨fun p => ihps p (noSelfCtorRecrArr_get hns.1 _ _),
           fun i => ihis i (noSelfCtorRecrArr_get hns.2 _ _)⟩
  | @ctor _ pos _ _ ι' η _ _ _ _ _ _ _ _ _ _ _ hlu _ _ _ _ _ _ _ _ ihps ihfds ihrec =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true, bne_iff_ne] at hns
    obtain ⟨⟨⟨hne, hps⟩, hfds⟩, hrec⟩ := hns
    cases η with
    | here =>
      exact absurd rfl (lookup_ne_here hlu hne rfl)
    | there η' =>
      exact ⟨fun p => ihps p (noSelfCtorRecrArr_get hps _ _),
             fun f => ihfds f (noSelfCtorRecrArr_get hfds _ _),
             fun f => ihrec f (noSelfCtorRecrArr_get hrec _ _)⟩
  | @recr _ pos _ ι' η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlu _ _ _ _ _ _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true, bne_iff_ne] at hns
    obtain ⟨⟨⟨⟨⟨hne, hps⟩, hms⟩, hmins⟩, his⟩, hmaj⟩ := hns
    cases η with
    | here =>
      exact absurd rfl (lookup_ne_here hlu hne rfl)
    | there η' =>
      exact ⟨fun p => ihps p (noSelfCtorRecrArr_get hps _ _),
             fun t => ihms t (noSelfCtorRecrArr_get hms _ _),
             fun t c => ihmins t c (noSelfCtorRecrArr_get hmins _ _),
             fun i => ihis i (noSelfCtorRecrArr_get his _ _),
             ihmaj hmaj⟩
  | quot _ _ _ _ ihα ihr =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihα hns.1, ihr hns.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihα hns.1.1, ihr hns.1.2, iha hns.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihα hns.1.1.1.1.1, ihr hns.1.1.1.1.2, ihβ hns.1.1.1.2, ihf hns.1.1.2, ihh hns.1.2, iha hns.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihα hns.1.1.1.1, ihr hns.1.1.1.2, ihβ hns.1.1.2, ihf hns.1.2, iha hns.2⟩
  | app _ _ ihf iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihf hns.1, iha hns.2⟩
  | lam _ _ iht ihb =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨iht hns.1, ihb hns.2⟩
  | forallE _ _ iht ihb =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨iht hns.1, ihb hns.2⟩
  | letE _ _ _ iht ihv ihb =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨iht hns.1.1, ihv hns.1.2, ihb hns.2⟩

/-- `DefeqNoRec E₀ I` depends only on `I.params`, `I.indices`, and `I.level` (never on
`I.ctors` or `I.auxSorts`), because `HeadRuleSet.noRec` allows only `indDF` at `Head.here`. -/
theorem DefeqNoRec.of_header_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι}
    (hp : I₁.params = I₂.params) (hi : I₁.indices = I₂.indices) (hl : I₁.level = I₂.level)
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : DefeqNoRec E₀ I₁ Γ e₁ e₂ t) :
    DefeqNoRec E₀ I₂ Γ e₁ e₂ t := by
  induction h with
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | @constDF _ _ _ _ η _ _ _ hK iht =>
    cases η with | there η' => exact .constDF iht hK
  | @indDF _ _ ι' η s ls ps₁ ps₂ is₁ is₂ _ _ hK ihps ihis =>
    cases η with
    | there η' => exact .indDF ihps ihis hK
    | here =>
      have hpt : ∀ p, ((E₀.snoc (.inductive I₁)).get .here).block.paramType ls ps₁ p =
          ((E₀.snoc (.inductive I₂)).get .here).block.paramType ls ps₁ p := fun p => by
        change (I₁.map (.step .refl)).paramType ls ps₁ p = (I₂.map (.step .refl)).paramType ls ps₁ p
        unfold Inductive.paramType
        simp [Inductive.map, hp]
      have hit : ∀ i, ((E₀.snoc (.inductive I₁)).get .here).block.indexType ls s ps₁ is₁ i =
          ((E₀.snoc (.inductive I₂)).get .here).block.indexType ls s ps₁ is₁ i := fun i => by
        change (I₁.map (.step .refl)).indexType ls s ps₁ is₁ i = (I₂.map (.step .refl)).indexType ls s ps₁ is₁ i
        unfold Inductive.indexType
        simp [Inductive.map, hi]
      have hlv : ((E₀.snoc (.inductive I₁)).get .here).block.level =
          ((E₀.snoc (.inductive I₂)).get .here).block.level := by
        change (I₁.map (.step .refl)).level = (I₂.map (.step .refl)).level
        simp [Inductive.map, hl]
      rw [hlv]
      exact .indDF (fun p => hpt p ▸ ihps p) (fun i => hit i ▸ ihis i) hK
  | @ctorDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihps ihf ihr ihft ihrt iht =>
    cases η with
    | here => cases hK
    | there η' => exact .ctorDF ihps ihf ihr ihft ihrt iht hK
  | @recrDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihis ihmaj ihres =>
    cases η with
    | here => cases hK
    | there η' => exact .recrDF ‹_› ihps ihms ihmins ihis ihmaj ihres hK
  | appDF _ _ _ _ _ iht iht' ihf iha ihres => exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht' iht₂' ihe₁ ihe₂ => exact .lamDF iht iht' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht ih₁ ih₂ => exact .forallEDF iht ih₁ ih₂
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihte ihee => exact .beta iht iht' ihe' ihe ihte ihee
  | zeta _ _ _ _ iht ihv ihr ihe => exact .zeta iht ihv ihr ihe
  | eta _ _ _ _ _ iht iht' ihtw ihew ihe => exact .eta iht iht' ihtw ihew ihe
  | @etaStruct _ _ _ η _ _ _ _ _ _ hs _ _ _ hK ihps ihmaj ihreb =>
    cases η with
    | here => cases hK
    | there η' => exact .etaStruct hs ihps ihmaj ihreb hK
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | @iota _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihf ihr iht ihl ihra =>
    cases η with
    | here => cases hK
    | there η' => exact .iota ‹_› ihps ihms ihmins ihf ihr iht ihl ihra hK
  | @auxIota _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihf ihr iht ihl ihra =>
    cases η with
    | here => cases hK
    | there η' => exact .auxIota ‹_› ihps ihms ihmins ihf ihr iht ihl ihra hK
  | @delta _ _ _ η _ _ _ hK ihv iht =>
    cases η with | there η' => exact .delta ihv iht hK
  | @quotDF _ _ η _ _ _ _ _ _ _ hK ihα ihr =>
    cases η with | there η' => exact .quotDF ihα ihr hK
  | @quotMkDF _ _ η _ _ _ _ _ _ _ _ _ hK ihα ihr iha =>
    cases η with | there η' => exact .quotMkDF ihα ihr iha hK
  | @quotLiftDF _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihα ihr ihβ ihf ihh iha =>
    cases η with | there η' => exact .quotLiftDF ihα ihr ihβ ihf ihh iha hK
  | @quotIndDF _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihα ihr ihβ ihf iha ihres =>
    cases η with | there η' => exact .quotIndDF ihα ihr ihβ ihf iha ihres hK
  | @quotIota _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihα ihr ihβ ihf ihh iha =>
    cases η with | there η' => exact .quotIota ihα ihr ihβ ihf ihh iha hK
  | @quotIndIota _ _ η _ _ _ _ _ _ _ _ _ _ _ _ hK ihα ihr ihβ ihf iha ihres =>
    cases η with | there η' => exact .quotIndIota ihα ihr ihβ ihf iha ihres hK

theorem TypeEqNoRec.of_header_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι}
    (hp : I₁.params = I₂.params) (hi : I₁.indices = I₂.indices) (hl : I₁.level = I₂.level)
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {t₁ t₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : TypeEqNoRec E₀ I₁ Γ t₁ t₂) :
    TypeEqNoRec E₀ I₂ Γ t₁ t₂ := by
  induction h with
  | ofDefEq d => exact .ofDefEq (DefeqNoRec.of_header_eq hp hi hl d)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem TeleWFNoRec.of_header_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι}
    (hp : I₁.params = I₂.params) (hi : I₁.indices = I₂.indices) (hl : I₁.level = I₂.level)
    {ℓ n m : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (h : TeleWFNoRec E₀ I₁ P Γ Δ) :
    TeleWFNoRec E₀ I₂ P Γ Δ := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    exact .snoc ih ⟨u, hPu, DefeqNoRec.of_header_eq hp hi hl hty⟩

/-! ### Part 2: Pure syntactic operations on `KExpr` (`lift`, `subst1`, `instLevels`, `substArr`) -/

mutual
/-- Shift de Bruijn indices `≥ c` up by `d`. -/
def KExpr.lift (c d : Nat) : KExpr → KExpr
  | .bvar idx => if idx < c then .bvar idx else .bvar (idx + d)
  | .sort l => .sort l
  | .const pos ls => .const pos ls
  | .ind pos s ls ps is => .ind pos s ls (KExpr.liftArr c d ps) (KExpr.liftArr c d is)
  | .ctor pos s c' ls ps fds recFds =>
    .ctor pos s c' ls (KExpr.liftArr c d ps) (KExpr.liftArr c d fds) (KExpr.liftArr c d recFds)
  | .recr pos s ls l ps ms mins is maj =>
    .recr pos s ls l (KExpr.liftArr c d ps) (KExpr.liftArr c d ms)
      (KExpr.liftArr c d mins) (KExpr.liftArr c d is) (KExpr.lift c d maj)
  | .quot pos l α r => .quot pos l (KExpr.lift c d α) (KExpr.lift c d r)
  | .quotMk pos l α r a => .quotMk pos l (KExpr.lift c d α) (KExpr.lift c d r) (KExpr.lift c d a)
  | .quotLift pos l₁ l₂ α r β f h a =>
    .quotLift pos l₁ l₂ (KExpr.lift c d α) (KExpr.lift c d r) (KExpr.lift c d β)
      (KExpr.lift c d f) (KExpr.lift c d h) (KExpr.lift c d a)
  | .quotInd pos l α r β f a =>
    .quotInd pos l (KExpr.lift c d α) (KExpr.lift c d r) (KExpr.lift c d β)
      (KExpr.lift c d f) (KExpr.lift c d a)
  | .app f a => .app (KExpr.lift c d f) (KExpr.lift c d a)
  | .lam t b => .lam (KExpr.lift c d t) (KExpr.lift (c + 1) d b)
  | .forallE t b => .forallE (KExpr.lift c d t) (KExpr.lift (c + 1) d b)
  | .letE t v b => .letE (KExpr.lift c d t) (KExpr.lift c d v) (KExpr.lift (c + 1) d b)

def KExpr.liftList (c d : Nat) : List KExpr → List KExpr
  | [] => []
  | x :: xs => KExpr.lift c d x :: KExpr.liftList c d xs

def KExpr.liftArr (c d : Nat) (xs : Array KExpr) : Array KExpr :=
  (KExpr.liftList c d xs.toList).toArray
end

private theorem liftList_length (c d : Nat) (xs : List KExpr) :
    (KExpr.liftList c d xs).length = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [KExpr.liftList, ih]

private theorem liftList_getElem (c d : Nat) (xs : List KExpr) (i : Nat) (h : i < xs.length) :
    (KExpr.liftList c d xs)[i]'(by rw [liftList_length]; exact h) = KExpr.lift c d xs[i] := by
  induction xs generalizing i with
  | nil => omega
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem KExpr.liftArr_size (c d : Nat) (xs : Array KExpr) :
    (KExpr.liftArr c d xs).size = xs.size := by
  simp [KExpr.liftArr, liftList_length]

theorem KExpr.liftArr_getElem (c d : Nat) (xs : Array KExpr) (i : Nat) (h : i < xs.size) :
    (KExpr.liftArr c d xs)[i]'(by rw [KExpr.liftArr_size]; exact h) = KExpr.lift c d xs[i] := by
  simp [KExpr.liftArr, liftList_getElem]

/-- Renaming corresponding to `KExpr.lift c d`: inserts `d` variables below the top `c` binders. -/
def liftRen (n d c : Nat) : Ren (n + c) (n + d + c) :=
  fun v => if h : v.val < n then ⟨v.val, by omega⟩ else ⟨v.val + d, by omega⟩

private theorem liftRen_lift (n d c : Nat) :
    (liftRen n d c).lift = liftRen n d (c + 1) := by
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp [Ren.lift, liftRen, show ¬ (n + c < n) by omega]
    omega
  | cast w =>
    simp only [Ren.lift, liftRen, Fin.val_castSucc]
    split <;> simp [Fin.ext_iff]

theorem KExpr.lift_denotes {ζ : Sigs} {E : Env ζ} {ℓ n d c : Nat} {e : KExpr}
    {e' : Expr ζ ℓ (n + c)}
    (hd : KExpr.Denotes E ℓ (n + c) e e') :
    KExpr.Denotes E ℓ (n + d + c) (e.lift c d) (e'.rename (liftRen n d c)) := by
  suffices ∀ {k : Nat} {e : KExpr} {e' : Expr ζ ℓ k} (hd : KExpr.Denotes E ℓ k e e')
      {n c : Nat} (hk : k = n + c),
      KExpr.Denotes E ℓ (n + d + c) (e.lift c d) ((hk ▸ e').rename (liftRen n d c)) from
    this hd rfl
  intro k e e' hd
  induction hd with
  | @bvar k idx hlt =>
    intro n c hk; subst hk
    simp only [KExpr.lift, Expr.rename, liftRen]
    by_cases hc : idx < c
    · have hge : ¬ (n + c - 1 - idx < n) := by omega
      simp only [hc, ↓reduceIte, hge]
      have hfin : (⟨n + c - 1 - idx + d, by omega⟩ : Var (n + d + c)) =
          ⟨n + d + c - 1 - idx, by omega⟩ := Fin.ext (by omega)
      rw [hfin]
      exact .bvar (by omega)
    · have hlt' : n + c - 1 - idx < n := by omega
      simp only [hc, ↓reduceIte, hlt']
      have hfin : (⟨n + c - 1 - idx, by omega⟩ : Var (n + d + c)) =
          ⟨n + d + c - 1 - (idx + d), by omega⟩ := Fin.ext (by omega)
      rw [hfin]
      exact .bvar (by omega)
  | sort hl =>
    intro n c hk; subst hk; exact .sort hl
  | const hlu hsz hls =>
    intro n c hk; subst hk; exact .const hlu hsz hls
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    intro n c hk; subst hk
    refine .ind hs hlu hls hdls (by rw [KExpr.liftArr_size, hps])
      (fun p => by rw [KExpr.liftArr_getElem]; exact ihps p rfl)
      (by rw [KExpr.liftArr_size, his])
      (fun i => by rw [KExpr.liftArr_getElem]; exact ihis i rfl)
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    intro n c hk; subst hk
    refine .ctor hs hc hlu hls hdls (by rw [KExpr.liftArr_size, hps])
      (fun p => by rw [KExpr.liftArr_getElem]; exact ihps p rfl)
      (by rw [KExpr.liftArr_size, hfds])
      (fun f => by rw [KExpr.liftArr_getElem]; exact ihfds f rfl)
      (by rw [KExpr.liftArr_size, hrec])
      (fun f => by rw [KExpr.liftArr_getElem]; exact ihrec f rfl)
  | recr hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    intro n c hk; subst hk
    refine .recr hlu hs hls hdls hdl (by rw [KExpr.liftArr_size, hps])
      (fun p => by rw [KExpr.liftArr_getElem]; exact ihps p rfl)
      (by rw [KExpr.liftArr_size, hms])
      (fun t => by rw [KExpr.liftArr_getElem]; exact ihms t rfl)
      (by rw [KExpr.liftArr_size, hmins])
      (fun t c' => by rw [KExpr.liftArr_getElem]; exact ihmins t c' rfl)
      (by rw [KExpr.liftArr_size, his])
      (fun i => by rw [KExpr.liftArr_getElem]; exact ihis i rfl)
      (ihmaj rfl)
  | quot hlu hl _ _ ihα ihr =>
    intro n c hk; subst hk; exact .quot hlu hl (ihα rfl) (ihr rfl)
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    intro n c hk; subst hk; exact .quotMk hlu hl (ihα rfl) (ihr rfl) (iha rfl)
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    intro n c hk; subst hk
    exact .quotLift hlu hl₁ hl₂ (ihα rfl) (ihr rfl) (ihβ rfl) (ihf rfl) (ihh rfl) (iha rfl)
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    intro n c hk; subst hk
    exact .quotInd hlu hl (ihα rfl) (ihr rfl) (ihβ rfl) (ihf rfl) (iha rfl)
  | app _ _ ihf iha =>
    intro n c hk; subst hk; exact .app (ihf rfl) (iha rfl)
  | lam _ _ iht ihb =>
    intro n c hk; subst hk
    simp only [KExpr.lift, Expr.rename, liftRen_lift]
    exact .lam (iht rfl) (ihb rfl)
  | forallE _ _ iht ihb =>
    intro n c hk; subst hk
    simp only [KExpr.lift, Expr.rename, liftRen_lift]
    exact .forallE (iht rfl) (ihb rfl)
  | letE _ _ _ iht ihv ihb =>
    intro n c hk; subst hk
    simp only [KExpr.lift, Expr.rename, liftRen_lift]
    exact .letE (iht rfl) (ihv rfl) (ihb rfl)

theorem KExpr.lift0_denotes {ζ : Sigs} {E : Env ζ} {ℓ n d : Nat} {e : KExpr}
    {e' : Expr ζ ℓ n} (hd : KExpr.Denotes E ℓ n e e') :
    KExpr.Denotes E ℓ (n + d) (e.lift 0 d) (e'.wkN d) := by
  have h := KExpr.lift_denotes (d := d) (c := 0) hd
  have hwk : e'.rename (liftRen n d 0) = e'.wkN d := by
    rw [Expr.wkN_eq_rename]
    congr 1; funext v
    simp [liftRen, Ren.wkN, v.isLt]
  simpa [hwk] using h

mutual
/-- Substitute `arg` for de Bruijn index `c`, shifting indices `> c` down by 1. -/
def KExpr.subst1 (c : Nat) (arg : KExpr) : KExpr → KExpr
  | .bvar idx =>
    if idx < c then .bvar idx
    else if idx == c then arg.lift 0 c
    else .bvar (idx - 1)
  | .sort l => .sort l
  | .const pos ls => .const pos ls
  | .ind pos s ls ps is => .ind pos s ls (KExpr.subst1Arr c arg ps) (KExpr.subst1Arr c arg is)
  | .ctor pos s c' ls ps fds recFds =>
    .ctor pos s c' ls (KExpr.subst1Arr c arg ps) (KExpr.subst1Arr c arg fds) (KExpr.subst1Arr c arg recFds)
  | .recr pos s ls l ps ms mins is maj =>
    .recr pos s ls l (KExpr.subst1Arr c arg ps) (KExpr.subst1Arr c arg ms)
      (KExpr.subst1Arr c arg mins) (KExpr.subst1Arr c arg is) (KExpr.subst1 c arg maj)
  | .quot pos l α r => .quot pos l (KExpr.subst1 c arg α) (KExpr.subst1 c arg r)
  | .quotMk pos l α r a =>
    .quotMk pos l (KExpr.subst1 c arg α) (KExpr.subst1 c arg r) (KExpr.subst1 c arg a)
  | .quotLift pos l₁ l₂ α r β f h a =>
    .quotLift pos l₁ l₂ (KExpr.subst1 c arg α) (KExpr.subst1 c arg r) (KExpr.subst1 c arg β)
      (KExpr.subst1 c arg f) (KExpr.subst1 c arg h) (KExpr.subst1 c arg a)
  | .quotInd pos l α r β f a =>
    .quotInd pos l (KExpr.subst1 c arg α) (KExpr.subst1 c arg r) (KExpr.subst1 c arg β)
      (KExpr.subst1 c arg f) (KExpr.subst1 c arg a)
  | .app f a => .app (KExpr.subst1 c arg f) (KExpr.subst1 c arg a)
  | .lam t b => .lam (KExpr.subst1 c arg t) (KExpr.subst1 (c + 1) arg b)
  | .forallE t b => .forallE (KExpr.subst1 c arg t) (KExpr.subst1 (c + 1) arg b)
  | .letE t v b => .letE (KExpr.subst1 c arg t) (KExpr.subst1 c arg v) (KExpr.subst1 (c + 1) arg b)

def KExpr.subst1List (c : Nat) (arg : KExpr) : List KExpr → List KExpr
  | [] => []
  | x :: xs => KExpr.subst1 c arg x :: KExpr.subst1List c arg xs

def KExpr.subst1Arr (c : Nat) (arg : KExpr) (xs : Array KExpr) : Array KExpr :=
  (KExpr.subst1List c arg xs.toList).toArray
end

private theorem subst1List_length (c : Nat) (arg : KExpr) (xs : List KExpr) :
    (KExpr.subst1List c arg xs).length = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [KExpr.subst1List, ih]

private theorem subst1List_getElem (c : Nat) (arg : KExpr) (xs : List KExpr) (i : Nat) (h : i < xs.length) :
    (KExpr.subst1List c arg xs)[i]'(by rw [subst1List_length]; exact h) = KExpr.subst1 c arg xs[i] := by
  induction xs generalizing i with
  | nil => omega
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem KExpr.subst1Arr_size (c : Nat) (arg : KExpr) (xs : Array KExpr) :
    (KExpr.subst1Arr c arg xs).size = xs.size := by
  simp [KExpr.subst1Arr, subst1List_length]

theorem KExpr.subst1Arr_getElem (c : Nat) (arg : KExpr) (xs : Array KExpr) (i : Nat) (h : i < xs.size) :
    (KExpr.subst1Arr c arg xs)[i]'(by rw [KExpr.subst1Arr_size]; exact h) = KExpr.subst1 c arg xs[i] := by
  simp [KExpr.subst1Arr, subst1List_getElem]

/-- Substitution corresponding to `KExpr.subst1 c arg`: substitutes `arg'.wkN c` for var `n`. -/
def subst1Sub {ζ : Sigs} {ℓ n : Nat} (arg' : Expr ζ ℓ n) (c : Nat) :
    Subst ζ ℓ (n + 1 + c) (n + c) :=
  fun v =>
    if hlt : v.val < n then .var ⟨v.val, by omega⟩
    else if heq : v.val = n then arg'.wkN c
    else .var ⟨v.val - 1, by omega⟩

private theorem subst1Sub_lift {ζ : Sigs} {ℓ n : Nat} (arg' : Expr ζ ℓ n) (c : Nat) :
    (subst1Sub arg' c).lift = subst1Sub arg' (c + 1) := by
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp [Subst.lift, subst1Sub, show ¬ (n + 1 + c < n) by omega, show n + 1 + c ≠ n by omega]
    rfl
  | cast w =>
    simp only [Subst.lift, subst1Sub, Fin.val_castSucc]
    split
    · simp [Expr.wk]
    · split
      · rfl
      · simp [Expr.wk, Fin.ext_iff]

theorem KExpr.subst1_denotes {ζ : Sigs} {E : Env ζ} {ℓ n c : Nat} {arg e : KExpr}
    {arg' : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1 + c)}
    (ha : KExpr.Denotes E ℓ n arg arg')
    (he : KExpr.Denotes E ℓ (n + 1 + c) e e') :
    KExpr.Denotes E ℓ (n + c) (e.subst1 c arg) (e'.subst (subst1Sub arg' c)) := by
  suffices ∀ {k : Nat} {e : KExpr} {e' : Expr ζ ℓ k} (hd : KExpr.Denotes E ℓ k e e')
      {c : Nat} (hk : k = n + 1 + c),
      KExpr.Denotes E ℓ (n + c) (e.subst1 c arg) ((hk ▸ e').subst (subst1Sub arg' c)) from
    this he rfl
  intro k e e' hd
  induction hd with
  | @bvar k idx hlt =>
    intro c hk; subst hk
    simp only [KExpr.subst1, Expr.subst, subst1Sub]
    by_cases hc : idx < c
    · have h1 : ¬ (n + 1 + c - 1 - idx < n) := by omega
      have h2 : ¬ (n + 1 + c - 1 - idx = n) := by omega
      simp only [hc, ↓reduceIte, h1, h2]
      have hfin : (⟨n + 1 + c - 1 - idx - 1, by omega⟩ : Var (n + c)) =
          ⟨n + c - 1 - idx, by omega⟩ := Fin.ext (by omega)
      rw [hfin]
      exact .bvar (by omega)
    · by_cases heq : idx = c
      · subst heq
        have h1 : ¬ (n + 1 + idx - 1 - idx < n) := by omega
        have h2 : n + 1 + idx - 1 - idx = n := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, h1, h2]
        exact KExpr.lift0_denotes ha
      · have h1 : n + 1 + c - 1 - idx < n := by omega
        simp only [hc, ↓reduceIte, beq_iff_eq.not.mpr heq, h1]
        have hfin : (⟨n + 1 + c - 1 - idx, by omega⟩ : Var (n + c)) =
            ⟨n + c - 1 - (idx - 1), by omega⟩ := Fin.ext (by omega)
        rw [hfin]
        exact .bvar (by omega)
  | sort hl => intro c hk; subst hk; exact .sort hl
  | const hlu hsz hls => intro c hk; subst hk; exact .const hlu hsz hls
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    intro c hk; subst hk
    refine .ind hs hlu hls hdls (by rw [KExpr.subst1Arr_size, hps])
      (fun p => by rw [KExpr.subst1Arr_getElem]; exact ihps p rfl)
      (by rw [KExpr.subst1Arr_size, his])
      (fun i => by rw [KExpr.subst1Arr_getElem]; exact ihis i rfl)
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    intro c hk; subst hk
    refine .ctor hs hc hlu hls hdls (by rw [KExpr.subst1Arr_size, hps])
      (fun p => by rw [KExpr.subst1Arr_getElem]; exact ihps p rfl)
      (by rw [KExpr.subst1Arr_size, hfds])
      (fun f => by rw [KExpr.subst1Arr_getElem]; exact ihfds f rfl)
      (by rw [KExpr.subst1Arr_size, hrec])
      (fun f => by rw [KExpr.subst1Arr_getElem]; exact ihrec f rfl)
  | recr hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    intro c hk; subst hk
    refine .recr hlu hs hls hdls hdl (by rw [KExpr.subst1Arr_size, hps])
      (fun p => by rw [KExpr.subst1Arr_getElem]; exact ihps p rfl)
      (by rw [KExpr.subst1Arr_size, hms])
      (fun t => by rw [KExpr.subst1Arr_getElem]; exact ihms t rfl)
      (by rw [KExpr.subst1Arr_size, hmins])
      (fun t c' => by rw [KExpr.subst1Arr_getElem]; exact ihmins t c' rfl)
      (by rw [KExpr.subst1Arr_size, his])
      (fun i => by rw [KExpr.subst1Arr_getElem]; exact ihis i rfl)
      (ihmaj rfl)
  | quot hlu hl _ _ ihα ihr => intro c hk; subst hk; exact .quot hlu hl (ihα rfl) (ihr rfl)
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    intro c hk; subst hk; exact .quotMk hlu hl (ihα rfl) (ihr rfl) (iha rfl)
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    intro c hk; subst hk
    exact .quotLift hlu hl₁ hl₂ (ihα rfl) (ihr rfl) (ihβ rfl) (ihf rfl) (ihh rfl) (iha rfl)
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    intro c hk; subst hk
    exact .quotInd hlu hl (ihα rfl) (ihr rfl) (ihβ rfl) (ihf rfl) (iha rfl)
  | app _ _ ihf iha => intro c hk; subst hk; exact .app (ihf rfl) (iha rfl)
  | lam _ _ iht ihb =>
    intro c hk; subst hk
    simp only [KExpr.subst1, Expr.subst, subst1Sub_lift]
    exact .lam (iht rfl) (ihb rfl)
  | forallE _ _ iht ihb =>
    intro c hk; subst hk
    simp only [KExpr.subst1, Expr.subst, subst1Sub_lift]
    exact .forallE (iht rfl) (ihb rfl)
  | letE _ _ _ iht ihv ihb =>
    intro c hk; subst hk
    simp only [KExpr.subst1, Expr.subst, subst1Sub_lift]
    exact .letE (iht rfl) (ihv rfl) (ihb rfl)

theorem KExpr.subst1_zero_denotes {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {arg e : KExpr}
    {arg' : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
    (ha : KExpr.Denotes E ℓ n arg arg')
    (he : KExpr.Denotes E ℓ (n + 1) e e') :
    KExpr.Denotes E ℓ n (e.subst1 0 arg) (e'.inst arg') := by
  have h := KExpr.subst1_denotes (c := 0) ha he
  have hsub : subst1Sub arg' 0 = Subst.inst arg' := by
    funext v
    cases v using Fin.lastCases with
    | last => simp [subst1Sub, Subst.inst, Expr.wkN]
    | cast w => simp [subst1Sub, Subst.inst, w.isLt]
  simpa [Expr.inst, hsub] using h

mutual
/-- Instantiate universe level parameters in a `KExpr`. -/
def KExpr.instLevels (ls : Array FLevel) : KExpr → KExpr
  | .bvar idx => .bvar idx
  | .sort l => .sort (l.inst ls)
  | .const pos fls => .const pos (fls.map (·.inst ls))
  | .ind pos s fls ps is =>
    .ind pos s (fls.map (·.inst ls)) (KExpr.instLevelsArr ls ps) (KExpr.instLevelsArr ls is)
  | .ctor pos s c fls ps fds recFds =>
    .ctor pos s c (fls.map (·.inst ls))
      (KExpr.instLevelsArr ls ps) (KExpr.instLevelsArr ls fds) (KExpr.instLevelsArr ls recFds)
  | .recr pos s fls fl ps ms mins is maj =>
    .recr pos s (fls.map (·.inst ls)) (fl.inst ls)
      (KExpr.instLevelsArr ls ps) (KExpr.instLevelsArr ls ms)
      (KExpr.instLevelsArr ls mins) (KExpr.instLevelsArr ls is) (KExpr.instLevels ls maj)
  | .quot pos fl α r => .quot pos (fl.inst ls) (KExpr.instLevels ls α) (KExpr.instLevels ls r)
  | .quotMk pos fl α r a =>
    .quotMk pos (fl.inst ls) (KExpr.instLevels ls α) (KExpr.instLevels ls r) (KExpr.instLevels ls a)
  | .quotLift pos fl₁ fl₂ α r β f h a =>
    .quotLift pos (fl₁.inst ls) (fl₂.inst ls)
      (KExpr.instLevels ls α) (KExpr.instLevels ls r) (KExpr.instLevels ls β)
      (KExpr.instLevels ls f) (KExpr.instLevels ls h) (KExpr.instLevels ls a)
  | .quotInd pos fl α r β f a =>
    .quotInd pos (fl.inst ls)
      (KExpr.instLevels ls α) (KExpr.instLevels ls r) (KExpr.instLevels ls β)
      (KExpr.instLevels ls f) (KExpr.instLevels ls a)
  | .app f a => .app (KExpr.instLevels ls f) (KExpr.instLevels ls a)
  | .lam t b => .lam (KExpr.instLevels ls t) (KExpr.instLevels ls b)
  | .forallE t b => .forallE (KExpr.instLevels ls t) (KExpr.instLevels ls b)
  | .letE t v b => .letE (KExpr.instLevels ls t) (KExpr.instLevels ls v) (KExpr.instLevels ls b)

def KExpr.instLevelsList (ls : Array FLevel) : List KExpr → List KExpr
  | [] => []
  | x :: xs => KExpr.instLevels ls x :: KExpr.instLevelsList ls xs

def KExpr.instLevelsArr (ls : Array FLevel) (xs : Array KExpr) : Array KExpr :=
  (KExpr.instLevelsList ls xs.toList).toArray
end

private theorem instLevelsList_length (ls : Array FLevel) (xs : List KExpr) :
    (KExpr.instLevelsList ls xs).length = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [KExpr.instLevelsList, ih]

private theorem instLevelsList_getElem (ls : Array FLevel) (xs : List KExpr) (i : Nat) (h : i < xs.length) :
    (KExpr.instLevelsList ls xs)[i]'(by rw [instLevelsList_length]; exact h) = KExpr.instLevels ls xs[i] := by
  induction xs generalizing i with
  | nil => omega
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem KExpr.instLevelsArr_size (ls : Array FLevel) (xs : Array KExpr) :
    (KExpr.instLevelsArr ls xs).size = xs.size := by
  simp [KExpr.instLevelsArr, instLevelsList_length]

theorem KExpr.instLevelsArr_getElem (ls : Array FLevel) (xs : Array KExpr) (i : Nat) (h : i < xs.size) :
    (KExpr.instLevelsArr ls xs)[i]'(by rw [KExpr.instLevelsArr_size]; exact h) = KExpr.instLevels ls xs[i] := by
  simp [KExpr.instLevelsArr, instLevelsList_getElem]

theorem KExpr.instLevels_denotes {ζ : Sigs} {E : Env ζ} {ℓ₀ ℓ k : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    (hls : fls.size = ℓ₀)
    (hdls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    {e : KExpr} {e' : Expr ζ ℓ₀ k}
    (he : KExpr.Denotes E ℓ₀ k e e') :
    KExpr.Denotes E ℓ k (e.instLevels fls) (e'.instL fun j => ⟦rls j⟧) := by
  have hmk : ∀ rl : RawLevel ℓ₀, Level.inst (fun j => (⟦rls j⟧ : Level ℓ)) ⟦rl⟧ = ⟦rl.inst rls⟧ :=
    fun rl => (Level.mk_inst rls rl).symm
  induction he with
  | bvar hlt => exact .bvar hlt
  | sort hl =>
    simp only [KExpr.instLevels, Expr.instL, hmk]
    exact .sort (hl.inst hls hdls)
  | const hlu hsz hdfls =>
    simp only [KExpr.instLevels, Expr.instL]
    have hfn : (fun j => Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦_⟧) = fun j => ⟦(_ : RawLevel ℓ₀).inst rls⟧ :=
      funext fun j => hmk _
    rw [show (fun j => (⟦_⟧ : Level ℓ₀){fun i => ⟦rls i⟧}) = (fun j => ⟦(_ : RawLevel ℓ₀).inst rls⟧) from funext fun j => hmk _]
    exact .const hlu (by simp [hsz]) (fun j => by simp only [Array.getElem_map]; exact (hdfls j).inst hls hdls)
  | ind hs hlu hsz hdfls hps _ his _ ihps ihis =>
    simp only [KExpr.instLevels, Expr.instL]
    rw [show (fun j => (⟦_⟧ : Level ℓ₀){fun i => ⟦rls i⟧}) = (fun j => ⟦(_ : RawLevel ℓ₀).inst rls⟧) from funext fun j => hmk _]
    exact .ind hs hlu (by simp [hsz]) (fun j => by simp only [Array.getElem_map]; exact (hdfls j).inst hls hdls)
      (by rw [KExpr.instLevelsArr_size, hps]) (fun p => by rw [KExpr.instLevelsArr_getElem]; exact ihps p)
      (by rw [KExpr.instLevelsArr_size, his]) (fun i => by rw [KExpr.instLevelsArr_getElem]; exact ihis i)
  | ctor hs hc hlu hsz hdfls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    simp only [KExpr.instLevels, Expr.instL]
    rw [show (fun j => (⟦_⟧ : Level ℓ₀){fun i => ⟦rls i⟧}) = (fun j => ⟦(_ : RawLevel ℓ₀).inst rls⟧) from funext fun j => hmk _]
    exact .ctor hs hc hlu (by simp [hsz]) (fun j => by simp only [Array.getElem_map]; exact (hdfls j).inst hls hdls)
      (by rw [KExpr.instLevelsArr_size, hps]) (fun p => by rw [KExpr.instLevelsArr_getElem]; exact ihps p)
      (by rw [KExpr.instLevelsArr_size, hfds]) (fun f => by rw [KExpr.instLevelsArr_getElem]; exact ihfds f)
      (by rw [KExpr.instLevelsArr_size, hrec]) (fun f => by rw [KExpr.instLevelsArr_getElem]; exact ihrec f)
  | recr hlu hs hsz hdfls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    simp only [KExpr.instLevels, Expr.instL, hmk]
    rw [show (fun j => (⟦_⟧ : Level ℓ₀){fun i => ⟦rls i⟧}) = (fun j => ⟦(_ : RawLevel ℓ₀).inst rls⟧) from funext fun j => hmk _]
    exact .recr hlu hs (by simp [hsz]) (fun j => by simp only [Array.getElem_map]; exact (hdfls j).inst hls hdls)
      (hdl.inst hls hdls)
      (by rw [KExpr.instLevelsArr_size, hps]) (fun p => by rw [KExpr.instLevelsArr_getElem]; exact ihps p)
      (by rw [KExpr.instLevelsArr_size, hms]) (fun t => by rw [KExpr.instLevelsArr_getElem]; exact ihms t)
      (by rw [KExpr.instLevelsArr_size, hmins]) (fun t c' => by rw [KExpr.instLevelsArr_getElem]; exact ihmins t c')
      (by rw [KExpr.instLevelsArr_size, his]) (fun i => by rw [KExpr.instLevelsArr_getElem]; exact ihis i)
      ihmaj
  | quot hlu hl _ _ ihα ihr =>
    simp only [KExpr.instLevels, Expr.instL, hmk]; exact .quot hlu (hl.inst hls hdls) ihα ihr
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    simp only [KExpr.instLevels, Expr.instL, hmk]; exact .quotMk hlu (hl.inst hls hdls) ihα ihr iha
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [KExpr.instLevels, Expr.instL, hmk]
    exact .quotLift hlu (hl₁.inst hls hdls) (hl₂.inst hls hdls) ihα ihr ihβ ihf ihh iha
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [KExpr.instLevels, Expr.instL, hmk]
    exact .quotInd hlu (hl.inst hls hdls) ihα ihr ihβ ihf iha
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb

mutual
/-- Parallel substitution of `args` (outermost-first: `args[0]` = var `0`, `args[m-1]` = var `m-1`)
under `c` extra local binders. -/
def KExpr.substArr (c : Nat) (args : Array KExpr) : KExpr → KExpr
  | .bvar idx =>
    if idx < c then .bvar idx
    else if h : idx - c < args.size then
      (args[args.size - 1 - (idx - c)]'(by omega)).lift 0 c
    else .bvar idx
  | .sort l => .sort l
  | .const pos ls => .const pos ls
  | .ind pos s ls ps is => .ind pos s ls (KExpr.substArrArr c args ps) (KExpr.substArrArr c args is)
  | .ctor pos s c' ls ps fds recFds =>
    .ctor pos s c' ls (KExpr.substArrArr c args ps) (KExpr.substArrArr c args fds) (KExpr.substArrArr c args recFds)
  | .recr pos s ls l ps ms mins is maj =>
    .recr pos s ls l (KExpr.substArrArr c args ps) (KExpr.substArrArr c args ms)
      (KExpr.substArrArr c args mins) (KExpr.substArrArr c args is) (KExpr.substArr c args maj)
  | .quot pos l α r => .quot pos l (KExpr.substArr c args α) (KExpr.substArr c args r)
  | .quotMk pos l α r a =>
    .quotMk pos l (KExpr.substArr c args α) (KExpr.substArr c args r) (KExpr.substArr c args a)
  | .quotLift pos l₁ l₂ α r β f h a =>
    .quotLift pos l₁ l₂ (KExpr.substArr c args α) (KExpr.substArr c args r) (KExpr.substArr c args β)
      (KExpr.substArr c args f) (KExpr.substArr c args h) (KExpr.substArr c args a)
  | .quotInd pos l α r β f a =>
    .quotInd pos l (KExpr.substArr c args α) (KExpr.substArr c args r) (KExpr.substArr c args β)
      (KExpr.substArr c args f) (KExpr.substArr c args a)
  | .app f a => .app (KExpr.substArr c args f) (KExpr.substArr c args a)
  | .lam t b => .lam (KExpr.substArr c args t) (KExpr.substArr (c + 1) args b)
  | .forallE t b => .forallE (KExpr.substArr c args t) (KExpr.substArr (c + 1) args b)
  | .letE t v b => .letE (KExpr.substArr c args t) (KExpr.substArr c args v) (KExpr.substArr (c + 1) args b)

def KExpr.substArrList (c : Nat) (args : Array KExpr) : List KExpr → List KExpr
  | [] => []
  | x :: xs => KExpr.substArr c args x :: KExpr.substArrList c args xs

def KExpr.substArrArr (c : Nat) (args : Array KExpr) (xs : Array KExpr) : Array KExpr :=
  (KExpr.substArrList c args xs.toList).toArray
end

private theorem substArrList_length (c : Nat) (args : Array KExpr) (xs : List KExpr) :
    (KExpr.substArrList c args xs).length = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [KExpr.substArrList, ih]

private theorem substArrList_getElem (c : Nat) (args : Array KExpr) (xs : List KExpr) (i : Nat) (h : i < xs.length) :
    (KExpr.substArrList c args xs)[i]'(by rw [substArrList_length]; exact h) = KExpr.substArr c args xs[i] := by
  induction xs generalizing i with
  | nil => omega
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem KExpr.substArrArr_size (c : Nat) (args : Array KExpr) (xs : Array KExpr) :
    (KExpr.substArrArr c args xs).size = xs.size := by
  simp [KExpr.substArrArr, substArrList_length]

theorem KExpr.substArrArr_getElem (c : Nat) (args : Array KExpr) (xs : Array KExpr) (i : Nat) (h : i < xs.size) :
    (KExpr.substArrArr c args xs)[i]'(by rw [KExpr.substArrArr_size]; exact h) = KExpr.substArr c args xs[i] := by
  simp [KExpr.substArrArr, substArrList_getElem]

/-- `c`-times lifted substitution `σ`. -/
def substLiftN {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) : (c : Nat) → Subst ζ ℓ (m + c) (n + c)
  | 0 => σ
  | c + 1 => (substLiftN σ c).lift

private theorem substLiftN_apply {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) (c : Nat)
    (v : Var (m + c)) :
    substLiftN σ c v =
      if h : v.val < m then (σ ⟨v.val, h⟩).wkN c
      else .var ⟨n + (v.val - m), by omega⟩ := by
  induction c with
  | zero =>
    have hv : v.val < m := v.isLt
    simp [substLiftN, hv, Expr.wkN]
  | succ c ih =>
    cases v using Fin.lastCases with
    | last =>
      simp [substLiftN, Subst.lift, show ¬ (m + c < m) by omega]
      omega
    | cast w =>
      simp only [substLiftN, Subst.lift, ih w, Fin.val_castSucc]
      split
      · rfl
      · simp [Expr.wk, Fin.ext_iff]; omega

theorem KExpr.substArr_denotes {ζ : Sigs} {E : Env ζ} {ℓ m n : Nat}
    {args : Array KExpr} {σ : Subst ζ ℓ m n}
    (hsz : args.size = m)
    (hargs : ∀ v : Fin m, KExpr.Denotes E ℓ n (args[v.val]'(hsz.symm ▸ v.isLt)) (σ v))
    {c : Nat} {e : KExpr} {e' : Expr ζ ℓ (m + c)}
    (he : KExpr.Denotes E ℓ (m + c) e e') :
    KExpr.Denotes E ℓ (n + c) (e.substArr c args) (e'.subst (substLiftN σ c)) := by
  suffices ∀ {k : Nat} {e : KExpr} {e' : Expr ζ ℓ k} (hd : KExpr.Denotes E ℓ k e e')
      {c : Nat} (hk : k = m + c),
      KExpr.Denotes E ℓ (n + c) (e.substArr c args) ((hk ▸ e').subst (substLiftN σ c)) from
    this he rfl
  intro k e e' hd
  induction hd with
  | @bvar k idx hlt =>
    intro c hk; subst hk
    simp only [KExpr.substArr, Expr.subst, substLiftN_apply]
    by_cases hc : idx < c
    · have hge : ¬ (m + c - 1 - idx < m) := by omega
      simp only [hc, ↓reduceIte, hge]
      have hfin : (⟨n + (m + c - 1 - idx - m), by omega⟩ : Var (n + c)) =
          ⟨n + c - 1 - idx, by omega⟩ := Fin.ext (by omega)
      rw [hfin]
      exact .bvar (by omega)
    · have hltm : m + c - 1 - idx < m := by omega
      have hsub : idx - c < args.size := by omega
      simp only [hc, ↓reduceIte, hsub, hltm]
      have hidx : args.size - 1 - (idx - c) = m + c - 1 - idx := by omega
      have harg := hargs ⟨m + c - 1 - idx, hltm⟩
      have hget : args[args.size - 1 - (idx - c)]'(by omega) = args[m + c - 1 - idx]'(by omega) := by
        congr 1
      rw [hget]
      exact KExpr.lift0_denotes harg
  | sort hl => intro c hk; subst hk; exact .sort hl
  | const hlu hsz' hls => intro c hk; subst hk; exact .const hlu hsz' hls
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    intro c hk; subst hk
    refine .ind hs hlu hls hdls (by rw [KExpr.substArrArr_size, hps])
      (fun p => by rw [KExpr.substArrArr_getElem]; exact ihps p rfl)
      (by rw [KExpr.substArrArr_size, his])
      (fun i => by rw [KExpr.substArrArr_getElem]; exact ihis i rfl)
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    intro c hk; subst hk
    refine .ctor hs hc hlu hls hdls (by rw [KExpr.substArrArr_size, hps])
      (fun p => by rw [KExpr.substArrArr_getElem]; exact ihps p rfl)
      (by rw [KExpr.substArrArr_size, hfds])
      (fun f => by rw [KExpr.substArrArr_getElem]; exact ihfds f rfl)
      (by rw [KExpr.substArrArr_size, hrec])
      (fun f => by rw [KExpr.substArrArr_getElem]; exact ihrec f rfl)
  | recr hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    intro c hk; subst hk
    refine .recr hlu hs hls hdls hdl (by rw [KExpr.substArrArr_size, hps])
      (fun p => by rw [KExpr.substArrArr_getElem]; exact ihps p rfl)
      (by rw [KExpr.substArrArr_size, hms])
      (fun t => by rw [KExpr.substArrArr_getElem]; exact ihms t rfl)
      (by rw [KExpr.substArrArr_size, hmins])
      (fun t c' => by rw [KExpr.substArrArr_getElem]; exact ihmins t c' rfl)
      (by rw [KExpr.substArrArr_size, his])
      (fun i => by rw [KExpr.substArrArr_getElem]; exact ihis i rfl)
      (ihmaj rfl)
  | quot hlu hl _ _ ihα ihr => intro c hk; subst hk; exact .quot hlu hl (ihα rfl) (ihr rfl)
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    intro c hk; subst hk; exact .quotMk hlu hl (ihα rfl) (ihr rfl) (iha rfl)
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    intro c hk; subst hk
    exact .quotLift hlu hl₁ hl₂ (ihα rfl) (ihr rfl) (ihβ rfl) (ihf rfl) (ihh rfl) (iha rfl)
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    intro c hk; subst hk
    exact .quotInd hlu hl (ihα rfl) (ihr rfl) (ihβ rfl) (ihf rfl) (iha rfl)
  | app _ _ ihf iha => intro c hk; subst hk; exact .app (ihf rfl) (iha rfl)
  | lam _ _ iht ihb =>
    intro c hk; subst hk
    exact .lam (iht rfl) (ihb rfl)
  | forallE _ _ iht ihb =>
    intro c hk; subst hk
    exact .forallE (iht rfl) (ihb rfl)
  | letE _ _ _ iht ihv ihb =>
    intro c hk; subst hk
    exact .letE (iht rfl) (ihv rfl) (ihb rfl)

theorem KExpr.substArr_zero_denotes {ζ : Sigs} {E : Env ζ} {ℓ m n : Nat}
    {args : Array KExpr} {σ : Subst ζ ℓ m n}
    (hsz : args.size = m)
    (hargs : ∀ v : Fin m, KExpr.Denotes E ℓ n (args[v.val]'(hsz.symm ▸ v.isLt)) (σ v))
    {e : KExpr} {e' : Expr ζ ℓ m}
    (he : KExpr.Denotes E ℓ m e e') :
    KExpr.Denotes E ℓ n (e.substArr 0 args) (e'.subst σ) :=
  KExpr.substArr_denotes (c := 0) hsz hargs he

/-- Helper: `Ctx.get v Γ` equals `(Γ.entry (Nat.zero_le _) v.isLt).wkN (n - v.val)`. -/
theorem ctx_get_eq_wkN_entry {ζ : Sigs} {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (v : Var n) :
    Γ.get v = (Γ.entry (Nat.zero_le v.val) v.isLt).wkN (n - v.val) := by
  induction Γ with
  | nil => exact v.elim0
  | @snoc c Γ t ih =>
    cases v using Fin.lastCases with
    | last =>
      simp only [Ctx.get, Fin.last, Ctx.entry_snoc_self]
      have h1 : c + 1 - c = 1 := by omega
      rw [h1]; rfl
    | cast w =>
      simp only [Ctx.get, Fin.val_castSucc, Ctx.entry_snoc_of_lt _ _ _ _ w.isLt]
      rw [ih w]
      have h1 : c + 1 - w.val = (c - w.val) + 1 := by omega
      rw [h1]; rfl

/-! ### Part 3: Family-only (`DefeqNoRec`) checker for nested inductive certificates -/

/-- Header-only denotation of a candidate inductive block `kI` (only `nlevels`, `params`, `indices`, `level`). -/
structure KIndHeader.Denotes {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig}
    (kI : KInductive) (I : Inductive ζ₀ ι) : Prop where
  nlevelsEq : kI.nlevels = ι.nlevels
  params : KTele.Denotes E₀ ι.nlevels 0 ι.nparams kI.params I.params
  indicesSize : kI.indices.size = ι.nsorts
  indices : ∀ s : Fin ι.nsorts,
    KTele.Denotes E₀ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)
      (kI.indices[s.val]'(indicesSize.symm ▸ s.isLt)) (I.indices s)
  level : ∃ rl : RawLevel ι.nlevels, FLevel.Denotes kI.level rl ∧ ⟦rl⟧ = I.level

/-- Look up an inductive block's header (`nlevels, params, indices, level`) at `pos` in `kE₀` or at `selfPos := kE₀.size`. -/
def getNoRecIndHeader (kE₀ : KEnv) (kI : KInductive) (pos : Nat) :
    Option (Nat × Array KExpr × Array (Array KExpr) × FLevel) :=
  if pos == kE₀.size then
    some (kI.nlevels, kI.params, kI.indices, kI.level)
  else
    match kE₀[pos]? with
    | some (.inductive kIa) => some (kIa.nlevels, kIa.params, kIa.indices, kIa.level)
    | _ => none

/-- Look up the type of a variable `bvar idx` in context `ctx`, already lifted to scope `ctx.size`. -/
def ctxLookupType (ctx : Array KExpr) (idx : Nat) : Option KExpr :=
  if h : idx < ctx.size then
    some ((ctx[ctx.size - 1 - idx]'(by omega)).lift 0 (idx + 1))
  else none

theorem ctxLookupType_denotes {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {ctx : Array KExpr} {Γ : Ctx ζ ℓ 0 n}
    (hctx : KTele.Denotes E ℓ 0 n ctx Γ) {idx : Nat} {ty : KExpr}
    (hlu : ctxLookupType ctx idx = some ty) :
    ∃ hlt : idx < n, KExpr.Denotes E ℓ n ty (Γ.get ⟨n - 1 - idx, by omega⟩) := by
  unfold ctxLookupType at hlu
  split at hlu
  · rename_i hlt
    have hlt' : idx < n := by have := hctx.size; omega
    simp only [Option.some.injEq] at hlu
    subst hlu
    refine ⟨hlt', ?_⟩
    have hent := hctx.entries (n - 1 - idx) (by omega)
    have hget : ctx[ctx.size - 1 - idx]'(by omega) = ctx[n - 1 - idx]'(by have := hctx.size; omega) := by
      congr 1; have := hctx.size; omega
    rw [hget, ctx_get_eq_wkN_entry]
    have hd := KExpr.lift0_denotes (d := idx + 1) hent
    have hsub : n - 1 - idx + (idx + 1) = n := by omega
    have hsub2 : n - (n - 1 - idx) = idx + 1 := by omega
    simpa [hsub, hsub2] using hd
  · cases hlu

/-- Instantiate a telescope `tele` of length `m` at level args `ls` and prefix args `prefixArgs`
(with `args[0..i-1]` already checked). -/
def instTeleEntry (ls : Array FLevel) (prefixArgs : Array KExpr) (args : Array KExpr)
    (tele : Array KExpr) (i : Nat) (hi : i < tele.size) : KExpr :=
  (tele[i].instLevels ls).substArr 0 (prefixArgs ++ args.extract 0 i)

mutual
/-- Infer a type AND weak-head-reduce `e` in the family-only fragment `DefeqNoRec`:
returns `(w, ty)` with `E'[Γ] ⊢[.noRec] e ≡ w : ty` and `E'[Γ] ⊢[.noRec] ty : .sort u`. -/
def noRecInferWhnf (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → Option (KExpr × KExpr)
  | 0, _, _ => none
  | fuel + 1, ctx, e =>
    match e with
    | .bvar idx => do
      let ty ← ctxLookupType ctx idx
      pure (.bvar idx, ty)
    | .sort fl => do
      guard (checkLevelValid ℓ fl)
      pure (.sort fl, .sort (.succ fl))
    | .const pos fls =>
      match kE₀[pos]? with
      | some (.axiom nlevels ty) => do
        guard (fls.size == nlevels && checkLevelsValid ℓ fls)
        pure (.const pos fls, (ty.instLevels fls).lift 0 ctx.size)
      | some (.opaque nlevels ty) => do
        guard (fls.size == nlevels && checkLevelsValid ℓ fls)
        pure (.const pos fls, (ty.instLevels fls).lift 0 ctx.size)
      | some (.def nlevels ty val _) => do
        guard (fls.size == nlevels && checkLevelsValid ℓ fls)
        let ty' := (ty.instLevels fls).lift 0 ctx.size
        let val' := (val.instLevels fls).lift 0 ctx.size
        -- Unfold definition via `DefeqR.delta`, then optionally reduce `val'` at `ty'`
        match noRecWhnfAt kE₀ kI ℓ fuel ctx val' ty' with
        | some w => pure (w, ty')
        | none => pure (val', ty')
      | _ => none
    | .ind pos s fls ps is =>
      match getNoRecIndHeader kE₀ kI pos with
      | some (nlevels, params, indices, level) => do
        guard (fls.size == nlevels && checkLevelsValid ℓ fls)
        let idxTele ← indices[s]?
        guard (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] params ps)
        guard (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps idxTele is)
        pure (.ind pos s fls ps is, .sort (level.inst fls))
      | none => none
    | .ctor pos s c fls ps fds recFds =>
      -- Strictly earlier constructors only (`pos < kE₀.size`)!
      match kE₀[pos]? with
      | some (.inductive kIa) => do
        guard (fls.size == kIa.nlevels && checkLevelsValid ℓ fls)
        let cs ← kIa.ctors[s]?
        let kc ← cs[c]?
        guard (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kIa.params ps)
        guard (fds.size == kc.ordinary.size)
        guard (recFds.size == kc.recursive.size)
        let okOrd := (List.range kc.ordinary.size).all fun f =>
          let kf := kc.ordinary[f]?.getD default
          let fTy := (kf.type.instLevels fls).substArr 0 (ps ++ fds.extract 0 f)
          let arg := fds[f]?.getD default
          noRecCheck kE₀ kI ℓ fuel ctx arg fTy &&
          (noRecWhnfType kE₀ kI ℓ fuel ctx fTy).isSome
        guard okOrd
        let okRec := (List.range kc.recursive.size).all fun f =>
          let krf := kc.recursive[f]?.getD default
          let rfExpr := kRecFieldTypeExpr pos kIa kc.ordinary.size krf
          let fTy := (rfExpr.instLevels fls).substArr 0 (ps ++ fds)
          let arg := recFds[f]?.getD default
          noRecCheck kE₀ kI ℓ fuel ctx arg fTy &&
          (noRecWhnfType kE₀ kI ℓ fuel ctx fTy).isSome
        guard okRec
        let idxTele ← kIa.indices[s]?
        let tgtIs := kc.targetIndices.map fun ti => (ti.instLevels fls).substArr 0 (ps ++ fds)
        guard (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps idxTele tgtIs)
        let retTy := KExpr.ind pos s fls ps tgtIs
        pure (.ctor pos s c fls ps fds recFds, retTy)
      | _ => none
    | .forallE t b => do
      let (_, u) ← noRecWhnfType kE₀ kI ℓ fuel ctx t
      let (_, v) ← noRecWhnfType kE₀ kI ℓ fuel (ctx.push t) b
      pure (.forallE t b, .sort (.imax u v))
    | .lam t b => do
      let _ ← noRecWhnfType kE₀ kI ℓ fuel ctx t
      let (_, tb) ← noRecInferWhnf kE₀ kI ℓ fuel (ctx.push t) b
      pure (.lam t b, .forallE t tb)
    | .letE t v b => do
      let _ ← noRecWhnfType kE₀ kI ℓ fuel ctx t
      guard (noRecCheck kE₀ kI ℓ fuel ctx v t)
      let _ ← noRecInferWhnf kE₀ kI ℓ fuel (ctx.push t) b
      noRecInferWhnf kE₀ kI ℓ fuel ctx (b.subst1 0 v)
    | .app f a => do
      let (wf, tf) ← noRecInferWhnf kE₀ kI ℓ fuel ctx f
      let (wtf, _) ← noRecWhnfType kE₀ kI ℓ fuel ctx tf
      match wtf with
      | .forallE d cod => do
        let _ ← noRecWhnfType kE₀ kI ℓ fuel ctx d
        let _ ← noRecWhnfType kE₀ kI ℓ fuel (ctx.push d) cod
        guard (noRecCheck kE₀ kI ℓ fuel ctx a d)
        let resTy := cod.subst1 0 a
        let _ ← noRecWhnfType kE₀ kI ℓ fuel ctx resTy
        match wf with
        | .lam td body =>
          if noRecConvType kE₀ kI ℓ fuel ctx td d then
            match noRecInferWhnf kE₀ kI ℓ fuel (ctx.push td) body with
            | some (_, tb) =>
              if noRecConvType kE₀ kI ℓ fuel (ctx.push d) tb cod then
                let reduced := body.subst1 0 a
                match noRecWhnfAt kE₀ kI ℓ fuel ctx reduced resTy with
                | some w => pure (w, resTy)
                | none => pure (reduced, resTy)
              else pure (.app wf a, resTy)
            | none => pure (.app wf a, resTy)
          else pure (.app wf a, resTy)
        | _ => pure (.app wf a, resTy)
      | _ => none
    | _ => none

/-- Reduce `e` at a known type `ty` (producing `E'[Γ] ⊢[.noRec] e ≡ w : ty`). -/
def noRecWhnfAt (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → KExpr → Option KExpr
  | 0, _, _, _ => none
  | fuel + 1, ctx, e, ty => do
    let (w, ty') ← noRecInferWhnf kE₀ kI ℓ fuel ctx e
    guard (noRecConvType kE₀ kI ℓ fuel ctx ty' ty)
    pure w

/-- Weak-head reduce a type `t`, returning `(w, u)` with `E'[Γ] ⊢[.noRec] t ≡ w : .sort u`. -/
def noRecWhnfType (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → Option (KExpr × FLevel)
  | 0, _, _ => none
  | fuel + 1, ctx, t => do
    let (w, ty) ← noRecInferWhnf kE₀ kI ℓ fuel ctx t
    match ty with
    | .sort u => pure (w, u)
    | _ => do
      let (wty, _) ← noRecWhnfType kE₀ kI ℓ fuel ctx ty
      match wty with
      | .sort u => pure (w, u)
      | _ => none

/-- Check `e : expectedTy` in `DefeqNoRec`. -/
def noRecCheck (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → KExpr → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, e, expectedTy =>
    match noRecInferWhnf kE₀ kI ℓ fuel ctx e with
    | some (_, ty) => noRecConvType kE₀ kI ℓ fuel ctx ty expectedTy
    | none => false

/-- Check `TypeEqNoRec E₀ I Γ t₁ t₂` (both sides well-formed types). -/
def noRecConvType (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → KExpr → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, t₁, t₂ =>
    match noRecWhnfType kE₀ kI ℓ fuel ctx t₁, noRecWhnfType kE₀ kI ℓ fuel ctx t₂ with
    | some (w₁, _), some (w₂, _) =>
      if w₁ == w₂ then true
      else
        match w₁, w₂ with
        | .sort l₁, .sort l₂ => kLevelEq ℓ l₁ l₂
        | .forallE d₁ b₁, .forallE d₂ b₂ =>
          noRecConvType kE₀ kI ℓ fuel ctx d₁ d₂ &&
          noRecConvType kE₀ kI ℓ fuel (ctx.push d₁) b₁ b₂
        | .ind p₁ s₁ ls₁ ps₁ is₁, .ind p₂ s₂ ls₂ ps₂ is₂ =>
          p₁ == p₂ && s₁ == s₂ && kLevelsEq ℓ ls₁ ls₂ &&
          ps₁.size == ps₂.size && is₁.size == is₂.size &&
          (List.range ps₁.size).all (fun i => (ps₁[i]?.getD default) == (ps₂[i]?.getD default)) &&
          (List.range is₁.size).all (fun i => (is₁[i]?.getD default) == (is₂[i]?.getD default))
        | _, _ => false
    | _, _ => false

/-- Check a telescope of argument expressions `args` against `tele` at levels `fls` and prefix `prefixArgs`. -/
def noRecCheckTeleArgs (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → Array FLevel → Array KExpr → Array KExpr → Array KExpr → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, ctx, fls, prefixArgs, tele, args =>
    args.size == tele.size &&
      (List.range tele.size).all fun i =>
        if h : i < tele.size then
          let expTy := instTeleEntry fls prefixArgs args tele i h
          noRecCheck kE₀ kI ℓ fuel ctx (args[i]?.getD default) expTy
        else false
end

/-- Check a telescope `tele` of types is well-formed in `DefeqNoRec` over base context `ctx`. -/
def noRecCheckTele (kE₀ : KEnv) (kI : KInductive) (ℓ fuel : Nat)
    (ctx : Array KExpr) (tele : Array KExpr) : Bool :=
  (List.range tele.size).all fun i =>
    (noRecWhnfType kE₀ kI ℓ fuel (ctx ++ tele.extract 0 i) (tele[i]?.getD default)).isSome

end Metalean.Checker.Value
