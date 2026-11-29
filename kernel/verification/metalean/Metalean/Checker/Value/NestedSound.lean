/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Check
public import Metalean.Checker.Value.NoRecSound
public import Metalean.Typing.NestedSupported
import Metalean.Typing.TypeEq
import Metalean.Typing.Env
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Part 1: Level well-formedness, uniqueness, and predecessor-only denotations -/

theorem kLevelWf_denotes {ℓ : Nat} {fl : FLevel} (h : kLevelWf ℓ fl = true) :
    ∃ rl : RawLevel ℓ, FLevel.Denotes fl rl := by
  induction fl with
  | zero => exact ⟨.zero, .zero⟩
  | succ l ih =>
    obtain ⟨rl, hr⟩ := ih h
    exact ⟨.succ rl, .succ hr⟩
  | max l₁ l₂ ih₁ ih₂ =>
    simp only [kLevelWf, Bool.and_eq_true] at h
    obtain ⟨r₁, hr₁⟩ := ih₁ h.1
    obtain ⟨r₂, hr₂⟩ := ih₂ h.2
    exact ⟨.max r₁ r₂, .max hr₁ hr₂⟩
  | imax l₁ l₂ ih₁ ih₂ =>
    simp only [kLevelWf, Bool.and_eq_true] at h
    obtain ⟨r₁, hr₁⟩ := ih₁ h.1
    obtain ⟨r₂, hr₂⟩ := ih₂ h.2
    exact ⟨.imax r₁ r₂, .imax hr₁ hr₂⟩
  | param i =>
    simp only [kLevelWf, decide_eq_true_eq] at h
    exact ⟨.param ⟨i, h⟩, .param h⟩

theorem FLevel.denotes_unique {ℓ : Nat} {fl : FLevel} {r₁ r₂ : RawLevel ℓ}
    (h₁ : FLevel.Denotes fl r₁) (h₂ : FLevel.Denotes fl r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | zero => cases h₂; rfl
  | succ _ ih => cases h₂ with | succ h₂' => exact congrArg RawLevel.succ (ih h₂')
  | max _ _ ih₁ ih₂ => cases h₂ with | max h₂a h₂b => rw [ih₁ h₂a, ih₂ h₂b]
  | imax _ _ ih₁ ih₂ => cases h₂ with | imax h₂a h₂b => rw [ih₁ h₂a, ih₂ h₂b]
  | param _ => cases h₂; rfl

private theorem sigs_lookup_snoc_unstep {ζ₀ : Sigs} {ι : IndSig} {pos : Nat} {sig : Sig}
    {η : Head (ζ₀.snoc (.inductive ι)) sig}
    (hlu : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨sig, η⟩)
    (hne : pos ≠ ζ₀.length) :
    ∃ η₀ : Head ζ₀ sig, ζ₀.lookup pos = some ⟨sig, η₀⟩ ∧ η = .there η₀ := by
  simp only [Sigs.lookup, hne, ↓reduceIte] at hlu
  cases h0 : ζ₀.lookup pos with
  | none => simp [h0] at hlu
  | some p =>
    rcases p with ⟨s₀, η₀⟩
    simp only [h0, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hlu
    obtain ⟨rfl, hη⟩ := hlu
    exact ⟨η₀, rfl, eq_of_heq hη.symm⟩

private theorem sigs_lookup_snoc_ne_ind {ζ₀ : Sigs} {ι : IndSig} {pos : Nat} {sig : Sig}
    {η : Head (ζ₀.snoc (.inductive ι)) sig}
    (hlu : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨sig, η⟩)
    (hsig : sig ≠ .inductive ι) :
    pos ≠ ζ₀.length := by
  intro heq
  subst heq
  simp only [Sigs.lookup, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hlu
  exact hsig hlu.1.symm

private theorem kExprArrAll_get {pAtom : Nat → KExpr → Bool} {depth : Nat} {xs : Array KExpr}
    (h : kExprArrAll pAtom depth xs = true) (i : Nat) (hi : i < xs.size) :
    kExprAll pAtom depth xs[i] = true := by
  unfold kExprArrAll at h
  have hmem : xs[i] ∈ xs.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  generalize xs.toList = l at h hmem
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [kExprListAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact ih h.2 hmem'

private theorem khead_denotes_unstep {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ : Nat} {kh : KHead} {H : HeadSpec (ζ₀.snoc (.inductive ι)) ℓ}
    (hd : KHead.Denotes (E₀.snoc (.inductive I)) ℓ kh H)
    (hne : kh.pos ≠ ζ₀.length) :
    ∃ H₀ : HeadSpec ζ₀ ℓ, KHead.Denotes E₀ ℓ kh H₀ ∧ H = H₀.map (.step .refl) := by
  cases hd with
  | @ind pos s ι' η fls rls hs hlu hls hdls =>
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hd₀ : KHead.Denotes E₀ ℓ (.ind pos s fls) (indHeadSpec E₀ η₀ ⟨s, hs⟩ fun j => ⟦rls j⟧) :=
      .ind hs hlu₀ hls hdls
    have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I)) (.step .refl)
    exact ⟨_, hd₀, (KHead.Denotes.ind hs hlu hls hdls).unique h1⟩
  | @ctor pos s c ι' η fls rls hs hc hlu hls hdls =>
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hd₀ : KHead.Denotes E₀ ℓ (.ctor pos s c fls)
        (canonCtorHeadSpec E₀ η₀ ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧) :=
      .ctor hs hc hlu₀ hls hdls
    have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I)) (.step .refl)
    exact ⟨_, hd₀, (KHead.Denotes.ctor hs hc hlu hls hdls).unique h1⟩
  | @recr pos sNat ι' η s fls fl rls rl hlu hs hls hdls hdl =>
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hd₀ : KHead.Denotes E₀ ℓ (.recr pos sNat fls fl)
        (recrHeadSpec E₀ η₀ s (fun j => ⟦rls j⟧) ⟦rl⟧) :=
      .recr hlu₀ hs hls hdls hdl
    have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I)) (.step .refl)
    exact ⟨_, hd₀, (KHead.Denotes.recr hlu hs hls hdls hdl).unique h1⟩
  | @quot pos η kind fls rls H' hlu hls hdls hH =>
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    cases hq₀ : quotHeadSpec E₀ η₀ kind (rls.map Quotient.mk') with
    | none =>
      cases kind <;> cases rls with
      | nil => simp [quotHeadSpec] at hH
      | cons _ r1 => cases r1 with
        | nil => simp [quotHeadSpec] at hq₀ hH
        | cons _ r2 => cases r2 <;> simp [quotHeadSpec] at hq₀ hH
    | some H₀ =>
      have hd₀ : KHead.Denotes E₀ ℓ (.quot pos kind fls) H₀ := .quot hlu₀ hls hdls hq₀
      have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I)) (.step .refl)
      exact ⟨H₀, hd₀, (KHead.Denotes.quot hlu hls hdls hH).unique h1⟩

/-- Every `KExpr` accepted by `kExprNoOcc ζ₀.length` denoting in `E₀.snoc (.inductive I)`
comes by prefix weakening from a `KExpr.Denotes` in `E₀`. -/
theorem kExprNoOcc_denotes_map {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {e : KExpr} {e' : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hd : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e')
    (hno : kExprNoOcc ζ₀.length e = true) :
    ∃ e₀ : Expr ζ₀ ℓ n, KExpr.Denotes E₀ ℓ n e e₀ ∧ e' = e₀.map (.step .refl) := by
  unfold kExprNoOcc at hno
  generalize hdepth : (0 : Nat) = d at hno
  clear hdepth
  induction hd generalizing d with
  | bvar hlt => exact ⟨.var _, .bvar hlt, rfl⟩
  | sort hl => exact ⟨.sort _, .sort hl, rfl⟩
  | const hlu hsz hls =>
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    exact ⟨.const η₀ _, .const hlu₀ hsz hls, rfl⟩
  | @head _ kh H hdH =>
    simp only [kExprAll, kExprNoOccAtom, bne_iff_ne] at hno
    obtain ⟨H₀, hd₀, hHeq⟩ := khead_denotes_unstep hdH hno
    subst hHeq
    exact ⟨H₀.term.wkClosed, .head hd₀, by simp [HeadSpec.term_map]⟩
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true, bne_iff_ne] at hno
    obtain ⟨⟨hne, hnoPs⟩, hnoIs⟩ := hno
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hps₀ := fun p => ihps p d (kExprArrAll_get hnoPs p.val (hps.symm ▸ p.isLt))
    have his₀ := fun i => ihis i d (kExprArrAll_get hnoIs i.val (his.symm ▸ i.isLt))
    refine ⟨.ind η₀ ⟨_, hs⟩ _ (fun p => (hps₀ p).choose) (fun i => (his₀ i).choose),
      .ind hs hlu₀ hls hdls hps (fun p => (hps₀ p).choose_spec.1) his (fun i => (his₀ i).choose_spec.1), ?_⟩
    simp only [Expr.map]
    congr 1
    · funext p; exact (hps₀ p).choose_spec.2
    · funext i; exact (his₀ i).choose_spec.2
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true, bne_iff_ne] at hno
    obtain ⟨⟨⟨hne, hnoPs⟩, hnoFds⟩, hnoRec⟩ := hno
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hps₀ := fun p => ihps p d (kExprArrAll_get hnoPs p.val (hps.symm ▸ p.isLt))
    have hfds₀ := fun f => ihfds f d (kExprArrAll_get hnoFds f.val (hfds.symm ▸ f.isLt))
    have hrec₀ := fun r => ihrec r d (kExprArrAll_get hnoRec r.val (hrec.symm ▸ r.isLt))
    refine ⟨.ctor η₀ ⟨_, hs⟩ ⟨_, hc⟩ _ (fun p => (hps₀ p).choose) (fun f => (hfds₀ f).choose) (fun r => (hrec₀ r).choose),
      .ctor hs hc hlu₀ hls hdls hps (fun p => (hps₀ p).choose_spec.1) hfds (fun f => (hfds₀ f).choose_spec.1)
        hrec (fun r => (hrec₀ r).choose_spec.1), ?_⟩
    simp only [Expr.map]
    congr 1
    · funext p; exact (hps₀ p).choose_spec.2
    · funext f; exact (hfds₀ f).choose_spec.2
    · funext r; exact (hrec₀ r).choose_spec.2
  | @recr _ pos sNat ι' η s fls fl fps fms fmins fis fmaj rls rl ps' ms' mins' is' maj'
      hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true, bne_iff_ne] at hno
    obtain ⟨⟨⟨⟨⟨hne, hnoPs⟩, hnoMs⟩, hnoMins⟩, hnoIs⟩, hnoMaj⟩ := hno
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hps₀ := fun p => ihps p d (kExprArrAll_get hnoPs p.val (hps.symm ▸ p.isLt))
    have hms₀ := fun t => ihms t d (kExprArrAll_get hnoMs (ι'.motiveIdx t) (hms.symm ▸ ι'.motiveIdx_lt t))
    have hmins₀ := fun t c => ihmins t c d (kExprArrAll_get hnoMins (ι'.minorIdx t c) (hmins.symm ▸ ι'.minorIdx_lt t c))
    have his₀ := fun i => ihis i d (kExprArrAll_get hnoIs i.val (his.symm ▸ i.isLt))
    obtain ⟨maj₀, hmaj₀, hmajEq⟩ := ihmaj d hnoMaj
    refine ⟨.recr η₀ _ _ _ (fun p => (hps₀ p).choose) (fun t => (hms₀ t).choose)
        (fun t c => (hmins₀ t c).choose) (fun i => (his₀ i).choose) maj₀,
      .recr hlu₀ hs hls hdls hdl hps (fun p => (hps₀ p).choose_spec.1) hms (fun t => (hms₀ t).choose_spec.1)
        hmins (fun t c => (hmins₀ t c).choose_spec.1) his (fun i => (his₀ i).choose_spec.1) hmaj₀, ?_⟩
    simp only [Expr.map, hmajEq]
    congr 1
    · funext p; exact (hps₀ p).choose_spec.2
    · funext t; exact (hms₀ t).choose_spec.2
    · funext t c; exact (hmins₀ t c).choose_spec.2
    · funext i; exact (his₀ i).choose_spec.2
  | quot hlu hl _ _ ihα ihr =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    obtain ⟨α₀, hα₀, rfl⟩ := ihα d hno.1.2
    obtain ⟨r₀, hr₀, rfl⟩ := ihr d hno.2
    exact ⟨.quot η₀ _ α₀ r₀, .quot hlu₀ hl hα₀ hr₀, rfl⟩
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    obtain ⟨α₀, hα₀, rfl⟩ := ihα d hno.1.1.2
    obtain ⟨r₀, hr₀, rfl⟩ := ihr d hno.1.2
    obtain ⟨a₀, ha₀, rfl⟩ := iha d hno.2
    exact ⟨.quotMk η₀ _ α₀ r₀ a₀, .quotMk hlu₀ hl hα₀ hr₀ ha₀, rfl⟩
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    obtain ⟨α₀, hα₀, rfl⟩ := ihα d hno.1.1.1.1.1.2
    obtain ⟨r₀, hr₀, rfl⟩ := ihr d hno.1.1.1.1.2
    obtain ⟨β₀, hβ₀, rfl⟩ := ihβ d hno.1.1.1.2
    obtain ⟨f₀, hf₀, rfl⟩ := ihf d hno.1.1.2
    obtain ⟨h₀, hh₀, rfl⟩ := ihh d hno.1.2
    obtain ⟨a₀, ha₀, rfl⟩ := iha d hno.2
    exact ⟨.quotLift η₀ _ _ α₀ r₀ β₀ f₀ h₀ a₀, .quotLift hlu₀ hl₁ hl₂ hα₀ hr₀ hβ₀ hf₀ hh₀ ha₀, rfl⟩
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    obtain ⟨α₀, hα₀, rfl⟩ := ihα d hno.1.1.1.1.2
    obtain ⟨r₀, hr₀, rfl⟩ := ihr d hno.1.1.1.2
    obtain ⟨β₀, hβ₀, rfl⟩ := ihβ d hno.1.1.2
    obtain ⟨f₀, hf₀, rfl⟩ := ihf d hno.1.2
    obtain ⟨a₀, ha₀, rfl⟩ := iha d hno.2
    exact ⟨.quotInd η₀ _ α₀ r₀ β₀ f₀ a₀, .quotInd hlu₀ hl hα₀ hr₀ hβ₀ hf₀ ha₀, rfl⟩
  | natLit hlu =>
    simp only [kExprAll, kExprNoOccAtom, bne_iff_ne] at hno
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hno
    exact ⟨Expr.natLit η₀ _, .natLit hlu₀, by simp [Head.map]⟩
  | strLit hN hL hC hON hOL =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true, bne_iff_ne] at hno
    obtain ⟨⟨⟨⟨hnN, hnL⟩, hnC⟩, hnON⟩, hnOL⟩ := hno
    obtain ⟨ηN, hN₀, rfl⟩ := sigs_lookup_snoc_unstep hN hnN
    obtain ⟨ηL, hL₀, rfl⟩ := sigs_lookup_snoc_unstep hL hnL
    obtain ⟨ηC, hC₀, rfl⟩ := sigs_lookup_snoc_unstep hC hnC
    obtain ⟨ηON, hON₀, rfl⟩ := sigs_lookup_snoc_unstep hON hnON
    obtain ⟨ηOL, hOL₀, rfl⟩ := sigs_lookup_snoc_unstep hOL hnOL
    refine ⟨Expr.strLit ηN ηL ηC ηON ηOL _, .strLit hN₀ hL₀ hC₀ hON₀ hOL₀, ?_⟩
    simp only [Expr.strLit, Expr.stringOfList, Expr.map, Expr.charList_map, Head.map]
    congr 1
  | proj _ _ _ _ _ _ _ _ => simp [kExprAll, kExprNoOccAtom] at hno
  | app _ _ ihf iha =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    obtain ⟨f₀, hf₀, rfl⟩ := ihf d hno.1.2
    obtain ⟨a₀, ha₀, rfl⟩ := iha d hno.2
    exact ⟨.app f₀ a₀, .app hf₀ ha₀, rfl⟩
  | lam _ _ iht ihb =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    obtain ⟨t₀, ht₀, rfl⟩ := iht d hno.1.2
    obtain ⟨b₀, hb₀, rfl⟩ := ihb (d + 1) hno.2
    exact ⟨.lam t₀ b₀, .lam ht₀ hb₀, rfl⟩
  | forallE _ _ iht ihb =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    obtain ⟨t₀, ht₀, rfl⟩ := iht d hno.1.2
    obtain ⟨b₀, hb₀, rfl⟩ := ihb (d + 1) hno.2
    exact ⟨.forallE t₀ b₀, .forallE ht₀ hb₀, rfl⟩
  | letE _ _ _ iht ihv ihb =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    obtain ⟨t₀, ht₀, rfl⟩ := iht d hno.1.1.2
    obtain ⟨v₀, hv₀, rfl⟩ := ihv d hno.1.2
    obtain ⟨b₀, hb₀, rfl⟩ := ihb (d + 1) hno.2
    exact ⟨.letE t₀ v₀ b₀, .letE ht₀ hv₀ hb₀, rfl⟩

/-! ### Part 2: Variable avoidance (`kExprAvoidsFields_denotes`) -/

def liftVarMaskN {m : Nat} : (d : Nat) → (Var m → Bool) → Var (m + d) → Bool
  | 0, p => p
  | d + 1, p => liftVarMask (liftVarMaskN d p)

private theorem liftVarMaskN_lt {m d : Nat} (p : Var m → Bool) (v : Var (m + d)) (hv : v.val < m) :
    liftVarMaskN d p v = p ⟨v.val, hv⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases v using Fin.lastCases with
    | last => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_right m d))
    | cast w =>
      dsimp only [liftVarMaskN, liftVarMask]
      rw [Fin.lastCases_castSucc]
      exact ih w hv

private theorem liftVarMaskN_ge {m d : Nat} (p : Var m → Bool) (v : Var (m + d)) (hv : m ≤ v.val) :
    liftVarMaskN d p v = false := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases v using Fin.lastCases with
    | last => simp [liftVarMaskN, liftVarMask]
    | cast w =>
      dsimp only [liftVarMaskN, liftVarMask]
      rw [Fin.lastCases_castSucc]
      exact ih w hv

private theorem expr_avoidsVar_wkClosed {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (p : Var n → Bool) (e : Expr ζ ℓ 0), (e.wkClosed : Expr ζ ℓ n).avoidsVar p = true := by
  have hgen : ∀ {k n : Nat} (r : Var k → Var n) (p : Var n → Bool) (e : Expr ζ ℓ k),
      (∀ v, p (r v) = false) → (e.rename r).avoidsVar p = true := by
    intro k n r p e
    induction e generalizing n with
    | var v => intro hr; simp [Expr.rename, Expr.avoidsVar, hr v]
    | sort _ => intro _; rfl
    | const _ _ => intro _; rfl
    | ind _ _ _ ps is ihps ihis =>
      intro hr
      simp only [Expr.rename, Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun i _ => ihps i r p hr, fun i _ => ihis i r p hr⟩
    | ctor _ _ _ _ ps fds rs ihps ihfds ihrs =>
      intro hr
      simp only [Expr.rename, Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
      exact ⟨⟨fun i _ => ihps i r p hr, fun i _ => ihfds i r p hr⟩, fun i _ => ihrs i r p hr⟩
    | recr _ _ _ _ ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
      intro hr
      simp only [Expr.rename, Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨fun i _ => ihps i r p hr, fun s _ => ihms (.inl s) r p hr⟩,
        fun a _ => ihms (.inr a) r p hr⟩,
        fun s _ c _ => ihmins (.inl s) c r p hr⟩,
        fun a _ c _ => ihmins (.inr a) c r p hr⟩,
        fun i _ => ihis i r p hr⟩, ihmaj r p hr⟩
    | quot _ _ _ _ ihα ihr => intro hr; simp [Expr.rename, Expr.avoidsVar, ihα r p hr, ihr r p hr]
    | quotMk _ _ _ _ _ ihα ihr iha =>
      intro hr; simp [Expr.rename, Expr.avoidsVar, ihα r p hr, ihr r p hr, iha r p hr]
    | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
      intro hr
      simp [Expr.rename, Expr.avoidsVar, ihα r p hr, ihr r p hr, ihβ r p hr, ihf r p hr, ihh r p hr, iha r p hr]
    | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
      intro hr
      simp [Expr.rename, Expr.avoidsVar, ihα r p hr, ihr r p hr, ihβ r p hr, ihf r p hr, iha r p hr]
    | app _ _ ihf iha => intro hr; simp [Expr.rename, Expr.avoidsVar, ihf r p hr, iha r p hr]
    | lam _ _ iht ihb =>
      intro hr
      simp only [Expr.rename, Expr.avoidsVar, Bool.and_eq_true]
      exact ⟨iht r p hr, ihb (Ren.lift r) (liftVarMask p) fun v => by
        cases v using Fin.lastCases with
        | last => simp [Ren.lift, liftVarMask]
        | cast w => simpa [Ren.lift, liftVarMask] using hr w⟩
    | forallE _ _ iht ihb =>
      intro hr
      simp only [Expr.rename, Expr.avoidsVar, Bool.and_eq_true]
      exact ⟨iht r p hr, ihb (Ren.lift r) (liftVarMask p) fun v => by
        cases v using Fin.lastCases with
        | last => simp [Ren.lift, liftVarMask]
        | cast w => simpa [Ren.lift, liftVarMask] using hr w⟩
    | letE _ _ _ iht ihv ihb =>
      intro hr
      simp only [Expr.rename, Expr.avoidsVar, Bool.and_eq_true]
      exact ⟨⟨iht r p hr, ihv r p hr⟩, ihb (Ren.lift r) (liftVarMask p) fun v => by
        cases v using Fin.lastCases with
        | last => simp [Ren.lift, liftVarMask]
        | cast w => simpa [Ren.lift, liftVarMask] using hr w⟩
  intro n p e
  have hwkEq : ∀ (m : Nat) (e : Expr ζ ℓ 0), (e.wkClosed : Expr ζ ℓ m) = e.rename Fin.elim0 := by
    intro m e
    induction m with
    | zero =>
      change e = e.rename Fin.elim0
      have hid : (Fin.elim0 : Var 0 → Var 0) = Ren.id := funext fun v => v.elim0
      rw [hid, Expr.rename_id]
    | succ m ih =>
      change e.wkClosed.wk = e.rename Fin.elim0
      rw [ih, Expr.wk, Expr.wkFrom, Expr.rename_rename]
      congr 1; funext v; exact v.elim0
  rw [hwkEq]
  exact hgen Fin.elim0 p e (fun v => v.elim0)

private theorem kExprNoProj_arr_get {xs : Array KExpr}
    (h : (xs.attach.all fun ⟨e, _⟩ => e.noProj) = true) (i : Nat) (hi : i < xs.size) :
    xs[i].noProj = true := by
  have hi' : i < xs.attach.size := by simpa using hi
  simpa using Array.all_eq_true.mp h i hi'

private theorem kExprNoProj_arr_of_forall {xs : Array KExpr}
    (h : ∀ (i : Nat) (hi : i < xs.size), xs[i].noProj = true) :
    (xs.attach.all fun ⟨e, _⟩ => e.noProj) = true := by
  refine Array.all_eq_true.mpr fun i hi => ?_
  have hi' : i < xs.size := by simpa using hi
  simpa using h i hi'

private theorem kExprAvoidsBVars_denotes_aux {ζ : Sigs} {E : Env ζ} {ℓ m : Nat}
    {forbidden : Nat → Bool} {p : Var m → Bool}
    (hforb : ∀ v : Var m, p v = true → forbidden (m - 1 - v.val) = true)
    {n : Nat} {e : KExpr} {e' : Expr ζ ℓ n}
    (hd : KExpr.Denotes E ℓ n e e') :
    ∀ {d : Nat} (hn : n = m + d),
      e.noProj = true →
      kExprAll (fun depth ke => match ke with
        | .bvar idx => if idx < depth then true else !forbidden (idx - depth)
        | _ => true) d e = true →
      (hn ▸ e').avoidsVar (liftVarMaskN d p) = true := by
  induction hd with
  | @bvar k idx hlt =>
    intro d hn _ hav
    subst hn
    simp only [kExprAll] at hav
    simp only [Expr.avoidsVar, Bool.not_eq_true']
    by_cases hltD : idx < d
    · exact liftVarMaskN_ge p ⟨m + d - 1 - idx, by omega⟩ (by dsimp; omega)
    · rw [liftVarMaskN_lt p ⟨m + d - 1 - idx, by omega⟩ (by dsimp; omega)]
      simp only [hltD, ↓reduceIte, Bool.not_eq_true'] at hav
      cases hp : p ⟨m + d - 1 - idx, by omega⟩ with
      | false => rfl
      | true =>
        have hf := hforb ⟨m + d - 1 - idx, by omega⟩ hp
        have hidx : m - 1 - (m + d - 1 - idx) = idx - d := by omega
        rw [hidx] at hf
        rw [hf] at hav
        cases hav
  | sort _ => intro d hn _ _; subst hn; rfl
  | const _ _ _ => intro d hn _ _; subst hn; rfl
  | head _ => intro d hn _ _; subst hn; exact expr_avoidsVar_wkClosed _ _
  | ind _ _ _ _ hps _ his _ ihps ihis =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, Bool.and_eq_true] at hav
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun i _ => ihps i rfl (kExprNoProj_arr_get hnp.1 i.val (hps.symm ▸ i.isLt)) (kExprArrAll_get hav.1.2 i.val (hps.symm ▸ i.isLt)),
      fun i _ => ihis i rfl (kExprNoProj_arr_get hnp.2 i.val (his.symm ▸ i.isLt)) (kExprArrAll_get hav.2 i.val (his.symm ▸ i.isLt))⟩
  | ctor _ _ _ _ _ hps _ hfds _ hrec _ ihps ihfds ihrec =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, Bool.and_eq_true] at hav
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun i _ => ihps i rfl (kExprNoProj_arr_get hnp.1.1 i.val (hps.symm ▸ i.isLt)) (kExprArrAll_get hav.1.1.2 i.val (hps.symm ▸ i.isLt)),
      fun i _ => ihfds i rfl (kExprNoProj_arr_get hnp.1.2 i.val (hfds.symm ▸ i.isLt)) (kExprArrAll_get hav.1.2 i.val (hfds.symm ▸ i.isLt))⟩,
      fun i _ => ihrec i rfl (kExprNoProj_arr_get hnp.2 i.val (hrec.symm ▸ i.isLt)) (kExprArrAll_get hav.2 i.val (hrec.symm ▸ i.isLt))⟩
  | @recr _ _ _ ι' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, Bool.and_eq_true] at hav
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨
      fun i _ => ihps i rfl (kExprNoProj_arr_get hnp.1.1.1.1 i.val (hps.symm ▸ i.isLt)) (kExprArrAll_get hav.1.1.1.1.2 i.val (hps.symm ▸ i.isLt)),
      fun s _ => ihms (.inl s) rfl (kExprNoProj_arr_get hnp.1.1.1.2 (ι'.motiveIdx (.inl s)) (hms.symm ▸ ι'.motiveIdx_lt (.inl s))) (kExprArrAll_get hav.1.1.1.2 (ι'.motiveIdx (.inl s)) (hms.symm ▸ ι'.motiveIdx_lt (.inl s)))⟩,
      fun a _ => ihms (.inr a) rfl (kExprNoProj_arr_get hnp.1.1.1.2 (ι'.motiveIdx (.inr a)) (hms.symm ▸ ι'.motiveIdx_lt (.inr a))) (kExprArrAll_get hav.1.1.1.2 (ι'.motiveIdx (.inr a)) (hms.symm ▸ ι'.motiveIdx_lt (.inr a)))⟩,
      fun s _ c _ => ihmins (.inl s) c rfl (kExprNoProj_arr_get hnp.1.1.2 (ι'.minorIdx (.inl s) c) (hmins.symm ▸ ι'.minorIdx_lt (.inl s) c)) (kExprArrAll_get hav.1.1.2 (ι'.minorIdx (.inl s) c) (hmins.symm ▸ ι'.minorIdx_lt (.inl s) c))⟩,
      fun a _ c _ => ihmins (.inr a) c rfl (kExprNoProj_arr_get hnp.1.1.2 (ι'.minorIdx (.inr a) c) (hmins.symm ▸ ι'.minorIdx_lt (.inr a) c)) (kExprArrAll_get hav.1.1.2 (ι'.minorIdx (.inr a) c) (hmins.symm ▸ ι'.minorIdx_lt (.inr a) c))⟩,
      fun i _ => ihis i rfl (kExprNoProj_arr_get hnp.1.2 i.val (his.symm ▸ i.isLt)) (kExprArrAll_get hav.1.2 i.val (his.symm ▸ i.isLt))⟩,
      ihmaj rfl hnp.2 hav.2⟩
  | quot _ _ _ _ ihα ihr =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihα rfl hnp.1 hav.1.2, ihr rfl hnp.2 hav.2]
  | quotMk _ _ _ _ _ ihα ihr iha =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihα rfl hnp.1.1 hav.1.1.2, ihr rfl hnp.1.2 hav.1.2, iha rfl hnp.2 hav.2]
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihα rfl hnp.1.1.1.1.1 hav.1.1.1.1.1.2, ihr rfl hnp.1.1.1.1.2 hav.1.1.1.1.2,
      ihβ rfl hnp.1.1.1.2 hav.1.1.1.2, ihf rfl hnp.1.1.2 hav.1.1.2, ihh rfl hnp.1.2 hav.1.2, iha rfl hnp.2 hav.2]
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihα rfl hnp.1.1.1.1 hav.1.1.1.1.2, ihr rfl hnp.1.1.1.2 hav.1.1.1.2,
      ihβ rfl hnp.1.1.2 hav.1.1.2, ihf rfl hnp.1.2 hav.1.2, iha rfl hnp.2 hav.2]
  | @natLit _ _ num η _ =>
    intro d hn _ _; subst hn
    have hnat : ∀ n' : Nat, (Expr.natLit η n' : Expr ζ ℓ (m + d)).avoidsVar (liftVarMaskN d p) = true := by
      intro n'; induction n' with | zero => rfl | succ k ih => simpa [Expr.natLit, Expr.avoidsVar] using ih
    exact hnat num
  | @strLit _ _ str ηN ηL ηC ηON ηOL _ _ _ _ _ =>
    intro d hn _ _; subst hn
    have hnat : ∀ num : Nat, (Expr.natLit ηN num : Expr ζ ℓ (m + d)).avoidsVar (liftVarMaskN d p) = true := by
      intro num; induction num with | zero => rfl | succ k ih => simpa [Expr.natLit, Expr.avoidsVar] using ih
    have hcl : ∀ cs : List Char,
        (Expr.charList ηN ηL ηC ηON cs : Expr ζ ℓ (m + d)).avoidsVar (liftVarMaskN d p) = true := by
      intro cs
      induction cs with
      | nil => rfl
      | cons ch tl ih =>
        simp [Expr.charList, Expr.listCons, Expr.char, Expr.charOfNat, Expr.avoidsVar, hnat, ih]
    simp [Expr.avoidsVar, hcl]
  | proj _ _ _ _ _ _ _ _ => intro _ _ hnp _; simp [KExpr.noProj] at hnp
  | app _ _ ihf iha =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihf rfl hnp.1 hav.1.2, iha rfl hnp.2 hav.2]
  | lam _ _ iht ihb =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨iht rfl hnp.1 hav.1.2, ihb (d := d + 1) rfl hnp.2 hav.2⟩
  | forallE _ _ iht ihb =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨iht rfl hnp.1 hav.1.2, ihb (d := d + 1) rfl hnp.2 hav.2⟩
  | letE _ _ _ iht ihv ihb =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨⟨iht rfl hnp.1.1 hav.1.1.2, ihv rfl hnp.1.2 hav.1.2⟩, ihb (d := d + 1) rfl hnp.2 hav.2⟩

theorem kExprAvoidsBVars_denotes {ζ : Sigs} {E : Env ζ} {ℓ m d : Nat}
    {forbidden : Nat → Bool} {p : Var m → Bool} {e : KExpr} {e' : Expr ζ ℓ (m + d)}
    (hd : KExpr.Denotes E ℓ (m + d) e e')
    (hnp : e.noProj = true)
    (hav : kExprAvoidsBVars forbidden d e = true)
    (hforb : ∀ v : Var m, p v = true → forbidden (m - 1 - v.val) = true) :
    e'.avoidsVar (liftVarMaskN d p) = true :=
  kExprAvoidsBVars_denotes_aux hforb hd rfl hnp hav

private theorem kExprNoOcc_noProj_aux (pos : Nat) (e : KExpr) (d : Nat)
    (h : kExprAll (kExprNoOccAtom pos) d e = true) : e.noProj = true := by
  cases e with
  | bvar _ | sort _ | const _ _ | head _ | natLit _ _ | strLit _ _ => simp [KExpr.noProj]
  | proj _ _ _ _ => simp [kExprAll, kExprNoOccAtom] at h
  | ind _ _ _ ps is =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos ps[i] d (kExprArrAll_get h.1.2 i hi),
      kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos is[i] d (kExprArrAll_get h.2 i hi)⟩
  | ctor _ _ _ _ ps fds rs =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos ps[i] d (kExprArrAll_get h.1.1.2 i hi),
        kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos fds[i] d (kExprArrAll_get h.1.2 i hi)⟩,
      kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos rs[i] d (kExprArrAll_get h.2 i hi)⟩
  | recr _ _ _ _ ps ms mins is maj =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨⟨⟨kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos ps[i] d (kExprArrAll_get h.1.1.1.1.2 i hi),
            kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos ms[i] d (kExprArrAll_get h.1.1.1.2 i hi)⟩,
          kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos mins[i] d (kExprArrAll_get h.1.1.2 i hi)⟩,
        kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos is[i] d (kExprArrAll_get h.1.2 i hi)⟩,
      kExprNoOcc_noProj_aux pos maj d h.2⟩
  | quot _ _ α r =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoOcc_noProj_aux pos α d h.1.2, kExprNoOcc_noProj_aux pos r d h.2⟩
  | quotMk _ _ α r a =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨kExprNoOcc_noProj_aux pos α d h.1.1.2, kExprNoOcc_noProj_aux pos r d h.1.2⟩,
      kExprNoOcc_noProj_aux pos a d h.2⟩
  | quotLift _ _ _ α r β f h' a =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp [KExpr.noProj, kExprNoOcc_noProj_aux pos α d h.1.1.1.1.1.2, kExprNoOcc_noProj_aux pos r d h.1.1.1.1.2,
      kExprNoOcc_noProj_aux pos β d h.1.1.1.2, kExprNoOcc_noProj_aux pos f d h.1.1.2,
      kExprNoOcc_noProj_aux pos h' d h.1.2, kExprNoOcc_noProj_aux pos a d h.2]
  | quotInd _ _ α r β f a =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp [KExpr.noProj, kExprNoOcc_noProj_aux pos α d h.1.1.1.1.2, kExprNoOcc_noProj_aux pos r d h.1.1.1.2,
      kExprNoOcc_noProj_aux pos β d h.1.1.2, kExprNoOcc_noProj_aux pos f d h.1.2, kExprNoOcc_noProj_aux pos a d h.2]
  | app f a =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoOcc_noProj_aux pos f d h.1.2, kExprNoOcc_noProj_aux pos a d h.2⟩
  | lam t b =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoOcc_noProj_aux pos t d h.1.2, kExprNoOcc_noProj_aux pos b (d + 1) h.2⟩
  | forallE t b =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoOcc_noProj_aux pos t d h.1.2, kExprNoOcc_noProj_aux pos b (d + 1) h.2⟩
  | letE t v b =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨kExprNoOcc_noProj_aux pos t d h.1.1.2, kExprNoOcc_noProj_aux pos v d h.1.2⟩,
      kExprNoOcc_noProj_aux pos b (d + 1) h.2⟩
termination_by sizeOf e

theorem kExprNoOcc_noProj {pos : Nat} {e : KExpr} (h : kExprNoOcc pos e = true) : e.noProj = true :=
  kExprNoOcc_noProj_aux pos e 0 h

theorem kExprAvoidsFields_denotes {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {nOrd k extra : Nat} (hk : k ≤ nOrd)
    {isChild : Fin nOrd → Bool} {childFields : List Nat}
    (hcf : ∀ f : Fin nOrd, isChild f = true → f.val < k → f.val ∈ childFields)
    {e : KExpr} {e₀ : Expr ζ₀ ι.nlevels (ι.nparams + k + extra)}
    (hd : KExpr.Denotes E₀ ι.nlevels (ι.nparams + k + extra) e e₀)
    (hnp : e.noProj = true)
    (hav : kExprAvoidsFields childFields k extra e = true) :
    e₀.avoidsVar (childAvoidMask (ι := ι) isChild k extra hk) = true := by
  have hmask : liftVarMaskN extra (childAvoidMask (ι := ι) isChild k 0 hk) =
      childAvoidMask (ι := ι) isChild k extra hk := by
    funext v
    by_cases hlt : v.val < ι.nparams + k
    · rw [liftVarMaskN_lt _ v hlt]
      simp [childAvoidMask, hlt]
    · rw [liftVarMaskN_ge _ v (by omega)]
      simp [childAvoidMask, hlt]
  rw [← hmask]
  refine kExprAvoidsBVars_denotes hd hnp hav fun v hv => ?_
  simp only [childAvoidMask] at hv
  by_cases h1 : ι.nparams ≤ v.val
  · simp only [h1, ↓reduceDIte] at hv
    by_cases h2 : v.val < ι.nparams + k
    · simp only [h2, ↓reduceDIte] at hv
      have hltOrd : v.val - ι.nparams < nOrd := Nat.lt_of_lt_of_le (by omega) hk
      have hmem := hcf ⟨v.val - ι.nparams, hltOrd⟩ hv (by dsimp; omega)
      simp only [List.any_eq_true, beq_iff_eq]
      refine ⟨v.val - ι.nparams, hmem, ?_⟩
      change ι.nparams + k - 1 - v.val = k - 1 - (v.val - ι.nparams)
      omega
    · simp only [h2, ↓reduceDIte] at hv; cases hv
  · simp only [h1, ↓reduceDIte] at hv; cases hv

/-! ### Part 3: Self-uniformity (`kExprSelfUniform_denotes`) -/

private theorem expr_selfUniform_map_step {ζ₀ : Sigs} {ι : IndSig} {n : Nat} {hn : ι.nparams ≤ n}
    (e₀ : Expr ζ₀ ι.nlevels n) : (e₀.map (.step .refl)).SelfUniform hn := by
  induction e₀ with
  | var _ | sort _ | const _ _ => trivial
  | ind _ _ _ _ _ ihps ihis => exact ⟨fun p => ihps p (hn := hn), fun i => ihis i (hn := hn)⟩
  | ctor _ _ _ _ _ _ _ ihps ihfds ihrec =>
    exact ⟨trivial, fun p => ihps p (hn := hn), fun f => ihfds f (hn := hn), fun r => ihrec r (hn := hn)⟩
  | recr _ _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    exact ⟨trivial, fun p => ihps p (hn := hn), fun t => ihms t (hn := hn),
      fun t c => ihmins t c (hn := hn), fun i => ihis i (hn := hn), ihmaj (hn := hn)⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα (hn := hn), ihr (hn := hn)⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα (hn := hn), ihr (hn := hn), iha (hn := hn)⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα (hn := hn), ihr (hn := hn), ihβ (hn := hn), ihf (hn := hn), ihh (hn := hn), iha (hn := hn)⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα (hn := hn), ihr (hn := hn), ihβ (hn := hn), ihf (hn := hn), iha (hn := hn)⟩
  | app _ _ ihf iha => exact ⟨ihf (hn := hn), iha (hn := hn)⟩
  | lam _ _ iht ihb => exact ⟨iht (hn := hn), ihb (hn := by omega)⟩
  | forallE _ _ iht ihb => exact ⟨iht (hn := hn), ihb (hn := by omega)⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht (hn := hn), ihv (hn := hn), ihb (hn := by omega)⟩

private theorem kExprArrSelfUniform_get {selfPos nlevels nparams depth : Nat} {xs : Array KExpr}
    (h : kExprArrSelfUniform selfPos nlevels nparams depth xs = true) (i : Nat) (hi : i < xs.size) :
    kExprSelfUniform selfPos nlevels nparams depth xs[i] = true := by
  unfold kExprArrSelfUniform at h
  have hmem : xs[i] ∈ xs.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  generalize xs.toList = l at h hmem
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [kExprListSelfUniform, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact ih h.2 hmem'

theorem kExprSelfUniform_denotes {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {n : Nat} (hn : ι.nparams ≤ n) {e : KExpr} {e' : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (hd : KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels n e e')
    (hsu : kExprSelfUniform ζ₀.length ι.nlevels ι.nparams n e = true) :
    e'.SelfUniform hn := by
  induction hd with
  | bvar _ => trivial
  | sort _ => trivial
  | const _ _ _ => trivial
  | @head _ kh H hdH =>
    simp only [kExprSelfUniform, bne_iff_ne] at hsu
    obtain ⟨H₀, _, hHeq⟩ := khead_denotes_unstep hdH hsu
    subst hHeq
    rw [HeadSpec.term_map, ← Expr.wkClosed_map]
    exact expr_selfUniform_map_step H₀.term.wkClosed
  | @ind k pos s ι' η fls ps is rls ps' hs is' hlu hls hdls hps hdp his hdi ihps ihis =>
    unfold kExprSelfUniform at hsu
    by_cases hpEq : pos = ζ₀.length
    · subst hpEq
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsu
      obtain ⟨⟨hflsEq, hpsEq⟩, hsuIs⟩ := hsu
      simp only [Sigs.lookup, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hlu
      obtain ⟨hιEq, hηEq⟩ := hlu
      cases hιEq
      have hη : η = .here := eq_of_heq hηEq.symm
      subst hη
      refine ⟨⟨?_, ?_⟩, fun i => ihis i hn (kExprArrSelfUniform_get hsuIs i.val (his.symm ▸ i.isLt))⟩
      · funext j
        have hd1 := hdls j
        have hdj : FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (.param j) := by
          have : fls[j.val]'(hls.symm ▸ j.isLt) = .param j.val := by
            simp [hflsEq, FLevel.params]
          rw [this]; exact .param j.isLt
        rw [FLevel.denotes_unique hd1 hdj]; rfl
      · intro p
        have hdp' := hdp p
        have hpv : ps[p.val]'(hps.symm ▸ p.isLt) = .bvar (k - 1 - p.val) := by
          simp [hpsEq]
        rw [hpv] at hdp'
        generalize heq : ps' p = ep at hdp' ⊢
        cases hdp' with
        | bvar hlt =>
          congr 1; ext; dsimp; have := p.isLt; have := hn; omega
    · simp only [beq_iff_eq, hpEq, ↓reduceIte, Bool.and_eq_true] at hsu
      obtain ⟨η₀, _, rfl⟩ := sigs_lookup_snoc_unstep hlu hpEq
      exact ⟨fun p => ihps p hn (kExprArrSelfUniform_get hsu.1 p.val (hps.symm ▸ p.isLt)),
        fun i => ihis i hn (kExprArrSelfUniform_get hsu.2 i.val (his.symm ▸ i.isLt))⟩
  | ctor _ _ hlu _ _ hps _ hfds _ hrec _ ihps ihfds ihrec =>
    simp only [kExprSelfUniform, Bool.and_eq_true, bne_iff_ne] at hsu
    obtain ⟨⟨⟨hne, hsuPs⟩, hsuFds⟩, hsuRec⟩ := hsu
    obtain ⟨η₀, _, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    exact ⟨trivial,
      fun p => ihps p hn (kExprArrSelfUniform_get hsuPs p.val (hps.symm ▸ p.isLt)),
      fun f => ihfds f hn (kExprArrSelfUniform_get hsuFds f.val (hfds.symm ▸ f.isLt)),
      fun r => ihrec r hn (kExprArrSelfUniform_get hsuRec r.val (hrec.symm ▸ r.isLt))⟩
  | @recr _ _ _ ι' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlu _ _ _ _ hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    simp only [kExprSelfUniform, Bool.and_eq_true, bne_iff_ne] at hsu
    obtain ⟨⟨⟨⟨⟨hne, hsuPs⟩, hsuMs⟩, hsuMins⟩, hsuIs⟩, hsuMaj⟩ := hsu
    obtain ⟨η₀, _, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    exact ⟨trivial,
      fun p => ihps p hn (kExprArrSelfUniform_get hsuPs p.val (hps.symm ▸ p.isLt)),
      fun t => ihms t hn (kExprArrSelfUniform_get hsuMs (ι'.motiveIdx t) (hms.symm ▸ ι'.motiveIdx_lt t)),
      fun t c => ihmins t c hn (kExprArrSelfUniform_get hsuMins (ι'.minorIdx t c) (hmins.symm ▸ ι'.minorIdx_lt t c)),
      fun i => ihis i hn (kExprArrSelfUniform_get hsuIs i.val (his.symm ▸ i.isLt)),
      ihmaj hn hsuMaj⟩
  | quot _ _ _ _ ihα ihr =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihα hn hsu.1, ihr hn hsu.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihα hn hsu.1.1, ihr hn hsu.1.2, iha hn hsu.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihα hn hsu.1.1.1.1.1, ihr hn hsu.1.1.1.1.2, ihβ hn hsu.1.1.1.2,
      ihf hn hsu.1.1.2, ihh hn hsu.1.2, iha hn hsu.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihα hn hsu.1.1.1.1, ihr hn hsu.1.1.1.2, ihβ hn hsu.1.1.2, ihf hn hsu.1.2, iha hn hsu.2⟩
  | @natLit k _ num _ hlu =>
    simp only [kExprSelfUniform, bne_iff_ne] at hsu
    obtain ⟨η₀, _, rfl⟩ := sigs_lookup_snoc_unstep hlu hsu
    have hmap : (Expr.natLit (.there η₀) num : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels k) =
        (Expr.natLit η₀ num : Expr ζ₀ ι.nlevels k).map (.step .refl) := by
      simp [Head.map]
    rw [hmap]
    exact expr_selfUniform_map_step _
  | @strLit k _ str _ _ _ _ _ hN hL hC hON hOL =>
    simp only [kExprSelfUniform, Bool.and_eq_true, bne_iff_ne] at hsu
    obtain ⟨⟨⟨⟨hnN, hnL⟩, hnC⟩, hnON⟩, hnOL⟩ := hsu
    obtain ⟨ηN, _, rfl⟩ := sigs_lookup_snoc_unstep hN hnN
    obtain ⟨ηL, _, rfl⟩ := sigs_lookup_snoc_unstep hL hnL
    obtain ⟨ηC, _, rfl⟩ := sigs_lookup_snoc_unstep hC hnC
    obtain ⟨ηON, _, rfl⟩ := sigs_lookup_snoc_unstep hON hnON
    obtain ⟨ηOL, _, rfl⟩ := sigs_lookup_snoc_unstep hOL hnOL
    have hmap : (Expr.strLit (.there ηN) (.there ηL) (.there ηC) (.there ηON) (.there ηOL) str :
          Expr (ζ₀.snoc (.inductive ι)) ι.nlevels k) =
        (Expr.strLit ηN ηL ηC ηON ηOL str : Expr ζ₀ ι.nlevels k).map (.step .refl) := by
      simp only [Expr.strLit, Expr.stringOfList, Expr.map, Expr.charList_map, Head.map]
      congr 1
    rw [hmap]
    exact expr_selfUniform_map_step _
  | proj _ _ _ _ _ _ _ _ => simp [kExprSelfUniform] at hsu
  | app _ _ ihf iha =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihf hn hsu.1, iha hn hsu.2⟩
  | lam _ _ iht ihb =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨iht hn hsu.1, ihb (by omega) hsu.2⟩
  | forallE _ _ iht ihb =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨iht hn hsu.1, ihb (by omega) hsu.2⟩
  | letE _ _ _ iht ihv ihb =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨iht hn hsu.1.1, ihv hn hsu.1.2, ihb (by omega) hsu.2⟩

/-! ### Part 4: Lowering (`kExprLower_denotes`) -/

private theorem kExprArrLower_get {shift depth : Nat} {xs ys : Array KExpr}
    (h : kExprArrLower shift depth xs = some ys) :
    ∃ hsz : ys.size = xs.size, ∀ (i : Nat) (hi : i < xs.size),
      kExprLower shift depth xs[i] = some (ys[i]'(hsz.symm ▸ hi)) := by
  unfold kExprArrLower at h
  cases hl : kExprListLower shift depth xs.toList with
  | none => rw [hl] at h; cases h
  | some ysl =>
    rw [hl, Option.map_some, Option.some.injEq] at h
    subst h
    have haux : ∀ (l₁ l₂ : List KExpr), kExprListLower shift depth l₁ = some l₂ →
        ∃ hlen : l₂.length = l₁.length, ∀ (i : Nat) (hi : i < l₁.length),
          kExprLower shift depth l₁[i] = some (l₂[i]'(hlen.symm ▸ hi)) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ hl
        simp only [kExprListLower, Option.some.injEq] at hl
        subst hl
        exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | cons x xs' ih =>
        intro l₂ hl
        simp only [kExprListLower, Bind.bind, Option.bind_eq_some_iff] at hl
        obtain ⟨x', hx', l', hl', hEq⟩ := hl
        cases hEq
        obtain ⟨hlen, hget⟩ := ih l' hl'
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hx'
        | succ j => exact hget j (by simpa using hi)
    obtain ⟨hlen, hget⟩ := haux xs.toList ysl hl
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    exact hget i (by simpa using hi)

private theorem kExprLower_lift_eq {shift depth : Nat} (e : KExpr) {eBase : KExpr}
    (h : kExprLower shift depth e = some eBase) :
    eBase.lift depth shift = e := by
  have harr : ∀ {xs ys : Array KExpr},
      (∀ (i : Nat) (hi : i < xs.size), ∀ {y}, kExprLower shift depth xs[i] = some y → y.lift depth shift = xs[i]) →
      kExprArrLower shift depth xs = some ys →
      (ys.attach.map fun ⟨x, _⟩ => x.lift depth shift) = xs := by
    intro xs ys hih hxs
    obtain ⟨hsz, hget⟩ := kExprArrLower_get hxs
    apply Array.ext
    · simp [hsz]
    · intro i hi1 hi2
      simp only [Array.getElem_map, Array.getElem_attach]
      exact hih i hi2 (hget i hi2)
  cases e with
  | bvar idx =>
    simp only [kExprLower] at h
    split at h
    · rename_i hlt; cases h; simp [KExpr.lift, hlt]
    · split at h
      · cases h
      · rename_i hge hge2; cases h
        have hge' : ¬ (idx - shift < depth) := by omega
        simp only [KExpr.lift, hge', ↓reduceIte]; congr 1; omega
  | sort _ | const _ _ | head _ | natLit _ _ | strLit _ _ => cases h; simp [KExpr.lift]
  | proj _ _ _ _ => simp [kExprLower] at h
  | ind _ _ _ ps is =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps', hps', is', his', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]
    congr 1
    · exact harr (fun i hi _ h' => kExprLower_lift_eq ps[i] h') hps'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq is[i] h') his'
  | ctor _ _ _ _ ps fds rs =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps', hps', fds', hfds', rs', hrs', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]
    congr 1
    · exact harr (fun i hi _ h' => kExprLower_lift_eq ps[i] h') hps'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq fds[i] h') hfds'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq rs[i] h') hrs'
  | recr _ _ _ _ ps ms mins is maj =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps', hps', ms', hms', mins', hmins', is', his', maj', hmaj', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]
    congr 1
    · exact harr (fun i hi _ h' => kExprLower_lift_eq ps[i] h') hps'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq ms[i] h') hms'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq mins[i] h') hmins'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq is[i] h') his'
    · exact kExprLower_lift_eq maj hmaj'
  | quot _ _ α r =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨α', hα', r', hr', hEq⟩ := h; cases hEq
    simp [KExpr.lift, kExprLower_lift_eq α hα', kExprLower_lift_eq r hr']
  | quotMk _ _ α r a =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨α', hα', r', hr', a', ha', hEq⟩ := h; cases hEq
    simp [KExpr.lift, kExprLower_lift_eq α hα', kExprLower_lift_eq r hr', kExprLower_lift_eq a ha']
  | quotLift _ _ _ α r β f h' a =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨α', hα', r', hr', β', hβ', f', hf', h'', hh'', a', ha', hEq⟩ := h; cases hEq
    simp [KExpr.lift, kExprLower_lift_eq α hα', kExprLower_lift_eq r hr', kExprLower_lift_eq β hβ',
      kExprLower_lift_eq f hf', kExprLower_lift_eq h' hh'', kExprLower_lift_eq a ha']
  | quotInd _ _ α r β f a =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨α', hα', r', hr', β', hβ', f', hf', a', ha', hEq⟩ := h; cases hEq
    simp [KExpr.lift, kExprLower_lift_eq α hα', kExprLower_lift_eq r hr', kExprLower_lift_eq β hβ',
      kExprLower_lift_eq f hf', kExprLower_lift_eq a ha']
  | app f a =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨f', hf', a', ha', hEq⟩ := h; cases hEq
    simp [KExpr.lift, kExprLower_lift_eq f hf', kExprLower_lift_eq a ha']
  | lam t b =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨t', ht', b', hb', hEq⟩ := h; cases hEq
    simp [KExpr.lift, kExprLower_lift_eq t ht', kExprLower_lift_eq b hb']
  | forallE t b =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨t', ht', b', hb', hEq⟩ := h; cases hEq
    simp [KExpr.lift, kExprLower_lift_eq t ht', kExprLower_lift_eq b hb']
  | letE t v b =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨t', ht', v', hv', b', hb', hEq⟩ := h; cases hEq
    simp [KExpr.lift, kExprLower_lift_eq t ht', kExprLower_lift_eq v hv', kExprLower_lift_eq b hb']
termination_by sizeOf e

/-- If `e` denotes `e'` (with no `.proj`), `eBase` denotes `e₀`, and `kExprLower shift 0 e = some eBase`,
then `e' = e₀.wkN shift`. -/
theorem kExprLower0_denotes_eq {ζ : Sigs} {E : Env ζ} {ℓ n shift : Nat}
    {e eBase : KExpr} {e' : Expr ζ ℓ (n + shift)} {e₀ : Expr ζ ℓ n}
    (hd : KExpr.Denotes E ℓ (n + shift) e e')
    (hnp : e.noProj = true)
    (hd₀ : KExpr.Denotes E ℓ n eBase e₀)
    (hlow : kExprLower shift 0 e = some eBase) :
    e' = e₀.wkN shift := by
  have hlift : eBase.lift 0 shift = e := kExprLower_lift_eq e hlow
  have hdLift : KExpr.Denotes E ℓ (n + shift) e (e₀.wkN shift) :=
    hlift ▸ KExpr.lift0_denotes (d := shift) hd₀
  exact KExpr.Denotes.unique_of_noProj hnp hd hdLift

/-! ### Part 5: `PosState.Denotes`, substitution helpers, and context builders -/

structure PosState.Denotes {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (st : PosState) (st' : NestedState E₀ I) : Prop where
  lookup : ζ₀.lookup st.cPos = some ⟨.inductive st'.sig, st'.head⟩
  sortEq : st.sort = st'.sort.val
  levelsSize : st.levels.size = st'.sig.nlevels
  levels : ∀ j : Fin st'.sig.nlevels, ∃ rl : RawLevel ι.nlevels,
    FLevel.Denotes (st.levels[j.val]'(levelsSize.symm ▸ j.isLt)) rl ∧ ⟦rl⟧ = st'.levels j
  paramsSize : st.params.size = st'.sig.nparams
  params : ∀ q : Fin st'.sig.nparams,
    KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels ι.nparams
      (st.params[q.val]'(paramsSize.symm ▸ q.isLt)) (st'.params q)

private theorem subst_liftN_left {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) (k : Nat) (p : Fin m) :
    Subst.liftN σ k (p.castAdd k) = (σ p).wkN k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (σ.liftN k).lift (p.castAdd k).castSucc = ((σ p).wkN k).wk
    rw [Subst.lift_castSucc, ih]

private theorem subst_liftN_right {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) (k : Nat) (q : Fin k) :
    Subst.liftN σ k (Fin.natAdd m q) = .var (Fin.natAdd n q) := by
  induction k with
  | zero => exact q.elim0
  | succ k ih =>
    cases q using Fin.lastCases with
    | last =>
      have h1 : Fin.natAdd m (Fin.last k) = Fin.last (m + k) := by ext; simp
      have h2 : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := by ext; simp
      rw [h1, h2, Subst.liftN_last]
    | cast w =>
      have h1 : Fin.natAdd m w.castSucc = (Fin.natAdd m w).castSucc := by ext; simp
      have h2 : Fin.natAdd n w.castSucc = (Fin.natAdd n w).castSucc := by ext; simp
      rw [h1, h2, Subst.liftN, Subst.lift_castSucc, ih w]
      simp [Expr.wk, Expr.wkFrom, Ren.wkFrom]

private theorem expr_wkN_var {ζ : Sigs} {ℓ n : Nat} (v : Var n) (k : Nat) :
    (Expr.var v : Expr ζ ℓ n).wkN k = .var (v.castAdd k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((Expr.var v : Expr ζ ℓ n).wkN k).wk = .var (v.castAdd (k + 1))
    rw [ih]
    have hlt : (v.castAdd k).val < n + k := (v.castAdd k).isLt
    simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, hlt, ↓reduceDIte]
    congr 1

private theorem expr_wk_cast {ζ : Sigs} {ℓ a b : Nat} (h : a = b) (e : Expr ζ ℓ a) :
    (cast (congrArg (Expr ζ ℓ) h) e).wk = cast (congrArg (Expr ζ ℓ) (congrArg (· + 1) h)) e.wk := by
  subst h; rfl

private theorem expr_wkN_wkN {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) (k₁ k₂ : Nat) :
    (e.wkN k₁).wkN k₂ = cast (congrArg (Expr ζ ℓ) (Nat.add_assoc n k₁ k₂).symm) (e.wkN (k₁ + k₂)) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    change ((e.wkN k₁).wkN k₂).wk = cast (congrArg (Expr ζ ℓ) (Nat.add_assoc n k₁ (k₂ + 1)).symm) ((e.wkN (k₁ + k₂)).wk)
    rw [ih]
    exact expr_wk_cast (Nat.add_assoc n k₁ k₂).symm (e.wkN (k₁ + k₂))

private theorem kexpr_denotes_cast {ζ : Sigs} {E : Env ζ} {ℓ k₁ k₂ : Nat} (hk : k₁ = k₂)
    {ke : KExpr} {e : Expr ζ ℓ k₁} (h : KExpr.Denotes E ℓ k₁ ke e) :
    KExpr.Denotes E ℓ k₂ ke (cast (congrArg (Expr ζ ℓ) hk) e) := by
  subst hk; exact h

theorem PosState.Denotes.unique {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st : PosState} {st₁ st₂ : NestedState E₀ I}
    (h₁ : PosState.Denotes E₀ I st st₁) (h₂ : PosState.Denotes E₀ I st st₂)
    (hnp : ∀ q (hq : q < st.params.size), st.params[q].noProj = true) :
    st₁ = st₂ := by
  cases st₁ with | mk sig₁ head₁ sort₁ levels₁ params₁ =>
  cases st₂ with | mk sig₂ head₂ sort₂ levels₂ params₂ =>
  have hlu := Option.some.inj (h₁.lookup.symm.trans h₂.lookup)
  obtain ⟨hsig, hhead⟩ := Sigma.mk.inj hlu
  cases hsig
  have hhead' := eq_of_heq hhead
  subst hhead'
  have hsort : sort₁ = sort₂ := Fin.ext (h₁.sortEq.symm.trans h₂.sortEq)
  subst hsort
  have hlv : levels₁ = levels₂ := funext fun j => by
    obtain ⟨r₁, hr₁, heq₁⟩ := h₁.levels j
    obtain ⟨r₂, hr₂, heq₂⟩ := h₂.levels j
    change ⟦r₁⟧ = levels₁ j at heq₁
    change ⟦r₂⟧ = levels₂ j at heq₂
    rw [← heq₁, ← heq₂]
    exact congrArg Quotient.mk' (FLevel.denotes_unique hr₁ hr₂)
  have hps : params₁ = params₂ := funext fun q =>
    KExpr.Denotes.unique_of_noProj (hnp q.val (h₁.paramsSize.symm ▸ q.isLt)) (h₁.params q) (h₂.params q)
  subst hlv; subst hps; rfl

theorem PosState.Denotes.substParams {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st : PosState} {st' : NestedState E₀ I} (hst : PosState.Denotes E₀ I st st')
    {k : Nat} {e : KExpr} {e₀ : Expr ζ₀ st'.sig.nlevels (st'.sig.nparams + k)}
    (he : KExpr.Denotes E₀ st'.sig.nlevels (st'.sig.nparams + k) e e₀) :
    KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k)
      (e.instSubst st.levels (st.params.map (·.lift 0 k) ++ Array.ofFn (fun q : Fin k => KExpr.bvar (k - 1 - q.val))) 0)
      (st'.substParams e₀) := by
  let rls : Fin st'.sig.nlevels → RawLevel ι.nlevels := fun j => (hst.levels j).choose
  have hrls : ∀ j, FLevel.Denotes (st.levels[j.val]'(hst.levelsSize.symm ▸ j.isLt)) (rls j) :=
    fun j => (hst.levels j).choose_spec.1
  have hrlsEq : (fun j => (⟦rls j⟧ : Level ι.nlevels)) = st'.levels :=
    funext fun j => (hst.levels j).choose_spec.2
  let sub := st.params.map (·.lift 0 k) ++ Array.ofFn (fun q : Fin k => KExpr.bvar (k - 1 - q.val))
  have hsubSz : sub.size = st'.sig.nparams + k := by simp [sub, hst.paramsSize]
  have hsubDen : ∀ i : Fin (st'.sig.nparams + k),
      KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k)
        (sub[i.val]'(hsubSz.symm ▸ i.isLt)) (Subst.liftN st'.params k i) := by
    intro i
    cases i using Fin.addCases with
    | left p =>
      have hget : sub[(p.castAdd k).val]'(hsubSz.symm ▸ (p.castAdd k).isLt) =
          (st.params[p.val]'(hst.paramsSize.symm ▸ p.isLt)).lift 0 k := by
        simp [sub, hst.paramsSize, p.isLt]
      rw [hget, subst_liftN_left]
      exact KExpr.lift0_denotes (d := k) (hst.params p)
    | right q =>
      have hget : sub[(Fin.natAdd st'.sig.nparams q).val]'(hsubSz.symm ▸ (Fin.natAdd st'.sig.nparams q).isLt) =
          .bvar (k - 1 - q.val) := by
        simp [sub, hst.paramsSize]
      rw [hget, subst_liftN_right]
      have hb := KExpr.Denotes.bvar (E := E₀.snoc (.inductive I)) (ℓ := ι.nlevels) (k := ι.nparams + k)
        (idx := k - 1 - q.val) (by omega)
      have hidx : (⟨ι.nparams + k - 1 - (k - 1 - q.val), by omega⟩ : Var (ι.nparams + k)) = Fin.natAdd ι.nparams q := by
        ext; simp; omega
      simpa [hidx] using hb
  have h := KExpr.instSubst0_denotes hst.levelsSize hrls hsubSz hsubDen (he.map (.step .refl))
  rw [hrlsEq] at h
  exact h

theorem PosState.Denotes.substParams₂ {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st : PosState} {st' : NestedState E₀ I} (hst : PosState.Denotes E₀ I st st')
    {k₁ k₂ : Nat} {e : KExpr} {e₀ : Expr ζ₀ st'.sig.nlevels (st'.sig.nparams + k₁ + k₂)}
    (he : KExpr.Denotes E₀ st'.sig.nlevels (st'.sig.nparams + k₁ + k₂) e e₀) :
    KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k₁ + k₂)
      (e.instSubst st.levels
        (st.params.map (·.lift 0 (k₁ + k₂)) ++
          Array.ofFn (fun q : Fin (k₁ + k₂) => KExpr.bvar (k₁ + k₂ - 1 - q.val))) 0)
      (st'.substParams₂ e₀) := by
  let rls : Fin st'.sig.nlevels → RawLevel ι.nlevels := fun j => (hst.levels j).choose
  have hrls : ∀ j, FLevel.Denotes (st.levels[j.val]'(hst.levelsSize.symm ▸ j.isLt)) (rls j) :=
    fun j => (hst.levels j).choose_spec.1
  have hrlsEq : (fun j => (⟦rls j⟧ : Level ι.nlevels)) = st'.levels :=
    funext fun j => (hst.levels j).choose_spec.2
  let sub := st.params.map (·.lift 0 (k₁ + k₂)) ++
    Array.ofFn (fun q : Fin (k₁ + k₂) => KExpr.bvar (k₁ + k₂ - 1 - q.val))
  have hsubSz : sub.size = st'.sig.nparams + k₁ + k₂ := by simp [sub, hst.paramsSize, Nat.add_assoc]
  have hsubDen : ∀ i : Fin (st'.sig.nparams + k₁ + k₂),
      KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k₁ + k₂)
        (sub[i.val]'(hsubSz.symm ▸ i.isLt)) (Subst.liftN (Subst.liftN st'.params k₁) k₂ i) := by
    intro i
    cases i using Fin.addCases with
    | left u =>
      cases u using Fin.addCases with
      | left p =>
        have hget : sub[((p.castAdd k₁).castAdd k₂).val]'(hsubSz.symm ▸ ((p.castAdd k₁).castAdd k₂).isLt) =
            (st.params[p.val]'(hst.paramsSize.symm ▸ p.isLt)).lift 0 (k₁ + k₂) := by
          simp [sub, hst.paramsSize, p.isLt]
        rw [hget, subst_liftN_left, subst_liftN_left, expr_wkN_wkN]
        exact kexpr_denotes_cast (Nat.add_assoc ι.nparams k₁ k₂).symm (KExpr.lift0_denotes (d := k₁ + k₂) (hst.params p))
      | right q₁ =>
        have hget : sub[((Fin.natAdd st'.sig.nparams q₁).castAdd k₂).val]'(hsubSz.symm ▸ ((Fin.natAdd st'.sig.nparams q₁).castAdd k₂).isLt) =
            .bvar (k₁ + k₂ - 1 - q₁.val) := by
          simp [sub, hst.paramsSize]
        rw [hget, subst_liftN_left, subst_liftN_right, expr_wkN_var]
        have hb := KExpr.Denotes.bvar (E := E₀.snoc (.inductive I)) (ℓ := ι.nlevels) (k := ι.nparams + k₁ + k₂)
          (idx := k₁ + k₂ - 1 - q₁.val) (by omega)
        have hidx : (⟨ι.nparams + k₁ + k₂ - 1 - (k₁ + k₂ - 1 - q₁.val), by omega⟩ : Var (ι.nparams + k₁ + k₂)) =
            (Fin.natAdd ι.nparams q₁).castAdd k₂ := by
          ext; simp; omega
        simpa [hidx] using hb
    | right q₂ =>
      have hget : sub[(Fin.natAdd (st'.sig.nparams + k₁) q₂).val]'(hsubSz.symm ▸ (Fin.natAdd (st'.sig.nparams + k₁) q₂).isLt) =
          .bvar (k₁ + k₂ - 1 - (k₁ + q₂.val)) := by
        simp only [sub, Fin.val_natAdd]
        rw [Array.getElem_append_right (by simp [hst.paramsSize]; omega)]
        simp [hst.paramsSize]; omega
      rw [hget, subst_liftN_right]
      have hb := KExpr.Denotes.bvar (E := E₀.snoc (.inductive I)) (ℓ := ι.nlevels) (k := ι.nparams + k₁ + k₂)
        (idx := k₁ + k₂ - 1 - (k₁ + q₂.val)) (by omega)
      have hidx : (⟨ι.nparams + k₁ + k₂ - 1 - (k₁ + k₂ - 1 - (k₁ + q₂.val)), by omega⟩ : Var (ι.nparams + k₁ + k₂)) =
          Fin.natAdd (ι.nparams + k₁) q₂ := by
        ext; simp; omega
      simpa [hidx] using hb
  have h := KExpr.instSubst0_denotes hst.levelsSize hrls hsubSz hsubDen (he.map (.step .refl))
  rw [hrlsEq] at h
  exact h

/-! ### Part 6: Context prefix helpers for `idxCtx` and `ctorOrdCtx` -/

private theorem ctx_takePrefix_snoc {ζ : Sigs} {ℓ a b : Nat} (Δ : Ctx ζ ℓ a b)
    (k : Nat) (hk : a + (k + 1) ≤ b) :
    Ctx.takePrefix Δ (k + 1) hk =
      (Ctx.takePrefix Δ k (by omega)).snoc (Δ.entry (by omega) (by omega)) := by
  induction Δ with
  | nil => omega
  | @snoc b' Δ' t ih =>
    by_cases h1 : a + (k + 1) = b' + 1
    · have hk' : a + k = b' := by omega
      have hne : a + k ≠ b' + 1 := by omega
      have hstep : Ctx.takePrefix (Δ'.snoc t) k (by omega) = Ctx.takePrefix Δ' k (by omega) := by
        rw [Ctx.takePrefix]; simp only [hne, ↓reduceDIte]
      have hstep1 : Ctx.takePrefix (Δ'.snoc t) (k + 1) hk = h1.symm ▸ Δ'.snoc t := by
        rw [Ctx.takePrefix]; simp only [h1, ↓reduceDIte]
      have hstep0 : Ctx.takePrefix Δ' k (by omega) = hk'.symm ▸ Δ' := by
        rw [Ctx.takePrefix]; simp only [hk', ↓reduceDIte]
      rw [hstep1, hstep, hstep0]
      subst hk'
      simp [Ctx.entry_snoc_self]
    · have hne : a + k ≠ b' + 1 := by omega
      have hstep1 : Ctx.takePrefix (Δ'.snoc t) (k + 1) hk = Ctx.takePrefix Δ' (k + 1) (by omega) := by
        rw [Ctx.takePrefix]; simp only [h1, ↓reduceDIte]
      have hstep0 : Ctx.takePrefix (Δ'.snoc t) k (by omega) = Ctx.takePrefix Δ' k (by omega) := by
        rw [Ctx.takePrefix]; simp only [hne, ↓reduceDIte]
      rw [hstep1, hstep0, Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
      exact ih (by omega)

private theorem idxCtx_zero {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st' : NestedState E₀ I) :
    st'.idxCtx 0 (Nat.zero_le _) = I.params.map (.step .refl) := by
  dsimp only [NestedState.idxCtx]
  have h0 : ∀ {b : Nat} (Δ : Ctx ζ₀ st'.sig.nlevels st'.sig.nparams b)
      (h : st'.sig.nparams + 0 ≤ b), Ctx.takePrefix Δ 0 h = .nil := by
    intro b Δ
    induction Δ with
    | nil => intro _; rw [Ctx.takePrefix]; simp
    | @snoc b' Δ' _ ih =>
      intro h
      have hne : st'.sig.nparams + 0 ≠ b' + 1 := by have := Δ'.le; omega
      rw [Ctx.takePrefix]; simp only [hne, ↓reduceDIte]
      exact ih (by have := Δ'.le; omega)
  rw [h0]; rfl

private theorem idxCtx_snoc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st' : NestedState E₀ I) (i : Nat) (hi : i < st'.sig.nindices st'.sort) :
    st'.idxCtx (i + 1) hi =
      (st'.idxCtx i (Nat.le_of_lt hi)).snoc
        (st'.substParams (((E₀.get st'.head).block.indices st'.sort).proj ⟨i, hi⟩)) := by
  dsimp only [NestedState.idxCtx]
  rw [ctx_takePrefix_snoc _ i (Nat.add_le_add_left hi _)]
  simp only [Ctx.map, Ctx.proj_eq_entry, NestedState.substParams]
  rfl

private theorem ctorOrdCtx_zero {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st' : NestedState E₀ I) (c : Fin (st'.sig.nctors st'.sort)) :
    st'.ctorOrdCtx c 0 (Nat.zero_le _) = I.params.map (.step .refl) := rfl

private theorem ctorOrdCtx_snoc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st' : NestedState E₀ I) (c : Fin (st'.sig.nctors st'.sort))
    (f : Nat) (hf : f < (st'.sig.ctors st'.sort c).nfields) :
    st'.ctorOrdCtx c (f + 1) hf =
      (st'.ctorOrdCtx c f (Nat.le_of_lt hf)).snoc
        (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary ⟨f, hf⟩).type) := rfl

private theorem ctx_pi_cons {ζ : Sigs} {ℓ a b : Nat}
    (dom : Expr ζ ℓ a) (Δ : Ctx ζ ℓ (a + 1) b) (body : Expr ζ ℓ b) :
    Ctx.pi body (((Ctx.nil.snoc dom) ++ Δ)) = .forallE dom (Ctx.pi body Δ) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih => exact ih (.forallE t body)

private theorem ctx_append_snoc_assoc {ζ : Sigs} {ℓ a b c : Nat}
    (Γ : Ctx ζ ℓ a b) (dom : Expr ζ ℓ b) (Δ : Ctx ζ ℓ (b + 1) c) :
    (Γ.snoc dom) ++ Δ = Γ ++ ((Ctx.nil.snoc dom) ++ Δ) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih => exact congrArg (·.snoc t) ih

private theorem teleWFNoRec_cons {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {a b : Nat} {P : Level ι.nlevels → Prop}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 a}
    {dom : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels a}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels (a + 1) b}
    (hdom : ∃ u, P u ∧ DefeqNoRec E₀ I Γ dom dom (.sort u))
    (hΔ : TeleWFNoRec E₀ I P (Γ.snoc dom) Δ) :
    TeleWFNoRec E₀ I P Γ ((Ctx.nil.snoc dom) ++ Δ) := by
  induction hΔ with
  | nil => exact .snoc .nil hdom
  | @snoc b' Δ' A _ ht ih =>
    obtain ⟨u, hu, hdef⟩ := ht
    refine .snoc ih ⟨u, hu, ?_⟩
    have hEq := ctx_append_snoc_assoc Γ dom Δ'
    change DefeqNoRec E₀ I (Γ ++ ((Ctx.nil.snoc dom) ++ Δ')) A A (.sort u)
    rw [← hEq]
    exact hdef

private theorem ctx_proj_cons_zero {ζ : Sigs} {ℓ a k : Nat}
    (dom : Expr ζ ℓ a) (Δ : Ctx ζ ℓ (a + 1) (a + (k + 1))) :
    ((Ctx.nil.snoc dom) ++ Δ).proj ⟨0, Nat.zero_lt_succ k⟩ = dom := by
  have h1 : ∀ {m : Nat} (Δ' : Ctx ζ ℓ (a + 1) m) (hm : a < m),
      ((Ctx.nil.snoc dom) ++ Δ').entry (by omega) hm = dom := by
    intro m Δ'
    induction Δ' with
    | nil => intro _; exact Ctx.entry_snoc_self Ctx.nil dom le_rfl (Nat.lt_succ_self a)
    | @snoc b' Δ' t ih =>
      intro hm
      have hlt : a < b' := by have := Δ'.le; omega
      change (((Ctx.nil.snoc dom) ++ Δ').snoc t).entry (by omega) hm = dom
      rw [Ctx.entry_snoc_of_lt _ _ _ _ hlt]
      exact ih hlt
  rw [Ctx.proj_eq_entry]
  exact h1 Δ (by omega)

private theorem ctx_entry_snoc_eq {ζ : Sigs} {ℓ a b' m : Nat} (Δ' : Ctx ζ ℓ a b') (t : Expr ζ ℓ b')
    (hb : a ≤ m) (hmb : m = b') (hp : m < b' + 1) :
    Ctx.entry (Δ'.snoc t) hb hp = cast (congrArg (Expr ζ ℓ) hmb.symm) t := by
  subst hmb; exact Ctx.entry_snoc_self Δ' t hb hp

private theorem ctx_proj_cons_succ {ζ : Sigs} {ℓ a k : Nat}
    (dom : Expr ζ ℓ a) (Δ : Ctx ζ ℓ (a + 1) (a + (k + 1))) (j : Fin k) :
    ((Ctx.nil.snoc dom) ++ Δ).proj ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
      cast (congrArg (Expr ζ ℓ) (show a + 1 + j.val = a + (j.val + 1) by omega))
        ((cast (congrArg (Ctx ζ ℓ (a + 1)) (show a + (k + 1) = a + 1 + k by omega)) Δ : Ctx ζ ℓ (a + 1) (a + 1 + k)).proj j) := by
  have h1 : ∀ {m : Nat} (Δ' : Ctx ζ ℓ (a + 1) m) (hjm : a + 1 + j.val < m),
      ((Ctx.nil.snoc dom) ++ Δ').entry (by omega) (by omega) =
        cast (congrArg (Expr ζ ℓ) (show a + 1 + j.val = a + (j.val + 1) by omega)) (Δ'.entry (by omega) hjm) := by
    intro m Δ'
    induction Δ' with
    | nil => intro hjm; omega
    | @snoc b' Δ' t ih =>
      intro hjm
      by_cases hlast : a + 1 + j.val = b'
      · have h2 : a + (j.val + 1) = b' := by omega
        subst h2
        change (((Ctx.nil.snoc dom) ++ Δ').snoc t).entry _ _ = _
        rw [Ctx.entry_snoc_self, ctx_entry_snoc_eq Δ' t (by omega) (by omega) hjm, cast_cast, cast_eq]
      · have hlt1 : a + (j.val + 1) < b' := by omega
        have hlt2 : a + 1 + j.val < b' := by omega
        change (((Ctx.nil.snoc dom) ++ Δ').snoc t).entry _ _ = _
        rw [Ctx.entry_snoc_of_lt _ _ _ _ hlt1, Ctx.entry_snoc_of_lt _ _ _ _ hlt2]
        exact ih hlt2
  rw [Ctx.proj_eq_entry, Ctx.proj_eq_entry]
  have hcast : ∀ {m : Nat} (hm : m = a + 1 + k) (Δ' : Ctx ζ ℓ (a + 1) m) (hjm : a + 1 + j.val < m),
      (cast (congrArg (Ctx ζ ℓ (a + 1)) hm) Δ' : Ctx ζ ℓ (a + 1) (a + 1 + k)).entry (by omega) (by omega) =
      Δ'.entry (by omega) hjm := by
    intro m hm Δ' hjm; subst hm; rfl
  have hjm : a + 1 + j.val < a + (k + 1) := by have := j.isLt; omega
  rw [hcast (by omega) Δ hjm]
  exact h1 Δ hjm

/-! ### Part 7: Soundness of `checkPosIdxDomains`, `checkPosFieldType`, `checkPosOrdFields`, `checkPosStateIn`, and `checkNestedConsistency` -/

private theorem takePrefix_self {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.takePrefix Δ k (le_refl _) = Δ := by
  unfold Ctx.takePrefix
  rw [dite_eq_left rfl]

private theorem takePrefix_snoc_le {ζ : Sigs} {ℓ a b k : Nat} (Δ : Ctx ζ ℓ a b) (t : Expr ζ ℓ b)
    (hk : a + k ≤ b) :
    Ctx.takePrefix (Δ.snoc t) k (Nat.le_succ_of_le hk) = Ctx.takePrefix Δ k hk := by
  conv_lhs => unfold Ctx.takePrefix; rw [dite_eq_right (by omega)]

private theorem teleWF_proj_type {ζ : Sigs} {E : Env ζ} {ℓ a k : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + k)}
    (hΔ : TeleWF E P Γ Δ) (i : Fin k) :
    ∃ u : Level ℓ, E[Γ ++ Ctx.takePrefix Δ i.val (Nat.add_le_add_left (Nat.le_of_lt i.isLt) a)] ⊢ Δ.proj i : .sort u := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases Δ with
    | snoc Δ' t =>
      cases hΔ with
      | snoc hΔ' ht =>
        cases i using Fin.lastCases with
        | last =>
          obtain ⟨u, _, htu⟩ := ht
          refine ⟨u, ?_⟩
          have htake : Ctx.takePrefix (Δ'.snoc t) k (Nat.add_le_add_left (Nat.le_of_lt (Fin.last k).isLt) a) = Δ' := by
            rw [takePrefix_snoc_le Δ' t (le_refl (a + k)), takePrefix_self Δ']
          simpa [Ctx.proj, htake] using htu
        | cast j =>
          have htake : Ctx.takePrefix (Δ'.snoc t) j.castSucc.val (Nat.add_le_add_left (Nat.le_of_lt j.castSucc.isLt) a) =
              Ctx.takePrefix Δ' j.val (Nat.add_le_add_left (Nat.le_of_lt j.isLt) a) :=
            takePrefix_snoc_le Δ' t (Nat.add_le_add_left (Nat.le_of_lt j.isLt) a)
          rw [htake]
          simpa [Ctx.proj] using ih hΔ' j

private theorem nestedState_paramsSubstEq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st' : NestedState E₀ I}
    (hparamsDefeq : ∀ q : Fin st'.sig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
        (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q)) :
    SubstEqR (E₀.snoc (.inductive I)) .noRec
      (((E₀.get st'.head).block.params.map (.step .refl)){st'.levels})
      (I.params.map (.step .refl)) st'.params st'.params := by
  intro q
  have h := hparamsDefeq q
  have hblk : ((E₀.snoc (.inductive I)).get (.there st'.head)).block =
      (E₀.get st'.head).block.map (.step .refl) :=
    Entry.block_map (E₀.get st'.head) (.step .refl)
  rw [hblk, ← Inductive.paramType_eq_get_subst, Ctx.get_instL] at h
  exact h

private theorem nestedState_liftN_substEq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st' : NestedState E₀ I}
    (hσ : SubstEqR (E₀.snoc (.inductive I)) .noRec
      (((E₀.get st'.head).block.params.map (.step (sig := .inductive ι) .refl)){st'.levels})
      (I.params.map (.step (sig := .inductive ι) .refl)) st'.params st'.params)
    {k : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels st'.sig.nparams (st'.sig.nparams + k))
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec
      ((I.params.map (.step (sig := .inductive ι) .refl)) ++ Ctx.substN st'.params k Δ)) :
    SubstEqR (E₀.snoc (.inductive I)) .noRec
      ((((E₀.get st'.head).block.params.map (.step (sig := .inductive ι) .refl)){st'.levels}) ++ Δ)
      ((I.params.map (.step (sig := .inductive ι) .refl)) ++ Ctx.substN st'.params k Δ)
      (Subst.liftN st'.params k) (Subst.liftN st'.params k) := by
  induction Δ using Tele.addInduction with
  | nil => simpa [Ctx.substN, Subst.liftN] using hσ
  | snoc k Δ' t ih =>
    simp only [Ctx.substN] at hΓ ⊢
    have hvar := hΓ.var (Fin.last _)
    cases hΓ with | snoc hΓ' _ =>
    have hprev := ih hΓ'
    intro v
    cases v using Fin.lastCases with
    | last =>
      simpa [Subst.liftN, Subst.lift, Ctx.get_last] using hvar
    | cast v =>
      simpa [Subst.liftN, Subst.lift] using (hprev v).wk (t.subst (Subst.liftN st'.params k))

private theorem nestedState_idx_self_defeq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (hE₀ : EnvWF E₀) {st' : NestedState E₀ I}
    (hparamsDefeq : ∀ q : Fin st'.sig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
        (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q))
    {i : Fin (st'.sig.nindices st'.sort)}
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.idxCtx i.val (Nat.le_of_lt i.isLt))) :
    ∃ u : Level ι.nlevels,
      DefeqNoRec E₀ I (st'.idxCtx i.val (Nat.le_of_lt i.isLt))
        (st'.substParams (((E₀.get st'.head).block.indices st'.sort).proj i))
        (st'.substParams (((E₀.get st'.head).block.indices st'.sort).proj i))
        (.sort u) := by
  obtain ⟨ζ_a, E_a, I_a, pre_a, hpre_a, _, hBa⟩ := hE₀.inductiveWF st'.head
  have hblk : (E₀.get st'.head).block = (I_a.map (.step .refl)).map pre_a.sigs := by
    have h1 := congrArg Entry.block (Env.get_map pre_a (Head.here (sig := .inductive st'.sig)))
    rw [← hpre_a, Entry.block_map] at h1
    exact h1
  have hidxWF : TeleWF E₀ (fun _ => True) (E₀.get st'.head).block.params
      ((E₀.get st'.head).block.indices st'.sort) := by
    rw [hblk]
    exact ((hBa.indices st'.sort).map (E₂ := E_a.snoc (.inductive I_a)) (.step .refl)).map pre_a
  obtain ⟨u, hu⟩ := teleWF_proj_type hidxWF i
  have hnoRec : DefeqNoRec E₀ I
      (((E₀.get st'.head).block.params ++
        Ctx.takePrefix ((E₀.get st'.head).block.indices st'.sort) i.val
          (Nat.add_le_add_left (Nat.le_of_lt i.isLt) _)).map (.step .refl))
      ((((E₀.get st'.head).block.indices st'.sort).proj i).map (.step .refl))
      ((((E₀.get st'.head).block.indices st'.sort).proj i).map (.step .refl))
      (.sort u) :=
    DefeqR.map (E₂ := E₀.snoc (.inductive I)) (K₂ := .noRec) (.step .refl) (fun _ _ _ => trivial) hu
  have hinst := hnoRec.instLevel st'.levels
  rw [Ctx.map_append, Ctx.instL_append] at hinst
  have hsub := nestedState_liftN_substEq (nestedState_paramsSubstEq hparamsDefeq)
    ((Ctx.takePrefix ((E₀.get st'.head).block.indices st'.sort) i.val
      (Nat.add_le_add_left (Nat.le_of_lt i.isLt) _)).map (.step .refl)){st'.levels}
    hΓ
  exact ⟨u{st'.levels}, hinst.substitution hsub⟩

private theorem nestedState_ord_self_defeq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (hE₀ : EnvWF E₀) {st' : NestedState E₀ I}
    (hparamsDefeq : ∀ q : Fin st'.sig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
        (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q))
    (c : Fin (st'.sig.nctors st'.sort)) {f : Fin (st'.sig.ctors st'.sort c).nfields}
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))) :
    ∃ u : Level ι.nlevels,
      DefeqNoRec E₀ I (st'.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
        (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type)
        (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type)
        (.sort u) := by
  obtain ⟨ζ_a, E_a, I_a, pre_a, hpre_a, _, hBa⟩ := hE₀.inductiveWF st'.head
  have hblk : (E₀.get st'.head).block = (I_a.map (.step .refl)).map pre_a.sigs := by
    have h1 := congrArg Entry.block (Env.get_map pre_a (Head.here (sig := .inductive st'.sig)))
    rw [← hpre_a, Entry.block_map] at h1
    exact h1
  obtain ⟨u, hfld⟩ := ((hBa.ctors st'.sort c).ordinary f).type
  have hfld0 : E₀[(E₀.get st'.head).block.params ++
      ((E₀.get st'.head).block.ctors st'.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)] ⊢
      (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type : .sort u := by
    rw [hblk]
    have hm := Defeq.map pre_a (Defeq.map (E₂ := E_a.snoc (.inductive I_a)) (.step .refl) hfld)
    rw [Ctx.map_append, Ctx.map_append] at hm
    have hsigs : (Env.Prefix.step (E₁ := E_a) (entry := .inductive I_a) .refl).sigs =
        Sigs.Prefix.step (sig := .inductive st'.sig) .refl := rfl
    rw [hsigs] at hm
    simpa [Inductive.map, Ctor.map, Field.map, Ctor.ordinaryTeleAux_map] using hm
  have hnoRec : DefeqNoRec E₀ I
      (((E₀.get st'.head).block.params ++
        ((E₀.get st'.head).block.ctors st'.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)).map (.step .refl))
      ((((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type.map (.step .refl))
      ((((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type.map (.step .refl))
      (.sort u) :=
    DefeqR.map (E₂ := E₀.snoc (.inductive I)) (K₂ := .noRec) (.step .refl) (fun _ _ _ => trivial) hfld0
  have hinst := hnoRec.instLevel st'.levels
  rw [Ctx.map_append, Ctx.instL_append] at hinst
  have hsub := nestedState_liftN_substEq (nestedState_paramsSubstEq hparamsDefeq)
    ((((E₀.get st'.head).block.ctors st'.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)).map (.step .refl)){st'.levels}
    hΓ
  exact ⟨u{st'.levels}, hinst.substitution hsub⟩

/-- Soundness of `checkPosIdxDomains`: given `EnvWF E₀`, `KEnv.Denotes kE₀ E₀`, header/state
denotations, well-formed outer parameter context, typed state parameters, and index-telescope
denotation, acceptance yields a `TypeEqNoRec`-convertible predecessor representative for every
specialized index domain. -/
private theorem checkPosIdxDomains_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {kE₀ : KEnv} {kI : KInductive} {fuel : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (hHdr : KIndHeader.Denotes E₀ kI I)
    (hIParamsWF : CtxWFR (E₀.snoc (.inductive I)) .noRec (I.params.map (.step .refl)))
    {st : PosState} {st' : NestedState E₀ I} (hst : PosState.Denotes E₀ I st st')
    (hparamsDefeq : ∀ q : Fin st'.sig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
        (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q))
    {idxTele : Array KExpr}
    (hidxDen : KTele.Denotes E₀ st'.sig.nlevels st'.sig.nparams (st'.sig.nparams + st'.sig.nindices st'.sort)
      idxTele ((E₀.get st'.head).block.indices st'.sort))
    (h : checkPosIdxDomains fuel kE₀ kI st idxTele = .ok ()) :
    ∀ i : Fin (st'.sig.nindices st'.sort),
      ∃ dom₀ : Expr ζ₀ ι.nlevels (ι.nparams + i.val),
        TypeEqNoRec E₀ I (st'.idxCtx i.val (Nat.le_of_lt i.isLt))
          (st'.substParams (((E₀.get st'.head).block.indices st'.sort).proj i))
          (dom₀.map (.step .refl)) := by
  unfold checkPosIdxDomains at h
  have hgo : ∀ (i : Nat) (hi : i ≤ st'.sig.nindices st'.sort) (idxCtx : Array KExpr),
      CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.idxCtx i hi) →
      KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + i) idxCtx (st'.idxCtx i hi) →
      checkPosIdxDomains.go fuel kE₀ kI st idxTele i idxCtx = .ok () →
      ∀ (j : Fin (st'.sig.nindices st'.sort)), i ≤ j.val →
        ∃ dom₀ : Expr ζ₀ ι.nlevels (ι.nparams + j.val),
          TypeEqNoRec E₀ I (st'.idxCtx j.val (Nat.le_of_lt j.isLt))
            (st'.substParams (((E₀.get st'.head).block.indices st'.sort).proj j))
            (dom₀.map (.step .refl)) := by
    intro i
    induction hrem : st'.sig.nindices st'.sort - i generalizing i with
    | zero => intro hi _ _ _ _ j hj; omega
    | succ d ih =>
      intro hi idxCtx hΓ hctx hcall j hj
      unfold checkPosIdxDomains.go at hcall
      have hiLt : i < idxTele.size := by have := hidxDen.size; omega
      simp only [hiLt, ↓reduceDIte] at hcall
      let args := st.params.map (·.lift 0 i) ++ Array.ofFn (fun q : Fin i => KExpr.bvar (i - 1 - q.val))
      let idxTy := idxTele[i].instSubst st.levels args 0
      have hidxTyDen : KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + i) idxTy
          (st'.substParams (((E₀.get st'.head).block.indices st'.sort).proj ⟨i, by omega⟩)) := by
        have he := hidxDen.entries i (by omega)
        rw [Ctx.proj_eq_entry]
        exact hst.substParams he
      by_cases hfast : kExprNoOcc kE₀.size idxTy = true
      · rw [ite_eq_left hfast] at hcall
        obtain ⟨uSelf, hself⟩ := nestedState_idx_self_defeq hE₀ hparamsDefeq (i := ⟨i, by omega⟩) hΓ
        by_cases hji : j.val = i
        · rcases j with ⟨jval, hjlt⟩
          dsimp only at hji
          subst hji
          obtain ⟨dom₀, _, hdomEq⟩ := kExprNoOcc_denotes_map hidxTyDen (hkE₀.size ▸ hfast)
          exact ⟨dom₀, hdomEq ▸ TypeEqR.ofDefEq hself⟩
        · have hΓ' : CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.idxCtx (i + 1) (by omega)) := by
            rw [idxCtx_snoc st' i (by omega)]
            exact .snoc hΓ ⟨uSelf, hself⟩
          have hctx' : KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + (i + 1))
              (idxCtx.push idxTy) (st'.idxCtx (i + 1) (by omega)) := by
            rw [idxCtx_snoc st' i (by omega)]
            exact hctx.snoc hidxTyDen
          exact ih (i + 1) (by omega) (by omega) (idxCtx.push idxTy) hΓ' hctx' hcall j (by omega)
      · rw [ite_eq_right hfast] at hcall
        cases hw : noRecWhnfType kE₀ kI kI.nlevels fuel idxCtx idxTy with
        | none => rw [hw] at hcall; cases hcall
        | some res =>
          rcases res with ⟨dom', uDom⟩
          rw [hw] at hcall
          dsimp only at hcall
          split at hcall; swap; cases hcall
          rename_i hnoDom
          have hw' : noRecWhnfType kE₀ kI ι.nlevels fuel idxCtx idxTy = some (dom', uDom) := hHdr.nlevelsEq ▸ hw
          obtain ⟨t', w', rl, htDen, hwDen, _, hdefeq⟩ := noRecWhnfType_sound hE₀ hkE₀ hHdr hΓ hctx hw'
          have htEq : t' = st'.substParams (((E₀.get st'.head).block.indices st'.sort).proj ⟨i, by omega⟩) :=
            KExpr.Denotes.unique_of_noProj (noRecWhnfType_noProj hw').1 htDen hidxTyDen
          subst htEq
          by_cases hji : j.val = i
          · rcases j with ⟨jval, hjlt⟩
            dsimp only at hji
            subst hji
            obtain ⟨dom₀, _, hdomEq⟩ := kExprNoOcc_denotes_map hwDen (hkE₀.size ▸ hnoDom)
            exact ⟨dom₀, hdomEq ▸ TypeEqR.ofDefEq hdefeq⟩
          · have hΓ' : CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.idxCtx (i + 1) (by omega)) := by
              rw [idxCtx_snoc st' i (by omega)]
              exact .snoc hΓ ⟨_, hdefeq.left⟩
            have hctx' : KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + (i + 1))
                (idxCtx.push idxTy) (st'.idxCtx (i + 1) (by omega)) := by
              rw [idxCtx_snoc st' i (by omega)]
              exact hctx.snoc hidxTyDen
            exact ih (i + 1) (by omega) (by omega) (idxCtx.push idxTy) hΓ' hctx' hcall j (by omega)
  exact fun i => hgo 0 (Nat.zero_le _) kI.params (by rw [idxCtx_zero]; exact hIParamsWF)
    (by rw [idxCtx_zero]; exact hHdr.params.map (.step .refl)) h i (Nat.zero_le _)

/-- Soundness of `checkPosFieldType`: given `EnvWF E₀`, `KEnv.Denotes kE₀ E₀`, header/graph/context/
expression/binder-level denotations, and `CtxWFR ... .noRec curΓ`, acceptance yields a positive
child telescope, target, avoiding indices, `TypeEqNoRec` conversion, and live binder smallness. -/
private theorem checkPosFieldType_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {kE₀ : KEnv} {kI : KInductive} {fuel : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    {nStates : Nat} {S : List PosState} {S' : Fin nStates → NestedState E₀ I}
    (hSlen : S.length = nStates)
    (hSDen : ∀ k : Fin nStates, PosState.Denotes E₀ I (S[k.val]'(hSlen.symm ▸ k.isLt)) (S' k))
    (_hSnp : ∀ k : Fin nStates, ∀ q (hq : q < (S[k.val]'(hSlen.symm ▸ k.isLt)).params.size),
      (S[k.val]'(hSlen.symm ▸ k.isLt)).params[q].noProj = true)
    {nOrd : Nat} {isChild : Fin nOrd → Bool} {f : Fin nOrd} {childFields : List Nat}
    (hcf : ∀ g : Fin nOrd, isChild g = true → g.val < f.val → g.val ∈ childFields) :
    ∀ {dDepth : Nat} {curCtx : Array KExpr}
      {curΓ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + f.val + dDepth)}
      {binderLevels : List FLevel} {binderRaw : List (RawLevel ι.nlevels)}
      {ty : KExpr} {ty' : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth)},
      CtxWFR (E₀.snoc (.inductive I)) .noRec curΓ →
      KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + f.val + dDepth) curCtx curΓ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth) ty ty' →
      List.Forall₂ FLevel.Denotes binderLevels binderRaw →
      checkPosFieldType fuel kE₀ kI S f.val childFields dDepth curCtx binderLevels ty = .ok () →
      ∃ (arity : Nat)
        (tele : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth) (ι.nparams + f.val + dDepth + arity))
        (tgt : Sum (Fin ι.nsorts) (Fin nStates))
        (idxs : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + arity)),
        (∀ j : Fin arity, (cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth j.val)) (tele.proj j)).avoidsVar
          (childAvoidMask (ι := ι) isChild f.val (dDepth + j.val) (Nat.le_of_lt f.isLt)) = true) ∧
        (∀ i, (cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth arity)) (idxs i)).avoidsVar
          (childAvoidMask (ι := ι) isChild f.val (dDepth + arity) (Nat.le_of_lt f.isLt)) = true) ∧
        TypeEqNoRec E₀ I curΓ ty'
          (Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth arity).symm)
            (NestedTarget.sortExpr S' f.val (dDepth + arity) tgt
              (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth arity)) (idxs i))))
            (tele.map (.step .refl))) ∧
        (NestedTarget.isLive S' tgt →
          TeleWFNoRec E₀ I I.LevelOK curΓ (tele.map (.step .refl)) ∧
          ∀ r ∈ binderRaw, I.LevelOK ⟦r⟧) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [checkPosFieldType] at h
  | succ fuel' ih =>
    intro dDepth curCtx curΓ binderLevels binderRaw ty ty' hΓ hctx htyDen hbl h
    unfold checkPosFieldType at h; dsimp only at h
    cases hw : noRecWhnfType kE₀ kI kI.nlevels (fuel' + 1) curCtx ty with
    | none => rw [hw] at h; cases h
    | some res =>
      rcases res with ⟨w, _⟩
      rw [hw] at h
      have hw' : noRecWhnfType kE₀ kI ι.nlevels (fuel' + 1) curCtx ty = some (w, _) := hHdr.nlevelsEq ▸ hw
      obtain ⟨t', w', rlW, htDen, hwDen, _, hdefeqW⟩ := noRecWhnfType_sound hE₀ hkE₀ hHdr hΓ hctx hw'
      have htEq : t' = ty' := KExpr.Denotes.unique_of_noProj (noRecWhnfType_noProj hw').1 htDen htyDen
      subst htEq
      cases w with
      | forallE dom body =>
        dsimp only at h
        cases hdw : noRecWhnfType kE₀ kI kI.nlevels (fuel' + 1) curCtx dom with
        | none => rw [hdw] at h; cases h
        | some dres =>
          rcases dres with ⟨dom', uDom⟩
          rw [hdw] at h; dsimp only at h
          have hdw' : noRecWhnfType kE₀ kI ι.nlevels (fuel' + 1) curCtx dom = some (dom', uDom) := hHdr.nlevelsEq ▸ hdw
          obtain ⟨d₁', d₂', rlDom, hd₁Den, hd₂Den, hrlDom, hdefeqDom⟩ := noRecWhnfType_sound hE₀ hkE₀ hHdr hΓ hctx hdw'
          cases hwDen with
          | forallE hdDomDen hdBodyDen =>
            have hdEq : d₁' = _ := KExpr.Denotes.unique_of_noProj (noRecWhnfType_noProj hdw').1 hd₁Den hdDomDen
            subst hdEq
            -- Determine which representative (`dom` or `dom'`) was chosen
            have hrep : ∃ (domRep : KExpr) (domRep' : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth))
                (dom₀ : Expr ζ₀ ι.nlevels (ι.nparams + f.val + dDepth)),
                domRep' = dom₀.map (.step .refl) ∧
                KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth) domRep domRep' ∧
                dom₀.avoidsVar (childAvoidMask (ι := ι) isChild f.val dDepth (Nat.le_of_lt f.isLt)) = true ∧
                DefeqNoRec E₀ I curΓ d₁' domRep' (.sort ⟦rlDom⟧) ∧
                checkPosFieldType fuel' kE₀ kI S f.val childFields (dDepth + 1)
                  (curCtx.push domRep) (uDom :: binderLevels) body = .ok () := by
              by_cases hcond1 : (kExprNoOcc kE₀.size dom && kExprAvoidsFields childFields f.val dDepth dom) = true
              · simp only [hcond1, ↓reduceIte] at h
                simp only [Bool.and_eq_true] at hcond1
                obtain ⟨dom₀, hdom₀Den, hdomEq⟩ := kExprNoOcc_denotes_map hd₁Den (hkE₀.size ▸ hcond1.1)
                have hav := kExprAvoidsFields_denotes (Nat.le_of_lt f.isLt) hcf hdom₀Den
                  (kExprNoOcc_noProj hcond1.1) hcond1.2
                exact ⟨dom, d₁', dom₀, hdomEq, hd₁Den, hav, hdefeqDom.left, h⟩
              · simp only [hcond1] at h
                by_cases hcond2 : (kExprNoOcc kE₀.size dom' && kExprAvoidsFields childFields f.val dDepth dom') = true
                · simp only [hcond2, ↓reduceIte] at h
                  simp only [Bool.and_eq_true] at hcond2
                  obtain ⟨dom₀, hdom₀Den, hdomEq⟩ := kExprNoOcc_denotes_map hd₂Den (hkE₀.size ▸ hcond2.1)
                  have hav := kExprAvoidsFields_denotes (Nat.le_of_lt f.isLt) hcf hdom₀Den
                    (kExprNoOcc_noProj hcond2.1) hcond2.2
                  exact ⟨dom', d₂', dom₀, hdomEq, hd₂Den, hav, hdefeqDom, h⟩
                · simp only [hcond2] at h; cases h
            obtain ⟨domRep, domRep', dom₀, hdomEq, hdomRepDen, hdomAvoid, hdomDefeq, hbodyCheck⟩ := hrep
            have hΓ' : CtxWFR (E₀.snoc (.inductive I)) .noRec (curΓ.snoc domRep') :=
              .snoc hΓ ⟨_, hdomDefeq.right⟩
            have hctx' : KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + f.val + (dDepth + 1))
                (curCtx.push domRep) (curΓ.snoc domRep') := hctx.snoc hdomRepDen
            obtain ⟨arity', tele', tgt, idxs', hteleAv', hidxAv', hconvBody, hlive'⟩ :=
              ih (dDepth := dDepth + 1) hΓ' hctx' hdBodyDen (.cons hrlDom hbl) hbodyCheck
            have hEqEnd : ι.nparams + f.val + (dDepth + 1) + arity' = ι.nparams + f.val + dDepth + (arity' + 1) := by omega
            let tele : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth) (ι.nparams + f.val + dDepth + (arity' + 1)) :=
              (Ctx.nil.snoc dom₀) ++ cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hEqEnd) tele'
            let idxs : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + (arity' + 1)) :=
              fun i => cast (congrArg (Expr ζ₀ ι.nlevels) hEqEnd) (idxs' i)
            refine ⟨arity' + 1, tele, tgt, idxs, ?_, ?_, ?_, ?_⟩
            · intro j
              cases j using Fin.cases with
              | zero =>
                have h0 : tele.proj 0 = dom₀ := ctx_proj_cons_zero dom₀ _
                rw [h0]
                have hcastEq : ∀ (n₁ n₂ : Nat) (h12 : n₁ = n₂) (e : Expr ζ₀ ι.nlevels n₁) (p₁ : Var n₁ → Bool) (p₂ : Var n₂ → Bool),
                    (∀ v : Var n₁, p₁ v = p₂ (v.cast h12)) →
                    e.avoidsVar p₁ = (cast (congrArg (Expr ζ₀ ι.nlevels) h12) e).avoidsVar p₂ := by
                  intro n₁ n₂ h12 e p₁ p₂ hp; subst h12; have : p₁ = p₂ := funext hp; subst this; rfl
                exact (hcastEq _ _ (Nat.add_assoc (ι.nparams + f.val) dDepth 0) dom₀
                  (childAvoidMask (ι := ι) isChild f.val dDepth (Nat.le_of_lt f.isLt))
                  (childAvoidMask (ι := ι) isChild f.val (dDepth + 0) (Nat.le_of_lt f.isLt))
                  (fun v => by simp [childAvoidMask])).symm.trans hdomAvoid
              | succ j' =>
                have h1 := hteleAv' j'
                have hproj : tele.proj j'.succ =
                    cast (congrArg (Expr ζ₀ ι.nlevels)
                      (show ι.nparams + f.val + (dDepth + 1) + j'.val = ι.nparams + f.val + dDepth + j'.succ.val by simp [Fin.val_succ]; omega))
                      (tele'.proj j') := by
                  have hc := ctx_proj_cons_succ dom₀
                    (cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hEqEnd) tele') j'
                  simpa [tele, Fin.succ] using hc
                rw [hproj]
                have hcastEq : ∀ (n₁ n₂ : Nat) (h12 : n₁ = n₂) (e : Expr ζ₀ ι.nlevels n₁) (p₁ : Var n₁ → Bool) (p₂ : Var n₂ → Bool),
                    (∀ v : Var n₁, p₁ v = p₂ (v.cast h12)) →
                    e.avoidsVar p₁ = (cast (congrArg (Expr ζ₀ ι.nlevels) h12) e).avoidsVar p₂ := by
                  intro n₁ n₂ h12 e p₁ p₂ hp; subst h12
                  have : p₁ = p₂ := funext hp
                  subst this; rfl
                have hEqJ : ι.nparams + f.val + (dDepth + 1 + j'.val) = ι.nparams + f.val + (dDepth + (j'.val + 1)) := by omega
                have hStep := hcastEq _ _ hEqJ
                  (cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) (dDepth + 1) j'.val)) (tele'.proj j'))
                  (childAvoidMask (ι := ι) isChild f.val (dDepth + 1 + j'.val) (Nat.le_of_lt f.isLt))
                  (childAvoidMask (ι := ι) isChild f.val (dDepth + (j'.val + 1)) (Nat.le_of_lt f.isLt))
                  (fun v => by simp [childAvoidMask])
                rw [h1] at hStep
                simpa [cast_cast] using hStep.symm
            · intro i
              have hi := hidxAv' i
              have hcastEq : ∀ (n₁ n₂ : Nat) (h12 : n₁ = n₂) (e : Expr ζ₀ ι.nlevels n₁) (p₁ : Var n₁ → Bool) (p₂ : Var n₂ → Bool),
                  (∀ v : Var n₁, p₁ v = p₂ (v.cast h12)) →
                  e.avoidsVar p₁ = (cast (congrArg (Expr ζ₀ ι.nlevels) h12) e).avoidsVar p₂ := by
                intro n₁ n₂ h12 e p₁ p₂ hp; subst h12
                have : p₁ = p₂ := funext hp
                subst this; rfl
              have hEqA : ι.nparams + f.val + (dDepth + 1 + arity') = ι.nparams + f.val + (dDepth + (arity' + 1)) := by omega
              have hStep := hcastEq _ _ hEqA
                (cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) (dDepth + 1) arity')) (idxs' i))
                (childAvoidMask (ι := ι) isChild f.val (dDepth + 1 + arity') (Nat.le_of_lt f.isLt))
                (childAvoidMask (ι := ι) isChild f.val (dDepth + (arity' + 1)) (Nat.le_of_lt f.isLt))
                (fun v => by simp [childAvoidMask])
              rw [hi] at hStep
              simpa [idxs, cast_cast] using hStep.symm
            · have hconvBody1 : TypeEqNoRec E₀ I (curΓ.snoc d₁') _ _ :=
                TypeEqR.snocConvTy (TypeEqR.ofDefEq hdomDefeq).symm hconvBody
              obtain ⟨uB, huB⟩ := hconvBody1.left
              have hpiDom : TypeEqNoRec E₀ I curΓ (.forallE d₁' _) (.forallE domRep' _) :=
                TypeEqR.forallE_dom (TypeEqR.ofDefEq hdomDefeq) huB
              have hpiCod : TypeEqNoRec E₀ I curΓ (.forallE domRep' _) (.forallE domRep' (Ctx.pi _ (tele'.map (.step .refl)))) :=
                TypeEqR.forallE_cod hdomDefeq.right hconvBody
              have htot := (TypeEqR.ofDefEq hdefeqW).trans (hpiDom.trans hpiCod)
              have hpiEq : Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth (arity' + 1)).symm)
                    (NestedTarget.sortExpr S' f.val (dDepth + (arity' + 1)) tgt
                      (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth (arity' + 1))) (idxs i))))
                    (tele.map (.step .refl)) =
                  .forallE domRep' (Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) (dDepth + 1) arity').symm)
                    (NestedTarget.sortExpr S' f.val (dDepth + 1 + arity') tgt
                      (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) (dDepth + 1) arity')) (idxs' i))))
                    (tele'.map (.step .refl))) := by
                have hgen : ∀ (d₁ d₂ : Nat) (hd12 : d₁ = d₂) (m₁ m₂ : Nat) (hm1 : m₁ = ι.nparams + f.val + d₁)
                    (hm2 : m₂ = ι.nparams + f.val + d₂) (hm12 : m₁ = m₂)
                    (Δ' : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1) m₁)
                    (is' : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels m₁),
                    Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) hm2.symm)
                      (NestedTarget.sortExpr S' f.val d₂ tgt
                        (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) hm2) (cast (congrArg (Expr ζ₀ ι.nlevels) hm12) (is' i)))))
                      (((Ctx.nil.snoc dom₀) ++ cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hm12) Δ').map (.step .refl)) =
                    .forallE (dom₀.map (.step .refl))
                      (Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) hm1.symm)
                        (NestedTarget.sortExpr S' f.val d₁ tgt
                          (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) hm1) (is' i))))
                        (Δ'.map (.step .refl))) := by
                  intro d₁ d₂ hd12 m₁ m₂ hm1 hm2 hm12 Δ' is'
                  subst hd12; subst hm12
                  rw [Ctx.map_append]
                  exact ctx_pi_cons (dom₀.map (.step .refl)) (Δ'.map (.step .refl)) _
                rw [hdomEq]
                exact hgen (dDepth + 1 + arity') (dDepth + (arity' + 1)) (by omega)
                  (ι.nparams + f.val + (dDepth + 1) + arity') (ι.nparams + f.val + dDepth + (arity' + 1))
                  (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) hEqEnd tele' idxs'
              rw [hpiEq]
              exact htot
            · intro hlive
              obtain ⟨htwf', hbl'⟩ := hlive' hlive
              have hdomOK : I.LevelOK ⟦rlDom⟧ := hbl' rlDom List.mem_cons_self
              have htwf : TeleWFNoRec E₀ I I.LevelOK curΓ (tele.map (.step .refl)) := by
                have hgen : ∀ (m₁ m₂ : Nat) (hm12 : m₁ = m₂)
                    (Δ' : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1) m₁),
                    TeleWFNoRec E₀ I I.LevelOK (curΓ.snoc (dom₀.map (.step .refl))) (Δ'.map (.step .refl)) →
                    TeleWFNoRec E₀ I I.LevelOK curΓ
                      (((Ctx.nil.snoc dom₀) ++ cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hm12) Δ').map (.step .refl)) := by
                  intro m₁ m₂ hm12 Δ' hΔ'
                  subst hm12
                  rw [Ctx.map_append]
                  have hdomDef : DefeqNoRec E₀ I curΓ (dom₀.map (.step .refl)) (dom₀.map (.step .refl)) (.sort ⟦rlDom⟧) := by
                    rw [← hdomEq]; exact hdomDefeq.right
                  exact teleWFNoRec_cons ⟨⟦rlDom⟧, hdomOK, hdomDef⟩ hΔ'
                exact hgen _ _ hEqEnd tele' (hdomEq ▸ htwf')
              exact ⟨htwf, fun r hr => hbl' r (List.mem_cons_of_mem _ hr)⟩
      | ind p s' ls' ps' is' =>
        dsimp only at h
        by_cases hpEq : p = kE₀.size
        · subst hpEq
          simp only [beq_self_eq_true, ↓reduceIte] at h
          split at h; swap; cases h
          rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨⟨⟨⟨⟨hsLt, hlsEq⟩, hpsEq⟩, hnoIs⟩, havIs⟩, hblOK⟩ := hcond
          cases hwDen with
          | @ind _ _ _ _ _ _ _ _ rlsW psW hs isW hlu hls hdls hps hdp his hdi =>
            have hluSelf := hkE₀.size ▸ hlu
            simp only [Sigs.lookup, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hluSelf
            obtain ⟨hιEq, hηEq⟩ := hluSelf
            cases hιEq
            have hη : _ = Head.here := eq_of_heq hηEq.symm
            subst hη
            have his₀ := fun i : Fin (ι.nindices ⟨s', hs⟩) =>
              kExprNoOcc_denotes_map (hdi i) (hkE₀.size ▸ kExprArrAll_get hnoIs i.val (his.symm ▸ i.isLt))
            have hlsId : (fun j => (⟦rlsW j⟧ : Level ι.nlevels)) = Level.param := by
              funext j
              have hdj : FLevel.Denotes (ls'[j.val]'(hls.symm ▸ j.isLt)) (.param j) := by
                have h1 : ls'[j.val]'(hls.symm ▸ j.isLt) = .param j.val := by
                  simp [hlsEq, FLevel.params]
                rw [h1]; exact .param j.isLt
              rw [FLevel.denotes_unique (hdls j) hdj]; rfl
            have hpsId : psW = (fun q : Fin ι.nparams => Expr.var ⟨q.val, by omega⟩) := by
              funext q
              have hq := hdp q
              have hqv : ps'[q.val]'(hps.symm ▸ q.isLt) = .bvar (kI.params.size + f.val + dDepth - 1 - q.val) := by
                simp [hpsEq]
              rw [hqv] at hq
              generalize heq : psW q = ep at hq ⊢
              cases hq with
              | bvar _ => congr 1; ext; dsimp; have := hHdr.params.size; have := q.isLt; omega
            refine ⟨0, .nil, .inl ⟨s', hs⟩, fun i => (his₀ i).choose,
              fun j => j.elim0, fun i => ?_, ?_, fun _ => ⟨.nil, fun r hr => ?_⟩⟩
            · have havI := Array.all_eq_true.mp havIs i.val (his.symm ▸ i.isLt)
              exact kExprAvoidsFields_denotes (Nat.le_of_lt f.isLt) hcf (his₀ i).choose_spec.1
                (kExprNoOcc_noProj (kExprArrAll_get hnoIs i.val (his.symm ▸ i.isLt))) (by simpa using havI)
            · have hEqSort : Expr.ind .here ⟨s', hs⟩ (fun j => ⟦rlsW j⟧) psW isW =
                  NestedTarget.sortExpr S' f.val (dDepth + 0) (.inl ⟨s', hs⟩) (fun i => (his₀ i).choose) := by
                simp only [NestedTarget.sortExpr, hlsId, hpsId]
                congr 1
                funext i; exact (his₀ i).choose_spec.2
              simpa [Ctx.pi, hEqSort] using TypeEqR.ofDefEq hdefeqW
            · obtain ⟨fl, hflMem, hflDen⟩ : ∃ fl ∈ binderLevels, FLevel.Denotes fl r := by
                clear hblOK
                induction hbl with
                | nil => cases hr
                | cons h1 _ ihb =>
                  rcases List.mem_cons.mp hr with rfl | hr'
                  · exact ⟨_, List.mem_cons_self, h1⟩
                  · obtain ⟨fl, hm, hd⟩ := ihb hr'
                    exact ⟨fl, List.mem_cons_of_mem _ hm, hd⟩
              have hle := List.all_eq_true.mp hblOK fl hflMem
              obtain ⟨rlI, hrlI, hIeq⟩ := hHdr.level
              change Level.imax ⟦r⟧ I.level ≤ I.level
              rw [← hIeq]
              exact kLevelLe_sound (hHdr.nlevelsEq ▸ hle) (.imax hflDen hrlI) hrlI
        · simp only [beq_iff_eq, hpEq, ↓reduceIte] at h
          by_cases hpLt : p < kE₀.size
          · simp only [hpLt, ↓reduceDIte] at h
            split at h; swap; cases h
            rename_i hnoAv
            simp only [Bool.and_eq_true] at hnoAv
            obtain ⟨hnoIs, havIs⟩ := hnoAv
            cases hl : kExprArrLower (f.val + dDepth) 0 ps' with
            | none => rw [hl] at h; cases h
            | some psBase =>
              rw [hl] at h
              dsimp only at h
              let isLive : Bool := match kE₀[p] with
                | .«inductive» kIa' => (kIa'.ctors[s']?.map (fun cs => !cs.isEmpty)).getD true
                | _ => true
              have hlow : (S.contains ⟨p, s', ls', psBase⟩ &&
                (!isLive || binderLevels.all (fun u => kLevelLe kI.nlevels (.imax u kI.level) kI.level))) = true := by
                have h' : (if (S.contains ⟨p, s', ls', psBase⟩ &&
                    (!isLive || binderLevels.all (fun u => kLevelLe kI.nlevels (.imax u kI.level) kI.level))) = true
                    then Except.ok () else Except.error false) = Except.ok () := h
                by_contra hne
                have hF : (S.contains ⟨p, s', ls', psBase⟩ &&
                    (!isLive || binderLevels.all (fun u => kLevelLe kI.nlevels (.imax u kI.level) kI.level))) = false :=
                  Bool.eq_false_iff.mpr hne
                rw [hF] at h'; cases h'
              simp only [Bool.and_eq_true] at hlow
              obtain ⟨hmemS, hliveOK⟩ := hlow
              have hmem : (⟨p, s', ls', psBase⟩ : PosState) ∈ S := List.contains_iff_mem.mp hmemS
              obtain ⟨idxNat, hidxLt, hSget⟩ := List.mem_iff_getElem.mp hmem
              let k' : Fin nStates := ⟨idxNat, hSlen ▸ hidxLt⟩
              have hSk' : S[k'.val]'(hSlen.symm ▸ k'.isLt) = ⟨p, s', ls', psBase⟩ := hSget
              have hk'Den := hSDen k'
              rw [hSk'] at hk'Den
              cases hwDen with
              | @ind _ _ _ _ _ _ _ _ rlsW psW hs isW hlu hls hdls hps hdp his hdi =>
                have hne : p ≠ ζ₀.length := hkE₀.size ▸ hpEq
                obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
                have hpair := Option.some.inj (hlu₀.symm.trans hk'Den.lookup)
                obtain ⟨hsigEq, hheadEq⟩ := Sigma.mk.inj hpair
                cases hsigEq
                have hηEq : η₀ = (S' k').head := eq_of_heq hheadEq
                subst hηEq
                have hsEq : (⟨s', hs⟩ : Fin (S' k').sig.nsorts) = (S' k').sort := Fin.ext hk'Den.sortEq
                have hlsEq : (fun j => (⟦rlsW j⟧ : Level ι.nlevels)) = (S' k').levels := by
                  funext j
                  obtain ⟨rl', hrl', hEq'⟩ := hk'Den.levels j
                  rw [← hEq', FLevel.denotes_unique (hdls j) hrl']
                obtain ⟨hlowSz, hlowGet⟩ := kExprArrLower_get hl
                have hpsEq : psW =
                    (fun q : Fin (S' k').sig.nparams => (((S' k').params q).wkN f.val).wkN dDepth) := by
                  funext q
                  have hnpQ : (ps'[q.val]'(hps.symm ▸ q.isLt)).noProj = true := by
                    have hnpW := (noRecWhnfType_noProj hw').2
                    simp only [KExpr.noProj, Bool.and_eq_true] at hnpW
                    exact kExprNoProj_arr_get hnpW.1 q.val (hps.symm ▸ q.isLt)
                  have hqLow := hlowGet q.val (hps.symm ▸ q.isLt)
                  have hqDen := hk'Den.params q
                  have hwk := kExprLower0_denotes_eq (shift := f.val + dDepth)
                    (kexpr_denotes_cast (Nat.add_assoc ι.nparams f.val dDepth) (hdp q)) hnpQ hqDen hqLow
                  have hwk2 := expr_wkN_wkN ((S' k').params q) f.val dDepth
                  have hwk3 : cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc ι.nparams f.val dDepth).symm)
                      (((S' k').params q).wkN (f.val + dDepth)) = (((S' k').params q).wkN f.val).wkN dDepth := hwk2.symm
                  have hcastBack : ∀ {a b : Nat} (h : a = b) (x : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels a)
                      (y : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels b),
                      cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) h) x = y →
                      x = cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) h.symm) y := by
                    intro a b h x y hxy; subst h; exact hxy
                  exact (hcastBack (Nat.add_assoc ι.nparams f.val dDepth) _ _ hwk).trans hwk3
                let hcastI : ∀ i : Fin ((S' k').sig.nindices (S' k').sort), Fin ((S' k').sig.nindices ⟨s', hs⟩) :=
                  fun i => i.cast (congrArg (S' k').sig.nindices hsEq.symm)
                have his₀ := fun i : Fin ((S' k').sig.nindices (S' k').sort) =>
                  kExprNoOcc_denotes_map (hdi (hcastI i))
                    (hkE₀.size ▸ kExprArrAll_get hnoIs i.val (his.symm ▸ (hcastI i).isLt))
                refine ⟨0, .nil, .inr k', fun i => (his₀ i).choose,
                  fun j => j.elim0, fun i => ?_, ?_, fun hlive => ⟨.nil, fun r hr => ?_⟩⟩
                · have havI := Array.all_eq_true.mp havIs i.val (his.symm ▸ (hcastI i).isLt)
                  have h1 := kExprAvoidsFields_denotes (Nat.le_of_lt f.isLt) hcf (his₀ i).choose_spec.1
                    (kExprNoOcc_noProj (kExprArrAll_get hnoIs i.val (his.symm ▸ (hcastI i).isLt)))
                    havI
                  exact h1
                · have hIndCongr : ∀ (s₁ s₂ : Fin (S' k').sig.nsorts) (heq : s₁ = s₂)
                      (f₁ : Fin ((S' k').sig.nindices s₁) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth))
                      (f₂ : Fin ((S' k').sig.nindices s₂) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth)),
                      (∀ i, f₁ (i.cast (congrArg (S' k').sig.nindices heq.symm)) = f₂ i) →
                      Expr.ind (.there (S' k').head) s₁ (S' k').levels (fun q => (((S' k').params q).wkN f.val).wkN dDepth) f₁ =
                      Expr.ind (.there (S' k').head) s₂ (S' k').levels (fun q => (((S' k').params q).wkN f.val).wkN dDepth) f₂ := by
                    intro s₁ s₂ heq f₁ f₂ hf; subst heq; congr 1; funext i; exact hf i
                  have hEqSort : Expr.ind (.there (S' k').head) ⟨s', hs⟩ (fun j => ⟦rlsW j⟧) psW isW =
                      NestedTarget.sortExpr S' f.val (dDepth + 0) (.inr k') (fun i => (his₀ i).choose) := by
                    simp only [NestedTarget.sortExpr, hlsEq, hpsEq]
                    exact hIndCongr ⟨s', hs⟩ (S' k').sort hsEq isW _ fun i => (his₀ i).choose_spec.2
                  simpa [Ctx.pi, hEqSort] using TypeEqR.ofDefEq hdefeqW
                · have hliveAll : (binderLevels.all fun u => kLevelLe kI.nlevels (u.imax kI.level) kI.level) = true := by
                    have hent := hkE₀.entries p hpLt
                    dsimp only [isLive] at hliveOK
                    cases hget : kE₀[p] with
                    | «inductive» kIa' =>
                      rw [hget] at hent hliveOK
                      cases hent with
                      | «inductive» hluA hdenA =>
                        have hpairA := Option.some.inj (hluA.symm.trans hk'Den.lookup)
                        obtain ⟨h1, _⟩ := Sigma.mk.inj hpairA
                        cases h1
                        have hcsLt : s' < kIa'.ctors.size := by
                          have := hdenA.ctorsSize; have := (S' k').sort.isLt; have := hk'Den.sortEq; omega
                        dsimp only at hliveOK
                        rw [Array.getElem?_eq_getElem hcsLt, Option.map_some, Option.getD_some] at hliveOK
                        have hrow := hdenA.ctorsRow (S' k').sort
                        have hpos : 0 < (S' k').sig.nctors (S' k').sort := hlive
                        have hszPos : kIa'.ctors[s'].size ≠ 0 := by
                          have : s' = (S' k').sort.val := hk'Den.sortEq
                          subst this; omega
                        have hneEmpty : kIa'.ctors[s'].isEmpty = false := by
                          simpa [Array.isEmpty_iff_size_eq_zero] using hszPos
                        rw [hneEmpty] at hliveOK
                        simpa using hliveOK
                    | _ => rw [hget] at hliveOK; simpa using hliveOK
                  obtain ⟨fl, hflMem, hflDen⟩ : ∃ fl ∈ binderLevels, FLevel.Denotes fl r := by
                    clear h hliveOK hliveAll isLive
                    induction hbl with
                    | nil => cases hr
                    | cons h1 _ ihb =>
                      rcases List.mem_cons.mp hr with rfl | hr'
                      · exact ⟨_, List.mem_cons_self, h1⟩
                      · obtain ⟨fl, hm, hd⟩ := ihb hr'
                        exact ⟨fl, List.mem_cons_of_mem _ hm, hd⟩
                  have hle := List.all_eq_true.mp hliveAll fl hflMem
                  obtain ⟨rlI, hrlI, hIeq⟩ := hHdr.level
                  change Level.imax ⟦r⟧ I.level ≤ I.level
                  rw [← hIeq]
                  exact kLevelLe_sound (hHdr.nlevelsEq ▸ hle) (.imax hflDen hrlI) hrlI
          · simp only [hpLt, ↓reduceDIte] at h; cases h
      | _ => cases h

/-- Soundness of `checkPosOrdFields`: given `EnvWF E₀`, `KEnv.Denotes kE₀ E₀`, header/graph/state/
ordinary-field denotations, well-formed outer parameter context, and typed state parameters,
acceptance partitions ordinary fields into avoiding predecessor-convertible non-child fields and
certified `NestedPosField` child fields. -/
private theorem checkPosOrdFields_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {kE₀ : KEnv} {kI : KInductive} {fuel : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hIParamsWF : CtxWFR (E₀.snoc (.inductive I)) .noRec (I.params.map (.step .refl)))
    {nStates : Nat} {S : List PosState} {S' : Fin nStates → NestedState E₀ I}
    (hSlen : S.length = nStates)
    (hSDen : ∀ k : Fin nStates, PosState.Denotes E₀ I (S[k.val]'(hSlen.symm ▸ k.isLt)) (S' k))
    (_hSnp : ∀ k : Fin nStates, ∀ q (hq : q < (S[k.val]'(hSlen.symm ▸ k.isLt)).params.size),
      (S[k.val]'(hSlen.symm ▸ k.isLt)).params[q].noProj = true)
    {st : PosState} {st' : NestedState E₀ I} (hst : PosState.Denotes E₀ I st st')
    (hparamsDefeq : ∀ q : Fin st'.sig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
        (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q))
    {c : Fin (st'.sig.nctors st'.sort)} {ords : Array KField} {childFields : List Nat}
    (hordSz : ords.size = (st'.sig.ctors st'.sort c).nfields)
    (hordDen : ∀ f : Fin (st'.sig.ctors st'.sort c).nfields,
      KExpr.Denotes E₀ st'.sig.nlevels (st'.sig.nparams + f.val)
        (ords[f.val]'(hordSz.symm ▸ f.isLt)).type
        (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type)
    (h : checkPosOrdFields fuel kE₀ kI S st ords = .ok childFields) :
    let isChild : Fin (st'.sig.ctors st'.sort c).nfields → Bool := fun f => childFields.contains f.val
    (∀ f, isChild f = true → f.val ∈ childFields) ∧
    (∀ f, isChild f = false →
      ∃ ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + f.val),
        TypeEqNoRec E₀ I (st'.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
          (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type)
          (ty₀.map (.step .refl)) ∧
        ty₀.avoidsVar (childAvoidMask (ι := ι) isChild f.val 0 (Nat.le_of_lt f.isLt)) = true) ∧
    (∀ f, isChild f = true → Nonempty (NestedPosField (E₀ := E₀) (I := I) S' st' c isChild f)) := by
  unfold checkPosOrdFields at h
  let nOrd := (st'.sig.ctors st'.sort c).nfields
  have hgo : ∀ (f : Nat) (hf : f ≤ nOrd) (ordCtx : Array KExpr) (cur : List Nat),
      (∀ q ∈ cur, q < f) →
      CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.ctorOrdCtx c f hf) →
      KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + f) ordCtx (st'.ctorOrdCtx c f hf) →
      (∀ g : Fin nOrd, g.val < f →
        let isCh : Fin nOrd → Bool := fun x => cur.contains x.val
        (isCh g = false →
          ∃ ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + g.val),
            TypeEqNoRec E₀ I (st'.ctorOrdCtx c g.val (Nat.le_of_lt g.isLt))
              (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary g).type)
              (ty₀.map (.step .refl)) ∧
            ty₀.avoidsVar (childAvoidMask (ι := ι) isCh g.val 0 (Nat.le_of_lt g.isLt)) = true) ∧
        (isCh g = true → Nonempty (NestedPosField (E₀ := E₀) (I := I) S' st' c isCh g))) →
      checkPosOrdFields.go fuel kE₀ kI S st ords f ordCtx cur = .ok childFields →
      (∀ g : Fin nOrd,
        let isCh : Fin nOrd → Bool := fun x => childFields.contains x.val
        (isCh g = false →
          ∃ ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + g.val),
            TypeEqNoRec E₀ I (st'.ctorOrdCtx c g.val (Nat.le_of_lt g.isLt))
              (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary g).type)
              (ty₀.map (.step .refl)) ∧
            ty₀.avoidsVar (childAvoidMask (ι := ι) isCh g.val 0 (Nat.le_of_lt g.isLt)) = true) ∧
        (isCh g = true → Nonempty (NestedPosField (E₀ := E₀) (I := I) S' st' c isCh g))) := by
    intro f
    induction hrem : nOrd - f generalizing f with
    | zero =>
      intro hf ordCtx cur _ _ _ hprev hcall g
      unfold checkPosOrdFields.go at hcall
      have hge : ¬ (f < ords.size) := by omega
      simp only [hge, ↓reduceDIte, Except.ok.injEq] at hcall
      subst hcall
      exact hprev g (by omega)
    | succ d ih =>
      intro hf ordCtx cur hltCur hΓ hctx hprev hcall
      unfold checkPosOrdFields.go at hcall
      have hfLt : f < ords.size := by omega
      simp only [hfLt, ↓reduceDIte] at hcall
      let fFin : Fin nOrd := ⟨f, by omega⟩
      let args := st.params.map (·.lift 0 f) ++ Array.ofFn (fun q : Fin f => KExpr.bvar (f - 1 - q.val))
      let ty := ords[f].type.instSubst st.levels args 0
      have htyDen : KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f) ty
          (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary fFin).type) :=
        hst.substParams (hordDen fFin)
      have hctx' : KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + (f + 1))
          (ordCtx.push ty) (st'.ctorOrdCtx c (f + 1) (by omega)) := by
        rw [ctorOrdCtx_snoc st' c f (by omega)]
        exact hctx.snoc htyDen
      have hnotIn : f ∉ cur := fun hm => Nat.lt_irrefl f (hltCur f hm)
      have hcfCur : ∀ g : Fin nOrd, cur.contains g.val = true → g.val < f → g.val ∈ cur :=
        fun g hg _ => List.contains_iff_mem.mp hg
      by_cases hfast : (kExprNoOcc kE₀.size ty && kExprAvoidsFields cur f 0 ty) = true
      · rw [ite_eq_left hfast] at hcall
        simp only [Bool.and_eq_true] at hfast
        obtain ⟨uSelf, hself⟩ := nestedState_ord_self_defeq hE₀ hparamsDefeq c (f := fFin) hΓ
        have hΓ' : CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.ctorOrdCtx c (f + 1) (by omega)) := by
          rw [ctorOrdCtx_snoc st' c f (by omega)]
          exact .snoc hΓ ⟨uSelf, hself⟩
        refine ih (f + 1) (by omega) (by omega) (ordCtx.push ty) cur
          (fun q hq => Nat.lt_trans (hltCur q hq) (Nat.lt_succ_self f)) hΓ' hctx' (fun g hg => ?_) hcall
        by_cases hgf : g.val < f
        · exact hprev g hgf
        · have hgEq : g = fFin := Fin.ext (show g.val = f by omega)
          subst hgEq
          have hcfF : cur.contains fFin.val = false := by
            cases hc : cur.contains fFin.val with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc) hnotIn
          refine ⟨fun _ => ?_, fun hT => by dsimp only at hT; rw [hcfF] at hT; cases hT⟩
          obtain ⟨ty₀, hty₀Den, hty₀Eq⟩ := kExprNoOcc_denotes_map htyDen (hkE₀.size ▸ hfast.1)
          have hav := kExprAvoidsFields_denotes (Nat.le_of_lt fFin.isLt) hcfCur hty₀Den
            (kExprNoOcc_noProj hfast.1) hfast.2
          exact ⟨ty₀, hty₀Eq ▸ TypeEqR.ofDefEq hself, hav⟩
      · rw [ite_eq_right hfast] at hcall
        cases hw : noRecWhnfType kE₀ kI kI.nlevels fuel ordCtx ty with
        | none => rw [hw] at hcall; cases hcall
        | some res =>
          rcases res with ⟨ty', uTy⟩
          rw [hw] at hcall; dsimp only at hcall
          have hw' : noRecWhnfType kE₀ kI ι.nlevels fuel ordCtx ty = some (ty', uTy) := hHdr.nlevelsEq ▸ hw
          obtain ⟨t', w', rl, htDen, hwDen, _, hdefeq⟩ := noRecWhnfType_sound hE₀ hkE₀ hHdr hΓ hctx hw'
          have htEq : t' = st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary fFin).type :=
            KExpr.Denotes.unique_of_noProj (noRecWhnfType_noProj hw').1 htDen htyDen
          subst htEq
          have hΓ' : CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.ctorOrdCtx c (f + 1) (by omega)) := by
            rw [ctorOrdCtx_snoc st' c f (by omega)]
            exact .snoc hΓ ⟨_, hdefeq.left⟩
          split at hcall
          · rename_i hnonChild
            refine ih (f + 1) (by omega) (by omega) (ordCtx.push ty) cur
              (fun q hq => Nat.lt_trans (hltCur q hq) (Nat.lt_succ_self f)) hΓ' hctx' (fun g hg => ?_) hcall
            by_cases hgf : g.val < f
            · exact hprev g hgf
            · have hgEq : g = fFin := Fin.ext (show g.val = f by omega)
              subst hgEq
              have hcfF : cur.contains fFin.val = false := by
                cases hc : cur.contains fFin.val with
                | false => rfl
                | true => exact absurd (List.contains_iff_mem.mp hc) hnotIn
              refine ⟨fun _ => ?_, fun hT => by dsimp only at hT; rw [hcfF] at hT; cases hT⟩
              simp only [Bool.and_eq_true] at hnonChild
              obtain ⟨ty₀, hty₀Den, hty₀Eq⟩ := kExprNoOcc_denotes_map hwDen (hkE₀.size ▸ hnonChild.1)
              have hav := kExprAvoidsFields_denotes (Nat.le_of_lt fFin.isLt) hcfCur hty₀Den
                (kExprNoOcc_noProj hnonChild.1) hnonChild.2
              exact ⟨ty₀, hty₀Eq ▸ TypeEqR.ofDefEq hdefeq, hav⟩
          · cases hpos : checkPosFieldType fuel kE₀ kI S f cur 0 ordCtx List.nil ty with
            | error _ => rw [hpos] at hcall; cases hcall
            | «ok» u =>
            cases u; rw [hpos] at hcall
            refine ih (f + 1) (by omega) (by omega) (ordCtx.push ty) (f :: cur)
              (fun q hq => by
                rcases List.mem_cons.mp hq with hqf | hq'
                · subst hqf; exact Nat.lt_succ_self q
                · exact Nat.lt_trans (hltCur q hq') (Nat.lt_succ_self f))
              hΓ' hctx' (fun g hg => ?_) hcall
            by_cases hgf : g.val < f
            · have hmaskEq : ∀ extra,
                  childAvoidMask (ι := ι) (fun x : Fin nOrd => (f :: cur).contains x.val) g.val extra (Nat.le_of_lt g.isLt) =
                  childAvoidMask (ι := ι) (fun x : Fin nOrd => cur.contains x.val) g.val extra (Nat.le_of_lt g.isLt) := by
                intro extra; funext v
                simp only [childAvoidMask]
                split
                · split
                  · have hne : v.val - ι.nparams ≠ f := by omega
                    simp [hne]
                  · rfl
                · rfl
              have hmemEq : (f :: cur).contains g.val = cur.contains g.val := by
                simp [Nat.ne_of_lt hgf]
              obtain ⟨hnc, hch⟩ := hprev g hgf
              refine ⟨fun hF => ?_, fun hT => ?_⟩
              · dsimp only at hF
                rw [hmemEq] at hF
                obtain ⟨ty₀, hconv, hav⟩ := hnc hF
                exact ⟨ty₀, hconv, by rw [hmaskEq 0]; exact hav⟩
              · dsimp only at hT
                rw [hmemEq] at hT
                obtain ⟨pf⟩ := hch hT
                exact ⟨{
                  arity := pf.arity
                  tele := pf.tele
                  teleAvoids := fun j => by rw [hmaskEq j.val]; exact pf.teleAvoids j
                  target := pf.target
                  indices := pf.indices
                  indicesAvoids := fun i => by rw [hmaskEq pf.arity]; exact pf.indicesAvoids i
                  conv := pf.conv
                  teleSmall := pf.teleSmall
                }⟩
            · have hgEq : g = fFin := Fin.ext (show g.val = f by omega)
              subst hgEq
              have hcfT : (f :: cur).contains fFin.val = true := by simp [fFin]
              refine ⟨fun hF => (by dsimp only at hF; rw [hcfT] at hF; cases hF), fun _ => ?_⟩
              have hcfCons : ∀ x : Fin nOrd, (f :: cur).contains x.val = true → x.val < fFin.val → x.val ∈ cur := by
                intro x hx hlt
                have hm := List.contains_iff_mem.mp hx
                rcases List.mem_cons.mp hm with hxf | hxc
                · omega
                · exact hxc
              obtain ⟨arity, tele, tgt, idxs, hteleAv, hidxAv, hconv, hlive⟩ :=
                checkPosFieldType_sound hE₀ hkE₀ hHdr hSlen hSDen _hSnp hcfCons
                  (dDepth := 0) hΓ hctx htyDen .nil hpos
              exact ⟨{
                arity := arity
                tele := tele
                teleAvoids := fun j => by
                  have h := hteleAv j
                  have hcast : ∀ (n₁ n₂ : Nat) (h12 : n₁ = n₂) (e : Expr ζ₀ ι.nlevels n₁) (p₁ : Var n₁ → Bool) (p₂ : Var n₂ → Bool),
                      (∀ v : Var n₁, p₁ v = p₂ (v.cast h12)) →
                      (cast (congrArg (Expr ζ₀ ι.nlevels) h12) e).avoidsVar p₂ = e.avoidsVar p₁ := by
                    intro n₁ n₂ h12 e p₁ p₂ hp; subst h12; have : p₁ = p₂ := funext hp; subst this; rfl
                  rw [hcast _ _ (Nat.add_assoc (ι.nparams + fFin.val) 0 j.val) (tele.proj j)
                    (childAvoidMask (ι := ι) (fun x => (f :: cur).contains x.val) fFin.val j.val (Nat.le_of_lt fFin.isLt))
                    (childAvoidMask (ι := ι) (fun x => (f :: cur).contains x.val) fFin.val (0 + j.val) (Nat.le_of_lt fFin.isLt))
                    (fun v => by simp [childAvoidMask])] at h
                  exact h
                target := tgt
                indices := idxs
                indicesAvoids := fun i => by
                  have h := hidxAv i
                  have hcast : ∀ (n₁ n₂ : Nat) (h12 : n₁ = n₂) (e : Expr ζ₀ ι.nlevels n₁) (p₁ : Var n₁ → Bool) (p₂ : Var n₂ → Bool),
                      (∀ v : Var n₁, p₁ v = p₂ (v.cast h12)) →
                      (cast (congrArg (Expr ζ₀ ι.nlevels) h12) e).avoidsVar p₂ = e.avoidsVar p₁ := by
                    intro n₁ n₂ h12 e p₁ p₂ hp; subst h12; have : p₁ = p₂ := funext hp; subst this; rfl
                  rw [hcast _ _ (Nat.add_assoc (ι.nparams + fFin.val) 0 arity) (idxs i)
                    (childAvoidMask (ι := ι) (fun x => (f :: cur).contains x.val) fFin.val arity (Nat.le_of_lt fFin.isLt))
                    (childAvoidMask (ι := ι) (fun x => (f :: cur).contains x.val) fFin.val (0 + arity) (Nat.le_of_lt fFin.isLt))
                    (fun v => by simp [childAvoidMask])] at h
                  exact h
                conv := by
                  have hEq : cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc (ι.nparams + fFin.val) 0 arity).symm)
                      (NestedTarget.sortExpr S' fFin.val (0 + arity) tgt
                        (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + fFin.val) 0 arity)) (idxs i))) =
                      NestedTarget.sortExpr S' fFin.val arity tgt idxs := by
                    have hgen : ∀ (a₁ a₂ : Nat) (h12 : a₁ = a₂) (is : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels (ι.nparams + fFin.val + a₁)),
                        cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (by rw [h12]))
                          (NestedTarget.sortExpr S' fFin.val a₂ tgt
                            (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (by rw [h12])) (is i))) =
                        NestedTarget.sortExpr S' fFin.val a₁ tgt is := by
                      intro a₁ a₂ h12 is; subst h12; rfl
                    exact hgen arity (0 + arity) (Nat.zero_add arity).symm idxs
                  rwa [hEq] at hconv
                teleSmall := fun hl => (hlive hl).1
              }⟩
  have hall := hgo 0 (Nat.zero_le _) kI.params List.nil (fun _ h => nomatch h)
    (by rw [ctorOrdCtx_zero]; exact hIParamsWF)
    (by rw [ctorOrdCtx_zero]; exact hHdr.params.map (.step .refl))
    (fun g hg => absurd hg (Nat.not_lt_zero _)) h
  exact ⟨fun _ h => List.contains_iff_mem.mp h, fun f hf => (hall f).1 hf, fun f hf => (hall f).2 hf⟩

/-- End-to-end soundness of `checkNestedConsistency`: given a well-formed predecessor `EnvWF E₀`,
environment denotation `KEnv.Denotes kE₀ E₀`, well-formed outer parameter context `hIParamsWF`,
header and installed-block denotations `hHdr` and `hIDen`, and bounded primary recursive binder
telescopes `hRecSmall` (as supplied by `checkGeneralInductive_sound`), acceptance by
`checkNestedConsistency` yields the calculus-level consistency certificate `I.NestedSupported E₀`. -/
theorem checkNestedConsistency_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {kE₀ : KEnv} {kI : KInductive} {ka : KAccel} {fuel : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (hIParamsWF : CtxWFR (E₀.snoc (.inductive I)) .noRec (I.params.map (.step .refl)))
    (hHdr : KIndHeader.Denotes E₀ kI I)
    (hIDen : KInductive.Denotes (E₀.snoc (.inductive I)) .here kI (I.map (.step .refl)))
    (hRecSmall : ∀ s c r,
      TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele)
    (h : checkNestedConsistency fuel kE₀ kI ka = true) :
    I.NestedSupported E₀ := by
  have hres : checkNestedConsistencyRes fuel kE₀ kI ka = .ok () := by
    unfold checkNestedConsistency at h
    cases hc : checkNestedConsistencyRes fuel kE₀ kI ka with
    | error _ => rw [hc] at h; cases h
    | «ok» u => cases u; rfl
  unfold checkNestedConsistencyRes at hres
  cases hpos : kLevelLe kI.nlevels (.succ .zero) kI.level with
  | false => rw [hpos] at hres; cases hres
  | true =>
  rw [hpos] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  split at hres; cases hres
  rename_i hprimNot
  have hprim : ((List.range kI.ctors.size).all fun s =>
      if hs : s < kI.ctors.size then
        (List.range kI.ctors[s].size).all fun c =>
          if hc : c < kI.ctors[s].size then
            let kc := kI.ctors[s][c]
            (List.range kc.ordinary.size).all (fun f =>
              if hf : f < kc.ordinary.size then
                kLevelLe kI.nlevels (.imax kc.ordinary[f].level kI.level) kI.level
              else false) &&
            (List.range kc.recursive.size).all (fun r =>
              if hr : r < kc.recursive.size then
                kExprArrNoOcc kE₀.size kc.recursive[r].indices
              else false)
          else false
      else false) = true := by
    simpa [Bool.not_eq_true'] using hprimNot
  -- 1. `levelPos`
  have hLevelPos : Level.succ .zero ≤ I.level := by
    obtain ⟨rlI, hrlI, hEqI⟩ := hHdr.level
    rw [← hEqI]
    exact kLevelLe_sound (hHdr.nlevelsEq ▸ hpos) (.succ .zero) hrlI
  -- 2. `ordSmall` & `recIdxNoHere`
  simp only [List.all_eq_true, List.mem_range] at hprim
  have hOrdSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level := by
    intro s c f
    have hsLt : s.val < kI.ctors.size := hIDen.ctorsSize.symm ▸ s.isLt
    have hs' := hprim s.val hsLt
    simp only [hsLt, ↓reduceDIte, List.all_eq_true, List.mem_range] at hs'
    have hcLt : c.val < kI.ctors[s.val].size := (hIDen.ctorsRow s).symm ▸ c.isLt
    have hc' := hs' c.val hcLt
    simp only [hcLt, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc'
    have hcden := hIDen.ctors s c
    have hfLt : f.val < kI.ctors[s.val][c.val].ordinary.size := hcden.ordinarySize.symm ▸ f.isLt
    have hf' := hc'.1 f.val hfLt
    simp only [hfLt, ↓reduceDIte] at hf'
    obtain ⟨rlF, hrlF, hEqF⟩ := (hcden.ordinary f).level
    obtain ⟨rlI, hrlI, hEqI⟩ := hHdr.level
    change Level.imax ((I.ctors s c).ordinary f).level I.level ≤ I.level
    rw [← hEqI]
    have hEqF' : ⟦rlF⟧ = ((I.ctors s c).ordinary f).level := by simpa [Inductive.map, Ctor.map, Field.map] using hEqF
    rw [← hEqF']
    exact kLevelLe_sound (hHdr.nlevelsEq ▸ hf') (.imax hrlF hrlI) hrlI
  have hRecIdxNoHere : ∀ s c r i,
      ∃ e₀ : Expr ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
        ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl) := by
    intro s c r i
    have hsLt : s.val < kI.ctors.size := hIDen.ctorsSize.symm ▸ s.isLt
    have hs' := hprim s.val hsLt
    simp only [hsLt, ↓reduceDIte, List.all_eq_true, List.mem_range] at hs'
    have hcLt : c.val < kI.ctors[s.val].size := (hIDen.ctorsRow s).symm ▸ c.isLt
    have hc' := hs' c.val hcLt
    simp only [hcLt, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc'
    have hcden := hIDen.ctors s c
    have hrLt : r.val < kI.ctors[s.val][c.val].recursive.size := hcden.recursiveSize.symm ▸ r.isLt
    have hr' := hc'.2 r.val hrLt
    simp only [hrLt, ↓reduceDIte] at hr'
    have hrfden := hcden.recursive r
    have hnoI := kExprArrAll_get hr' i.val (hrfden.indicesSize.symm ▸ i.isLt)
    have hidxDen := hrfden.indices i
    have hEqIdx : Expr.instSelf .here ((((I.map (.step .refl)).ctors s c).recursive r).indices i) =
        ((I.ctors s c).recursive r).indices i := by
      simpa [Inductive.map, Ctor.map, RecField.map] using
        Expr.instSelf_liftSelf_step (sig₀ := .inductive ι) (((I.ctors s c).recursive r).indices i)
    rw [hEqIdx] at hidxDen
    obtain ⟨e₀, _, he₀Eq⟩ := kExprNoOcc_denotes_map hidxDen (hkE₀.size ▸ hnoI)
    exact ⟨e₀, he₀Eq⟩
  -- 3. Positive container graph `S`
  cases hdisc : discoverPosStates fuel kE₀ kI with
  | error _ => rw [hdisc] at hres; cases hres
  | «ok» S =>
    rw [hdisc] at hres
    unfold checkPosGraph at hres
    dsimp only at hres
    split at hres; cases hres
    rename_i hAuxNot
    have hAuxInS : ∀ a < kI.auxSorts.size,
        (if ha : a < kI.auxSorts.size then
          let kaux := kI.auxSorts[a]
          S.contains ⟨kaux.containerPos, kaux.sort, kaux.levels, kaux.params⟩
        else false) = true := by
      have h1 : ((List.range kI.auxSorts.size).all fun a =>
          if ha : a < kI.auxSorts.size then
            let kaux := kI.auxSorts[a]
            S.contains ⟨kaux.containerPos, kaux.sort, kaux.levels, kaux.params⟩
          else false) = true := by
        simpa [Bool.not_eq_true'] using hAuxNot
      simpa [List.all_eq_true, List.mem_range] using h1
    have hStatesOK : ∀ st ∈ S, checkPosStateIn fuel kE₀ kI S st = .ok () := by
      have hgo : ∀ L : List PosState,
          checkPosGraph.go fuel kE₀ kI S L = .ok () →
          ∀ st ∈ L, checkPosStateIn fuel kE₀ kI S st = .ok () := by
        intro L
        induction L with
        | nil => intro _ _ hm; cases hm
        | cons x xs ih =>
          intro hL st hm
          unfold checkPosGraph.go at hL
          cases hx : checkPosStateIn fuel kE₀ kI S x with
          | error _ => rw [hx] at hL; cases hL
          | «ok» u =>
            cases u; rw [hx] at hL
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hx
            · exact ih hL st hm'
      exact hgo S hres
    -- First pass: extract denoted `NestedState E₀ I` + `paramsTyping` + `noProj` for every state in `S`
    have hStateData : ∀ (st : PosState), st ∈ S →
        ∃ (st' : NestedState E₀ I) (kIa : KInductive) (hlt : st.cPos < kE₀.size),
          kE₀[st.cPos] = .«inductive» kIa ∧
          KInductive.Denotes E₀ st'.head kIa (E₀.get st'.head).block ∧
          PosState.Denotes E₀ I st st' ∧
          (∀ q (hq : q < st.params.size), st.params[q].noProj = true) ∧
          (∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
            (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q)) := by
      intro st hstMem
      have hst := hStatesOK st hstMem
      unfold checkPosStateIn at hst
      split at hst; swap; cases hst
      rename_i hlt
      cases hget : kE₀[st.cPos] with
      | «inductive» kIa =>
        rw [hget] at hst; dsimp only at hst
        split at hst; swap; cases hst
        rename_i hszAll
        simp only [Bool.and_eq_true, beq_iff_eq] at hszAll
        obtain ⟨⟨hlvSz, hlvWf⟩, hpsSz⟩ := hszAll
        split at hst; swap; cases hst
        rename_i hsLt
        split at hst; swap; cases hst
        rename_i hcLt
        cases hULb : (!st.params.all (kExprSelfUniform kE₀.size kI.nlevels kI.params.size kI.params.size) ||
            !(if kIa.ctors[st.sort].size > 0 then
                kLevelLe kI.nlevels (.succ .zero) (kIa.level.inst st.levels) &&
                kLevelLe kI.nlevels (kIa.level.inst st.levels) kI.level
              else true)) with
        | true => rw [hULb] at hst; cases hst
        | false =>
        rw [hULb] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst
        cases hparamsTy : noRecCheckTeleArgs kE₀ kI kI.nlevels fuel kI.params st.levels #[] kIa.params st.params with
        | false => rw [hparamsTy] at hst; cases hst
        | true =>
        have hent := hkE₀.entries st.cPos hlt
        rw [hget] at hent
        cases hent with
        | @«inductive» sigA _ ηA hluA hdenA =>
          have hlvSz' : st.levels.size = sigA.nlevels := hlvSz.trans hdenA.nlevelsEq
          have hlvEx : ∀ j : Fin sigA.nlevels,
              ∃ rl : RawLevel ι.nlevels, FLevel.Denotes (st.levels[j.val]'(hlvSz'.symm ▸ j.isLt)) rl := fun j =>
            kLevelWf_denotes (hHdr.nlevelsEq ▸ (by simpa using Array.all_eq_true.mp hlvWf j.val (by simp [hlvSz'])))
          let rls : Fin sigA.nlevels → RawLevel ι.nlevels := fun j => (hlvEx j).choose
          have hrls : ∀ j, FLevel.Denotes (st.levels[j.val]'(hlvSz'.symm ▸ j.isLt)) (rls j) :=
            fun j => (hlvEx j).choose_spec
          have hparamsTy' : noRecCheckTeleArgs kE₀ kI ι.nlevels fuel kI.params st.levels #[] kIa.params st.params = true :=
            hHdr.nlevelsEq ▸ hparamsTy
          have hteleCast : ∀ {b₁ b₂ : Nat} (hb : b₁ = b₂) (Δ : Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0 b₁),
              KTele.Denotes (E₀.snoc (.inductive I)) sigA.nlevels 0 b₁ kIa.params Δ →
              KTele.Denotes (E₀.snoc (.inductive I)) sigA.nlevels 0 b₂ kIa.params
                (cast (congrArg (Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0) hb) Δ) := by
            intro b₁ b₂ hb Δ h; subst hb; exact h
          have hteleA : KTele.Denotes (E₀.snoc (.inductive I)) sigA.nlevels 0 (0 + sigA.nparams)
              kIa.params (cast (congrArg (Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0) (Nat.zero_add sigA.nparams).symm)
                ((E₀.get ηA).block.params.map (.step .refl))) :=
            hteleCast (Nat.zero_add sigA.nparams).symm _ (hdenA.params.map (E₂ := E₀.snoc (.inductive I)) (.step .refl))
          obtain ⟨hpsSz', ps', hpsDen, hpsDefeq⟩ :=
            noRecCheckTeleArgs_sound (a := 0) (prefixArgs := #[]) (σ₀ := fun v => v.elim0)
              hE₀ hkE₀ hHdr hIParamsWF (hHdr.params.map (.step .refl))
              hlvSz' hrls rfl (fun v => v.elim0) hteleA hparamsTy'
          let st' : NestedState E₀ I := {
            sig := sigA
            head := ηA
            sort := ⟨st.sort, hdenA.indicesSize ▸ hsLt⟩
            levels := fun j => ⟦rls j⟧
            params := ps'
          }
          refine ⟨st', kIa, hlt, hget, hdenA,
            ⟨hluA, rfl, hlvSz', fun j => ⟨rls j, hrls j, rfl⟩, hpsSz', hpsDen⟩,
            fun q hq => noRecCheckTeleArgs_noProj hparamsTy' q hq,
            fun q => ?_⟩
          have hdq := hpsDefeq q
          have hparamTyEq : Expr.subst (Fin.append (fun v : Fin 0 => v.elim0) fun prev : Fin q.val => ps' (prev.castLE q.isLt.le))
              (((cast (congrArg (Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0) (Nat.zero_add sigA.nparams).symm)
                  ((E₀.get ηA).block.params.map (.step .refl)) :
                  Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0 (0 + sigA.nparams)).proj q){fun j => (⟦rls j⟧ : Level ι.nlevels)}) =
              (((E₀.snoc (.inductive I)).get (.there ηA)).block.paramType st'.levels st'.params q) := by
            have hblk : ((E₀.snoc (.inductive I)).get (.there ηA)).block = (E₀.get ηA).block.map (.step .refl) := by
              have h1 := congrArg Entry.block (Env.get_map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (Env.Prefix.step .refl) ηA)
              simpa [Entry.block_map, Env.Prefix.sigs, Head.map] using h1
            simp only [Inductive.paramType, hblk, Inductive.map, st']
            have haux : ∀ (P : Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0 sigA.nparams),
                Expr.subst (Fin.append (fun v : Fin 0 => v.elim0) fun prev : Fin q.val => ps' (prev.castLE q.isLt.le))
                  (((cast (congrArg (Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0) (Nat.zero_add sigA.nparams).symm) P :
                      Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0 (0 + sigA.nparams)).proj q){fun j => (⟦rls j⟧ : Level ι.nlevels)}) =
                Expr.subst (fun prev : Fin q.val => ps' (prev.castLE q.isLt.le)) ((P.entry (Nat.zero_le _) q.isLt){fun j => (⟦rls j⟧ : Level ι.nlevels)}) := by
              intro P
              have hqLt0 : q.val < sigA.nparams := q.isLt
              have hsub : (Fin.append (fun v : Fin 0 => v.elim0) fun prev : Fin q.val => ps' (prev.castLE q.isLt.le)) =
                  (fun i : Fin (0 + q.val) => ps' ⟨i.val, by have := i.isLt; omega⟩) := by
                funext i; cases i using Fin.addCases with
                | left v => exact v.elim0
                | right p => simp only [Fin.append_right]; exact congrArg ps' (Fin.ext (by simp))
              rw [hsub, Ctx.proj_eq_entry]
              have hgen : ∀ (m : Nat) (hm : sigA.nparams = m) (qm : Nat) (hqm : q.val = qm)
                  (hqLt : qm < m) (P : Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0 sigA.nparams),
                  Expr.subst (fun i : Fin qm => ps' ⟨i.val, by have := i.isLt; omega⟩)
                    (((cast (congrArg (Ctx (ζ₀.snoc (.inductive ι)) sigA.nlevels 0) hm) P).entry (Nat.zero_le _) hqLt){fun j => (⟦rls j⟧ : Level ι.nlevels)}) =
                  Expr.subst (fun prev : Fin q.val => ps' (prev.castLE q.isLt.le)) ((P.entry (Nat.zero_le _) q.isLt){fun j => (⟦rls j⟧ : Level ι.nlevels)}) := by
                intro m hm qm hqm hqLt P
                subst hm; subst hqm; rfl
              exact hgen (0 + sigA.nparams) (Nat.zero_add _).symm (0 + q.val) (Nat.zero_add _).symm (by omega) P
            rw [haux, Ctx.entry_instL]
          simpa only [hparamTyEq] using hdq
      | _ => rw [hget] at hst; cases hst
    let S' : Fin S.length → NestedState E₀ I := fun k => (hStateData S[k.val] (List.getElem_mem k.isLt)).choose
    have hSDen : ∀ k : Fin S.length, PosState.Denotes E₀ I S[k.val] (S' k) :=
      fun k => (hStateData S[k.val] (List.getElem_mem k.isLt)).choose_spec.choose_spec.choose_spec.2.2.1
    have hSnp : ∀ k : Fin S.length, ∀ q (hq : q < S[k.val].params.size), S[k.val].params[q].noProj = true :=
      fun k => (hStateData S[k.val] (List.getElem_mem k.isLt)).choose_spec.choose_spec.choose_spec.2.2.2.1
    have hrawInst : ∀ {ℓ₁ ℓ₂ : Nat} (rl : RawLevel ℓ₁) (rls : Param ℓ₁ → RawLevel ℓ₂),
        (⟦rl{rls}⟧ : Level ℓ₂) = (⟦rl⟧ : Level ℓ₁){fun j : Param ℓ₁ => (⟦rls j⟧ : Level ℓ₂)} := by
      intro ℓ₁ ℓ₂ rl rls
      induction rl with
      | zero => rfl
      | succ l ih => exact congrArg Level.succ ih
      | max l₁ l₂ ih₁ ih₂ => exact congrArg₂ Level.max ih₁ ih₂
      | imax l₁ l₂ ih₁ ih₂ => exact congrArg₂ Level.imax ih₁ ih₂
      | param i => rfl
    -- Second pass: verify `Nonempty (NestedStateValid S' st')` for every state in `S`
    have hValidOne : ∀ (st : PosState) (st' : NestedState E₀ I),
        (∃ (kIa : KInductive) (hlt : st.cPos < kE₀.size),
          kE₀[st.cPos] = .«inductive» kIa ∧
          KInductive.Denotes E₀ st'.head kIa (E₀.get st'.head).block ∧
          PosState.Denotes E₀ I st st' ∧
          (∀ q (hq : q < st.params.size), st.params[q].noProj = true) ∧
          (∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
            (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q))) →
        checkPosStateIn fuel kE₀ kI S st = .ok () →
        Nonempty (NestedStateValid (E₀ := E₀) (I := I) S' st') := by
      intro st st' hspec hst0
      obtain ⟨kIa, hlt, hget, hdenA, hstDen, hstNp, hparamsDefeq⟩ := hspec
      rcases st with ⟨cPos, sort, levels, params⟩
      have hsortEq : sort = st'.sort.val := hstDen.sortEq
      subst hsortEq
      unfold checkPosStateIn at hst0
      simp only [hlt, ↓reduceDIte] at hst0
      rw [hget] at hst0; dsimp only at hst0
      cases hszCond : (levels.size == kIa.nlevels && levels.all (kLevelWf kI.nlevels) && params.size == kIa.params.size) with
      | false => rw [hszCond] at hst0; cases hst0
      | true =>
        rw [hszCond] at hst0; simp only [↓reduceIte] at hst0
        by_cases hsLt : st'.sort.val < kIa.indices.size
        · simp only [hsLt, ↓reduceDIte] at hst0
          by_cases hcLt : st'.sort.val < kIa.ctors.size
          · simp only [hcLt, ↓reduceDIte] at hst0
            cases hULb : (!params.all (kExprSelfUniform kE₀.size kI.nlevels kI.params.size kI.params.size) ||
                !(if kIa.ctors[st'.sort.val].size > 0 then
                    kLevelLe kI.nlevels (.succ .zero) (kIa.level.inst levels) &&
                    kLevelLe kI.nlevels (kIa.level.inst levels) kI.level
                  else true)) with
            | true => rw [hULb] at hst0; cases hst0
            | false =>
            rw [hULb] at hst0; simp only [Bool.false_eq_true, ↓reduceIte] at hst0
            have hUL : (params.all (kExprSelfUniform kE₀.size kI.nlevels kI.params.size kI.params.size)) = true ∧
                (if kIa.ctors[st'.sort.val].size > 0 then
                  kLevelLe kI.nlevels (.succ .zero) (kIa.level.inst levels) &&
                  kLevelLe kI.nlevels (kIa.level.inst levels) kI.level
                else true) = true := by
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hULb
              exact hULb
            obtain ⟨hUnif, hLvl⟩ := hUL
            cases hptB : noRecCheckTeleArgs kE₀ kI kI.nlevels fuel kI.params levels #[] kIa.params params with
            | false => rw [hptB] at hst0; cases hst0
            | true =>
            rw [hptB] at hst0; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst0
            cases hIdx : checkPosIdxDomains fuel kE₀ kI ⟨cPos, st'.sort.val, levels, params⟩ kIa.indices[st'.sort.val] with
            | error _ => rw [hIdx] at hst0; cases hst0
            | «ok» uIdx =>
              cases uIdx; rw [hIdx] at hst0
              have hCtorsSizeEq : kIa.ctors[st'.sort.val].size = st'.sig.nctors st'.sort :=
                hdenA.ctorsRow st'.sort
              have hGoCtors : ∀ (c₀ : Nat) (c : Nat) (hc0 : c₀ ≤ c) (hcCLt : c < kIa.ctors[st'.sort.val].size),
                  checkPosStateIn.goCtors fuel kE₀ kI S ⟨cPos, st'.sort.val, levels, params⟩ kIa kIa.ctors[st'.sort.val] c₀ = .ok () →
                  match checkPosOrdFields fuel kE₀ kI S ⟨cPos, st'.sort.val, levels, params⟩ kIa.ctors[st'.sort.val][c].ordinary with
                  | .error _ => False
                  | .ok childFields =>
                    ((List.range kIa.ctors[st'.sort.val][c].targetIndices.size).all fun i =>
                      if hi : i < kIa.ctors[st'.sort.val][c].targetIndices.size then
                        let nOrd := kIa.ctors[st'.sort.val][c].ordinary.size
                        let args := params.map (·.lift 0 nOrd) ++
                          Array.ofFn (fun q : Fin nOrd => KExpr.bvar (nOrd - 1 - q.val))
                        let ti := kIa.ctors[st'.sort.val][c].targetIndices[i].instSubst levels args 0
                        kExprNoOcc kE₀.size ti && kExprAvoidsFields childFields nOrd 0 ti
                      else false) = true ∧
                    ((List.range kIa.ctors[st'.sort.val][c].recursive.size).all fun r =>
                      if hr : r < kIa.ctors[st'.sort.val][c].recursive.size then
                        let nOrd := kIa.ctors[st'.sort.val][c].ordinary.size
                        let krf := kIa.ctors[st'.sort.val][c].recursive[r]
                        let teleOk := (List.range krf.tele.size).all fun j =>
                          if hj : j < krf.tele.size then
                            let shift := nOrd + j
                            let args := params.map (·.lift 0 shift) ++
                              Array.ofFn (fun q : Fin shift => KExpr.bvar (shift - 1 - q.val))
                            let bTy := krf.tele[j].instSubst levels args 0
                            kExprNoOcc kE₀.size bTy && kExprAvoidsFields childFields nOrd j bTy
                          else false
                        let idxROk := (List.range krf.indices.size).all fun i =>
                          if hi : i < krf.indices.size then
                            let shift := nOrd + krf.tele.size
                            let args := params.map (·.lift 0 shift) ++
                              Array.ofFn (fun q : Fin shift => KExpr.bvar (shift - 1 - q.val))
                            let rIdx := krf.indices[i].instSubst levels args 0
                            kExprNoOcc kE₀.size rIdx && kExprAvoidsFields childFields nOrd krf.tele.size rIdx
                          else false
                        let tgtStateOk :=
                          match krf.target with
                          | .inl s₁ => S.contains ⟨cPos, s₁, levels, params⟩
                          | .inr a₁ =>
                            if ha₁ : a₁ < kIa.auxSorts.size then
                              let kaux₁ := kIa.auxSorts[a₁]
                              S.contains ⟨kaux₁.containerPos, kaux₁.sort,
                                kaux₁.levels.map (·.inst levels),
                                kaux₁.params.map (·.instSubst levels params 0)⟩
                            else false
                        teleOk && idxROk && tgtStateOk
                      else false) = true := by
                intro c₀ c hc0 hcCLt hgoC
                induction hrem : kIa.ctors[st'.sort.val].size - c₀ generalizing c₀ with
                | zero => omega
                | succ d ih =>
                  unfold checkPosStateIn.goCtors at hgoC
                  have hc0Lt : c₀ < kIa.ctors[st'.sort.val].size := by omega
                  simp only [hc0Lt, ↓reduceDIte] at hgoC
                  cases hord : checkPosOrdFields fuel kE₀ kI S ⟨cPos, st'.sort.val, levels, params⟩ kIa.ctors[st'.sort.val][c₀].ordinary with
                  | error _ => rw [hord] at hgoC; cases hgoC
                  | «ok» childFields =>
                    rw [hord] at hgoC; dsimp only at hgoC
                    split at hgoC; swap; cases hgoC
                    rename_i htr
                    by_cases hcc : c₀ = c
                    · subst hcc
                      rw [hord]
                      simp only [Bool.and_eq_true] at htr
                      exact ⟨htr.1, htr.2⟩
                    · exact ih (c₀ + 1) (by omega) hgoC (by omega)
              exact ⟨{
                paramsUniform := fun q => by
                  have hq := Array.all_eq_true.mp hUnif q.val (by rw [hstDen.paramsSize]; exact q.isLt)
                  rw [hkE₀.size, hHdr.nlevelsEq, hHdr.params.size] at hq
                  exact kExprSelfUniform_denotes le_rfl (hstDen.params q) hq
                paramsTyping := hparamsDefeq
                idxDomainsIndependent := checkPosIdxDomains_sound hE₀ hkE₀ hHdr hIParamsWF hstDen
                  hparamsDefeq (hdenA.indices st'.sort) hIdx
                levelPos := fun hpos => by
                  have hcsPos : kIa.ctors[st'.sort.val].size > 0 := by omega
                  simp only [hcsPos, ↓reduceIte, Bool.and_eq_true] at hLvl
                  obtain ⟨rlA, hrlA, hEqA⟩ := hdenA.level
                  let rls : Fin st'.sig.nlevels → RawLevel ι.nlevels := fun j => (hstDen.levels j).choose
                  have hrls : ∀ j, FLevel.Denotes (levels[j.val]'(hstDen.levelsSize.symm ▸ j.isLt)) (rls j) :=
                    fun j => (hstDen.levels j).choose_spec.1
                  have hrlsEq : (fun j => (⟦rls j⟧ : Level ι.nlevels)) = st'.levels :=
                    funext fun j => (hstDen.levels j).choose_spec.2
                  have hinst := FLevel.Denotes.inst hstDen.levelsSize hrls hrlA
                  have hle := kLevelLe_sound (hHdr.nlevelsEq ▸ hLvl.1) (.succ .zero) hinst
                  rw [hrawInst, hrlsEq, hEqA] at hle
                  exact hle
                levelLe := fun hpos => by
                  have hcsPos : kIa.ctors[st'.sort.val].size > 0 := by omega
                  simp only [hcsPos, ↓reduceIte, Bool.and_eq_true] at hLvl
                  obtain ⟨rlA, hrlA, hEqA⟩ := hdenA.level
                  obtain ⟨rlI, hrlI, hEqI⟩ := hHdr.level
                  let rls : Fin st'.sig.nlevels → RawLevel ι.nlevels := fun j => (hstDen.levels j).choose
                  have hrls : ∀ j, FLevel.Denotes (levels[j.val]'(hstDen.levelsSize.symm ▸ j.isLt)) (rls j) :=
                    fun j => (hstDen.levels j).choose_spec.1
                  have hrlsEq : (fun j => (⟦rls j⟧ : Level ι.nlevels)) = st'.levels :=
                    funext fun j => (hstDen.levels j).choose_spec.2
                  have hinst := FLevel.Denotes.inst hstDen.levelsSize hrls hrlA
                  have hle := kLevelLe_sound (hHdr.nlevelsEq ▸ hLvl.2) hinst hrlI
                  rw [hrawInst, hrlsEq, hEqA, hEqI] at hle
                  exact hle
                ctors := fun c => by
                  have hcCLt : c.val < kIa.ctors[st'.sort.val].size := by omega
                  have hcdenA := hdenA.ctors st'.sort c
                  have hcRes := hGoCtors 0 c.val (Nat.zero_le _) hcCLt hst0
                  cases hord : checkPosOrdFields fuel kE₀ kI S ⟨cPos, st'.sort.val, levels, params⟩ kIa.ctors[st'.sort.val][c.val].ordinary with
                  | error _ => rw [hord] at hcRes; exact hcRes.elim
                  | «ok» childFields =>
                  rw [hord] at hcRes
                  obtain ⟨htgtCheck, hrecCheck⟩ := hcRes
                  simp only [List.all_eq_true, List.mem_range] at htgtCheck hrecCheck
                  have hordSz' : kIa.ctors[st'.sort.val][c.val].ordinary.size = (st'.sig.ctors st'.sort c).nfields :=
                    hcdenA.ordinarySize
                  have hordDen' : ∀ f : Fin (st'.sig.ctors st'.sort c).nfields,
                      KExpr.Denotes E₀ st'.sig.nlevels (st'.sig.nparams + f.val)
                        (kIa.ctors[st'.sort.val][c.val].ordinary[f.val]'(by rw [hordSz']; exact f.isLt)).type
                        (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type := fun f =>
                    (hcdenA.ordinary f).type
                  obtain ⟨hcfMem, hordNC, hordCh⟩ :=
                    checkPosOrdFields_sound hE₀ hkE₀ hHdr hIParamsWF rfl hSDen hSnp hstDen hparamsDefeq hordSz' hordDen' hord
                  let isCh : Fin (st'.sig.ctors st'.sort c).nfields → Bool := fun f => childFields.contains f.val
                  exact {
                    isChild := isCh
                    ordNonChild := hordNC
                    ordChild := fun f hf => Classical.choice (hordCh f hf)
                    targetNoHere := fun i => by
                      have hiLt : i.val < kIa.ctors[st'.sort.val][c.val].targetIndices.size :=
                        hcdenA.targetSize.symm ▸ i.isLt
                      have hiCheck := htgtCheck i.val hiLt
                      simp only [hiLt, ↓reduceDIte, Bool.and_eq_true] at hiCheck
                      have htiDen := hstDen.substParams (hcdenA.targetIndices i)
                      have htiNo := hiCheck.1
                      rw [hkE₀.size, hordSz'] at htiNo
                      have htiAvB := hiCheck.2
                      rw [hordSz'] at htiAvB
                      obtain ⟨ti₀, hti₀Den, hti₀Eq⟩ := kExprNoOcc_denotes_map htiDen htiNo
                      have htiAv := kExprAvoidsFields_denotes le_rfl (fun f hf _ => hcfMem f hf) hti₀Den
                        (kExprNoOcc_noProj htiNo) htiAvB
                      exact ⟨ti₀, hti₀Eq, htiAv⟩
                    recTeleNoHere := fun r j => by
                      have hrLt : r.val < kIa.ctors[st'.sort.val][c.val].recursive.size :=
                        hcdenA.recursiveSize.symm ▸ r.isLt
                      have hrCheck := hrecCheck r.val hrLt
                      simp only [hrLt, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrCheck
                      have hrfden := hcdenA.recursive r
                      have hjLt : j.val < kIa.ctors[st'.sort.val][c.val].recursive[r.val].tele.size := by
                        have := hrfden.tele.size; omega
                      have hjCheck := hrCheck.1.1 j.val hjLt
                      simp only [hjLt, ↓reduceDIte, Bool.and_eq_true] at hjCheck
                      have hbDen0 : KExpr.Denotes E₀ st'.sig.nlevels
                          (st'.sig.nparams + (st'.sig.ctors st'.sort c).nfields + j.val)
                          kIa.ctors[st'.sort.val][c.val].recursive[r.val].tele[j.val]
                          ((((E₀.get st'.head).block.ctors st'.sort c).recursive r).tele.proj j) := by
                        have he := hrfden.tele.entries j.val (by omega)
                        rw [Ctx.proj_eq_entry]
                        exact he
                      have hbDen := hstDen.substParams₂ hbDen0
                      have hbNo := hjCheck.1
                      rw [hkE₀.size, hordSz'] at hbNo
                      have hbAvB := hjCheck.2
                      rw [hordSz'] at hbAvB
                      obtain ⟨b₀, hb₀Den, hb₀Eq⟩ := kExprNoOcc_denotes_map hbDen hbNo
                      have hbAv := kExprAvoidsFields_denotes le_rfl (fun f hf _ => hcfMem f hf) hb₀Den
                        (kExprNoOcc_noProj hbNo) hbAvB
                      exact ⟨b₀, hb₀Eq, hbAv⟩
                    recIdxNoHere := fun r i => by
                      have hrLt : r.val < kIa.ctors[st'.sort.val][c.val].recursive.size :=
                        hcdenA.recursiveSize.symm ▸ r.isLt
                      have hrCheck := hrecCheck r.val hrLt
                      simp only [hrLt, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrCheck
                      have hrfden := hcdenA.recursive r
                      have hiLt : i.val < kIa.ctors[st'.sort.val][c.val].recursive[r.val].indices.size := by
                        have := hrfden.indicesSize; omega
                      have hiCheck := hrCheck.1.2 i.val hiLt
                      simp only [hiLt, ↓reduceDIte, Bool.and_eq_true] at hiCheck
                      have hteleSz : kIa.ctors[st'.sort.val][c.val].recursive[r.val].tele.size =
                          (st'.sig.ctors st'.sort c).recursiveArity r := by
                        have := hrfden.tele.size; omega
                      have hrDen := hstDen.substParams₂ (hrfden.indices i)
                      have hrNo := hiCheck.1
                      rw [hkE₀.size, hordSz', hteleSz] at hrNo
                      have hrAvB := hiCheck.2
                      rw [hordSz', hteleSz] at hrAvB
                      obtain ⟨r₀, hr₀Den, hr₀Eq⟩ := kExprNoOcc_denotes_map hrDen hrNo
                      have hrAv := kExprAvoidsFields_denotes le_rfl (fun f hf _ => hcfMem f hf) hr₀Den
                        (kExprNoOcc_noProj hrNo) hrAvB
                      exact ⟨r₀, hr₀Eq, hrAv⟩
                    recTarget := fun r => by
                      have hrLt : r.val < kIa.ctors[st'.sort.val][c.val].recursive.size :=
                        hcdenA.recursiveSize.symm ▸ r.isLt
                      have hrCheck := hrecCheck r.val hrLt
                      simp only [hrLt, ↓reduceDIte, Bool.and_eq_true] at hrCheck
                      have htgtS := hrCheck.2
                      have hrfden := hcdenA.recursive r
                      have hrtEq := hrfden.targetEq
                      cases hrt : (st'.sig.ctors st'.sort c).recursiveTarget r with
                      | inl s₁ =>
                        have hkrt : kIa.ctors[st'.sort.val][c.val].recursive[r.val].target = .inl s₁.val := by
                          simpa [hrt, IndSig.sortIdxToSum] using hrtEq
                        rw [hkrt] at htgtS
                        have hmem := List.contains_iff_mem.mp htgtS
                        obtain ⟨idxNat, hidxLt, hSget⟩ := List.mem_iff_getElem.mp hmem
                        let k' : Fin S.length := ⟨idxNat, hidxLt⟩
                        refine ⟨k', ?_⟩
                        unfold NestedRecTargetMatches
                        rw [hrt]
                        have hk'Den := hSDen k'
                        rw [hSget] at hk'Den
                        exact PosState.Denotes.unique hk'Den
                          ⟨hstDen.lookup, rfl, hstDen.levelsSize, hstDen.levels, hstDen.paramsSize, hstDen.params⟩
                          (hSget ▸ hSnp k')
                      | inr a₁ =>
                        have hkrt : kIa.ctors[st'.sort.val][c.val].recursive[r.val].target = .inr a₁.val := by
                          simpa [hrt, IndSig.sortIdxToSum] using hrtEq
                        rw [hkrt] at htgtS
                        dsimp only at htgtS
                        have ha₁Lt : a₁.val < kIa.auxSorts.size := hdenA.auxSize.symm ▸ a₁.isLt
                        simp only [ha₁Lt, ↓reduceDIte] at htgtS
                        have hmem := List.contains_iff_mem.mp htgtS
                        obtain ⟨idxNat, hidxLt, hSget⟩ := List.mem_iff_getElem.mp hmem
                        let k' : Fin S.length := ⟨idxNat, hidxLt⟩
                        refine ⟨k', ?_⟩
                        unfold NestedRecTargetMatches
                        rw [hrt]
                        have hauxDen := hdenA.auxSorts a₁
                        have hk'Den := hSDen k'
                        rw [hSget] at hk'Den
                        let rls : Fin st'.sig.nlevels → RawLevel ι.nlevels := fun j => (hstDen.levels j).choose
                        have hrls : ∀ j, FLevel.Denotes (levels[j.val]'(hstDen.levelsSize.symm ▸ j.isLt)) (rls j) :=
                          fun j => (hstDen.levels j).choose_spec.1
                        have hrlsEq : (fun j => (⟦rls j⟧ : Level ι.nlevels)) = st'.levels :=
                          funext fun j => (hstDen.levels j).choose_spec.2
                        refine PosState.Denotes.unique hk'Den ?_ (hSget ▸ hSnp k')
                        refine ⟨hauxDen.containerLookup, hauxDen.sortEq, by simp [hauxDen.levelsSize], ?_,
                          by simp [hauxDen.paramsSize], ?_⟩
                        · intro j
                          obtain ⟨rlj, hrlj, hEqj⟩ := hauxDen.levels j
                          refine ⟨rlj{rls}, ?_, ?_⟩
                          · dsimp only; rw [Array.getElem_map]
                            exact FLevel.Denotes.inst hstDen.levelsSize hrls hrlj
                          · rw [hrawInst, hrlsEq, hEqj]; rfl
                        · intro q
                          have hqDen := hauxDen.params q
                          have hsub := KExpr.instSubst0_denotes hstDen.levelsSize hrls
                            hstDen.paramsSize hstDen.params (hqDen.map (.step .refl))
                          dsimp only; rw [Array.getElem_map]
                          rw [hrlsEq] at hsub
                          exact hsub
                  }
              }⟩
          · simp only [hcLt, ↓reduceDIte] at hst0; cases hst0
        · simp only [hsLt, ↓reduceDIte] at hst0; cases hst0
    have hValid : ∀ k : Fin S.length, Nonempty (NestedStateValid (E₀ := E₀) (I := I) S' (S' k)) := fun k =>
      hValidOne S[k.val] (S' k) (hStateData S[k.val] (List.getElem_mem k.isLt)).choose_spec
        (hStatesOK S[k.val] (List.getElem_mem k.isLt))
    -- Third pass: match every `a : Fin ι.nnested` to its state in `S'`
    have hAuxMatch : ∀ a : Fin ι.nnested, ∃ k : Fin S.length, S' k = NestedState.ofAux I a := by
      intro a
      have haLt : a.val < kI.auxSorts.size := hIDen.auxSize.symm ▸ a.isLt
      have haIn := hAuxInS a.val haLt
      simp only [haLt, ↓reduceDIte] at haIn
      have hmem := List.contains_iff_mem.mp haIn
      obtain ⟨idxNat, hidxLt, hSget⟩ := List.mem_iff_getElem.mp hmem
      let k : Fin S.length := ⟨idxNat, hidxLt⟩
      refine ⟨k, ?_⟩
      have hkDen := hSDen k
      rw [hSget] at hkDen
      have hauxDen := hIDen.auxSorts a
      have hluA : ζ₀.lookup kI.auxSorts[a.val].containerPos = some ⟨.inductive (I.auxSorts a).containerSig, (I.auxSorts a).head⟩ := by
        have hlu' := hauxDen.containerLookup
        have hne : kI.auxSorts[a.val].containerPos ≠ ζ₀.length := by
          intro heq
          rw [heq] at hlu'
          simp only [Sigs.lookup, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hlu'
          obtain ⟨h1, h2⟩ := hlu'
          have hneHead : ∀ {s₁ s₂ : Sig} (heq : s₁ = s₂) {η₀ : Head ζ₀ s₂},
              ¬ HEq (Head.here : Head (ζ₀.snoc s₁) s₁) (Head.there η₀ : Head (ζ₀.snoc s₁) s₂) := by
            intro s₁ s₂ heq η₀ h; subst heq; cases eq_of_heq h
          exact hneHead h1 h2
        obtain ⟨η₀, hlu₀, hηEq⟩ := sigs_lookup_snoc_unstep hlu' hne
        have hη : η₀ = (I.auxSorts a).head := by cases hηEq; rfl
        subst hη
        exact hlu₀
      refine PosState.Denotes.unique hkDen ?_ (hSget ▸ hSnp k)
      refine ⟨hluA, hauxDen.sortEq, hauxDen.levelsSize, hauxDen.levels, hauxDen.paramsSize, fun q => ?_⟩
      have hqDen := hauxDen.params q
      have hEqP : (((I.map (.step .refl)).auxSorts a).params q).instSelf .here = (I.auxSorts a).params q := by
        simpa [Inductive.map, AuxSort.map] using
          Expr.instSelf_liftSelf_step (sig₀ := .inductive ι) ((I.auxSorts a).params q)
      rw [hEqP] at hqDen
      exact hqDen
    exact {
      levelPos := hLevelPos
      ordSmall := hOrdSmall
      recSmall := hRecSmall
      recIdxNoHere := hRecIdxNoHere
      graph := ⟨S.length, S', fun a => (hAuxMatch a).choose, fun k => Classical.choice (hValid k), fun a => (hAuxMatch a).choose_spec⟩
    }

end Metalean.Checker.Value
