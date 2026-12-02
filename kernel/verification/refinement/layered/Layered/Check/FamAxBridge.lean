import Metalean.Checker.Value.NoRecSound
import Metalean.Checker.Value.PartialHead

/-!
# Family-Only Axiom World → `DefeqNoRec` Bridge (`FamAxBridge`)

During inductive-block checking (`kernel/src/inductive.rs`), constructors and nested-container
parameters are checked after the `m` primary type formers `T_0, ..., T_{m-1}` have been declared
(with no constructors, recursors, ι/K reductions, projections, or structure-η on the new block).

This module formalizes that staged family-only axiom extension:
- `famAxSigs ζ₀ ℓ₀ k` and `famAxEnv E₀ params indices level`: extends a well-formed environment
  `E₀` with `k ≤ nsorts` opaque axioms `T_s : Π params, Π (indices s), Sort level`.
- `famAxEnv_envWF`: `EnvWF E₀` plus telescope well-formedness of `params` and `indices` gives
  `EnvWF (famAxEnv E₀ params indices level)`.
- `substFamAx`: structural translation from `famAxSigs ζ₀ ι.nlevels ι.nsorts` into
  `ζ₀.snoc (.inductive ι)`, sending every predecessor head `η₀` to `.there η₀` and every family
  axiom `s` at levels `ls` to `(indHeadSpec (E₀.snoc (.inductive I)) .here s ls).term.wkClosed`.
- `famAx_to_noRec`: every `Defeq` derivation in `famAxEnv` translates directly into
  `DefeqNoRec E₀ I` (for any `I : Inductive ζ₀ ι` with matching header `(params, indices, level)`),
  plus `TypeEqNoRec` and `TeleWFNoRec` corollaries.
- `famIndTerm_apps_defeqNoRec` and `CtxEquivNoRec` / `TeleEquivNoRec` transport: β-saturates
  applied family-axiom terms `(famIndTerm E₀ I s ls).wkClosed.apps (Fin.append ps is)` to bare
  `.ind .here s ls ps is` in `DefeqNoRec E₀ I` and transports `DefeqNoRec` / `TypeEqNoRec` /
  `TeleWFNoRec` across `TypeEqNoRec`-equivalent contexts and telescopes.
-/

set_option autoImplicit false

open CategoryTheory Metalean Metalean.Checker.Value

namespace Layered.Check

/-! ### 1. Family-Only Axiom Extension `famAxSigs` & `famAxEnv` -/

/-- Signature extending `ζ₀` with `k` opaque axioms of universe arity `ℓ₀`. -/
def famAxSigs (ζ₀ : Sigs) (ℓ₀ : Nat) : Nat → Sigs
  | 0 => ζ₀
  | k + 1 => (famAxSigs ζ₀ ℓ₀ k).snoc (.const .axiom ℓ₀)

/-- Signature inclusion `ζ₀ ⟶ famAxSigs ζ₀ ℓ₀ k`. -/
def famAxPrefix (ζ₀ : Sigs) (ℓ₀ : Nat) : (k : Nat) → (ζ₀ ⟶ famAxSigs ζ₀ ℓ₀ k)
  | 0 => .refl
  | k + 1 => .step (famAxPrefix ζ₀ ℓ₀ k)

/-- The `j`-th family axiom head (`j < k`) inside `famAxSigs ζ₀ ℓ₀ k`. -/
def famAxHeadOf (ζ₀ : Sigs) (ℓ₀ : Nat) : (k : Nat) → Fin k → Head (famAxSigs ζ₀ ℓ₀ k) (.const .axiom ℓ₀)
  | 0, j => j.elim0
  | k + 1, j =>
    if h : j.val = k then .here
    else .there (famAxHeadOf ζ₀ ℓ₀ k ⟨j.val, by omega⟩)

/-- Classification of any head in `famAxSigs ζ₀ ℓ₀ k` into either a predecessor head in `ζ₀` or one
of the `k` family axioms `Fin k`. -/
inductive FamAxHead (ζ₀ : Sigs) (ℓ₀ : Nat) :
    (k : Nat) → {sig : Sig} → Head (famAxSigs ζ₀ ℓ₀ k) sig → Type where
  | base {k : Nat} {sig : Sig} (η : Head ζ₀ sig) :
      FamAxHead ζ₀ ℓ₀ k (η.map (famAxPrefix ζ₀ ℓ₀ k))
  | fam {k : Nat} (s : Fin k) :
      FamAxHead ζ₀ ℓ₀ k (famAxHeadOf ζ₀ ℓ₀ k s)

/-- Classify any head in `famAxSigs ζ₀ ℓ₀ k`. -/
def classifyFamAxHead (ζ₀ : Sigs) (ℓ₀ : Nat) :
    (k : Nat) → {sig : Sig} → (η : Head (famAxSigs ζ₀ ℓ₀ k) sig) → FamAxHead ζ₀ ℓ₀ k η
  | 0, _, η => .base η
  | k + 1, _, η =>
    match η with
    | .here =>
      have h : famAxHeadOf ζ₀ ℓ₀ (k + 1) ⟨k, Nat.lt_succ_self k⟩ = .here := by
        simp only [famAxHeadOf, ↓reduceDIte]; rfl
      h ▸ .fam ⟨k, Nat.lt_succ_self k⟩
    | .there η' =>
      match classifyFamAxHead ζ₀ ℓ₀ k η' with
      | .base η₀ => .base η₀
      | .fam s =>
        have h : (famAxHeadOf ζ₀ ℓ₀ k s).there =
            famAxHeadOf ζ₀ ℓ₀ (k + 1) ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ := by
          have hne : s.val ≠ k := Nat.ne_of_lt s.isLt
          simp only [famAxHeadOf, hne, ↓reduceDIte]
        h ▸ .fam ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩

/-- For any signature other than `.const .axiom ℓ₀`, every head in `famAxSigs ζ₀ ℓ₀ k` comes from
a predecessor head in `ζ₀`. -/
def unstepFamAxHead {ζ₀ : Sigs} {ℓ₀ k : Nat} {sig : Sig}
    (hne : sig ≠ .const .axiom ℓ₀) (η : Head (famAxSigs ζ₀ ℓ₀ k) sig) :
    { η₀ : Head ζ₀ sig // η = η₀.map (famAxPrefix ζ₀ ℓ₀ k) } :=
  match classifyFamAxHead ζ₀ ℓ₀ k η with
  | .base η₀ => ⟨η₀, rfl⟩
  | .fam _ => (hne rfl).elim

/-- Closed Pi-type of family `s` in `ζ₀`: `Π params, Π (indices s), Sort level`. -/
def famFormerType {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (params : Ctx ζ₀ ℓ₀ 0 np) (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) (s : Fin nsorts) : Expr ζ₀ ℓ₀ 0 :=
  (params ++ indices s).pi (.sort level)

/-- Environment extending `E₀` with the first `k ≤ nsorts` family axioms `T_0, ..., T_{k-1}`. -/
def famAxEnvAux {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) : (k : Nat) → (hk : k ≤ nsorts) → Env (famAxSigs ζ₀ ℓ₀ k)
  | 0, _ => E₀
  | k + 1, hk =>
    (famAxEnvAux E₀ params indices level k (Nat.le_of_succ_le hk)).snoc
      (.axiom ((famFormerType params indices level ⟨k, hk⟩).map (famAxPrefix ζ₀ ℓ₀ k)))

/-- Environment prefix `E₀.as ⟶ (famAxEnvAux E₀ ... k hk).as`. -/
def famAxEnvPrefix {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) : (k : Nat) → (hk : k ≤ nsorts) →
    (E₀.as ⟶ (famAxEnvAux E₀ params indices level k hk).as)
  | 0, _ => .refl
  | k + 1, hk => .step (famAxEnvPrefix E₀ params indices level k (Nat.le_of_succ_le hk))

theorem famAxEnvPrefix_sigs {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) (k : Nat) (hk : k ≤ nsorts) :
    (famAxEnvPrefix E₀ params indices level k hk).sigs = famAxPrefix ζ₀ ℓ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Sigs.Prefix.step (ih (Nat.le_of_succ_le hk))

/-- Full family-only axiom environment extending `E₀` with all `nsorts` primary type formers. -/
abbrev famAxEnv {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) : Env (famAxSigs ζ₀ ℓ₀ nsorts) :=
  famAxEnvAux E₀ params indices level nsorts (Nat.le_refl nsorts)

/-- Every family former type `Π params, Π (indices s), Sort level` is a well-formed type in `E₀`. -/
theorem famFormerType_isType {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    {E₀ : Env ζ₀} {params : Ctx ζ₀ ℓ₀ 0 np}
    {indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s)} {level : Level ℓ₀}
    (hp : TeleWF E₀ (fun _ => True) .nil params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) params (indices s)) (s : Fin nsorts) :
    E₀[.nil] ⊢ famFormerType params indices level s typ := by
  unfold famFormerType
  have hpi : TeleWF E₀ (fun _ => True) .nil (params ++ indices s) :=
    hp.append (by simpa using hi s)
  have hctx : E₀[(.nil : Ctx ζ₀ ℓ₀ 0 0) ++ (params ++ indices s)] ⊢ ok :=
    hpi.appendCtxWF .nil
  have hsort : E₀[(.nil : Ctx ζ₀ ℓ₀ 0 0) ++ (params ++ indices s)] ⊢ .sort level : .sort (.succ level) :=
    .sortDF
  exact Ctx.pi_isType (Γ := .nil) (Δ := params ++ indices s) hctx hsort

/-- `famAxEnvAux` preserves `EnvWF`. -/
theorem famAxEnvAux_envWF {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    {E₀ : Env ζ₀} {params : Ctx ζ₀ ℓ₀ 0 np}
    {indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s)} {level : Level ℓ₀}
    (hE₀ : EnvWF E₀)
    (hp : TeleWF E₀ (fun _ => True) .nil params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) params (indices s)) :
    ∀ (k : Nat) (hk : k ≤ nsorts), EnvWF (famAxEnvAux E₀ params indices level k hk)
  | 0, _ => hE₀
  | k + 1, hk => by
    have hprev := famAxEnvAux_envWF (level := level) hE₀ hp hi k (Nat.le_of_succ_le hk)
    obtain ⟨u, hty⟩ := famFormerType_isType (level := level) hp hi ⟨k, hk⟩
    have hmap := Defeq.map (famAxEnvPrefix E₀ params indices level k (Nat.le_of_succ_le hk)) hty
    rw [famAxEnvPrefix_sigs] at hmap
    exact .snoc hprev (.«axiom» ⟨u, by simpa using hmap⟩)

/-- `famAxEnv` is well-formed whenever `E₀` is well-formed and `params`, `indices` are well-formed
telescopes in `E₀`. -/
theorem famAxEnv_envWF {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    {E₀ : Env ζ₀} {params : Ctx ζ₀ ℓ₀ 0 np}
    {indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s)} {level : Level ℓ₀}
    (hE₀ : EnvWF E₀)
    (hp : TeleWF E₀ (fun _ => True) .nil params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) params (indices s)) :
    EnvWF (famAxEnv E₀ params indices level) :=
  famAxEnvAux_envWF (level := level) hE₀ hp hi nsorts (Nat.le_refl nsorts)

/-- Looking up a predecessor head in `famAxEnvAux` returns its lifted `E₀` entry. -/
theorem famAxEnvAux_get_base {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) (k : Nat) (hk : k ≤ nsorts) {sig : Sig} (η₀ : Head ζ₀ sig) :
    (famAxEnvAux E₀ params indices level k hk).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) =
      (E₀.get η₀).map (famAxPrefix ζ₀ ℓ₀ k) := by
  have h := Env.get_map (famAxEnvPrefix E₀ params indices level k hk) η₀
  rwa [famAxEnvPrefix_sigs] at h

/-- Looking up family axiom `s` in `famAxEnvAux` returns its lifted `famFormerType`. -/
theorem famAxEnvAux_get_fam {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) :
    ∀ (k : Nat) (hk : k ≤ nsorts) (s : Fin k),
      ((famAxEnvAux E₀ params indices level k hk).get (famAxHeadOf ζ₀ ℓ₀ k s)).constType =
        (famFormerType params indices level ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩).map
          (famAxPrefix ζ₀ ℓ₀ k)
  | 0, _, s => s.elim0
  | k + 1, hk, s => by
    by_cases heq : s.val = k
    · have hhead : famAxHeadOf ζ₀ ℓ₀ (k + 1) s = .here := by
        simp only [famAxHeadOf, heq, ↓reduceDIte]; rfl
      rw [hhead]
      have hseq : (⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩ : Fin nsorts) = ⟨k, hk⟩ := Fin.ext heq
      rw [hseq]
      change ((famFormerType params indices level ⟨k, hk⟩).map (famAxPrefix ζ₀ ℓ₀ k)).map
        (.step .refl) = _
      simp only [Expr.map_eq_mapHead, Expr.mapHead_comp]
      rw [← Sigs.Prefix.toHeadRen_comp]
      rfl
    · have hlt : s.val < k := by omega
      have hhead : famAxHeadOf ζ₀ ℓ₀ (k + 1) s =
          .there (famAxHeadOf ζ₀ ℓ₀ k ⟨s.val, hlt⟩) := by
        simp only [famAxHeadOf, heq, ↓reduceDIte]; rfl
      rw [hhead]
      change (((famAxEnvAux E₀ params indices level k (Nat.le_of_succ_le hk)).get
        (famAxHeadOf ζ₀ ℓ₀ k ⟨s.val, hlt⟩)).map (.step .refl)).constType = _
      have hct : ∀ {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {e : Entry ζ₁ (.const .axiom ℓ₀)},
          (e.map pre).constType = e.constType.map pre := by
        intro _ _ _ e; cases e; rfl
      rw [hct, famAxEnvAux_get_fam E₀ params indices level k (Nat.le_of_succ_le hk) ⟨s.val, hlt⟩]
      simp only [Expr.map_eq_mapHead, Expr.mapHead_comp]
      rw [← Sigs.Prefix.toHeadRen_comp]
      rfl

/-! ### 2. Structural Translation `substFamAx` (`famAxSigs → ζ₀.snoc (.inductive ι)`) -/

/-- Closed `indHeadSpec` term for sort `s` of `I` at levels `ls`, in `ζ₀.snoc (.inductive ι)`. -/
def famIndTerm {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ : Nat} (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) :
    Expr (ζ₀.snoc (.inductive ι)) ℓ 0 :=
  (indHeadSpec (E₀.snoc (.inductive I)) .here s ls).term

theorem famIndTerm_instL {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ₁ ℓ₂ : Nat} (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ₁)
    (ls' : Param ℓ₁ → Level ℓ₂) :
    (famIndTerm E₀ I s ls){ls'} = famIndTerm E₀ I s (fun j => (ls j){ls'}) := by
  unfold famIndTerm
  rw [← HeadSpec.term_instL]
  congr 1
  unfold HeadSpec.instL indHeadSpec
  simp only [Ctx.instL_instL, Expr.inst_ind, Expr.inst_sort, Level.inst_inst]
  congr 1

/-- Structural translation of expressions from `famAxSigs ζ₀ ι.nlevels ι.nsorts` into
`ζ₀.snoc (.inductive ι)`: predecessor heads lift via `.there`, and family axioms `s` map to
`(famIndTerm E₀ I s ls).wkClosed`. -/
def substFamAx {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ : Nat} :
    {n : Nat} → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n →
      Expr (ζ₀.snoc (.inductive ι)) ℓ n
  | _, .var v => .var v
  | _, .sort l => .sort l
  | _, .const (kind := kind) (nlevels := nl) η ls =>
    match classifyFamAxHead ζ₀ ι.nlevels ι.nsorts η with
    | .base η₀ => .const (.there η₀) ls
    | .fam s => (famIndTerm E₀ I s ls).wkClosed
  | _, .ind η s ls ps is =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .ind (.there η₀) s ls (fun p => substFamAx E₀ I (ps p)) (fun i => substFamAx E₀ I (is i))
  | _, .ctor η s c ls ps fds recFds =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .ctor (.there η₀) s c ls (fun p => substFamAx E₀ I (ps p))
      (fun f => substFamAx E₀ I (fds f)) (fun r => substFamAx E₀ I (recFds r))
  | _, .recr η s ls l ps ms mins is maj =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .recr (.there η₀) s ls l (fun p => substFamAx E₀ I (ps p))
      (fun t => substFamAx E₀ I (ms t)) (fun t c => substFamAx E₀ I (mins t c))
      (fun i => substFamAx E₀ I (is i)) (substFamAx E₀ I maj)
  | _, .quot η l α r =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quot (.there η₀) l (substFamAx E₀ I α) (substFamAx E₀ I r)
  | _, .quotMk η l α r a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotMk (.there η₀) l (substFamAx E₀ I α) (substFamAx E₀ I r) (substFamAx E₀ I a)
  | _, .quotLift η l₁ l₂ α r β f h a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotLift (.there η₀) l₁ l₂ (substFamAx E₀ I α) (substFamAx E₀ I r)
      (substFamAx E₀ I β) (substFamAx E₀ I f) (substFamAx E₀ I h) (substFamAx E₀ I a)
  | _, .quotInd η l α r β f a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotInd (.there η₀) l (substFamAx E₀ I α) (substFamAx E₀ I r)
      (substFamAx E₀ I β) (substFamAx E₀ I f) (substFamAx E₀ I a)
  | _, .app f a => .app (substFamAx E₀ I f) (substFamAx E₀ I a)
  | _, .lam t b => .lam (substFamAx E₀ I t) (substFamAx E₀ I b)
  | _, .forallE t b => .forallE (substFamAx E₀ I t) (substFamAx E₀ I b)
  | _, .letE t v b => .letE (substFamAx E₀ I t) (substFamAx E₀ I v) (substFamAx E₀ I b)

/-- Apply `substFamAx` entry-by-entry across a telescope. -/
def substFamAxCtx {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ : Nat} :
    {a b : Nat} → Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ a b →
      Ctx (ζ₀.snoc (.inductive ι)) ℓ a b
  | _, _, .nil => .nil
  | _, _, .snoc Δ t => .snoc (substFamAxCtx E₀ I Δ) (substFamAx E₀ I t)

/-- `Head.map` along `famAxPrefix` is injective. -/
theorem head_map_famAxPrefix_inj {ζ₀ : Sigs} {ℓ₀ : Nat} :
    ∀ (k : Nat) {sig : Sig} {η₁ η₂ : Head ζ₀ sig},
      η₁.map (famAxPrefix ζ₀ ℓ₀ k) = η₂.map (famAxPrefix ζ₀ ℓ₀ k) → η₁ = η₂
  | 0, _, _, _, h => h
  | k + 1, _, _, _, h => head_map_famAxPrefix_inj k (Head.there.inj h)

/-- A predecessor head is never equal to a family axiom head `famAxHeadOf`. -/
theorem head_map_famAxPrefix_ne_fam {ζ₀ : Sigs} {ℓ₀ : Nat} :
    ∀ (k : Nat) (η₀ : Head ζ₀ (.const .axiom ℓ₀)) (s : Fin k),
      η₀.map (famAxPrefix ζ₀ ℓ₀ k) ≠ famAxHeadOf ζ₀ ℓ₀ k s
  | 0, _, s => s.elim0
  | k + 1, η₀, s => by
    by_cases h : s.val = k
    · simp only [famAxHeadOf, h, ↓reduceDIte]
      intro hc; cases hc
    · simp only [famAxHeadOf, h, ↓reduceDIte]
      intro heq
      exact head_map_famAxPrefix_ne_fam k η₀ ⟨s.val, by omega⟩ (Head.there.inj heq)

/-- `classifyFamAxHead` on a lifted predecessor head returns `.base η₀`. -/
theorem classifyFamAxHead_base {ζ₀ : Sigs} {ℓ₀ : Nat} :
    ∀ (k : Nat) {sig : Sig} (η₀ : Head ζ₀ sig),
      classifyFamAxHead ζ₀ ℓ₀ k (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) = .base η₀
  | 0, _, _ => rfl
  | k + 1, _, η₀ => by
    simp only [famAxPrefix, Head.map, classifyFamAxHead, classifyFamAxHead_base k η₀]
    rfl

/-- `unstepFamAxHead` on a lifted predecessor head recovers `η₀`. -/
theorem unstepFamAxHead_base {ζ₀ : Sigs} {ℓ₀ k : Nat} {sig : Sig}
    (hne : sig ≠ .const .axiom ℓ₀) (η₀ : Head ζ₀ sig) :
    (unstepFamAxHead hne (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1 = η₀ := by
  have h := (unstepFamAxHead hne (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).2
  exact (head_map_famAxPrefix_inj k h).symm

/-- `substFamAx` commutes with variable renaming. -/
theorem substFamAx_rename {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ m n : Nat} (r : Ren m n) :
    ∀ (e : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ m),
      (substFamAx E₀ I e).rename r = substFamAx E₀ I (e.rename r)
  | .var _ => rfl
  | .sort _ => rfl
  | .const η ls => by
    simp only [substFamAx, Expr.rename]
    cases classifyFamAxHead ζ₀ ι.nlevels ι.nsorts η with
    | base _ => rfl
    | fam s => exact Expr.wkClosed_rename r (famIndTerm E₀ I s ls)
  | .ind η s ls ps is => by
    simp only [substFamAx, Expr.rename]
    congr 1
    · funext p; exact substFamAx_rename E₀ I r (ps p)
    · funext i; exact substFamAx_rename E₀ I r (is i)
  | .ctor η s c ls ps fds recFds => by
    simp only [substFamAx, Expr.rename]
    congr 1
    · funext p; exact substFamAx_rename E₀ I r (ps p)
    · funext f; exact substFamAx_rename E₀ I r (fds f)
    · funext j; exact substFamAx_rename E₀ I r (recFds j)
  | .recr η s ls l ps ms mins is maj => by
    simp only [substFamAx, Expr.rename]
    congr 1
    · funext p; exact substFamAx_rename E₀ I r (ps p)
    · funext t; exact substFamAx_rename E₀ I r (ms t)
    · funext t c; exact substFamAx_rename E₀ I r (mins t c)
    · funext i; exact substFamAx_rename E₀ I r (is i)
    · exact substFamAx_rename E₀ I r maj
  | .quot η l α ρ => by
    simp only [substFamAx, Expr.rename, substFamAx_rename E₀ I r α, substFamAx_rename E₀ I r ρ]
  | .quotMk η l α ρ a => by
    simp only [substFamAx, Expr.rename, substFamAx_rename E₀ I r α, substFamAx_rename E₀ I r ρ,
      substFamAx_rename E₀ I r a]
  | .quotLift η l₁ l₂ α ρ β f h a => by
    simp only [substFamAx, Expr.rename, substFamAx_rename E₀ I r α, substFamAx_rename E₀ I r ρ,
      substFamAx_rename E₀ I r β, substFamAx_rename E₀ I r f, substFamAx_rename E₀ I r h,
      substFamAx_rename E₀ I r a]
  | .quotInd η l α ρ β f a => by
    simp only [substFamAx, Expr.rename, substFamAx_rename E₀ I r α, substFamAx_rename E₀ I r ρ,
      substFamAx_rename E₀ I r β, substFamAx_rename E₀ I r f, substFamAx_rename E₀ I r a]
  | .app f a => by
    simp only [substFamAx, Expr.rename, substFamAx_rename E₀ I r f, substFamAx_rename E₀ I r a]
  | .lam t b => by
    simp only [substFamAx, Expr.rename, substFamAx_rename E₀ I r t, substFamAx_rename E₀ I r.lift b]
  | .forallE t b => by
    simp only [substFamAx, Expr.rename, substFamAx_rename E₀ I r t, substFamAx_rename E₀ I r.lift b]
  | .letE t v b => by
    simp only [substFamAx, Expr.rename, substFamAx_rename E₀ I r t, substFamAx_rename E₀ I r v,
      substFamAx_rename E₀ I r.lift b]

@[simp] theorem substFamAx_wkFrom {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} (cut : Nat) (e : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) :
    substFamAx E₀ I (e.wkFrom cut) = (substFamAx E₀ I e).wkFrom cut :=
  (substFamAx_rename E₀ I (Ren.wkFrom cut) e).symm

@[simp] theorem substFamAx_wk {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} (e : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) :
    substFamAx E₀ I e.wk = (substFamAx E₀ I e).wk :=
  substFamAx_wkFrom E₀ I n e

@[simp] theorem substFamAx_wkN {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} (e : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) (k : Nat) :
    substFamAx E₀ I (e.wkN k) = (substFamAx E₀ I e).wkN k := by
  simp only [Expr.wkN_eq_rename, ← substFamAx_rename]

theorem substFamAx_apps {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n k : Nat} (f : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
    (xs : Fin k → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) :
    substFamAx E₀ I (f.apps xs) = (substFamAx E₀ I f).apps (fun j => substFamAx E₀ I (xs j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Expr.apps, Fin.foldl_succ_last, substFamAx]
    exact congrArg (fun g => Expr.app g (substFamAx E₀ I (xs (Fin.last k))))
      (ih (fun i => xs i.castSucc))

/-- `substFamAx` commutes with substitution. -/
theorem substFamAx_subst {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ m n : Nat} (σ : Subst (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ m n) :
    ∀ (e : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ m),
      (substFamAx E₀ I e).subst (fun v => substFamAx E₀ I (σ v)) = substFamAx E₀ I (e.subst σ)
  | .var _ => rfl
  | .sort _ => rfl
  | .const η ls => by
    cases hc : classifyFamAxHead ζ₀ ι.nlevels ι.nsorts η with
    | base _ => simp [substFamAx, hc]
    | fam s =>
      simp only [substFamAx, hc, Expr.subst]
      rw [Expr.wkClosed_subst]
  | .ind η s ls ps is => by
    simp only [substFamAx, Expr.subst]
    congr 1
    · funext p; exact substFamAx_subst E₀ I σ (ps p)
    · funext i; exact substFamAx_subst E₀ I σ (is i)
  | .ctor η s c ls ps fds recFds => by
    simp only [substFamAx, Expr.subst]
    congr 1
    · funext p; exact substFamAx_subst E₀ I σ (ps p)
    · funext f; exact substFamAx_subst E₀ I σ (fds f)
    · funext j; exact substFamAx_subst E₀ I σ (recFds j)
  | .recr η s ls l ps ms mins is maj => by
    simp only [substFamAx, Expr.subst]
    congr 1
    · funext p; exact substFamAx_subst E₀ I σ (ps p)
    · funext t; exact substFamAx_subst E₀ I σ (ms t)
    · funext t c; exact substFamAx_subst E₀ I σ (mins t c)
    · funext i; exact substFamAx_subst E₀ I σ (is i)
    · exact substFamAx_subst E₀ I σ maj
  | .quot η l α ρ => by
    simp only [substFamAx, Expr.subst, substFamAx_subst E₀ I σ α, substFamAx_subst E₀ I σ ρ]
  | .quotMk η l α ρ a => by
    simp only [substFamAx, Expr.subst, substFamAx_subst E₀ I σ α, substFamAx_subst E₀ I σ ρ,
      substFamAx_subst E₀ I σ a]
  | .quotLift η l₁ l₂ α ρ β f h a => by
    simp only [substFamAx, Expr.subst, substFamAx_subst E₀ I σ α, substFamAx_subst E₀ I σ ρ,
      substFamAx_subst E₀ I σ β, substFamAx_subst E₀ I σ f, substFamAx_subst E₀ I σ h,
      substFamAx_subst E₀ I σ a]
  | .quotInd η l α ρ β f a => by
    simp only [substFamAx, Expr.subst, substFamAx_subst E₀ I σ α, substFamAx_subst E₀ I σ ρ,
      substFamAx_subst E₀ I σ β, substFamAx_subst E₀ I σ f, substFamAx_subst E₀ I σ a]
  | .app f a => by
    simp only [substFamAx, Expr.subst, substFamAx_subst E₀ I σ f, substFamAx_subst E₀ I σ a]
  | .lam t b => by
    have hlift : Subst.lift (fun v => substFamAx E₀ I (σ v)) = fun v => substFamAx E₀ I (σ.lift v) := by
      funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.lift_last, substFamAx]
      | cast w => simp [Subst.lift_castSucc]
    simp only [substFamAx, Expr.subst, substFamAx_subst E₀ I σ t, hlift, substFamAx_subst E₀ I σ.lift b]
  | .forallE t b => by
    have hlift : Subst.lift (fun v => substFamAx E₀ I (σ v)) = fun v => substFamAx E₀ I (σ.lift v) := by
      funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.lift_last, substFamAx]
      | cast w => simp [Subst.lift_castSucc]
    simp only [substFamAx, Expr.subst, substFamAx_subst E₀ I σ t, hlift, substFamAx_subst E₀ I σ.lift b]
  | .letE t v b => by
    have hlift : Subst.lift (fun w => substFamAx E₀ I (σ w)) = fun w => substFamAx E₀ I (σ.lift w) := by
      funext w
      cases w using Fin.lastCases with
      | last => simp [Subst.lift_last, substFamAx]
      | cast u => simp [Subst.lift_castSucc]
    simp only [substFamAx, Expr.subst, substFamAx_subst E₀ I σ t, substFamAx_subst E₀ I σ v,
      hlift, substFamAx_subst E₀ I σ.lift b]

/-- `substFamAx` commutes with single-variable instantiation `.inst`. -/
theorem substFamAx_inst {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} (b : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ (n + 1))
    (a : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) :
    (substFamAx E₀ I b).inst (substFamAx E₀ I a) = substFamAx E₀ I (b.inst a) := by
  unfold Expr.inst
  rw [← substFamAx_subst]
  congr 1
  funext v
  cases v using Fin.lastCases <;> simp [Subst.extend, Subst.id, substFamAx]

/-- `substFamAx` commutes with universe-level instantiation. -/
theorem substFamAx_instL {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ₁ ℓ₂ n : Nat} (ls' : Param ℓ₁ → Level ℓ₂) :
    ∀ (e : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ₁ n),
      (substFamAx E₀ I e){ls'} = substFamAx E₀ I e{ls'}
  | .var _ => rfl
  | .sort _ => rfl
  | .const η ls => by
    cases hc : classifyFamAxHead ζ₀ ι.nlevels ι.nsorts η with
    | base _ => simp [substFamAx, hc, Expr.inst_const]
    | fam s =>
      simp only [substFamAx, hc, Expr.inst_const]
      rw [Expr.instL_wkClosed, famIndTerm_instL]
      rfl
  | .ind η s ls ps is => by
    simp only [substFamAx, Expr.inst_ind]
    congr 1
    · funext p; exact substFamAx_instL E₀ I ls' (ps p)
    · funext i; exact substFamAx_instL E₀ I ls' (is i)
  | .ctor η s c ls ps fds recFds => by
    simp only [substFamAx, Expr.inst_ctor]
    congr 1
    · funext p; exact substFamAx_instL E₀ I ls' (ps p)
    · funext f; exact substFamAx_instL E₀ I ls' (fds f)
    · funext j; exact substFamAx_instL E₀ I ls' (recFds j)
  | .recr η s ls l ps ms mins is maj => by
    simp only [substFamAx, Expr.inst_recr]
    congr 1
    · funext p; exact substFamAx_instL E₀ I ls' (ps p)
    · funext t; exact substFamAx_instL E₀ I ls' (ms t)
    · funext t c; exact substFamAx_instL E₀ I ls' (mins t c)
    · funext i; exact substFamAx_instL E₀ I ls' (is i)
    · exact substFamAx_instL E₀ I ls' maj
  | .quot η l α ρ => by
    simp only [substFamAx, Expr.inst_quot, substFamAx_instL E₀ I ls' α, substFamAx_instL E₀ I ls' ρ]
  | .quotMk η l α ρ a => by
    simp only [substFamAx, Expr.inst_quotMk, substFamAx_instL E₀ I ls' α, substFamAx_instL E₀ I ls' ρ,
      substFamAx_instL E₀ I ls' a]
  | .quotLift η l₁ l₂ α ρ β f h a => by
    simp only [substFamAx, Expr.inst_quotLift, substFamAx_instL E₀ I ls' α, substFamAx_instL E₀ I ls' ρ,
      substFamAx_instL E₀ I ls' β, substFamAx_instL E₀ I ls' f, substFamAx_instL E₀ I ls' h,
      substFamAx_instL E₀ I ls' a]
  | .quotInd η l α ρ β f a => by
    simp only [substFamAx, Expr.inst_quotInd, substFamAx_instL E₀ I ls' α, substFamAx_instL E₀ I ls' ρ,
      substFamAx_instL E₀ I ls' β, substFamAx_instL E₀ I ls' f, substFamAx_instL E₀ I ls' a]
  | .app f a => by
    simp only [substFamAx, InstLevel.inst, Expr.instL]
    exact congrArg₂ Expr.app (substFamAx_instL E₀ I ls' f) (substFamAx_instL E₀ I ls' a)
  | .lam t b => by
    simp only [substFamAx, Expr.inst_lam, substFamAx_instL E₀ I ls' t, substFamAx_instL E₀ I ls' b]
  | .forallE t b => by
    simp only [substFamAx, Expr.inst_forallE, substFamAx_instL E₀ I ls' t, substFamAx_instL E₀ I ls' b]
  | .letE t v b => by
    simp only [substFamAx, Expr.inst_letE, substFamAx_instL E₀ I ls' t, substFamAx_instL E₀ I ls' v,
      substFamAx_instL E₀ I ls' b]

private theorem substFamAx_of_prefix_head {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} :
    ∀ (e : Expr ζ₀ ℓ n),
      substFamAx E₀ I (e.mapHead (famAxPrefix ζ₀ ι.nlevels ι.nsorts).toHeadRen) =
        e.mapHead (Sigs.Prefix.step .refl).toHeadRen
  | .var _ => rfl
  | .sort _ => rfl
  | .const η₀ ls => by
    simp only [Expr.mapHead, Sigs.Prefix.toHeadRen, substFamAx, classifyFamAxHead_base]; rfl
  | .ind η₀ s ls ps is => by
    simp only [Expr.mapHead, Sigs.Prefix.toHeadRen, substFamAx, unstepFamAxHead_base]
    exact congrArg₂ (Expr.ind (.there η₀) s ls)
      (funext fun p => substFamAx_of_prefix_head E₀ I (ps p))
      (funext fun i => substFamAx_of_prefix_head E₀ I (is i))
  | .ctor η₀ s c ls ps fds recFds => by
    simp only [Expr.mapHead, substFamAx]
    have hη : (unstepFamAxHead (by intro h; cases h)
        ((famAxPrefix ζ₀ ι.nlevels ι.nsorts).toHeadRen.apply η₀)).1 = η₀ :=
      unstepFamAxHead_base (by intro h; cases h) η₀
    rw [hη]
    have hps := funext fun p => substFamAx_of_prefix_head E₀ I (ps p)
    have hfds := funext fun f => substFamAx_of_prefix_head E₀ I (fds f)
    have hrec := funext fun j => substFamAx_of_prefix_head E₀ I (recFds j)
    rw [hps, hfds, hrec]; rfl
  | .recr η₀ s ls l ps ms mins is maj => by
    simp only [Expr.mapHead, substFamAx]
    have hη : (unstepFamAxHead (by intro h; cases h)
        ((famAxPrefix ζ₀ ι.nlevels ι.nsorts).toHeadRen.apply η₀)).1 = η₀ :=
      unstepFamAxHead_base (by intro h; cases h) η₀
    rw [hη]
    have hps := funext fun p => substFamAx_of_prefix_head E₀ I (ps p)
    have hms := funext fun t => substFamAx_of_prefix_head E₀ I (ms t)
    have hmins := funext fun t => funext fun c => substFamAx_of_prefix_head E₀ I (mins t c)
    have his := funext fun i => substFamAx_of_prefix_head E₀ I (is i)
    have hmaj := substFamAx_of_prefix_head E₀ I maj
    rw [hps, hms, hmins, his, hmaj]; rfl
  | .quot η₀ l α ρ => by
    simp only [Expr.mapHead, substFamAx]
    have hη : (unstepFamAxHead (by intro h; cases h)
        ((famAxPrefix ζ₀ ι.nlevels ι.nsorts).toHeadRen.apply η₀)).1 = η₀ :=
      unstepFamAxHead_base (by intro h; cases h) η₀
    rw [hη, substFamAx_of_prefix_head E₀ I α, substFamAx_of_prefix_head E₀ I ρ]; rfl
  | .quotMk η₀ l α ρ a => by
    simp only [Expr.mapHead, substFamAx]
    have hη : (unstepFamAxHead (by intro h; cases h)
        ((famAxPrefix ζ₀ ι.nlevels ι.nsorts).toHeadRen.apply η₀)).1 = η₀ :=
      unstepFamAxHead_base (by intro h; cases h) η₀
    rw [hη, substFamAx_of_prefix_head E₀ I α, substFamAx_of_prefix_head E₀ I ρ,
      substFamAx_of_prefix_head E₀ I a]; rfl
  | .quotLift η₀ l₁ l₂ α ρ β f h a => by
    simp only [Expr.mapHead, substFamAx]
    have hη : (unstepFamAxHead (by intro h; cases h)
        ((famAxPrefix ζ₀ ι.nlevels ι.nsorts).toHeadRen.apply η₀)).1 = η₀ :=
      unstepFamAxHead_base (by intro h; cases h) η₀
    rw [hη, substFamAx_of_prefix_head E₀ I α, substFamAx_of_prefix_head E₀ I ρ,
      substFamAx_of_prefix_head E₀ I β, substFamAx_of_prefix_head E₀ I f,
      substFamAx_of_prefix_head E₀ I h, substFamAx_of_prefix_head E₀ I a]; rfl
  | .quotInd η₀ l α ρ β f a => by
    simp only [Expr.mapHead, substFamAx]
    have hη : (unstepFamAxHead (by intro h; cases h)
        ((famAxPrefix ζ₀ ι.nlevels ι.nsorts).toHeadRen.apply η₀)).1 = η₀ :=
      unstepFamAxHead_base (by intro h; cases h) η₀
    rw [hη, substFamAx_of_prefix_head E₀ I α, substFamAx_of_prefix_head E₀ I ρ,
      substFamAx_of_prefix_head E₀ I β, substFamAx_of_prefix_head E₀ I f,
      substFamAx_of_prefix_head E₀ I a]; rfl
  | .app f a => by
    simp only [Expr.mapHead, substFamAx,
      substFamAx_of_prefix_head E₀ I f, substFamAx_of_prefix_head E₀ I a]
  | .lam t b => by
    simp only [Expr.mapHead, substFamAx,
      substFamAx_of_prefix_head E₀ I t, substFamAx_of_prefix_head E₀ I b]
  | .forallE t b => by
    simp only [Expr.mapHead, substFamAx,
      substFamAx_of_prefix_head E₀ I t, substFamAx_of_prefix_head E₀ I b]
  | .letE t v b => by
    simp only [Expr.mapHead, substFamAx,
      substFamAx_of_prefix_head E₀ I t, substFamAx_of_prefix_head E₀ I v,
      substFamAx_of_prefix_head E₀ I b]

/-- On any predecessor expression lifted via `famAxPrefix`, `substFamAx` is exact prefix lifting
`.map (.step .refl)`. -/
theorem substFamAx_of_prefix {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} (e : Expr ζ₀ ℓ n) :
    substFamAx E₀ I (e.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = e.map (.step .refl) := by
  simpa only [Expr.map_eq_mapHead] using substFamAx_of_prefix_head E₀ I e

theorem substFamAxCtx_of_prefix {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ a b : Nat} (Δ : Ctx ζ₀ ℓ a b) :
    substFamAxCtx E₀ I (Δ.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = Δ.map (.step .refl) := by
  induction Δ with
  | nil => simp [Ctx.map, Tele.map, substFamAxCtx]
  | snoc Δ t ih => simp [Ctx.map, Tele.map, substFamAxCtx, ih, substFamAx_of_prefix]

theorem substFamAxCtx_append {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ a b c : Nat} (Γ : Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ a b)
    (Δ : Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ b c) :
    substFamAxCtx E₀ I (Γ ++ Δ) = substFamAxCtx E₀ I Γ ++ substFamAxCtx E₀ I Δ := by
  induction Δ with
  | nil => simp [Tele.append_nil, substFamAxCtx]
  | snoc Δ t ih => simp only [Tele.append_snoc, substFamAxCtx, ih]

theorem substFamAxCtx_get {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} (Γ : Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ 0 n) (v : Var n) :
    (substFamAxCtx E₀ I Γ).get v = substFamAx E₀ I (Γ.get v) := by
  induction Γ with
  | nil => exact v.elim0
  | snoc Γ t ih =>
    cases v using Fin.lastCases with
    | last =>
      simp only [substFamAxCtx, Ctx.get_last, Expr.wk, Expr.wkFrom]
      exact substFamAx_rename E₀ I (Ren.wkFrom _) t
    | cast w =>
      have hne : w.val ≠ _ := Nat.ne_of_lt w.isLt
      simp only [substFamAxCtx, Ctx.get, Fin.val_castSucc, hne, ↓reduceDIte, Expr.wk, Expr.wkFrom]
      have hcast : w.castSucc.castLT (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.castSucc.isLt) hne) = w :=
        Fin.ext rfl
      rw [hcast, ih w, substFamAx_rename]

/-- `famIndTerm` contains no `.ctor .here` or `.recr .here` occurrences. -/
theorem famIndTerm_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ : Nat} (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) :
    (famIndTerm E₀ I s ls).NoSelfCtorRecr := by
  have hctx : ∀ {a b : Nat} (Δ : Ctx ζ₀ ℓ a b) (body : Expr (ζ₀.snoc (.inductive ι)) ℓ b),
      body.NoSelfCtorRecr → ((Δ.map (.step .refl)).lam body).NoSelfCtorRecr := by
    intro a b Δ
    induction Δ with
    | nil => intro body hb; exact hb
    | snoc Δ t ih =>
      intro body hb
      exact ih (.lam (t.map (.step .refl)) body) ⟨Expr.NoSelfCtorRecr.of_step, hb⟩
  unfold famIndTerm HeadSpec.term indHeadSpec
  have htele : (((E₀.snoc (.inductive I)).get .here).block.argTele s){ls} =
      ((I.argTele s){ls}).map (.step .refl) := by
    change ((I.map (.step .refl)).argTele s){ls} = _
    simp [Inductive.argTele, Inductive.map, Ctx.map_append, Ctx.map_instL]
  rw [htele]
  exact hctx _ _ ⟨fun _ => trivial, fun _ => trivial⟩

/-- Every translated expression `substFamAx E₀ I e` satisfies `NoSelfCtorRecr`. -/
theorem substFamAx_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} :
    ∀ (e : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n),
      (substFamAx E₀ I e).NoSelfCtorRecr
  | .var _ => trivial
  | .sort _ => trivial
  | .const η ls => by
    cases hc : classifyFamAxHead ζ₀ ι.nlevels ι.nsorts η with
    | base _ => simp [substFamAx, hc, Expr.NoSelfCtorRecr]
    | fam s =>
      simp only [substFamAx, hc]
      rw [Expr.wkClosed_eq_rename]
      exact (famIndTerm_noSelfCtorRecr E₀ I s ls).rename _
  | .ind η s ls ps is => by
    simp only [substFamAx, Expr.NoSelfCtorRecr]
    exact ⟨fun p => substFamAx_noSelfCtorRecr E₀ I (ps p),
      fun i => substFamAx_noSelfCtorRecr E₀ I (is i)⟩
  | .ctor η s c ls ps fds recFds => by
    simp only [substFamAx, Expr.NoSelfCtorRecr]
    exact ⟨fun p => substFamAx_noSelfCtorRecr E₀ I (ps p),
      fun f => substFamAx_noSelfCtorRecr E₀ I (fds f),
      fun r => substFamAx_noSelfCtorRecr E₀ I (recFds r)⟩
  | .recr η s ls l ps ms mins is maj => by
    simp only [substFamAx, Expr.NoSelfCtorRecr]
    exact ⟨fun p => substFamAx_noSelfCtorRecr E₀ I (ps p),
      fun t => substFamAx_noSelfCtorRecr E₀ I (ms t),
      fun t c => substFamAx_noSelfCtorRecr E₀ I (mins t c),
      fun i => substFamAx_noSelfCtorRecr E₀ I (is i),
      substFamAx_noSelfCtorRecr E₀ I maj⟩
  | .quot _ _ α ρ =>
    ⟨substFamAx_noSelfCtorRecr E₀ I α, substFamAx_noSelfCtorRecr E₀ I ρ⟩
  | .quotMk _ _ α ρ a =>
    ⟨substFamAx_noSelfCtorRecr E₀ I α, substFamAx_noSelfCtorRecr E₀ I ρ,
      substFamAx_noSelfCtorRecr E₀ I a⟩
  | .quotLift _ _ _ α ρ β f h a =>
    ⟨substFamAx_noSelfCtorRecr E₀ I α, substFamAx_noSelfCtorRecr E₀ I ρ,
      substFamAx_noSelfCtorRecr E₀ I β, substFamAx_noSelfCtorRecr E₀ I f,
      substFamAx_noSelfCtorRecr E₀ I h, substFamAx_noSelfCtorRecr E₀ I a⟩
  | .quotInd _ _ α ρ β f a =>
    ⟨substFamAx_noSelfCtorRecr E₀ I α, substFamAx_noSelfCtorRecr E₀ I ρ,
      substFamAx_noSelfCtorRecr E₀ I β, substFamAx_noSelfCtorRecr E₀ I f,
      substFamAx_noSelfCtorRecr E₀ I a⟩
  | .app f a => ⟨substFamAx_noSelfCtorRecr E₀ I f, substFamAx_noSelfCtorRecr E₀ I a⟩
  | .lam t b => ⟨substFamAx_noSelfCtorRecr E₀ I t, substFamAx_noSelfCtorRecr E₀ I b⟩
  | .forallE t b => ⟨substFamAx_noSelfCtorRecr E₀ I t, substFamAx_noSelfCtorRecr E₀ I b⟩
  | .letE t v b =>
    ⟨substFamAx_noSelfCtorRecr E₀ I t, substFamAx_noSelfCtorRecr E₀ I v,
      substFamAx_noSelfCtorRecr E₀ I b⟩

/-! ### 3. Typing `famIndTerm` in `DefeqNoRec E₀ I` -/

private theorem ctx_lam_typed_R {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m} {body ret : Expr ζ ℓ m} {l : Level ℓ}
    (hΔ : TeleWFR E K (fun _ => True) Γ Δ)
    (hret : E[Γ ++ Δ] ⊢[K] ret : .sort l)
    (hbody : E[Γ ++ Δ] ⊢[K] body : ret) :
    E[Γ] ⊢[K] Δ.lam body : Δ.pi ret := by
  induction Δ generalizing l with
  | nil => exact hbody
  | snoc Δ t ih =>
    have .snoc hΔ' ⟨u, _, ht⟩ := hΔ
    have hlam : E[Γ ++ Δ] ⊢[K] .lam t body : .forallE t ret :=
      .lamDF ht hret hret hbody hbody
    have hpi : E[Γ ++ Δ] ⊢[K] .forallE t ret : .sort (.imax u l) :=
      .forallEDF ht hret hret
    exact ih hΔ' hpi hlam

private theorem teleWF_map_noRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ a b : Nat} {P : Level ℓ → Prop} {Γ : Ctx ζ₀ ℓ 0 a} {Δ : Ctx ζ₀ ℓ a b}
    (h : TeleWF E₀ P Γ Δ) :
    TeleWFNoRec E₀ I P (Γ.map (.step .refl)) (Δ.map (.step .refl)) := by
  let pStep : ζ₀ ⟶ ζ₀.snoc (.inductive ι) := .step .refl
  induction h with
  | nil =>
    change TeleWFNoRec E₀ I P _ .nil
    exact .nil
  | @snoc _ Δ' A _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    change TeleWFNoRec E₀ I P _ ((Ctx.map pStep Δ').snoc (A.map pStep))
    refine .snoc ih ⟨u, hPu, ?_⟩
    have hm : DefeqNoRec E₀ I (Ctx.map pStep (Γ ++ Δ')) (A.map pStep) (A.map pStep) (.sort u) :=
      DefeqR.map (K₂ := .noRec) (Env.Prefix.step (entry := .inductive I) .refl)
        (fun η k _ => by change HeadRuleSet.noRec.allow (.there η) k; trivial) hty
    simpa [Ctx.map_append] using hm

private theorem ctx_get_eq_entry_subst {ζ : Sigs} {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (v : Var n) :
    Ctx.get v Γ =
      (Γ.entry (Nat.zero_le v.val) v.isLt).subst (fun w : Fin v.val => .var ⟨w.val, by omega⟩) := by
  induction Γ with
  | nil => exact v.elim0
  | @snoc m Δ A ih =>
    cases v using Fin.lastCases with
    | last =>
      rw [Ctx.get_last, Ctx.entry_snoc_self, ← Expr.subst_wk]
      congr 1
    | cast y =>
      have hne : y.val ≠ m := Nat.ne_of_lt y.isLt
      have h1 : Ctx.get y.castSucc (Δ.snoc A) = (Ctx.get y Δ).wk := by simp [Ctx.get, hne]
      have h2 : Ctx.entry (Δ.snoc A) (Nat.zero_le y.castSucc.val) y.castSucc.isLt =
          Ctx.entry Δ (Nat.zero_le y.val) y.isLt := by
        simp [Ctx.entry, hne]
      rw [h1, h2, ih y, ← Expr.subst_wk, Expr.subst_subst]
      congr 1

private theorem ctxWF_noRec_get_sort {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : TeleWFNoRec E₀ I (fun _ => True) .nil Γ) (v : Var n) :
    ∃ u', DefeqNoRec E₀ I Γ (Γ.get v) (Γ.get v) (.sort u') := by
  induction Γ with
  | nil => exact v.elim0
  | @snoc k' Δ' A ihΔ =>
    have .snoc hΔ' ⟨uA, _, hA⟩ := hΓ
    rw [Tele.nil_append] at hA
    cases v using Fin.lastCases with
    | last => exact ⟨uA, by rw [Ctx.get_last]; exact hA.wk A⟩
    | cast y =>
      obtain ⟨uy, hy⟩ := ihΔ hΔ' y
      have hne' : y.val ≠ k' := Nat.ne_of_lt y.isLt
      have hget' : Ctx.get y.castSucc (Δ'.snoc A) = (Ctx.get y Δ').wk := by
        simp [Ctx.get, hne']
      exact ⟨uy, by rw [hget']; exact hy.wk A⟩

private theorem ctxWF_noRec_var {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : TeleWFNoRec E₀ I (fun _ => True) .nil Γ) (v : Var n) :
    DefeqNoRec E₀ I Γ (.var v) (.var v) (Γ.get v) := by
  obtain ⟨_, hty⟩ := ctxWF_noRec_get_sort hΓ v
  exact .var hty

/-- `famIndTerm E₀ I s ls` is well-typed in `DefeqNoRec E₀ I` using only `TeleWF` of `I.params`
and `I.indices s` (no `InductiveBlockWF` or `EnvWF (E₀.snoc (.inductive I))` needed). -/
theorem famIndTerm_noRec_typed {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {ℓ n : Nat} (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) :
    DefeqNoRec E₀ I Γ (famIndTerm E₀ I s ls).wkClosed (famIndTerm E₀ I s ls).wkClosed
      (((I.params ++ I.indices s).pi (.sort I.level)).map (.step .refl)){ls}.wkClosed := by
  let pStep : ζ₀ ⟶ ζ₀.snoc (.inductive ι) := .step .refl
  have harg0 : TeleWF E₀ (fun _ => True) .nil (I.params ++ I.indices s) :=
    hp.append (by simpa using hi s)
  have harg : TeleWF E₀ (fun _ => True) .nil ((I.params ++ I.indices s){ls}) := by
    simpa using harg0.instLevel (Q := fun _ => True) ls (fun _ => trivial)
  have hargNoRec : TeleWFNoRec E₀ I (fun _ => True) .nil
      (((I.params ++ I.indices s){ls}).map pStep) := by
    simpa [Ctx.map] using teleWF_map_noRec (I := I) harg
  have hgetVar : ∀ (v : Var (ι.nparams + ι.nindices s)),
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var v) (.var v)
        ((((I.params ++ I.indices s){ls}).map pStep).get v) :=
    ctxWF_noRec_var hargNoRec
  have hps : ∀ p : Fin ι.nparams,
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var ⟨p.val, by omega⟩) (.var ⟨p.val, by omega⟩)
        (((E₀.snoc (.inductive I)).get .here).block.paramType ls
          (fun q => .var ⟨q.val, by omega⟩) p) := fun p => by
    have hv := hgetVar ⟨p.val, by omega⟩
    have hget : (((I.params ++ I.indices s){ls}).map pStep).get ⟨p.val, by omega⟩ =
        ((E₀.snoc (.inductive I)).get .here).block.paramType ls
          (fun q => .var ⟨q.val, by omega⟩) p := by
      rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL,
        Ctx.entry_append_left I.params (I.indices s) (Nat.zero_le _) p.isLt (by omega)]
      unfold Inductive.paramType
      change (((I.params.entry (Nat.zero_le _) p.isLt){ls}).map pStep).subst _ =
        (((I.params.map pStep).entry (Nat.zero_le _) p.isLt){ls}).subst _
      rw [← Ctx.entry_map, Expr.map_instL]
      rfl
    rwa [hget] at hv
  have his : ∀ i : Fin (ι.nindices s),
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var ⟨ι.nparams + i.val, by omega⟩) (.var ⟨ι.nparams + i.val, by omega⟩)
        (((E₀.snoc (.inductive I)).get .here).block.indexType ls s
          (fun q => .var ⟨q.val, by omega⟩)
          (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i) := fun i => by
    have hv := hgetVar ⟨ι.nparams + i.val, by omega⟩
    have hget : (((I.params ++ I.indices s){ls}).map pStep).get ⟨ι.nparams + i.val, by omega⟩ =
        ((E₀.snoc (.inductive I)).get .here).block.indexType ls s
          (fun q => .var ⟨q.val, by omega⟩)
          (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i := by
      rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL]
      dsimp only
      rw [Ctx.entry_append_right I.params (I.indices s) (Nat.zero_le _) (by omega) (by omega)]
      unfold Inductive.indexType
      rw [Ctx.proj_eq_entry]
      change ((((I.indices s).entry (by omega) (by omega)){ls}).map pStep).subst _ =
        ((((I.indices s).map pStep).entry (by omega) (by omega)){ls}).subst _
      rw [← Ctx.entry_map, Expr.map_instL]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q => simp [Fin.append_left]
      | right j => simp [Fin.append_right]
    rwa [hget] at hv
  have hind : DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
      (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
      (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
      (.sort I.level{ls}) :=
    DefeqR.indDF (E := E₀.snoc (.inductive I)) (K := .noRec) hps his rfl
  have hclosed : DefeqNoRec E₀ I .nil (famIndTerm E₀ I s ls) (famIndTerm E₀ I s ls)
      ((((I.params ++ I.indices s){ls}).map pStep).pi (.sort I.level{ls})) := by
    have hlam := ctx_lam_typed_R (Γ := .nil) (Δ := ((I.params ++ I.indices s){ls}).map pStep)
      hargNoRec (.sortDF) (by simpa using hind)
    have htele : (((E₀.snoc (.inductive I)).get .here).block.argTele s){ls} =
        ((I.params ++ I.indices s){ls}).map pStep := by
      change ((I.map pStep).argTele s){ls} = _
      simp [Inductive.argTele, Inductive.map, Ctx.map_append, Ctx.map_instL]
    simpa [famIndTerm, HeadSpec.term, indHeadSpec, htele] using hlam
  have hpiEq : ((((I.params ++ I.indices s){ls}).map pStep).pi (.sort I.level{ls})) =
      (((I.params ++ I.indices s).pi (.sort I.level)).map pStep){ls} := by
    rw [Ctx.map_pi, Ctx.pi_instL]
    simp [Ctx.map_instL]
  rw [← hpiEq]
  exact hclosed.wkClosed (Γ := Γ)

/-! ### 4. Main Bridge Theorem: `famAxEnv` → `DefeqNoRec E₀ I` -/

private theorem substFamAx_paramType {ζ₀ : Sigs} {ι ι' : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) (p : Fin ι'.nparams) :
    substFamAx E₀ I (((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.paramType ls ps p) =
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.paramType ls
        (fun q => substFamAx E₀ I (ps q)) p := by
  have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
  have hblk : ((famAxEnv E₀ I.params I.indices I.level).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
      (E₀.get η₀).block.map (.step .refl) := by
    change ((E₀.get η₀).map (.step .refl)).block = _; cases E₀.get η₀; rfl
  rw [hblk, hblk1]
  unfold Inductive.paramType
  simp only [Inductive.map, ctx_entry_map, ← substFamAx_subst, ← substFamAx_instL, substFamAx_of_prefix]

private theorem substFamAx_allMotiveType {ζ₀ : Sigs} {ι ι' : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
    (l : Level ℓ) (t : ι'.SortIdx) :
    substFamAx E₀ I ((famAxEnv E₀ I.params I.indices I.level).allMotiveType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps l t) =
      (E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls
        (fun q => substFamAx E₀ I (ps q)) l t := by
  let hpreF := famAxEnvPrefix E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels ι.nsorts :=
    famAxEnvPrefix_sigs E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
  have h1 : (E₀.allMotiveType η₀ ls (fun p => .var p) l t).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
      (famAxEnv E₀ I.params I.indices I.level).allMotiveType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls (fun p => .var p) l t := by
    have hm := Env.allMotiveType_map hpreF η₀ ls (fun p => .var p) l t
    rw [hpreFsigs] at hm
    exact hm
  have h2 : (E₀.allMotiveType η₀ ls (fun p => .var p) l t).map (.step .refl) =
      (E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls (fun p => .var p) l t :=
    Env.allMotiveType_map (E₁ := E₀) (Env.Prefix.step (entry := .inductive I) .refl) η₀ ls (fun p => .var p) l t
  have hsubL : (famAxEnv E₀ I.params I.indices I.level).allMotiveType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps l t =
      ((famAxEnv E₀ I.params I.indices I.level).allMotiveType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls (fun p => .var p) l t).subst ps := by
    rw [Env.allMotiveType_subst]; rfl
  have hsubR : (E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls
        (fun q => substFamAx E₀ I (ps q)) l t =
      ((E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls (fun p => .var p) l t).subst
        (fun q => substFamAx E₀ I (ps q)) := by
    rw [Env.allMotiveType_subst]; rfl
  rw [hsubL, ← h1, ← substFamAx_subst, substFamAx_of_prefix, h2, hsubR]

private theorem substFamAx_allCaseFnType {ζ₀ : Sigs} {ι ι' : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
    (ms : ι'.SortIdx → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
    (t : ι'.SortIdx) (c : Fin (ι'.allNctors t)) :
    substFamAx E₀ I ((famAxEnv E₀ I.params I.indices I.level).allCaseFnType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps ms t c) =
      (E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls
        (fun q => substFamAx E₀ I (ps q)) (fun u => substFamAx E₀ I (ms u)) t c := by
  let hpreF := famAxEnvPrefix E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels ι.nsorts :=
    famAxEnvPrefix_sigs E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ ι'.motivesEnd :=
    fun p => .var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩
  let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ ι'.motivesEnd := fun u =>
    match u with
    | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [IndSig.motivesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [IndSig.motivesEnd]; omega⟩
  let sub1 : Subst (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ ι'.motivesEnd n := fun v =>
    if h1 : v.val < ι'.nparams then ps ⟨v.val, h1⟩
    else if h2 : v.val < ι'.nparams + ι'.nsorts then ms (.inl ⟨v.val - ι'.nparams, by omega⟩)
    else ms (.inr ⟨v.val - ι'.nparams - ι'.nsorts, by have hv := v.isLt; dsimp [IndSig.motivesEnd] at hv; omega⟩)
  have hpsSub : (fun p => (psV p).subst sub1) = ps := by
    funext p; simp [psV, sub1, p.isLt]
  have hmsSub : (fun u => (msV u).subst sub1) = ms := by
    funext u; cases u with
    | inl s' => simp [msV, sub1, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
        show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
    | inr a' => simp [msV, sub1, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
        show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
        show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
  have h1 : (E₀.allCaseFnType η₀ ls psV msV t c).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
      (famAxEnv E₀ I.params I.indices I.level).allCaseFnType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls psV msV t c := by
    have hm := Env.allCaseFnType_map hpreF η₀ ls psV msV t c
    rw [hpreFsigs] at hm
    have hps : (fun p => (psV p).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = psV := funext fun _ => rfl
    have hms : (fun u => (msV u).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = msV := by
      funext u; cases u <;> rfl
    simpa only [hps, hms] using hm
  have h2 : (E₀.allCaseFnType η₀ ls psV msV t c).map (.step .refl) =
      (E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls psV msV t c := by
    let hpre2 : E₀.as ⟶ (E₀.snoc (.inductive I)).as := Env.Prefix.step .refl
    have hm := Env.allCaseFnType_map hpre2 η₀ ls psV msV t c
    have hps : (fun p => (psV (ζ := ζ₀) p).map hpre2.sigs) = psV := by
      funext p; rfl
    have hms : (fun u => (msV (ζ := ζ₀) u).map hpre2.sigs) = msV := by
      funext u; cases u <;> rfl
    have hs : hpre2.sigs = Sigs.Prefix.step (sig := .inductive ι) .refl := rfl
    rw [hps, hms, hs] at hm
    exact hm
  have hsubL : (famAxEnv E₀ I.params I.indices I.level).allCaseFnType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps ms t c =
      ((famAxEnv E₀ I.params I.indices I.level).allCaseFnType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls psV msV t c).subst sub1 := by
    rw [Env.allCaseFnType_subst, hpsSub, hmsSub]
  have hsubR : (E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls
        (fun q => substFamAx E₀ I (ps q)) (fun u => substFamAx E₀ I (ms u)) t c =
      ((E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls psV msV t c).subst
        (fun v => substFamAx E₀ I (sub1 v)) := by
    rw [Env.allCaseFnType_subst]
    congr 1
    · funext p; simp [psV, sub1, p.isLt]
    · funext u; cases u with
      | inl s' => simp [msV, sub1, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
          show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
      | inr a' => simp [msV, sub1, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
          show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
          show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
  rw [hsubL, ← h1, ← substFamAx_subst, substFamAx_of_prefix, h2, hsubR]

private theorem substFamAx_allIndexType {ζ₀ : Sigs} {ι ι' : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (s : ι'.SortIdx)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
    (is : Fin (ι'.allNindices s) → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
    (i : Fin (ι'.allNindices s)) :
    substFamAx E₀ I ((famAxEnv E₀ I.params I.indices I.level).allIndexType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls s ps is i) =
      (E₀.snoc (.inductive I)).allIndexType (.there η₀) ls s
        (fun q => substFamAx E₀ I (ps q)) (fun j => substFamAx E₀ I (is j)) i := by
  let hpreF := famAxEnvPrefix E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels ι.nsorts :=
    famAxEnvPrefix_sigs E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + ι'.allNindices s) :=
    fun p => .var ⟨p.val, by omega⟩
  let isV {ζ : Sigs} : Fin (ι'.allNindices s) → Expr ζ ℓ (ι'.nparams + ι'.allNindices s) :=
    fun j => .var ⟨ι'.nparams + j.val, by omega⟩
  have h1 : (E₀.allIndexType η₀ ls s psV isV i).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
      (famAxEnv E₀ I.params I.indices I.level).allIndexType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls s psV isV i := by
    have hm := Env.allIndexType_map hpreF η₀ ls s psV isV i
    rw [hpreFsigs] at hm
    exact hm
  have h2 : (E₀.allIndexType η₀ ls s psV isV i).map (.step .refl) =
      (E₀.snoc (.inductive I)).allIndexType (.there η₀) ls s psV isV i :=
    Env.allIndexType_map (E₁ := E₀) (Env.Prefix.step (entry := .inductive I) .refl) η₀ ls s psV isV i
  have hsubL : (famAxEnv E₀ I.params I.indices I.level).allIndexType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls s ps is i =
      ((famAxEnv E₀ I.params I.indices I.level).allIndexType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls s psV isV i).subst (Fin.append ps is) := by
    rw [Env.allIndexType_subst]
    congr 1
    · funext p; exact (Fin.append_left ps is p).symm
    · funext j; exact (Fin.append_right ps is j).symm
  have hsubR : (E₀.snoc (.inductive I)).allIndexType (.there η₀) ls s
        (fun q => substFamAx E₀ I (ps q)) (fun j => substFamAx E₀ I (is j)) i =
      ((E₀.snoc (.inductive I)).allIndexType (.there η₀) ls s psV isV i).subst
        (fun v => substFamAx E₀ I (Fin.append ps is v)) := by
    rw [Env.allIndexType_subst]
    congr 1
    · funext p
      have hL : (Fin.append ps is (Fin.castAdd (ι'.allNindices s) p)) = ps p :=
        Fin.append_left ps is p
      exact (congrArg (substFamAx E₀ I) hL).symm
    · funext j
      have hR : (Fin.append ps is (Fin.natAdd ι'.nparams j)) = is j :=
        Fin.append_right ps is j
      exact (congrArg (substFamAx E₀ I) hR).symm
  rw [hsubL, ← h1, ← substFamAx_subst, substFamAx_of_prefix, h2, hsubR]

private theorem substFamAx_recField_instantiatedType {ζ₀ : Sigs} {ι ι' : IndSig}
    (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (η₀ : Head ζ₀ (.inductive ι'))
    {ℓ n : Nat} (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s)) (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
    (f : Fin (ι'.ctors s c).nrecFields) :
    substFamAx E₀ I
      (((((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).recursive f).instantiatedType
        ((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps (Fin.append ps fds)) =
      ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursive f).instantiatedType
        ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
        (fun q => substFamAx E₀ I (ps q))
        (Fin.append (fun q => substFamAx E₀ I (ps q)) (fun g => substFamAx E₀ I (fds g))) := by
  have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
  have hblk : ((famAxEnv E₀ I.params I.indices I.level).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
      (E₀.get η₀).block.map (.step .refl) := by
    change ((E₀.get η₀).map (.step .refl)).block = _; cases E₀.get η₀; rfl
  have h1 : ((((E₀.get η₀).block.ctors s c).recursive f).instantiatedType
      (E₀.get η₀).block η₀ ls (fun p => .var ⟨p.val, by omega⟩)
      (fun v => .var v)).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
    (((((famAxEnv E₀ I.params I.indices I.level).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).recursive f).instantiatedType
      ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block
      (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)) := by
    rw [hblk]
    exact RecField.instantiatedType_map (((E₀.get η₀).block.ctors s c).recursive f) (E₀.get η₀).block
      (famAxPrefix ζ₀ ι.nlevels ι.nsorts) η₀ ls (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
  have h2 : ((((E₀.get η₀).block.ctors s c).recursive f).instantiatedType
      (E₀.get η₀).block η₀ ls (fun p => .var ⟨p.val, by omega⟩)
      (fun v => .var v)).map (.step .refl) =
    ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursive f).instantiatedType
      ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v) := by
    rw [hblk1]
    exact RecField.instantiatedType_map (((E₀.get η₀).block.ctors s c).recursive f) (E₀.get η₀).block
      (Sigs.Prefix.step .refl) η₀ ls (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
  have hsub1 : ((((famAxEnv E₀ I.params I.indices I.level).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).recursive f).instantiatedType
      ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block
      (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps (Fin.append ps fds) =
    (((((famAxEnv E₀ I.params I.indices I.level).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).recursive f).instantiatedType
      ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block
      (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append ps fds) := by
    rw [RecField.instantiatedType_subst]
    congr 1
    funext p
    exact (Fin.append_left ps fds p).symm
  have hsub2 : ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursive f).instantiatedType
      ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
      (fun q => substFamAx E₀ I (ps q))
      (Fin.append (fun q => substFamAx E₀ I (ps q)) (fun g => substFamAx E₀ I (fds g))) =
    (((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursive f).instantiatedType
      ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst
      (Fin.append (fun q => substFamAx E₀ I (ps q)) (fun g => substFamAx E₀ I (fds g))) := by
    rw [RecField.instantiatedType_subst]
    congr 1
    funext p
    exact (Fin.append_left (fun q => substFamAx E₀ I (ps q)) (fun g => substFamAx E₀ I (fds g)) p).symm
  rw [hsub1, ← h1, ← substFamAx_subst, substFamAx_of_prefix, h2, hsub2]
  congr 1; funext v; cases v using Fin.addCases <;> simp

private theorem substFamAx_quotRelType {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} (α : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) :
    substFamAx E₀ I (Quot.relType α) = Quot.relType (substFamAx E₀ I α) := by
  simp [Quot.relType, substFamAx]

private theorem substFamAx_quotCompatType {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (η₀ : Head ζ₀ .quot) {ℓ n : Nat} (l₂ : Level ℓ)
    (α r β f : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) :
    substFamAx E₀ I (Quot.compatType ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).eqHead l₂ α r β f) =
      Quot.compatType ((E₀.snoc (.inductive I)).get (.there η₀)).eqHead l₂
        (substFamAx E₀ I α) (substFamAx E₀ I r) (substFamAx E₀ I β) (substFamAx E₀ I f) := by
  have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
  have heqH : ((famAxEnv E₀ I.params I.indices I.level).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).eqHead =
      (E₀.get η₀).eqHead.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
    rw [hget]; cases E₀.get η₀; rfl
  have heqH1 : ((E₀.snoc (.inductive I)).get (.there η₀)).eqHead =
      .there (E₀.get η₀).eqHead := by
    change ((E₀.get η₀).map (.step .refl)).eqHead = _; cases E₀.get η₀; rfl
  rw [heqH, heqH1]
  unfold Quot.compatType Quot.eqApp
  simp only [Expr.appList, List.foldl, substFamAx, unstepFamAxHead_base, substFamAx_wk]
  congr 1; congr 1; congr 1; congr 1
  · funext p
    cases p using Fin.cases with
    | zero => simp [substFamAx_wk]
    | succ q =>
      cases q using Fin.cases with
      | zero => simp [substFamAx, substFamAx_wk]
      | succ u => exact u.elim0
  · funext i
    cases i using Fin.cases with
    | zero => simp [substFamAx, substFamAx_wk]
    | succ u => exact u.elim0

/-- **Main Bridge (`famAx_to_noRec`):** every `Defeq` derivation in the family-only axiom world
`famAxEnv E₀ I.params I.indices I.level` translates directly into `DefeqNoRec E₀ I` under
`substFamAx E₀ I`, requiring ONLY `TeleWF` of `I.params` and `I.indices` (not `InductiveBlockWF`). -/
theorem famAx_to_noRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ 0 n}
    {e₁ e₂ t : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n}
    (h : (famAxEnv E₀ I.params I.indices I.level)[Γ] ⊢ e₁ ≡ e₂ : t) :
    DefeqNoRec E₀ I (substFamAxCtx E₀ I Γ)
      (substFamAx E₀ I e₁) (substFamAx E₀ I e₂) (substFamAx E₀ I t) := by
  induction h with
  | @var n Γ v l _ ih =>
    rw [← substFamAxCtx_get E₀ I Γ v] at ih ⊢
    exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | @constDF n nl kind Γ η ls l _ _ iht =>
    cases hc : classifyFamAxHead ζ₀ ι.nlevels ι.nsorts η with
    | base η₀ =>
      have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
      have hct : ((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).constType =
          (E₀.get η₀).constType.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
        rw [hget]; cases E₀.get η₀ <;> rfl
      have hct1 : ((E₀.snoc (.inductive I)).get (.there η₀)).constType =
          (E₀.get η₀).constType.map (.step .refl) := by
        change ((E₀.get η₀).map (.step .refl)).constType = _
        cases E₀.get η₀ <;> rfl
      have htyEq : substFamAx E₀ I (((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).constType{ls}.wkClosed (n := n)) =
          ((E₀.snoc (.inductive I)).get (.there η₀)).constType{ls}.wkClosed (n := n) := by
        rw [hct, hct1, Expr.wkClosed_eq_rename, ← substFamAx_rename, ← substFamAx_instL,
          substFamAx_of_prefix, Expr.wkClosed_eq_rename]
      simp only [substFamAx, hc]
      rw [htyEq] at iht ⊢
      exact DefeqR.constDF iht trivial
    | fam s =>
      have hct := famAxEnvAux_get_fam E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) s
      have htyEq : substFamAx E₀ I (((famAxEnv E₀ I.params I.indices I.level).get
          (famAxHeadOf ζ₀ ι.nlevels ι.nsorts s)).constType{ls}.wkClosed (n := n)) =
          (((I.params ++ I.indices s).pi (.sort I.level)).map (.step .refl)){ls}.wkClosed (n := n) := by
        rw [hct, Expr.wkClosed_eq_rename, ← substFamAx_rename, ← substFamAx_instL,
          substFamAx_of_prefix, Expr.wkClosed_eq_rename]
        rfl
      simp only [substFamAx, hc]
      rw [htyEq]
      exact famIndTerm_noRec_typed hp hi (substFamAxCtx E₀ I Γ) s ls
  | @indDF n Γ ι' η s ls ps₁ ps₂ is₁ is₂ _ _ _ ihps ihis =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
    have hblk : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hpt := substFamAx_paramType E₀ I η₀ ls ps₁
    have hit : ∀ i, substFamAx E₀ I (((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.indexType ls s ps₁ is₁ i) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls s
          (fun q => substFamAx E₀ I (ps₁ q)) (fun j => substFamAx E₀ I (is₁ j)) i := fun i => by
      rw [hblk, hblk1]
      unfold Inductive.indexType
      simp only [Inductive.map, Ctx.proj_eq_entry, ctx_entry_map, ← substFamAx_subst,
        ← substFamAx_instL, substFamAx_of_prefix]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q => simp [Fin.append_left]
      | right j => simp [Fin.append_right]
    simp only [substFamAx, unstepFamAxHead_base]
    have hlv : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.level =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.level := by
      rw [hblk, hblk1]; rfl
    rw [hlv]
    exact DefeqR.indDF (fun p => hpt p ▸ ihps p) (fun i => hit i ▸ ihis i) trivial
  | @ctorDF n Γ ι' η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ fLv rLv _ _ _ _ _ _ _ ihps ihf ihr ihft ihrt iht =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
    have hblk : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hpt := substFamAx_paramType E₀ I η₀ ls ps₁
    have hord : ∀ f, substFamAx E₀ I
        (((((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) =
        ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append (fun q => substFamAx E₀ I (ps₁ q)) fun previous : Fin f.val =>
            substFamAx E₀ I (fds₁ (previous.castLE f.isLt.le))) := fun f => by
      rw [hblk, hblk1]
      simp only [Inductive.map, Ctor.map, Field.map, ← substFamAx_subst, ← substFamAx_instL, substFamAx_of_prefix]
      congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
    have hrecT := substFamAx_recField_instantiatedType E₀ I η₀ s c ls ps₁ fds₁
    have hofe : ∀ (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
        (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) f,
        substFamAx E₀ I
        ((((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).ordinaryFieldExpr ls ps fds f) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).ordinaryFieldExpr ls
          (fun q => substFamAx E₀ I (ps q)) (fun g => substFamAx E₀ I (fds g)) f := fun ps fds f => by
      rw [hblk, hblk1]
      simp only [Ctor.ordinaryFieldExpr, Inductive.map, Ctor.map, Field.map,
        ← substFamAx_subst, ← substFamAx_instL, substFamAx_of_prefix]
      congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
    have hrfe : ∀ (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
        (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) f,
        substFamAx E₀ I
        ((((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).recursiveFieldExpr
          ((famAxEnv E₀ I.params I.indices I.level).get
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps fds f) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursiveFieldExpr
          ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
          (fun q => substFamAx E₀ I (ps q)) (fun g => substFamAx E₀ I (fds g)) f := fun ps fds f =>
      substFamAx_recField_instantiatedType E₀ I η₀ s c ls ps fds f
    have hti : ∀ (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
        (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) i,
        substFamAx E₀ I
        ((((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).targetIndex ls ps fds i) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).targetIndex ls
          (fun q => substFamAx E₀ I (ps q)) (fun g => substFamAx E₀ I (fds g)) i := fun ps fds i => by
      rw [hblk, hblk1]
      simp only [Ctor.targetIndex, Inductive.map, Ctor.map,
        ← substFamAx_subst, ← substFamAx_instL, substFamAx_of_prefix]
      congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
    simp only [substFamAx, unstepFamAxHead_base] at iht ⊢
    have hlv : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.level =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.level := by rw [hblk, hblk1]; rfl
    have hti1 : (fun i => substFamAx E₀ I
        ((((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).targetIndex ls ps₁ fds₁ i)) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).targetIndex ls
          (fun q => substFamAx E₀ I (ps₁ q)) (fun g => substFamAx E₀ I (fds₁ g)) := funext (hti ps₁ fds₁)
    have hti2 : (fun i => substFamAx E₀ I
        ((((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).targetIndex ls ps₂ fds₂ i)) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).targetIndex ls
          (fun q => substFamAx E₀ I (ps₂ q)) (fun g => substFamAx E₀ I (fds₂ g)) := funext (hti ps₂ fds₂)
    rw [hti1]
    exact DefeqR.ctorDF
      (fun p => hpt p ▸ ihps p)
      (fun f => hord f ▸ ihf f)
      (fun f => hrecT f ▸ ihr f)
      (fun f => by simpa only [substFamAx, hofe] using ihft f)
      (fun f => by simpa only [substFamAx, hrfe] using ihrt f)
      (by rwa [hti1, hti2, hlv] at iht)
      trivial
  | @recrDF n Γ ι' η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal _ _ _ _ _ _ _
      ihps ihms ihmins ihis ihmaj ihres =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    let hpreF := famAxEnvPrefix E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
    have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels ι.nsorts :=
      famAxEnvPrefix_sigs E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
    have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
    have hblk : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hal' : ((E₀.snoc (.inductive I)).get (.there η₀)).block.RecAllowed ls l := by
      rw [hblk1, Inductive.recAllowed_map]
      rw [hblk, Inductive.recAllowed_map] at hal
      exact hal
    have hpt := substFamAx_paramType E₀ I η₀ ls ps₁
    have hmot := substFamAx_allMotiveType E₀ I η₀ ls ps₁ l
    have hcase := substFamAx_allCaseFnType E₀ I η₀ ls ps₁ ms₁
    have hidx := substFamAx_allIndexType E₀ I η₀ ls s ps₁ is₁
    have hsortT : substFamAx E₀ I
        (((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.sortType
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) s ls ps₁ is₁) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.sortType (.there η₀) s ls
          (fun q => substFamAx E₀ I (ps₁ q)) (fun j => substFamAx E₀ I (is₁ j)) := by
      cases s with
      | inl s₀ => simp [Inductive.sortType, substFamAx, unstepFamAxHead_base]
      | inr a₀ =>
        let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + ι'.auxNindices a₀) :=
          fun p => .var ⟨p.val, by omega⟩
        let isV {ζ : Sigs} : Fin (ι'.auxNindices a₀) → Expr ζ ℓ (ι'.nparams + ι'.auxNindices a₀) :=
          fun j => .var ⟨ι'.nparams + j.val, by omega⟩
        have h1 : ((E₀.get η₀).block.sortType η₀ (.inr a₀) ls psV isV).map
            (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
            ((famAxEnv E₀ I.params I.indices I.level).get
              (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.sortType
              (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) (.inr a₀) ls psV isV := by
          rw [hblk]
          exact Inductive.sortType_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels ι.nsorts) ls psV
            η₀ (.inr a₀) isV
        have h2 : ((E₀.get η₀).block.sortType η₀ (.inr a₀) ls psV isV).map (.step .refl) =
            ((E₀.snoc (.inductive I)).get (.there η₀)).block.sortType (.there η₀) (.inr a₀) ls psV isV := by
          rw [hblk1]
          exact Inductive.sortType_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
            ls psV η₀ (.inr a₀) isV
        have hsubL : ((famAxEnv E₀ I.params I.indices I.level).get
              (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.sortType
              (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) (.inr a₀) ls ps₁ is₁ =
            (((famAxEnv E₀ I.params I.indices I.level).get
              (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.sortType
              (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) (.inr a₀) ls psV isV).subst
              (Fin.append ps₁ is₁) := by
          rw [Inductive.sortType_subst]; congr 1
          · funext p; exact (Fin.append_left ps₁ is₁ p).symm
          · funext j; exact (Fin.append_right ps₁ is₁ j).symm
        have hsubR : ((E₀.snoc (.inductive I)).get (.there η₀)).block.sortType (.there η₀) (.inr a₀) ls
              (fun q => substFamAx E₀ I (ps₁ q)) (fun j => substFamAx E₀ I (is₁ j)) =
            (((E₀.snoc (.inductive I)).get (.there η₀)).block.sortType (.there η₀) (.inr a₀) ls psV isV).subst
              (fun v => substFamAx E₀ I (Fin.append ps₁ is₁ v)) := by
          rw [Inductive.sortType_subst]; congr 1
          · funext p; exact (congrArg (substFamAx E₀ I) (Fin.append_left ps₁ is₁ p)).symm
          · funext j; exact (congrArg (substFamAx E₀ I) (Fin.append_right ps₁ is₁ j)).symm
        rw [hsubL, ← h1, ← substFamAx_subst, substFamAx_of_prefix, h2, hsubR]
    have hmres : ∀ (ms : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
        (is : Fin (ι'.allNindices s) → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n)
        (maj : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n),
        substFamAx E₀ I (Inductive.motiveResult ms is maj) =
        Inductive.motiveResult (substFamAx E₀ I ms) (fun j => substFamAx E₀ I (is j))
          (substFamAx E₀ I maj) := fun ms is maj => by
      unfold Inductive.motiveResult
      simp only [substFamAx, substFamAx_apps]
    simp only [substFamAx, unstepFamAxHead_base, hmres] at ihres ⊢
    exact DefeqR.recrDF hal'
      (fun p => hpt p ▸ ihps p)
      (fun t => hmot t ▸ ihms t)
      (fun t c => hcase t c ▸ ihmins t c)
      (fun i => hidx i ▸ ihis i)
      (hsortT ▸ ihmaj)
      ihres trivial
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    simp only [← substFamAx_inst] at ihres ⊢
    exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht' iht₂' ihe₁ ihe₂ =>
    exact .lamDF iht iht' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht ih₁ ih₂ =>
    exact .forallEDF iht ih₁ ih₂
  | defeqDF _ _ iht ihe =>
    exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihte ihee =>
    simp only [← substFamAx_inst] at ihte ihee ⊢
    exact .beta iht iht' ihe' ihe ihte ihee
  | zeta _ _ _ _ iht ihv ihr ihe =>
    simp only [← substFamAx_inst] at ihe ⊢
    exact .zeta iht ihv ihr ihe
  | eta _ _ _ _ _ iht iht' ihtw ihew ihe =>
    simp only [substFamAx, substFamAx_wk, substFamAx_wkFrom] at ihtw ihew ⊢
    exact .eta iht iht' ihtw ihew ihe
  | @etaStruct n Γ ι' η s c ls ps is maj hs _ _ _ _ ihps ihmaj ihreb =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
    have hblk : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hs0 : (E₀.get η₀).block.IsStructure s c := by
      rw [hblk] at hs
      exact ⟨hs.ctor_unique, hs.no_nested, hs.no_indices, hs.no_recursive, hs.projectable⟩
    have hs1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block.IsStructure s c := by
      rw [hblk1]; exact hs0.map (.step .refl)
    have hpt := substFamAx_paramType E₀ I η₀ ls ps
    have hreb : substFamAx E₀ I
        (hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps maj) =
        hs1.rebuildTerm (.there η₀) ls (fun q => substFamAx E₀ I (ps q)) (substFamAx E₀ I maj) := by
      let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + 1) := fun p => .var ⟨p.val, by omega⟩
      let majV {ζ : Sigs} : Expr ζ ℓ (ι'.nparams + 1) := .var (Fin.last ι'.nparams)
      have h1 : (hs0.rebuildTerm η₀ ls psV majV).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
          hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls psV majV := by
        simp [hblk, psV, majV]
      have h2 : (hs0.rebuildTerm η₀ ls psV majV).map (.step .refl) =
          hs1.rebuildTerm (.there η₀) ls psV majV := by
        simp [hblk1, psV, majV]; rfl
      have hsub1 : hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps maj =
          (hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls psV majV).subst
            (Subst.extend ps maj) := by
        rw [Inductive.IsStructure.rebuildTerm_subst]
        congr 1
        · funext p; exact (Subst.extend_castSucc ps maj p).symm
        · simp [majV, Subst.extend_last]
      have hsub2 : hs1.rebuildTerm (.there η₀) ls (fun q => substFamAx E₀ I (ps q)) (substFamAx E₀ I maj) =
          (hs1.rebuildTerm (.there η₀) ls psV majV).subst
            (fun v => substFamAx E₀ I (Subst.extend ps maj v)) := by
        rw [Inductive.IsStructure.rebuildTerm_subst]
        congr 1
        · funext p; exact (congrArg (substFamAx E₀ I) (Subst.extend_castSucc ps maj p)).symm
        · simp [majV, Subst.extend_last]
      rw [hsub1, ← h1, ← substFamAx_subst, substFamAx_of_prefix, h2, hsub2]
    simp only [substFamAx, unstepFamAxHead_base] at ihmaj ihreb ⊢
    rw [hreb] at ihreb ⊢
    exact DefeqR.etaStruct hs1 (fun p => hpt p ▸ ihps p) ihmaj ihreb trivial
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    exact .proofIrrel ihp ih1 ih2
  | @iota n Γ ι' η s c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ _
      ihps ihms ihmins ihf ihr iht ihl ihra =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    let hpreF := famAxEnvPrefix E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
    have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels ι.nsorts :=
      famAxEnvPrefix_sigs E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
    have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
    have hblk : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hal' : ((E₀.snoc (.inductive I)).get (.there η₀)).block.RecAllowed ls u := by
      rw [hblk1, Inductive.recAllowed_map]; rw [hblk, Inductive.recAllowed_map] at hal; exact hal
    have hpt := substFamAx_paramType E₀ I η₀ ls ps
    have hmot := substFamAx_allMotiveType E₀ I η₀ ls ps u
    have hcase := substFamAx_allCaseFnType E₀ I η₀ ls ps ms
    have hord : ∀ f, substFamAx E₀ I
        (((((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) =
        ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append (fun q => substFamAx E₀ I (ps q)) fun previous : Fin f.val =>
            substFamAx E₀ I (fds (previous.castLE f.isLt.le))) := fun f => by
      rw [hblk, hblk1]
      simp only [Inductive.map, Ctor.map, Field.map, ← substFamAx_subst, ← substFamAx_instL, substFamAx_of_prefix]
      congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
    have hrecT := substFamAx_recField_instantiatedType E₀ I η₀ s c ls ps fds
    -- Transport `iotaType`, `iotaLhs`, `iotaRhs` via variable-template substitution + prefix lift:
    let mTot := ι'.casesEnd + (ι'.ctors s c).nfields + (ι'.ctors s c).nrecFields
    let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ mTot := fun p => .var ⟨p.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ mTot := fun w =>
      match w with
      | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let minsV {ζ : Sigs} : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr ζ ℓ mTot := fun t c₁ =>
      match t with
      | .inl s' => .var ⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val, by
          have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
          dsimp [mTot, IndSig.casesEnd]; omega⟩
      | .inr a' => .var ⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val, by
          have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt
          dsimp [mTot, IndSig.casesEnd]; omega⟩
    let fdsV {ζ : Sigs} : Fin (ι'.ctors s c).nfields → Expr ζ ℓ mTot := fun f =>
      .var ⟨ι'.casesEnd + f.val, by dsimp [mTot]; omega⟩
    let recFdsV {ζ : Sigs} : Fin (ι'.ctors s c).nrecFields → Expr ζ ℓ mTot := fun r =>
      .var ⟨ι'.casesEnd + (ι'.ctors s c).nfields + r.val, by dsimp [mTot]; omega⟩
    let subIota : Subst (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ mTot n := fun v =>
      if h1 : v.val < ι'.nparams then ps ⟨v.val, h1⟩
      else if h2 : v.val < ι'.nparams + ι'.nsorts then ms (.inl ⟨v.val - ι'.nparams, by omega⟩)
      else if h3 : v.val < ι'.motivesEnd then ms (.inr ⟨v.val - ι'.nparams - ι'.nsorts, by dsimp [IndSig.motivesEnd] at h3; omega⟩)
      else if h4 : v.val < ι'.casesEnd then
        let idx := v.val - ι'.motivesEnd
        if h5 : idx < Fin.sum ι'.nctors then
          let ⟨s', c'⟩ := Fin.decodeSigma ι'.nctors ⟨idx, h5⟩
          mins (.inl s') c'
        else
          let ⟨a', c'⟩ := Fin.decodeSigma ι'.auxNctors ⟨idx - Fin.sum ι'.nctors, by dsimp [IndSig.casesEnd] at h4; omega⟩
          mins (.inr a') c'
      else if h6 : v.val < ι'.casesEnd + (ι'.ctors s c).nfields then
        fds ⟨v.val - ι'.casesEnd, by omega⟩
      else
        recFds ⟨v.val - ι'.casesEnd - (ι'.ctors s c).nfields, by have hv := v.isLt; dsimp [mTot] at hv; omega⟩
    have hpsS : (fun p => (psV p).subst subIota) = ps := by
      funext p; simp [psV, subIota, p.isLt]
    have hmsS : (fun w => (msV w).subst subIota) = ms := by
      funext w; cases w with
      | inl s' => simp [msV, subIota, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
          show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
      | inr a' => simp [msV, subIota, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
          show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
          show ι'.nparams + ι'.nsorts + a'.val < ι'.motivesEnd by dsimp [IndSig.motivesEnd]; omega,
          show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
    have hminsS : (fun t c₁ => (minsV t c₁).subst subIota) = mins := by
      funext t c₁
      cases t with
      | inl s' =>
        simp only [minsV, Expr.subst, subIota]
        have hlt1 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams) := by
          dsimp [IndSig.motivesEnd]; omega
        have hlt2 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
          dsimp [IndSig.motivesEnd]; omega
        have hlt3 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.motivesEnd) := by omega
        have hlt4 : ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.casesEnd := by
          have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
        have hlt5 : (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < Fin.sum ι'.nctors :=
          (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
        simp only [hlt1, hlt2, hlt3, hlt4, ↓reduceDIte, Nat.add_sub_cancel_left, hlt5]
        have heq : (⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd,
            by omega⟩ : Fin (Fin.sum ι'.nctors)) = Fin.encodeSigma ι'.nctors ⟨s', c₁⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq, Fin.decodeSigma_encodeSigma]
      | inr a' =>
        simp only [minsV, Expr.subst, subIota]
        have hlt1 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams) := by
          dsimp [IndSig.motivesEnd]; omega
        have hlt2 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
          dsimp [IndSig.motivesEnd]; omega
        have hlt3 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.motivesEnd) := by omega
        have hlt4 : ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.casesEnd := by
          have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
        have hlt5 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd < Fin.sum ι'.nctors) := by omega
        simp only [hlt1, hlt2, hlt3, hlt4, hlt5, ↓reduceDIte]
        have heq : (⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd - Fin.sum ι'.nctors,
            by dsimp [IndSig.casesEnd] at hlt4; omega⟩ : Fin (Fin.sum ι'.auxNctors)) =
            Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, Fin.decodeSigma_encodeSigma]
    have hfdsS : (fun f => (fdsV f).subst subIota) = fds := by
      funext f
      simp only [fdsV, Expr.subst, subIota]
      have h1 : ¬ (ι'.casesEnd + f.val < ι'.nparams) := by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h2 : ¬ (ι'.casesEnd + f.val < ι'.nparams + ι'.nsorts) := by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h3 : ¬ (ι'.casesEnd + f.val < ι'.motivesEnd) := by dsimp [IndSig.casesEnd]; omega
      have h4 : ¬ (ι'.casesEnd + f.val < ι'.casesEnd) := by omega
      have h6 : ι'.casesEnd + f.val < ι'.casesEnd + (ι'.ctors s c).nfields := by omega
      simp [h1, h2, h3, h4, h6]
    have hrecFdsS : (fun r => (recFdsV r).subst subIota) = recFds := by
      funext r
      simp only [recFdsV, Expr.subst, subIota]
      have h1 : ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.nparams) := by
        dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h2 : ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h3 : ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.motivesEnd) := by
        dsimp [IndSig.casesEnd]; omega
      have h4 : ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.casesEnd) := by omega
      have h6 : ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.casesEnd + (ι'.ctors s c).nfields) := by omega
      simp [h1, h2, h3, h4, h6, show ι'.casesEnd + (ι'.ctors s c).nfields + r.val - ι'.casesEnd - (ι'.ctors s c).nfields = r.val by omega]
    have hpsS' : (fun p => (psV p).subst (fun v => substFamAx E₀ I (subIota v))) =
        fun p => substFamAx E₀ I (ps p) := by
      funext p; have h := congrFun hpsS p; simp only [psV, Expr.subst] at h ⊢; rw [h]
    have hmsS' : (fun w => (msV w).subst (fun v => substFamAx E₀ I (subIota v))) =
        fun w => substFamAx E₀ I (ms w) := by
      funext w; have h := congrFun hmsS w; cases w <;> (simp only [msV, Expr.subst] at h ⊢; rw [h])
    have hminsS' : (fun t c₁ => (minsV t c₁).subst (fun v => substFamAx E₀ I (subIota v))) =
        fun t c₁ => substFamAx E₀ I (mins t c₁) := by
      funext t c₁; have h := congrFun (congrFun hminsS t) c₁; cases t <;> (simp only [minsV, Expr.subst] at h ⊢; rw [h])
    have hfdsS' : (fun f => (fdsV f).subst (fun v => substFamAx E₀ I (subIota v))) =
        fun f => substFamAx E₀ I (fds f) := by
      funext f; have h := congrFun hfdsS f; simp only [fdsV, Expr.subst] at h ⊢; rw [h]
    have hrecFdsS' : (fun r => (recFdsV r).subst (fun v => substFamAx E₀ I (subIota v))) =
        fun r => substFamAx E₀ I (recFds r) := by
      funext r; have h := congrFun hrecFdsS r; simp only [recFdsV, Expr.subst] at h ⊢; rw [h]
    have hpsM1 : (fun p => (psV (ζ := ζ₀) p).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = psV := funext fun _ => rfl
    have hpsM2 : (fun p => (psV (ζ := ζ₀) p).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = psV := funext fun _ => rfl
    have hmsM1 : (fun w => (msV (ζ := ζ₀) w).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = msV := by
      funext w; cases w <;> rfl
    have hmsM2 : (fun w => (msV (ζ := ζ₀) w).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = msV := by
      funext w; cases w <;> rfl
    have hminsM1 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = minsV := by
      funext t c₁; cases t <;> rfl
    have hminsM2 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = minsV := by
      funext t c₁; cases t <;> rfl
    have hfdsM1 : (fun f => (fdsV (ζ := ζ₀) f).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = fdsV := funext fun _ => rfl
    have hfdsM2 : (fun f => (fdsV (ζ := ζ₀) f).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = fdsV := funext fun _ => rfl
    have hrecFdsM1 : (fun r => (recFdsV (ζ := ζ₀) r).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = recFdsV := funext fun _ => rfl
    have hrecFdsM2 : (fun r => (recFdsV (ζ := ζ₀) r).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = recFdsV := funext fun _ => rfl
    have hiotaT : substFamAx E₀ I
        (((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.iotaType
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps ms s c fds recFds) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaType (.there η₀) ls
          (fun p => substFamAx E₀ I (ps p)) (fun w => substFamAx E₀ I (ms w)) s c
          (fun f => substFamAx E₀ I (fds f)) (fun r => substFamAx E₀ I (recFds r)) := by
      have h1 : ((E₀.get η₀).block.iotaType η₀ ls psV msV s c fdsV recFdsV).map
          (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
          ((famAxEnv E₀ I.params I.indices I.level).get
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.iotaType
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls psV msV s c fdsV recFdsV := by
        rw [hblk]
        have hm := Inductive.iotaType_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels ι.nsorts)
          η₀ ls psV msV s c fdsV recFdsV
        rw [hpsM1, hmsM1, hfdsM1, hrecFdsM1] at hm; exact hm
      have h2 : ((E₀.get η₀).block.iotaType η₀ ls psV msV s c fdsV recFdsV).map (.step .refl) =
          ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaType (.there η₀) ls
            psV msV s c fdsV recFdsV := by
        rw [hblk1]
        have hm := Inductive.iotaType_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
          η₀ ls psV msV s c fdsV recFdsV
        rw [hpsM2, hmsM2, hfdsM2, hrecFdsM2] at hm; exact hm
      conv_lhs => rw [← hpsS, ← hmsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaType_subst, ← h1,
        ← substFamAx_subst, substFamAx_of_prefix, h2, Inductive.iotaType_subst,
        hpsS', hmsS', hfdsS', hrecFdsS']
    have hiotaL : substFamAx E₀ I
        (((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.iotaLhs
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls u ps ms mins s c fds recFds) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaLhs (.there η₀) ls u
          (fun p => substFamAx E₀ I (ps p)) (fun w => substFamAx E₀ I (ms w))
          (fun t c₁ => substFamAx E₀ I (mins t c₁)) s c
          (fun f => substFamAx E₀ I (fds f)) (fun r => substFamAx E₀ I (recFds r)) := by
      have h1 : ((E₀.get η₀).block.iotaLhs η₀ ls u psV msV minsV s c fdsV recFdsV).map
          (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
          ((famAxEnv E₀ I.params I.indices I.level).get
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.iotaLhs
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls u psV msV minsV s c fdsV recFdsV := by
        rw [hblk]
        have hm := Inductive.iotaLhs_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels ι.nsorts)
          η₀ ls u psV msV minsV s c fdsV recFdsV
        rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
      have h2 : ((E₀.get η₀).block.iotaLhs η₀ ls u psV msV minsV s c fdsV recFdsV).map (.step .refl) =
          ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaLhs (.there η₀) ls u
            psV msV minsV s c fdsV recFdsV := by
        rw [hblk1]
        have hm := Inductive.iotaLhs_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
          η₀ ls u psV msV minsV s c fdsV recFdsV
        rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
      conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaLhs_subst, ← h1,
        ← substFamAx_subst, substFamAx_of_prefix, h2, Inductive.iotaLhs_subst,
        hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
    have hiotaR : substFamAx E₀ I
        (((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.iotaRhs
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls u ps ms mins s c fds recFds) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaRhs (.there η₀) ls u
          (fun p => substFamAx E₀ I (ps p)) (fun w => substFamAx E₀ I (ms w))
          (fun t c₁ => substFamAx E₀ I (mins t c₁)) s c
          (fun f => substFamAx E₀ I (fds f)) (fun r => substFamAx E₀ I (recFds r)) := by
      have h1 : ((E₀.get η₀).block.iotaRhs η₀ ls u psV msV minsV s c fdsV recFdsV).map
          (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
          ((famAxEnv E₀ I.params I.indices I.level).get
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.iotaRhs
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls u psV msV minsV s c fdsV recFdsV := by
        rw [hblk]
        have hm := Inductive.iotaRhs_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels ι.nsorts)
          η₀ ls u psV msV minsV s c fdsV recFdsV
        rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
      have h2 : ((E₀.get η₀).block.iotaRhs η₀ ls u psV msV minsV s c fdsV recFdsV).map (.step .refl) =
          ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaRhs (.there η₀) ls u
            psV msV minsV s c fdsV recFdsV := by
        rw [hblk1]
        have hm := Inductive.iotaRhs_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
          η₀ ls u psV msV minsV s c fdsV recFdsV
        rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
      conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaRhs_subst, ← h1,
        ← substFamAx_subst, substFamAx_of_prefix, h2, Inductive.iotaRhs_subst,
        hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
    rw [hiotaT] at iht ihl ihra ⊢
    rw [hiotaL] at ihl ⊢
    rw [hiotaR] at ihra ⊢
    exact DefeqR.iota hal' (fun p => hpt p ▸ ihps p) (fun t => hmot t ▸ ihms t)
      (fun t c₁ => hcase t c₁ ▸ ihmins t c₁) (fun f => hord f ▸ ihf f)
      (fun f => hrecT f ▸ ihr f) iht ihl ihra trivial
  | @auxIota n Γ ι' η a c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ _
      ihps ihms ihmins ihf ihr iht ihl ihra =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    let hpreF := famAxEnvPrefix E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
    have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels ι.nsorts :=
      famAxEnvPrefix_sigs E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
    have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
    have hblk : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hal' : ((E₀.snoc (.inductive I)).get (.there η₀)).block.RecAllowed ls u := by
      rw [hblk1, Inductive.recAllowed_map]; rw [hblk, Inductive.recAllowed_map] at hal; exact hal
    have hpt := substFamAx_paramType E₀ I η₀ ls ps
    have hmot := substFamAx_allMotiveType E₀ I η₀ ls ps u
    have hcase := substFamAx_allCaseFnType E₀ I η₀ ls ps ms
    -- Aux ordinary & recursive field types + auxIota{Type,Lhs,Rhs}:
    let mTot := ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + (ι'.auxCtors a c).ctorNrecFields
    let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ mTot := fun p => .var ⟨p.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ mTot := fun w =>
      match w with
      | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let minsV {ζ : Sigs} : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr ζ ℓ mTot := fun t c₁ =>
      match t with
      | .inl s' => .var ⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val, by
          have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
          dsimp [mTot, IndSig.casesEnd]; omega⟩
      | .inr a' => .var ⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val, by
          have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt
          dsimp [mTot, IndSig.casesEnd]; omega⟩
    let fdsV {ζ : Sigs} : Fin (ι'.auxCtors a c).ctorNfields → Expr ζ ℓ mTot := fun f =>
      .var ⟨ι'.casesEnd + f.val, by dsimp [mTot]; omega⟩
    let recFdsV {ζ : Sigs} : Fin (ι'.auxCtors a c).ctorNrecFields → Expr ζ ℓ mTot := fun r =>
      .var ⟨ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val, by dsimp [mTot]; omega⟩
    let subAux : Subst (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ mTot n := fun v =>
      if h1 : v.val < ι'.nparams then ps ⟨v.val, h1⟩
      else if h2 : v.val < ι'.nparams + ι'.nsorts then ms (.inl ⟨v.val - ι'.nparams, by omega⟩)
      else if h3 : v.val < ι'.motivesEnd then ms (.inr ⟨v.val - ι'.nparams - ι'.nsorts, by dsimp [IndSig.motivesEnd] at h3; omega⟩)
      else if h4 : v.val < ι'.casesEnd then
        let idx := v.val - ι'.motivesEnd
        if h5 : idx < Fin.sum ι'.nctors then
          let ⟨s', c'⟩ := Fin.decodeSigma ι'.nctors ⟨idx, h5⟩
          mins (.inl s') c'
        else
          let ⟨a', c'⟩ := Fin.decodeSigma ι'.auxNctors ⟨idx - Fin.sum ι'.nctors, by dsimp [IndSig.casesEnd] at h4; omega⟩
          mins (.inr a') c'
      else if h6 : v.val < ι'.casesEnd + (ι'.auxCtors a c).ctorNfields then
        fds ⟨v.val - ι'.casesEnd, by omega⟩
      else
        recFds ⟨v.val - ι'.casesEnd - (ι'.auxCtors a c).ctorNfields, by have hv := v.isLt; dsimp [mTot] at hv; omega⟩
    have hpsS : (fun p => (psV p).subst subAux) = ps := by
      funext p; simp [psV, subAux, p.isLt]
    have hmsS : (fun w => (msV w).subst subAux) = ms := by
      funext w; cases w with
      | inl s' => simp [msV, subAux, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
          show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
      | inr a' => simp [msV, subAux, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
          show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
          show ι'.nparams + ι'.nsorts + a'.val < ι'.motivesEnd by dsimp [IndSig.motivesEnd]; omega,
          show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
    have hminsS : (fun t c₁ => (minsV t c₁).subst subAux) = mins := by
      funext t c₁
      cases t with
      | inl s' =>
        simp only [minsV, Expr.subst, subAux]
        have hlt1 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams) := by
          dsimp [IndSig.motivesEnd]; omega
        have hlt2 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
          dsimp [IndSig.motivesEnd]; omega
        have hlt3 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.motivesEnd) := by omega
        have hlt4 : ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.casesEnd := by
          have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
        have hlt5 : (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < Fin.sum ι'.nctors :=
          (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
        simp only [hlt1, hlt2, hlt3, hlt4, ↓reduceDIte, Nat.add_sub_cancel_left, hlt5]
        have heq : (⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd,
            by omega⟩ : Fin (Fin.sum ι'.nctors)) = Fin.encodeSigma ι'.nctors ⟨s', c₁⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq, Fin.decodeSigma_encodeSigma]
      | inr a' =>
        simp only [minsV, Expr.subst, subAux]
        have hlt1 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams) := by
          dsimp [IndSig.motivesEnd]; omega
        have hlt2 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
          dsimp [IndSig.motivesEnd]; omega
        have hlt3 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.motivesEnd) := by omega
        have hlt4 : ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.casesEnd := by
          have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
        have hlt5 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd < Fin.sum ι'.nctors) := by omega
        simp only [hlt1, hlt2, hlt3, hlt4, hlt5, ↓reduceDIte]
        have heq : (⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd - Fin.sum ι'.nctors,
            by dsimp [IndSig.casesEnd] at hlt4; omega⟩ : Fin (Fin.sum ι'.auxNctors)) =
            Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, Fin.decodeSigma_encodeSigma]
    have hfdsS : (fun f => (fdsV f).subst subAux) = fds := by
      funext f
      simp only [fdsV, Expr.subst, subAux]
      have h1 : ¬ (ι'.casesEnd + f.val < ι'.nparams) := by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h2 : ¬ (ι'.casesEnd + f.val < ι'.nparams + ι'.nsorts) := by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h3 : ¬ (ι'.casesEnd + f.val < ι'.motivesEnd) := by dsimp [IndSig.casesEnd]; omega
      have h4 : ¬ (ι'.casesEnd + f.val < ι'.casesEnd) := by omega
      have h6 : ι'.casesEnd + f.val < ι'.casesEnd + (ι'.auxCtors a c).ctorNfields := by omega
      simp [h1, h2, h3, h4, h6]
    have hrecFdsS : (fun r => (recFdsV r).subst subAux) = recFds := by
      funext r
      simp only [recFdsV, Expr.subst, subAux]
      have h1 : ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.nparams) := by
        dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h2 : ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h3 : ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.motivesEnd) := by
        dsimp [IndSig.casesEnd]; omega
      have h4 : ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.casesEnd) := by omega
      have h6 : ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.casesEnd + (ι'.auxCtors a c).ctorNfields) := by omega
      simp [h1, h2, h3, h4, h6, show ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val - ι'.casesEnd - (ι'.auxCtors a c).ctorNfields = r.val by omega]
    have hpsS' : (fun p => (psV p).subst (fun v => substFamAx E₀ I (subAux v))) =
        fun p => substFamAx E₀ I (ps p) := by
      funext p; have h := congrFun hpsS p; simp only [psV, Expr.subst] at h ⊢; rw [h]
    have hmsS' : (fun w => (msV w).subst (fun v => substFamAx E₀ I (subAux v))) =
        fun w => substFamAx E₀ I (ms w) := by
      funext w; have h := congrFun hmsS w; cases w <;> (simp only [msV, Expr.subst] at h ⊢; rw [h])
    have hminsS' : (fun t c₁ => (minsV t c₁).subst (fun v => substFamAx E₀ I (subAux v))) =
        fun t c₁ => substFamAx E₀ I (mins t c₁) := by
      funext t c₁; have h := congrFun (congrFun hminsS t) c₁; cases t <;> (simp only [minsV, Expr.subst] at h ⊢; rw [h])
    have hfdsS' : (fun f => (fdsV f).subst (fun v => substFamAx E₀ I (subAux v))) =
        fun f => substFamAx E₀ I (fds f) := by
      funext f; have h := congrFun hfdsS f; simp only [fdsV, Expr.subst] at h ⊢; rw [h]
    have hrecFdsS' : (fun r => (recFdsV r).subst (fun v => substFamAx E₀ I (subAux v))) =
        fun r => substFamAx E₀ I (recFds r) := by
      funext r; have h := congrFun hrecFdsS r; simp only [recFdsV, Expr.subst] at h ⊢; rw [h]
    have hpsM1 : (fun p => (psV (ζ := ζ₀) p).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = psV := funext fun _ => rfl
    have hpsM2 : (fun p => (psV (ζ := ζ₀) p).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = psV := funext fun _ => rfl
    have hmsM1 : (fun w => (msV (ζ := ζ₀) w).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = msV := by
      funext w; cases w <;> rfl
    have hmsM2 : (fun w => (msV (ζ := ζ₀) w).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = msV := by
      funext w; cases w <;> rfl
    have hminsM1 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = minsV := by
      funext t c₁; cases t <;> rfl
    have hminsM2 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = minsV := by
      funext t c₁; cases t <;> rfl
    have hfdsM1 : (fun f => (fdsV (ζ := ζ₀) f).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = fdsV := funext fun _ => rfl
    have hfdsM2 : (fun f => (fdsV (ζ := ζ₀) f).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = fdsV := funext fun _ => rfl
    have hrecFdsM1 : (fun r => (recFdsV (ζ := ζ₀) r).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = recFdsV := funext fun _ => rfl
    have hrecFdsM2 : (fun r => (recFdsV (ζ := ζ₀) r).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = recFdsV := funext fun _ => rfl
    have hauxP : ∀ q : Fin ((E₀.get η₀).block.auxSorts a).containerSig.nparams,
        substFamAx E₀ I (((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).auxParams
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) a ls ps q) =
        ((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls
          (fun p => substFamAx E₀ I (ps p)) q := fun q => by
      have h1 : ((E₀.get η₀).block.auxParams η₀ a ls (fun p => .var p) q).map
          (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
          ((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).auxParams
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) a ls (fun p => .var p) q :=
        Inductive.auxParams_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels ι.nsorts) ls
          (fun p => .var p) η₀ a q
      have h2 : ((E₀.get η₀).block.auxParams η₀ a ls (fun p => .var p) q).map (.step .refl) =
          ((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls (fun p => .var p) q :=
        Inductive.auxParams_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl) ls
          (fun p => .var p) η₀ a q
      have hs1 : ((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).auxParams
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) a ls ps q =
          (((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).auxParams
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) a ls (fun p => .var p) q).subst ps := by
        unfold Inductive.auxParams; simp only [Expr.subst_subst]; rfl
      have hs2 : ((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls
            (fun p => substFamAx E₀ I (ps p)) q =
          (((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls (fun p => .var p) q).subst
            (fun p => substFamAx E₀ I (ps p)) := by
        unfold Inductive.auxParams; simp only [Expr.subst_subst]; rfl
      rw [hs1, ← h1, ← substFamAx_subst, substFamAx_of_prefix, h2, hs2]
    have hauxOrd : ∀ f : Fin (ι'.auxCtors a c).ctorNfields, substFamAx E₀ I
        (let I' := ((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block
         let aux := I'.auxSorts a
         let I_a := ((famAxEnv E₀ I.params I.indices I.level).get aux.head).block
         let c' := c.cast aux.nctors_eq.symm
         ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I'.auxLevels a ls}.subst
           (Fin.append (I'.auxParams (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) a ls ps)
             fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) =
        (let I' := ((E₀.snoc (.inductive I)).get (.there η₀)).block
         let aux := I'.auxSorts a
         let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
         let c' := c.cast aux.nctors_eq.symm
         ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I'.auxLevels a ls}.subst
           (Fin.append (I'.auxParams (.there η₀) a ls (fun p => substFamAx E₀ I (ps p)))
             fun previous : Fin f.val => substFamAx E₀ I (fds (previous.castLE f.isLt.le)))) := fun f => by
      have hauxHead := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)
        ((E₀.get η₀).block.auxSorts a).head
      have hblkA : ((famAxEnv E₀ I.params I.indices I.level).get
          (((E₀.get η₀).block.auxSorts a).head.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
          (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
        rw [hauxHead]; cases E₀.get ((E₀.get η₀).block.auxSorts a).head; rfl
      have hblkA1 : ((E₀.snoc (.inductive I)).get (.there ((E₀.get η₀).block.auxSorts a).head)).block =
          (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (.step .refl) := by
        change ((E₀.get ((E₀.get η₀).block.auxSorts a).head).map (.step .refl)).block = _
        cases E₀.get ((E₀.get η₀).block.auxSorts a).head; rfl
      dsimp only
      generalize hB1 : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block = B1
      generalize hB2 : ((E₀.snoc (.inductive I)).get (.there η₀)).block = B2
      rw [hblk] at hB1; rw [hblk1] at hB2; subst hB1; subst hB2
      have hblkA' : ((famAxEnv E₀ I.params I.indices I.level).get
          (((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).auxSorts a).head).block =
          (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := hblkA
      have hblkA1' : ((E₀.snoc (.inductive I)).get
          (((E₀.get η₀).block.map (.step .refl)).auxSorts a).head).block =
          (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (.step .refl) := hblkA1
      rw [hblkA', hblkA1', Inductive.auxLevels_map, Inductive.auxLevels_map, ← substFamAx_subst]
      congr 1
      · funext v
        cases v using Fin.addCases with
        | left q =>
          rw [Fin.append_left]
          exact (hauxP q).trans (Fin.append_left _ _ q).symm
        | right j =>
          rw [Fin.append_right]
          exact Eq.symm (Fin.append_right
            (((Inductive.map (Sigs.Prefix.step (sig := .inductive ι) .refl) (E₀.get η₀).block).auxParams
              (.there η₀) a ls fun p => substFamAx E₀ I (ps p)))
            (fun previous => substFamAx E₀ I (fds (Fin.castLE (by omega) previous))) j)
      · let e0 := (((E₀.get ((E₀.get η₀).block.auxSorts a).head).block.ctors
            ((E₀.get η₀).block.auxSorts a).sort
            (c.cast ((E₀.get η₀).block.auxSorts a).nctors_eq.symm)).ordinary
            (f.cast (((E₀.get η₀).block.auxSorts a).ctorArity_eq c).1.symm)).type
        change substFamAx E₀ I ((e0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)){(E₀.get η₀).block.auxLevels a ls}) =
          (e0.map (.step .refl)){(E₀.get η₀).block.auxLevels a ls}
        rw [← substFamAx_instL, substFamAx_of_prefix]
    have hauxRec : ∀ f : Fin (ι'.auxCtors a c).ctorNrecFields, substFamAx E₀ I
        (let I' := ((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block
         let aux := I'.auxSorts a
         let I_a := ((famAxEnv E₀ I.params I.indices I.level).get aux.head).block
         let c' := c.cast aux.nctors_eq.symm
         ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
           I_a aux.head (I'.auxLevels a ls)
           (I'.auxParams (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) a ls ps)
           (Fin.append (I'.auxParams (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) a ls ps)
             fun g => fds (g.cast (aux.ctorArity_eq c).1))) =
        (let I' := ((E₀.snoc (.inductive I)).get (.there η₀)).block
         let aux := I'.auxSorts a
         let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
         let c' := c.cast aux.nctors_eq.symm
         ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
           I_a aux.head (I'.auxLevels a ls)
           (I'.auxParams (.there η₀) a ls (fun p => substFamAx E₀ I (ps p)))
           (Fin.append (I'.auxParams (.there η₀) a ls (fun p => substFamAx E₀ I (ps p)))
             fun g => substFamAx E₀ I (fds (g.cast (aux.ctorArity_eq c).1)))) := fun f => by
      let aux0 := (E₀.get η₀).block.auxSorts a
      let I_a0 := (E₀.get aux0.head).block
      let c'0 := c.cast aux0.nctors_eq.symm
      let r0 := (I_a0.ctors aux0.sort c'0).recursive (f.cast (aux0.ctorArity_eq c).2.symm)
      have hauxHead := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) aux0.head
      have hblkA : ((famAxEnv E₀ I.params I.indices I.level).get
          (aux0.head.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block =
          I_a0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
        rw [hauxHead]; dsimp [I_a0]; cases E₀.get aux0.head; rfl
      have hblkA1 : ((E₀.snoc (.inductive I)).get (.there aux0.head)).block =
          I_a0.map (.step .refl) := by
        dsimp [I_a0]
        change ((E₀.get aux0.head).map (.step .refl)).block = _
        cases E₀.get aux0.head; rfl
      dsimp only
      generalize hB1 : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block = B1
      generalize hB2 : ((E₀.snoc (.inductive I)).get (.there η₀)).block = B2
      rw [hblk] at hB1; rw [hblk1] at hB2; subst hB1; subst hB2
      have hblkA' : ((famAxEnv E₀ I.params I.indices I.level).get
          (((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).auxSorts a).head).block =
          I_a0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := hblkA
      have hblkA1' : ((E₀.snoc (.inductive I)).get
          (((E₀.get η₀).block.map (.step .refl)).auxSorts a).head).block =
          I_a0.map (.step .refl) := hblkA1
      rw [hblkA', hblkA1', Inductive.auxLevels_map, Inductive.auxLevels_map]
      have h1 : (r0.instantiatedType I_a0 aux0.head ((E₀.get η₀).block.auxLevels a ls)
          (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).map
          (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
          (r0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).instantiatedType
            (I_a0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
            (aux0.head.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
            ((E₀.get η₀).block.auxLevels a ls)
            (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v) := by
        have hm := RecField.instantiatedType_map r0 I_a0
          (famAxPrefix ζ₀ ι.nlevels ι.nsorts) aux0.head
          ((E₀.get η₀).block.auxLevels a ls) (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
        have hpsM : (fun (i : Fin aux0.containerSig.nparams) => Expr.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)
            (Expr.var (ζ := ζ₀) (ℓ := ℓ) (n := aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) ⟨i.val, by omega⟩)) =
            (fun (p : Fin aux0.containerSig.nparams) => Expr.var ⟨p.val, by omega⟩) := funext fun _ => rfl
        have hsubM : Subst.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)
            (fun v : Fin (aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) =>
              Expr.var (ζ := ζ₀) (ℓ := ℓ) v) =
            (fun v => Expr.var v) := funext fun _ => rfl
        rw [hpsM, hsubM] at hm
        exact hm
      let pS : ζ₀ ⟶ (ζ₀.snoc (.inductive ι)) := Sigs.Prefix.step .refl
      have h2 : (r0.instantiatedType I_a0 aux0.head ((E₀.get η₀).block.auxLevels a ls)
          (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).map pS =
          (r0.map pS).instantiatedType
            (I_a0.map pS) (.there aux0.head)
            ((E₀.get η₀).block.auxLevels a ls)
            (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v) := by
        have hm := RecField.instantiatedType_map r0 I_a0
          pS aux0.head
          ((E₀.get η₀).block.auxLevels a ls) (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
        have hpsM : (fun (i : Fin aux0.containerSig.nparams) => Expr.map pS
            (Expr.var (ζ := ζ₀) (ℓ := ℓ) (n := aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) ⟨i.val, by omega⟩)) =
            (fun (p : Fin aux0.containerSig.nparams) => Expr.var ⟨p.val, by omega⟩) := funext fun _ => rfl
        have hsubM : Subst.map pS
            (fun v : Fin (aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) =>
              Expr.var (ζ := ζ₀) (ℓ := ℓ) v) =
            (fun v => Expr.var v) := funext fun _ => rfl
        rw [hpsM, hsubM] at hm
        exact hm
      let aps1 : Fin aux0.containerSig.nparams → Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n :=
        ((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).auxParams
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) a ls ps
      let aps2 : Fin aux0.containerSig.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
        ((E₀.get η₀).block.map pS).auxParams (.there η₀) a ls
          (fun p => substFamAx E₀ I (ps p))
      let afd1 : Fin (aux0.containerSig.ctors aux0.sort c'0).nfields →
          Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n :=
        fun g => fds (g.cast (aux0.ctorArity_eq c).1)
      let afd2 : Fin (aux0.containerSig.ctors aux0.sort c'0).nfields →
          Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
        fun g => substFamAx E₀ I (fds (g.cast (aux0.ctorArity_eq c).1))
      have hsub1 : (r0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).instantiatedType
            (I_a0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
            (aux0.head.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
            ((E₀.get η₀).block.auxLevels a ls) aps1 (Fin.append aps1 afd1) =
          ((r0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).instantiatedType
            (I_a0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
            (aux0.head.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
            ((E₀.get η₀).block.auxLevels a ls)
            (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append aps1 afd1) := by
        rw [RecField.instantiatedType_subst]; congr 1; funext p
        exact (Fin.append_left aps1 afd1 p).symm
      have hsub2 : (r0.map pS).instantiatedType
            (I_a0.map pS) (.there aux0.head)
            ((E₀.get η₀).block.auxLevels a ls) aps2 (Fin.append aps2 afd2) =
          ((r0.map pS).instantiatedType
            (I_a0.map pS) (.there aux0.head)
            ((E₀.get η₀).block.auxLevels a ls)
            (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append aps2 afd2) := by
        rw [RecField.instantiatedType_subst]; congr 1; funext p
        exact (Fin.append_left aps2 afd2 p).symm
      change substFamAx E₀ I ((r0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)).instantiatedType
          (I_a0.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
          (aux0.head.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
          ((E₀.get η₀).block.auxLevels a ls) aps1 (Fin.append aps1 afd1)) =
        (r0.map pS).instantiatedType (I_a0.map pS) (.there aux0.head)
          ((E₀.get η₀).block.auxLevels a ls) aps2 (Fin.append aps2 afd2)
      rw [hsub1, ← h1, ← substFamAx_subst, substFamAx_of_prefix, h2, hsub2]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q => rw [Fin.append_left]; exact (hauxP q).trans (Fin.append_left _ _ q).symm
      | right g => rw [Fin.append_right]; exact (Fin.append_right aps2 afd2 g).symm
    let hpre2 : E₀.as ⟶ (E₀.snoc (.inductive I)).as := Env.Prefix.step .refl
    have hpre2sigs : hpre2.sigs = Sigs.Prefix.step (sig := .inductive ι) .refl := rfl
    have hauxT : substFamAx E₀ I
        ((famAxEnv E₀ I.params I.indices I.level).auxIotaType
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls ps ms a c fds recFds) =
        (E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls
          (fun p => substFamAx E₀ I (ps p)) (fun w => substFamAx E₀ I (ms w)) a c
          (fun f => substFamAx E₀ I (fds f)) (fun r => substFamAx E₀ I (recFds r)) := by
      have h1 : (E₀.auxIotaType η₀ ls psV msV a c fdsV recFdsV).map
          (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
          (famAxEnv E₀ I.params I.indices I.level).auxIotaType
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls psV msV a c fdsV recFdsV := by
        have hm := Env.auxIotaType_map η₀ ls psV msV hpreF a c fdsV recFdsV
        rw [hpreFsigs, hpsM1, hmsM1, hfdsM1, hrecFdsM1] at hm; exact hm
      have h2 : (E₀.auxIotaType η₀ ls psV msV a c fdsV recFdsV).map (.step .refl) =
          (E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls psV msV a c fdsV recFdsV := by
        have hm := Env.auxIotaType_map η₀ ls psV msV hpre2 a c fdsV recFdsV
        rw [hpre2sigs, hpsM2, hmsM2, hfdsM2, hrecFdsM2] at hm; exact hm
      conv_lhs => rw [← hpsS, ← hmsS, ← hfdsS, ← hrecFdsS, ← Env.auxIotaType_subst, ← h1,
        ← substFamAx_subst, substFamAx_of_prefix, h2, Env.auxIotaType_subst,
        hpsS', hmsS', hfdsS', hrecFdsS']
    have hauxL : substFamAx E₀ I
        ((famAxEnv E₀ I.params I.indices I.level).auxIotaLhs
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls u ps ms mins a c fds recFds) =
        (E₀.snoc (.inductive I)).auxIotaLhs (.there η₀) ls u
          (fun p => substFamAx E₀ I (ps p)) (fun w => substFamAx E₀ I (ms w))
          (fun t c₁ => substFamAx E₀ I (mins t c₁)) a c
          (fun f => substFamAx E₀ I (fds f)) (fun r => substFamAx E₀ I (recFds r)) := by
      have h1 : (E₀.auxIotaLhs η₀ ls u psV msV minsV a c fdsV recFdsV).map
          (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
          (famAxEnv E₀ I.params I.indices I.level).auxIotaLhs
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls u psV msV minsV a c fdsV recFdsV := by
        have hm := Env.auxIotaLhs_map η₀ ls u psV msV minsV hpreF a c fdsV recFdsV
        rw [hpreFsigs, hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
      have h2 : (E₀.auxIotaLhs η₀ ls u psV msV minsV a c fdsV recFdsV).map (.step .refl) =
          (E₀.snoc (.inductive I)).auxIotaLhs (.there η₀) ls u psV msV minsV a c fdsV recFdsV := by
        have hm := Env.auxIotaLhs_map η₀ ls u psV msV minsV hpre2 a c fdsV recFdsV
        rw [hpre2sigs, hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
      conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Env.auxIotaLhs_subst, ← h1,
        ← substFamAx_subst, substFamAx_of_prefix, h2, Env.auxIotaLhs_subst,
        hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
    have hauxR : substFamAx E₀ I
        (((famAxEnv E₀ I.params I.indices I.level).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.auxIotaRhs
          (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls u ps ms mins a c fds recFds) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.auxIotaRhs (.there η₀) ls u
          (fun p => substFamAx E₀ I (ps p)) (fun w => substFamAx E₀ I (ms w))
          (fun t c₁ => substFamAx E₀ I (mins t c₁)) a c
          (fun f => substFamAx E₀ I (fds f)) (fun r => substFamAx E₀ I (recFds r)) := by
      have h1 : ((E₀.get η₀).block.auxIotaRhs η₀ ls u psV msV minsV a c fdsV recFdsV).map
          (famAxPrefix ζ₀ ι.nlevels ι.nsorts) =
          ((famAxEnv E₀ I.params I.indices I.level).get
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).block.auxIotaRhs
            (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) ls u psV msV minsV a c fdsV recFdsV := by
        rw [hblk]
        have hm := Inductive.auxIotaRhs_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels ι.nsorts)
          η₀ ls u psV msV minsV a c fdsV recFdsV
        rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
      have h2 : ((E₀.get η₀).block.auxIotaRhs η₀ ls u psV msV minsV a c fdsV recFdsV).map (.step .refl) =
          ((E₀.snoc (.inductive I)).get (.there η₀)).block.auxIotaRhs (.there η₀) ls u
            psV msV minsV a c fdsV recFdsV := by
        rw [hblk1]
        have hm := Inductive.auxIotaRhs_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
          η₀ ls u psV msV minsV a c fdsV recFdsV
        rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
      conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.auxIotaRhs_subst, ← h1,
        ← substFamAx_subst, substFamAx_of_prefix, h2, Inductive.auxIotaRhs_subst,
        hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
    rw [hauxT] at iht ihl ihra ⊢
    rw [hauxL] at ihl ⊢
    rw [hauxR] at ihra ⊢
    exact DefeqR.auxIota hal' (fun p => hpt p ▸ ihps p) (fun t => hmot t ▸ ihms t)
      (fun t c₁ => hcase t c₁ ▸ ihmins t c₁) (fun f => hauxOrd f ▸ ihf f)
      (fun f => hauxRec f ▸ ihr f) iht ihl ihra trivial
  | @delta n nl Γ η ls l _ _ _ iht ihv =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hget := famAxEnvAux_get_base E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _) η₀
    have hct : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).constType =
        (E₀.get η₀).constType.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hval : ((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).defValue =
        (E₀.get η₀).defValue.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hct1 : ((E₀.snoc (.inductive I)).get (.there η₀)).constType =
        (E₀.get η₀).constType.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).constType = _; cases E₀.get η₀; rfl
    have hval1 : ((E₀.snoc (.inductive I)).get (.there η₀)).defValue =
        (E₀.get η₀).defValue.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).defValue = _; cases E₀.get η₀; rfl
    have htyEq : substFamAx E₀ I (((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).constType{ls}.wkClosed (n := n)) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).constType{ls}.wkClosed (n := n) := by
      rw [hct, hct1, Expr.wkClosed_eq_rename, ← substFamAx_rename, ← substFamAx_instL,
        substFamAx_of_prefix, Expr.wkClosed_eq_rename]
    have hvEq : substFamAx E₀ I (((famAxEnv E₀ I.params I.indices I.level).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))).defValue{ls}.wkClosed (n := n)) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).defValue{ls}.wkClosed (n := n) := by
      rw [hval, hval1, Expr.wkClosed_eq_rename, ← substFamAx_rename, ← substFamAx_instL,
        substFamAx_of_prefix, Expr.wkClosed_eq_rename]
    simp only [substFamAx, classifyFamAxHead_base]
    rw [htyEq] at iht ihv ⊢
    rw [hvEq] at ihv ⊢
    exact DefeqR.delta iht ihv trivial
  | @quotDF n Γ η l α₁ α₂ r₁ r₂ _ _ _ ihα ihr =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    simp only [substFamAx, unstepFamAxHead_base]
    exact DefeqR.quotDF ihα (substFamAx_quotRelType E₀ I α₁ ▸ ihr) trivial
  | @quotMkDF n Γ η l α₁ α₂ r₁ r₂ a₁ a₂ _ _ _ _ ihα ihr iha =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    simp only [substFamAx, unstepFamAxHead_base]
    exact DefeqR.quotMkDF ihα (substFamAx_quotRelType E₀ I α₁ ▸ ihr) iha trivial
  | @quotLiftDF n Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ _ _ _ _ _ _ _
      ihα ihr ihβ ihf ihh iha =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    simp only [substFamAx, unstepFamAxHead_base, substFamAx_wk] at ihf iha ⊢
    exact DefeqR.quotLiftDF ihα (substFamAx_quotRelType E₀ I α₁ ▸ ihr) ihβ ihf
      (substFamAx_quotCompatType E₀ I η₀ l₂ α₁ r₁ β₁ f₁ ▸ ihh) iha trivial
  | @quotIndDF n Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ _ _ _ _ _ _ _
      ihα ihr ihβ ihf iha ihres =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hmot : substFamAx E₀ I (Quot.motiveType (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) l α₁ r₁) =
        Quot.motiveType (.there η₀) l (substFamAx E₀ I α₁) (substFamAx E₀ I r₁) := by
      simp [Quot.motiveType, substFamAx, unstepFamAxHead_base]
    have hmin : substFamAx E₀ I (Quot.minorType (η₀.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) l α₁ r₁ β₁) =
        Quot.minorType (.there η₀) l (substFamAx E₀ I α₁) (substFamAx E₀ I r₁) (substFamAx E₀ I β₁) := by
      simp [Quot.minorType, substFamAx, unstepFamAxHead_base]
    simp only [substFamAx, unstepFamAxHead_base] at iha ihres ⊢
    exact DefeqR.quotIndDF ihα (substFamAx_quotRelType E₀ I α₁ ▸ ihr) (hmot ▸ ihβ) (hmin ▸ ihf)
      iha ihres trivial
  | @quotIota n Γ η l₁ l₂ α r β f h a _ _ _ _ _ _ _ _ _
      ihα ihr ihβ ihf ihh iha ihl ihra =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    simp only [substFamAx, unstepFamAxHead_base, substFamAx_wk] at ihf ihl ihra ⊢
    exact DefeqR.quotIota ihα (substFamAx_quotRelType E₀ I α ▸ ihr) ihβ ihf
      (substFamAx_quotCompatType E₀ I η₀ l₂ α r β f ▸ ihh) iha ihl ihra trivial

/-- `TypeEq` transport from `famAxEnv` into `TypeEqNoRec E₀ I`. -/
theorem famAx_to_typeEqNoRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ 0 n}
    {t₁ t₂ : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n}
    (h : (famAxEnv E₀ I.params I.indices I.level)[Γ] ⊢ t₁ ≡ t₂ typ) :
    TypeEqNoRec E₀ I (substFamAxCtx E₀ I Γ) (substFamAx E₀ I t₁) (substFamAx E₀ I t₂) := by
  induction h with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, famAx_to_noRec hp hi hd⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact .tail ih ⟨u, famAx_to_noRec hp hi hd⟩

/-- `TeleWF` transport from `famAxEnv` into `TeleWFNoRec E₀ I`. -/
theorem famAx_to_teleWFNoRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ 0 a}
    {Δ : Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ a b}
    (h : TeleWF (famAxEnv E₀ I.params I.indices I.level) P Γ Δ) :
    TeleWFNoRec E₀ I P (substFamAxCtx E₀ I Γ) (substFamAxCtx E₀ I Δ) := by
  induction h with
  | nil =>
    simp only [substFamAxCtx]
    exact Tele.Forall.nil
  | snoc _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    change TeleWFNoRec E₀ I P (substFamAxCtx E₀ I Γ) ((substFamAxCtx E₀ I _).snoc _)
    refine .snoc ih ⟨u, hPu, ?_⟩
    have h1 := famAx_to_noRec hp hi hty
    rw [substFamAxCtx_append] at h1
    exact h1

/-! ### 5. β-Saturation of `famIndTerm` and `CtxEquivNoRec` / `TeleEquivNoRec` Transport -/

/-- General β-saturation of a closed telescope λ-abstraction `(Δ.lam body).wkClosed.apps xs`
in `DefeqR E K` (holds for `DefeqNoRec` without `EnvWF` or inversion). -/
theorem ctx_lam_wkClosed_apps_beta_R {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ 0 k) (body ret : Expr ζ ℓ k) {uRet : Level ℓ}
      (xs : Fin k → Expr ζ ℓ n),
      TeleWFR E K (fun _ => True) .nil Δ →
      DefeqR E K Δ ret ret (.sort uRet) →
      DefeqR E K Δ body body ret →
      SubstWFR E K Δ Γ xs →
      DefeqR E K Γ (((Δ.lam body).wkClosed (n := n)).apps xs) (body.subst xs) (ret.subst xs)
  | 0, .nil, body, ret, _, xs, _, _, hBody, hxs => by
    have hsub := hBody.substitution hxs
    have hwk : body.wkClosed (n := n) = body.subst xs := by
      rw [← Expr.subst_closed (σ := xs)]
    simpa [Ctx.lam, Expr.apps_zero, hwk] using hsub
  | m + 1, .snoc Δ' A, body, ret, uRet, xs, hΔ, hRet, hBody, hxs => by
    cases hΔ with
    | snoc hΔ' hA =>
      obtain ⟨uA, _, hATy⟩ := hA
      have hATy : DefeqR E K Δ' A A (.sort uA) := by simpa using hATy
      let xs' : Subst ζ ℓ m n := fun i => xs i.castSucc
      let a : Expr ζ ℓ n := xs (Fin.last m)
      have hxsEq : xs = Subst.extend xs' a := by
        funext v
        cases v using Fin.lastCases with
        | last => simp [Subst.extend, a]
        | cast i => simp [Subst.extend, xs']
      have hxsExt : SubstWFR E K (Δ'.snoc A) Γ (Subst.extend xs' a) := hxsEq ▸ hxs
      have hxs' : SubstWFR E K Δ' Γ xs' := fun v => by
        have hv := hxsExt v.castSucc
        rw [Ctx.get_snoc _ _ _ (Nat.ne_of_lt v.isLt), Expr.wk_subst_extend] at hv
        simpa [Subst.extend] using hv
      have ha : DefeqR E K Γ a a (A.subst xs') := by
        have hv := hxsExt (Fin.last m)
        rw [Ctx.get_last, Expr.wk_subst_extend] at hv
        simpa [Subst.extend] using hv
      have hAppL : DefeqR E K Γ
          (((Δ'.lam (Expr.lam A body)).wkClosed (n := n)).apps xs')
          ((Expr.lam A body).subst xs')
          ((Expr.forallE A ret).subst xs') :=
        ctx_lam_wkClosed_apps_beta_R Δ' (Expr.lam A body) (Expr.forallE A ret) xs'
          hΔ' (.forallEDF hATy hRet hRet) (.lamDF hATy hRet hRet hBody hBody) hxs'
      have hATy' : DefeqR E K Γ (A.subst xs') (A.subst xs') (.sort uA) :=
        hATy.substitution hxs'
      have hLift : SubstWFR E K (Δ'.snoc A) (Γ.snoc (A.subst xs')) xs'.lift :=
        hxs'.lift ⟨uA, hATy⟩
      have hRet' : DefeqR E K (Γ.snoc (A.subst xs')) (ret.subst xs'.lift) (ret.subst xs'.lift) (.sort uRet) :=
        hRet.substitution hLift
      have hBody' : DefeqR E K (Γ.snoc (A.subst xs')) (body.subst xs'.lift) (body.subst xs'.lift) (ret.subst xs'.lift) :=
        hBody.substitution hLift
      have hInstEq : ∀ e : Expr ζ ℓ (m + 1), (e.subst xs'.lift).inst a = e.subst xs := fun e => by
        rw [Expr.inst, Expr.subst_subst, hxsEq]
        congr 1; funext v
        cases v using Fin.lastCases with
        | last => simp [Subst.comp, Subst.lift, Subst.extend, Expr.subst]
        | cast i =>
          simp only [Subst.comp, Subst.lift, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
          rw [Expr.wk_subst_extend, Expr.subst_id]
          simp [Subst.extend]
      have hRetSub : DefeqR E K Γ (ret.subst xs) (ret.subst xs) (.sort uRet) :=
        hRet.substitution hxs
      have hBodySub : DefeqR E K Γ (body.subst xs) (body.subst xs) (ret.subst xs) :=
        hBody.substitution hxs
      have hStep1 : DefeqR E K Γ
          ((((Δ'.lam (Expr.lam A body)).wkClosed (n := n)).apps xs').app a)
          ((Expr.lam (A.subst xs') (body.subst xs'.lift)).app a)
          ((ret.subst xs'.lift).inst a) :=
        DefeqR.appDF hATy' hRet' hAppL ha (by rw [hInstEq]; exact hRetSub)
      have hStep2 : DefeqR E K Γ
          ((Expr.lam (A.subst xs') (body.subst xs'.lift)).app a)
          ((body.subst xs'.lift).inst a)
          ((ret.subst xs'.lift).inst a) :=
        DefeqR.beta hATy' hRet' hBody' ha
          (by rw [hInstEq]; exact hRetSub)
          (by rw [hInstEq, hInstEq]; exact hBodySub)
      have hComb := hStep1.trans hStep2
      rw [hInstEq body, hInstEq ret] at hComb
      have hAppsSnoc : (((Δ'.snoc A).lam body).wkClosed (n := n)).apps xs =
          (((Δ'.lam (Expr.lam A body)).wkClosed (n := n)).apps xs').app a := by
        simp only [Ctx.lam, Tele.foldr, Expr.apps, Fin.foldl_succ_last, xs', a]
      rwa [hAppsSnoc]

/-- **β-saturation of `famIndTerm` in `DefeqNoRec`:** applying the family-axiom translation
`(famIndTerm E₀ I s ls).wkClosed` to well-typed parameters `ps` and indices `is` β-reduces
definitionally to the bare inductive type former `.ind .here s ls ps is` at `.sort I.level{ls}`,
using only `TeleWF` of `I.params` and `I.indices` (no `InductiveBlockWF` needed). -/
theorem famIndTerm_apps_defeqNoRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (hps : ∀ p, DefeqNoRec E₀ I Γ (ps p) (ps p)
      (((E₀.snoc (.inductive I)).get .here).block.paramType ls ps p))
    (his : ∀ i, DefeqNoRec E₀ I Γ (is i) (is i)
      (((E₀.snoc (.inductive I)).get .here).block.indexType ls s ps is i)) :
    DefeqNoRec E₀ I Γ
      (((famIndTerm E₀ I s ls).wkClosed (n := n)).apps (Fin.append ps is))
      (.ind .here s ls ps is)
      (.sort I.level{ls}) := by
  let pStep : ζ₀ ⟶ ζ₀.snoc (.inductive ι) := .step .refl
  have harg0 : TeleWF E₀ (fun _ => True) .nil (I.params ++ I.indices s) :=
    hp.append (by simpa using hi s)
  have harg : TeleWF E₀ (fun _ => True) .nil ((I.params ++ I.indices s){ls}) := by
    simpa using harg0.instLevel (Q := fun _ => True) ls (fun _ => trivial)
  have hargNoRec : TeleWFNoRec E₀ I (fun _ => True) .nil
      (((I.params ++ I.indices s){ls}).map pStep) := by
    simpa [Ctx.map] using teleWF_map_noRec (I := I) harg
  have htele : (((E₀.snoc (.inductive I)).get .here).block.argTele s){ls} =
      ((I.params ++ I.indices s){ls}).map pStep := by
    change ((I.map pStep).argTele s){ls} = _
    simp [Inductive.argTele, Inductive.map, Ctx.map_append, Ctx.map_instL]
  have hgetVar := ctxWF_noRec_var hargNoRec
  have hpsV : ∀ p : Fin ι.nparams,
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var ⟨p.val, by omega⟩) (.var ⟨p.val, by omega⟩)
        (((E₀.snoc (.inductive I)).get .here).block.paramType ls
          (fun q => .var ⟨q.val, by omega⟩) p) := fun p => by
    have hv := hgetVar ⟨p.val, by omega⟩
    have hget : (((I.params ++ I.indices s){ls}).map pStep).get ⟨p.val, by omega⟩ =
        ((E₀.snoc (.inductive I)).get .here).block.paramType ls
          (fun q => .var ⟨q.val, by omega⟩) p := by
      rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL,
        Ctx.entry_append_left I.params (I.indices s) (Nat.zero_le _) p.isLt (by omega)]
      unfold Inductive.paramType
      change (((I.params.entry (Nat.zero_le _) p.isLt){ls}).map pStep).subst _ =
        (((I.params.map pStep).entry (Nat.zero_le _) p.isLt){ls}).subst _
      rw [← Ctx.entry_map, Expr.map_instL]; rfl
    rwa [hget] at hv
  have hisV : ∀ i : Fin (ι.nindices s),
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var ⟨ι.nparams + i.val, by omega⟩) (.var ⟨ι.nparams + i.val, by omega⟩)
        (((E₀.snoc (.inductive I)).get .here).block.indexType ls s
          (fun q => .var ⟨q.val, by omega⟩)
          (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i) := fun i => by
    have hv := hgetVar ⟨ι.nparams + i.val, by omega⟩
    have hget : (((I.params ++ I.indices s){ls}).map pStep).get ⟨ι.nparams + i.val, by omega⟩ =
        ((E₀.snoc (.inductive I)).get .here).block.indexType ls s
          (fun q => .var ⟨q.val, by omega⟩)
          (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i := by
      rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL]
      dsimp only
      rw [Ctx.entry_append_right I.params (I.indices s) (Nat.zero_le _) (by omega) (by omega)]
      unfold Inductive.indexType
      rw [Ctx.proj_eq_entry]
      change ((((I.indices s).entry (by omega) (by omega)){ls}).map pStep).subst _ =
        ((((I.indices s).map pStep).entry (by omega) (by omega)){ls}).subst _
      rw [← Ctx.entry_map, Expr.map_instL]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q => simp [Fin.append_left]
      | right j => simp [Fin.append_right]
    rwa [hget] at hv
  have hind : DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
      (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
      (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
      (.sort I.level{ls}) :=
    DefeqR.indDF (E := E₀.snoc (.inductive I)) (K := .noRec) hpsV hisV rfl
  have hxs : SubstWFR (E₀.snoc (.inductive I)) .noRec
      (((I.params ++ I.indices s){ls}).map pStep) Γ (Fin.append ps is) := fun v => by
    cases v using Fin.addCases with
    | left p =>
      have hp' := hps p
      have hty : ((((I.params ++ I.indices s){ls}).map pStep).get (Fin.castAdd (ι.nindices s) p)).subst
          (Fin.append ps is) = ((E₀.snoc (.inductive I)).get .here).block.paramType ls ps p := by
        rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL,
          Ctx.entry_append_left I.params (I.indices s) (Nat.zero_le _) p.isLt (by omega),
          Expr.subst_subst]
        unfold Inductive.paramType
        change (((I.params.entry (Nat.zero_le _) p.isLt){ls}).map pStep).subst _ =
          (((I.params.map pStep).entry (Nat.zero_le _) p.isLt){ls}).subst _
        rw [← Ctx.entry_map, Expr.map_instL]
        congr 1; funext q
        simp only [Subst.comp, Expr.subst]
        exact Fin.append_left ps is (q.castLE p.isLt.le)
      rw [Fin.append_left, hty]
      exact hp'
    | right i =>
      have hi' := his i
      have hty : ((((I.params ++ I.indices s){ls}).map pStep).get (Fin.natAdd ι.nparams i)).subst
          (Fin.append ps is) = ((E₀.snoc (.inductive I)).get .here).block.indexType ls s ps is i := by
        rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL, Expr.subst_subst]
        have heq := Ctx.entry_append_right I.params (I.indices s) (Nat.zero_le _)
          (Nat.le_add_right ι.nparams i.val) (Nat.add_lt_add_left i.isLt ι.nparams)
        change ((((I.params ++ I.indices s).entry (Nat.zero_le _)
            (Nat.add_lt_add_left i.isLt ι.nparams)){ls}).map pStep).subst _ = _
        rw [heq]
        unfold Inductive.indexType
        rw [Ctx.proj_eq_entry]
        change ((((I.indices s).entry (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt ι.nparams)){ls}).map pStep).subst _ =
          ((((I.indices s).map pStep).entry (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt ι.nparams)){ls}).subst _
        rw [← Ctx.entry_map, Expr.map_instL]
        congr 1; funext v
        cases v using Fin.addCases with
        | left q =>
          simp only [Subst.comp, Expr.subst, Fin.append_left]
          exact Fin.append_left ps is q
        | right j =>
          simp only [Subst.comp, Expr.subst, Fin.append_right]
          exact Fin.append_right ps is (j.castLE i.isLt.le)
      rw [Fin.append_right, hty]
      exact hi'
  have hbeta := ctx_lam_wkClosed_apps_beta_R
    (Δ := ((I.params ++ I.indices s){ls}).map pStep)
    (body := .ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
    (ret := .sort I.level{ls})
    (xs := Fin.append ps is)
    hargNoRec .sortDF hind hxs
  have hsubBody :
      (Expr.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩)).subst
        (Fin.append ps is) = .ind .here s ls ps is := by
    simp only [Expr.subst]
    congr 1
    · funext p; exact Fin.append_left ps is p
    · funext i; exact Fin.append_right ps is i
  have hterm : famIndTerm E₀ I s ls =
      (((I.params ++ I.indices s){ls}).map pStep).lam
        (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩)) := by
    simp [famIndTerm, HeadSpec.term, indHeadSpec, htele]
  rw [hterm]
  rw [hsubBody] at hbeta
  exact hbeta

/-- Retyping a `DefeqNoRec` judgment along a `TypeEqNoRec` chain. -/
theorem typeEqNoRec_retype {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) (he : DefeqNoRec E₀ I Γ e₁ e₂ A) :
    DefeqNoRec E₀ I Γ e₁ e₂ B := by
  induction hAB with
  | single d =>
    obtain ⟨_, hd⟩ := d
    exact DefeqR.defeqDF hd he
  | tail _ d ih =>
    obtain ⟨_, hd⟩ := d
    exact DefeqR.defeqDF hd ih

/-- Symmetry of `TypeEqNoRec`. -/
theorem typeEqNoRec_symm {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) : TypeEqNoRec E₀ I Γ B A := by
  induction hAB with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, hd.symm⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact Relation.TransGen.trans (.single ⟨u, hd.symm⟩) ih

/-- Transitivity of `TypeEqNoRec`. -/
theorem typeEqNoRec_trans {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A B C : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) (hBC : TypeEqNoRec E₀ I Γ B C) :
    TypeEqNoRec E₀ I Γ A C :=
  Relation.TransGen.trans hAB hBC

/-- Weakening of `TypeEqNoRec` by one binder. -/
theorem typeEqNoRec_wk {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (t : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) : TypeEqNoRec E₀ I (Γ.snoc t) A.wk B.wk := by
  induction hAB with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, by simpa [Expr.wk] using hd.wk t⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact .tail ih ⟨u, by simpa [Expr.wk] using hd.wk t⟩

/-- Substitution along `SubstWFR` for `TypeEqNoRec`. -/
theorem typeEqNoRec_substitution {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat}
    {Γ₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 m}
    {σ : Subst (ζ₀.snoc (.inductive ι)) ℓ n m}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hσ : SubstWFR (E₀.snoc (.inductive I)) .noRec Γ₁ Γ₂ σ)
    (hAB : TypeEqNoRec E₀ I Γ₁ A B) :
    TypeEqNoRec E₀ I Γ₂ (A.subst σ) (B.subst σ) := by
  induction hAB with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, by simpa [Expr.subst] using hd.substitution hσ⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact .tail ih ⟨u, by simpa [Expr.subst] using hd.substitution hσ⟩

/-- Right endpoint of `TypeEqNoRec` is a well-formed type in `DefeqNoRec`. -/
theorem typeEqNoRec_right_isType {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) :
    ∃ u, DefeqNoRec E₀ I Γ B B (.sort u) := by
  cases hAB with
  | single d => obtain ⟨u, hd⟩ := d; exact ⟨u, hd.right⟩
  | tail _ d => obtain ⟨u, hd⟩ := d; exact ⟨u, hd.right⟩

/-- Binder-by-binder `TypeEqNoRec` equivalence between two well-formed contexts of the same length. -/
inductive CtxEquivNoRec {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ : Nat} :
    {n : Nat} → Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n → Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n → Prop where
  | nil : CtxEquivNoRec E₀ I .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      CtxEquivNoRec E₀ I Γ₁ Γ₂ →
      TypeEqNoRec E₀ I Γ₁ A B →
      CtxEquivNoRec E₀ I (Γ₁.snoc A) (Γ₂.snoc B)

/-- Reflexivity of `CtxEquivNoRec` on any `TeleWFNoRec`-well-formed context. -/
theorem CtxEquivNoRec.of_teleWF {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {P : Level ℓ → Prop} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (h : TeleWFNoRec E₀ I P .nil Γ) : CtxEquivNoRec E₀ I Γ Γ := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, _, hty⟩ := ht
    exact .snoc ih (.single ⟨u, by simpa using hty⟩)

/-- Extending a `CtxEquivNoRec` with a well-formed identical telescope suffix. -/
theorem CtxEquivNoRec.append_wf {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {P : Level ℓ → Prop}
    {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (h : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hΔ : TeleWFNoRec E₀ I P Γ₁ Δ) :
    CtxEquivNoRec E₀ I (Γ₁ ++ Δ) (Γ₂ ++ Δ) := by
  induction hΔ with
  | nil => exact h
  | snoc _ ht ih =>
    obtain ⟨u, _, hty⟩ := ht
    exact .snoc ih (.single ⟨u, hty⟩)

/-- Any `CtxEquivNoRec E₀ I Γ₁ Γ₂` makes `Subst.id` well-typed from `Γ₁` into `Γ₂` in `DefeqNoRec`. -/
theorem CtxEquivNoRec.substId {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (h : CtxEquivNoRec E₀ I Γ₁ Γ₂) :
    SubstWFR (E₀.snoc (.inductive I)) .noRec Γ₁ Γ₂ Subst.id := by
  induction h with
  | nil => intro v; exact v.elim0
  | @snoc m Γ₁ Γ₂ A B _ hAB ih =>
    intro v
    cases v using Fin.lastCases with
    | last =>
      have hAB₂ : TypeEqNoRec E₀ I Γ₂ A B := by
        simpa [Expr.subst_id] using typeEqNoRec_substitution ih hAB
      obtain ⟨u, hB⟩ := typeEqNoRec_right_isType hAB₂
      have hBwk : DefeqNoRec E₀ I (Γ₂.snoc B) B.wk B.wk (.sort u) := by
        simpa [Expr.wk] using hB.wk B
      have hvar : DefeqNoRec E₀ I (Γ₂.snoc B) (.var (Fin.last m)) (.var (Fin.last m)) B.wk := by
        simpa [Ctx.get_last] using
          (DefeqR.var (E := E₀.snoc (.inductive I)) (K := .noRec) (Γ := Γ₂.snoc B) (v := Fin.last m)
            (by simpa [Ctx.get_last] using hBwk))
      have hBAwk : TypeEqNoRec E₀ I (Γ₂.snoc B) B.wk A.wk :=
        typeEqNoRec_wk B (typeEqNoRec_symm hAB₂)
      have hres := typeEqNoRec_retype hBAwk hvar
      rw [Ctx.get_last, Expr.subst_id]
      exact hres
    | cast i =>
      have hi := ih i
      rw [Expr.subst_id] at hi
      have hwk : DefeqNoRec E₀ I (Γ₂.snoc B) (.var i.castSucc) (.var i.castSucc) (Γ₁.get i).wk := by
        simpa [Subst.id, Expr.wk] using hi.wk B
      rw [Ctx.get_snoc Γ₁ A i.castSucc (Nat.ne_of_lt i.isLt), Expr.subst_id]
      exact hwk

/-- Context-conversion transport for `DefeqNoRec`. -/
theorem defeqNoRec_ctxEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ T : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hCtx : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hd : DefeqNoRec E₀ I Γ₁ e₁ e₂ T) :
    DefeqNoRec E₀ I Γ₂ e₁ e₂ T := by
  simpa [Expr.subst_id] using hd.substitution hCtx.substId

/-- Context-conversion transport for `TypeEqNoRec`. -/
theorem typeEqNoRec_ctxEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hCtx : CtxEquivNoRec E₀ I Γ₁ Γ₂) (ht : TypeEqNoRec E₀ I Γ₁ A B) :
    TypeEqNoRec E₀ I Γ₂ A B := by
  simpa [Expr.subst_id] using typeEqNoRec_substitution hCtx.substId ht

/-- Context-conversion transport for `TeleWFNoRec`. -/
theorem teleWFNoRec_ctxEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {P : Level ℓ → Prop}
    {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (hCtx : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hΔ : TeleWFNoRec E₀ I P Γ₁ Δ) :
    TeleWFNoRec E₀ I P Γ₂ Δ := by
  induction hΔ with
  | nil => exact .nil
  | snoc hΔ' ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    exact .snoc ih ⟨u, hPu, defeqNoRec_ctxEquiv (hCtx.append_wf hΔ') hty⟩

/-- Binder-by-binder `TypeEqNoRec` equivalence between two telescopes over `Γ`. -/
inductive TeleEquivNoRec {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) :
    {m : Nat} → Ctx (ζ₀.snoc (.inductive ι)) ℓ n m → Ctx (ζ₀.snoc (.inductive ι)) ℓ n m → Prop where
  | nil : TeleEquivNoRec E₀ I Γ .nil .nil
  | snoc {m : Nat} {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
      {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ m} :
      TeleEquivNoRec E₀ I Γ Δ₁ Δ₂ →
      TypeEqNoRec E₀ I (Γ ++ Δ₁) A B →
      TeleEquivNoRec E₀ I Γ (Δ₁.snoc A) (Δ₂.snoc B)

/-- Reflexivity of `TeleEquivNoRec` on any `TeleWFNoRec`-well-formed telescope. -/
theorem TeleEquivNoRec.of_teleWF {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (hΔ : TeleWFNoRec E₀ I P Γ Δ) : TeleEquivNoRec E₀ I Γ Δ Δ := by
  induction hΔ with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, _, hty⟩ := ht
    exact .snoc ih (.single ⟨u, hty⟩)

/-- Appending a `TeleEquivNoRec` to a `CtxEquivNoRec` produces a `CtxEquivNoRec`. -/
theorem TeleEquivNoRec.toCtxEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (hΓ : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hΔ : TeleEquivNoRec E₀ I Γ₁ Δ₁ Δ₂) :
    CtxEquivNoRec E₀ I (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) := by
  induction hΔ with
  | nil => exact hΓ
  | snoc _ hAB ih => exact .snoc ih hAB

/-- Transport `TeleWFNoRec E₀ I (fun _ => True)` across equivalent base contexts and telescopes. -/
theorem teleWFNoRec_of_teleEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (hΓ : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hΔ : TeleEquivNoRec E₀ I Γ₁ Δ₁ Δ₂)
    (hWF : TeleWFNoRec E₀ I (fun _ => True) Γ₁ Δ₁) :
    TeleWFNoRec E₀ I (fun _ => True) Γ₂ Δ₂ := by
  induction hΔ with
  | nil => exact .nil
  | snoc hΔ' hAB ih =>
    cases hWF with
    | snoc hWF' _ =>
      obtain ⟨u, hB⟩ := typeEqNoRec_right_isType hAB
      exact .snoc (ih hWF') ⟨u, trivial, defeqNoRec_ctxEquiv (hΔ'.toCtxEquiv hΓ) hB⟩

#print axioms famAxEnv_envWF
#print axioms famAx_to_noRec
#print axioms famAx_to_typeEqNoRec
#print axioms famAx_to_teleWFNoRec
#print axioms famIndTerm_apps_defeqNoRec
#print axioms defeqNoRec_ctxEquiv
#print axioms typeEqNoRec_ctxEquiv
#print axioms teleWFNoRec_of_teleEquiv

end Layered.Check
