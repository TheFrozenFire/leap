import Layered.Check.AddTyped
import Layered.Check.InductiveBridge
import Layered.Check.ParseSoundness

/-!
# End-to-End Non-Nested Inductive Soundness (`InductiveEndToEnd`)

Connects the outer non-nested `inductive.rs` refinement pipeline
(`Layered.Check.AddTyped.add_typed_block_ok` → `Layered.Check.CheckBlock.check_block_generated_ok` →
`Layered.Check.GenerateInnerOk.generate_inner_ok` + `Layered.Check.Unannotate.gadgets_find_ok`)
through `Layered.Check.InductiveBridge`, `Layered.Check.Stage1Bridge`, and
`Layered.Check.InductiveSoundness` to `Metalean` inductive-block admission, `Entry.SetSupported`,
`WorldAgreesC` extension, and `DeclStreamStep`:

1. **Canonical Gadgets Bridge (§1, wired to `inductive.Gadgets.find`):**
   - `denoteCoord_level_arity_unique`, `unary_gadget_exprDenotes`, `binary_gadget_exprDenotes`,
     `gadgetsSound_of_gadgetsOK`, and `gadgetsSound_of_gadgets_find` proving `GadgetsSound`
     directly from `Unannotate.gadgets_find_ok` + `WorldAgreesC` + `unary_gadget_beta` /
     `binary_gadget_beta`.
2. **Universe, Elimination-into-`Prop`, K-Like, Admission & `SetSupported` Bridges (§2):**
   - `former_binders_distinct_of_pairwise`: turns `FormerCert`'s strictly-increasing `VarOK` list
     into `FormerCertClean`'s full pairwise binder distinctness.
   - `level_eq_zero_of_terms_level_eq`: `universe.Terms.level_eq t res 0#u32 = ok true` +
     `LvlEval` + `LvlDenotes` → `∀ ν, lv.eval ν = 0`.
   - `one_le_of_terms_positive`: `term.Terms.positive t res = ok true` + `LvlEval` +
     `LvlDenotes` → `Level.one ≤ lv`.
   - `kLike_of_generate_inner`: discharges `rowReadsAsC_new_recursor`'s `hkProp` directly from
     `generate_inner_ok`'s K-like biconditional.
   - `recAllowed_of_generate_phase3`: discharges `I.RecAllowed ls l` across all elimination
     branches (`b = true` Prop elimination, `Terms.positive`, 0-constructor empty family, and
     single-constructor subsingleton).
   - `ordinary_block_admit_and_setSupported`: packages `inductiveBlockWF_ordinary` +
     `envWF_snoc_inductive_of_famAx` + `setSmall_of_ordinary` + `setSupported_of_ordinary`.
   - `nat_block_admit_and_setSupported` and `bool_block_admit_and_setSupported`: direct fast-path
     `InductiveBlockWF` + `EnvWF` + `Entry.SetSupported` witnesses for `Nat` and `Bool`.
3. **Primary Recursor ι-Rule Bridge (§3, wiring `publicRule_iota_sound_primary`):**
   - `rowReadsAsC_new_recursor_primary_iota`: composes `rowReadsAsC_new_recursor` with
     `publicRule_iota_sound_primary` so each computation rule only needs
     `rhs₀.wkClosed.apps (fun v => .var v) ≡ B.iotaRhs`.
4. **End-to-End Non-Nested `inductive.add_typed` Soundness (§4, wired to `inductive.add_typed`):**
   - `inductive_add_typed_generate_inner`: chains `add_typed_block_ok` → `check_block_generated_ok`
     → `generate_inner_ok` directly on `inductive.add_typed` (extracting the non-nested
     `FormerCert`s, `CtorCert`s, elimination-into-`Prop` witness, `recursor_declarations` call,
     and full `out` physical invariants).
   - `inductive_add_typed_metalean_sound`: composes `inductive_add_typed_generate_inner` with
     `ordinary_block_admit_and_setSupported`, `rowReadsAsC_new_{inductive,constructor}`,
     `rowReadsAsC_new_recursor_primary_iota` (wiring `publicRule_iota_sound_primary`), and
     `worldAgrees_extend_step_lifted`, yielding `InductiveBlockWF`, `EnvWF`, `Entry.SetSupported`,
     `WorldAgreesC W₁ g₁ K₁ L₁`, and a set-supported `DeclStreamStep`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes UnivDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell arenaLen
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-! ### 1. Canonical Gadgets Bridge (`Gadgets.find` / `GadgetsOK` → `GadgetsSound`) -/

/-- `listToFinFun` succeeds only when the input list has exact length `n`. -/
private theorem listToFinFun_some_length {α : Type} {xs : List α} {n : Nat} {f : Fin n → α}
    (h : Leap.EndStatement.listToFinFun xs n = some f) : xs.length = n := by
  unfold Leap.EndStatement.listToFinFun at h
  split at h
  · assumption
  · cases h

/-- `quotHeadSpec` succeeds only at the fixed universe arity of each `KQuotKind`. -/
private theorem quotHeadSpec_some_length {ζ : Sigs} {E : Env ζ} {η : Head ζ .quot}
    {qk : KQuotKind} {ℓ : Nat} {ls : List (Level ℓ)} {H : HeadSpec ζ ℓ}
    (h : quotHeadSpec E η qk ls = some H) :
    ls.length = match qk with | .type => 1 | .mk => 1 | .lift => 2 | .ind => 1 := by
  cases qk <;> cases ls with
  | nil => simp [quotHeadSpec] at h
  | cons u rest =>
    cases rest with
    | nil => simp [quotHeadSpec] at h ⊢
    | cons v rest' =>
      cases rest' with
      | nil => simp [quotHeadSpec] at h ⊢
      | cons _ _ => simp [quotHeadSpec] at h

/-- Any `RoleCoord` accepts universe argument lists of a single fixed arity: if `denoteCoord`
succeeds at both `ls₁` and `ls₂`, then `ls₁.length = ls₂.length`. -/
theorem denoteCoord_level_arity_unique {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {rc : RoleCoord (ζ := ζ)} {ℓ₁ ℓ₂ : Nat}
    {ls₁ : List (Level ℓ₁)} {ls₂ : List (Level ℓ₂)}
    {t₁ : Expr ζ ℓ₁ 0} {t₂ : Expr ζ ℓ₂ 0}
    (h₁ : denoteCoord E B rc ls₁ = some t₁)
    (h₂ : denoteCoord E B rc ls₂ = some t₂) :
    ls₁.length = ls₂.length := by
  cases rc with
  | const _ nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨f₁, hf₁, _⟩ := h₁
    obtain ⟨f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | ind η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨f₁, hf₁, _⟩ := h₁
    obtain ⟨f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | ctor η s c =>
    simp only [denoteCoord, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₁ h₂
    obtain ⟨_, _, f₁, hf₁, _⟩ := h₁
    obtain ⟨_, _, f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | recr η s =>
    simp only [denoteCoord, Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨d₁, hd₁, h₁⟩ := h₁
    obtain ⟨d₂, hd₂, h₂⟩ := h₂
    rw [hd₁] at hd₂
    cases Option.some.inj hd₂
    cases hop : d₁.onlyProp with
    | true =>
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h₁ h₂
      obtain ⟨f₁, hf₁, _⟩ := h₁
      obtain ⟨f₂, hf₂, _⟩ := h₂
      exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
      cases ls₁ with
      | nil => cases h₁
      | cons _ r₁ =>
        cases ls₂ with
        | nil => cases h₂
        | cons _ r₂ =>
          simp only [Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h₁ h₂
          obtain ⟨f₁, hf₁, _⟩ := h₁
          obtain ⟨f₂, hf₂, _⟩ := h₂
          simp [listToFinFun_some_length hf₁, listToFinFun_some_length hf₂]
  | quotTy η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm
  | quotMk η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm
  | quotLift η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm
  | quotInd η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm

/-- Inverting `UnivDenotes` on a single-parameter `Param p` level yields `.param ⟨0, _⟩`. -/
private theorem univDenotes_singleton_param {levels : Nat → Option level_ast.Univ}
    {p l : U32} {hnd : ([p] : List U32).Nodup} {u : Level ([p] : List U32).length}
    (hl : levels l.val = some (.Param p))
    (hu : UnivDenotes levels ([p] : List U32) hnd l u) :
    u = .param ⟨0, Nat.zero_lt_one⟩ := by
  obtain ⟨r, hr, rfl⟩ := hu
  cases hr with
  | zero h0 => rw [hl] at h0; cases h0
  | succ h0 _ => rw [hl] at h0; cases h0
  | max h0 _ _ => rw [hl] at h0; cases h0
  | imax h0 _ _ => rw [hl] at h0; cases h0
  | @param _ _ i h0 _ =>
    rw [hl] at h0
    have hlt : i.val < 1 := i.isLt
    have hi0 : i.val = 0 := by omega
    have hiEq : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hi0
    subst hiEq
    rfl

/-- Structural inversion of `ExprDenotes` on a canonical unary gadget value
`fun (α : Sort p) => α` (`GadgetOK` with `binary = false`). -/
theorem unary_gadget_exprDenotes {L : LogicalWorld} {p value sort body l : U32}
    {hnd : ([p] : List U32).Nodup} {v₀ : Expr L.ζ ([p] : List U32).length 0}
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Bound 0#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ([p] : List U32) hnd .nil (fun _ => none) value v₀) :
    v₀ = .lam (.sort (.param ⟨0, Nat.zero_lt_one⟩)) (.var ⟨0, Nat.zero_lt_one⟩) := by
  cases hDen with
  | lam h1 hS hB =>
    rw [hVal] at h1; cases h1
    cases hS with
    | sort h2 hU =>
      rw [hSort] at h2; cases h2
      have hu := univDenotes_singleton_param hLvl hU
      subst hu
      cases hB with
      | bound _ h3 =>
        rw [hBody] at h3; cases h3
        rfl
      | free h3 _ | sort h3 _ | const h3 _ _ _ _ | app h3 _ _ | lam h3 _ _ | pi h3 _ _
        | letE h3 _ _ _ | natLit h3 _ | strLit h3 _ | proj h3 _ _ _ _ _ _ _ =>
        rw [hBody] at h3; cases h3
    | bound _ h2 | free h2 _ | const h2 _ _ _ _ | app h2 _ _ | lam h2 _ _ | pi h2 _ _
      | letE h2 _ _ _ | natLit h2 _ | strLit h2 _ | proj h2 _ _ _ _ _ _ _ =>
      rw [hSort] at h2; cases h2
  | bound _ h1 | free h1 _ | sort h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _
    | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ =>
    rw [hVal] at h1; cases h1

/-- Structural inversion of `ExprDenotes` on a canonical binary gadget value
`fun (α : Sort p) (_ : B) => α` (`GadgetOK` with `binary = true`). -/
theorem binary_gadget_exprDenotes {L : LogicalWorld} {p value sort body a b l : U32}
    {hnd : ([p] : List U32).Nodup} {v₀ : Expr L.ζ ([p] : List U32).length 0}
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Lam a b))
    (hRet : L.nodes b.val = some (.Bound 1#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ([p] : List U32) hnd .nil (fun _ => none) value v₀) :
    ∃ B : Expr L.ζ ([p] : List U32).length 1,
      v₀ = .lam (.sort (.param ⟨0, Nat.zero_lt_one⟩)) (.lam B (.var ⟨0, by decide⟩)) := by
  cases hDen with
  | lam h1 hS hB =>
    rw [hVal] at h1; cases h1
    cases hS with
    | sort h2 hU =>
      rw [hSort] at h2; cases h2
      have hu := univDenotes_singleton_param hLvl hU
      subst hu
      cases hB with
      | lam h3 _ hR =>
        rw [hBody] at h3; cases h3
        cases hR with
        | bound _ h4 =>
          rw [hRet] at h4; cases h4
          exact ⟨_, rfl⟩
        | free h4 _ | sort h4 _ | const h4 _ _ _ _ | app h4 _ _ | lam h4 _ _ | pi h4 _ _
          | letE h4 _ _ _ | natLit h4 _ | strLit h4 _ | proj h4 _ _ _ _ _ _ _ =>
          rw [hRet] at h4; cases h4
      | bound _ h3 | free h3 _ | sort h3 _ | const h3 _ _ _ _ | app h3 _ _ | pi h3 _ _
        | letE h3 _ _ _ | natLit h3 _ | strLit h3 _ | proj h3 _ _ _ _ _ _ _ =>
        rw [hBody] at h3; cases h3
    | bound _ h2 | free h2 _ | const h2 _ _ _ _ | app h2 _ _ | lam h2 _ _ | pi h2 _ _
      | letE h2 _ _ _ | natLit h2 _ | strLit h2 _ | proj h2 _ _ _ _ _ _ _ =>
      rw [hSort] at h2; cases h2
  | bound _ h1 | free h1 _ | sort h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _
    | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ =>
    rw [hVal] at h1; cases h1

/-- Helper: instantiate a unary gadget body `v₀` at universe arguments `ls` when `ps = [p]`. -/
private theorem unary_gadget_inst {L : LogicalWorld} {ps : List U32} {p value sort body l : U32}
    {hnd : ps.Nodup} {v₀ : Expr L.ζ ps.length 0}
    (hps : ps = [p])
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Bound 0#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) value v₀)
    {ℓ : Nat} {ls : List (Level ℓ)} (hlsLen : ls.length = ps.length) :
    v₀{fun i : Param ps.length => ls[i.val]'(by have := i.isLt; omega)} =
      Expr.lam (.sort (ls[0]'(by rw [hlsLen, hps]; exact Nat.zero_lt_one)))
        (.var ⟨0, Nat.zero_lt_one⟩) := by
  subst hps
  have hv0 := unary_gadget_exprDenotes (L := L) (p := p) (hnd := hnd)
    hVal hSort hLvl hBody hDen
  rw [hv0]
  rfl

/-- Helper: instantiate a binary gadget body `v₀` at universe arguments `ls` when `ps = [p]`. -/
private theorem binary_gadget_inst {L : LogicalWorld} {ps : List U32} {p value sort body a b l : U32}
    {hnd : ps.Nodup} {v₀ : Expr L.ζ ps.length 0}
    (hps : ps = [p])
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Lam a b))
    (hRet : L.nodes b.val = some (.Bound 1#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) value v₀)
    {ℓ : Nat} {ls : List (Level ℓ)} (hlsLen : ls.length = ps.length) :
    ∃ B : Expr L.ζ ℓ 1,
      v₀{fun i : Param ps.length => ls[i.val]'(by have := i.isLt; omega)} =
        Expr.lam (.sort (ls[0]'(by rw [hlsLen, hps]; exact Nat.zero_lt_one)))
          (.lam B (.var ⟨0, by decide⟩)) := by
  subst hps
  obtain ⟨B0, hv0⟩ := binary_gadget_exprDenotes (L := L) (p := p) (hnd := hnd)
    hVal hSort hLvl hBody hRet hDen
  refine ⟨B0{fun i : Param ([p] : List U32).length => ls[i.val]'(by have := i.isLt; omega)}, ?_⟩
  rw [hv0]
  rfl

/-- **Direct `Unannotate.GadgetsOK` → `InductiveBridge.GadgetsSound` bridge:**
any `Gadgets` structure satisfying `Unannotate.GadgetsOK` inside an agreeing `LogicalWorld`
satisfies `GadgetsSound`, via `RowReadsAsC` δ-unfolding + `unary_gadget_beta` /
`binary_gadget_beta`. -/
theorem gadgetsSound_of_gadgetsOK {W : World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    {t : term.Terms} {rows : U32 → Option env.Decl} {gad : inductive.Gadgets}
    (hL : WorldAgreesC W g K L)
    (hOK : GadgetsOK t rows gad)
    (hRowW : ∀ n d, rows n = some d → W.decl n = some (declInfo d))
    (hFoot : ∀ n, (some n ∈ gad.unary.val ∨ some n ∈ gad.binary.val) → CFootprint W g K n)
    (hnd : L.nodes = arenaCell t.scope.nodes)
    (hlv : ∀ k, L.srcLevels k = arenaCell t.u.levels k) :
    GadgetsSound L gad.unary.val gad.binary.val := by
  refine ⟨?_, ?_⟩
  · -- Unary gadgets (`outParam`, `semiOutParam`)
    intro n hn
    obtain ⟨d, value, hints, sort, body, l, p, hrow, hkind, huns, hpart, hps,
      hvalC, hsortC, hlvlC, hbodyC, -⟩ := hOK.1 n hn
    have hWd : W.decl n = some (declInfo d) := hRowW n d hrow
    have hSafe : (declInfo d).Safe := ⟨huns, hpart⟩
    obtain ⟨occ, hres⟩ := hL.resolvesSafeFoot n (declInfo d) (hFoot n (.inl hn)) hWd hSafe
    obtain ⟨rc, hnd', ty₀, u, hco, _, _, _, hdtTy, hdef, _, _, _, _⟩ :=
      hL.declSound n (declInfo d) occ hWd hres
    have hdk : (declInfo d).kind = .Definition value hints := by simp [declInfo, hkind]
    have hdps : (declInfo d).params = [p] := by simp [declInfo, hps]
    obtain ⟨v₀, hvD, _, hvTy, hdelta⟩ := hdef value hints hdk hSafe
    have hlen1 : (declInfo d).params.length = 1 := by simp [hdps]
    obtain ⟨tRef, htRef, _⟩ := hdtTy ([Level.zero] : List (Level 0)) (by simp [hlen1])
    refine ⟨occ, rc, hres, hco, ?_⟩
    intro ℓ m Γ ls t₀ A uApp hΓ hdt happ
    have hlsLen : ls.length = (declInfo d).params.length := by
      have h1 := denoteCoord_level_arity_unique hdt htRef
      simp only [List.length_singleton] at h1
      omega
    have hDelta := hdelta ls hlsLen t₀ hdt
    have hvEq := unary_gadget_inst hdps (hnd ▸ hvalC) (hnd ▸ hsortC)
      ((hlv l.val).trans hlvlC) (hnd ▸ hbodyC rfl) hvD hlsLen
    rw [hvEq] at hDelta
    have hsort0 : L.E[.nil] ⊢ .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hsort1 : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hvar0 : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .var ⟨0, Nat.zero_lt_one⟩ : .sort (ls[0]'(by omega)) := by
      have h := Defeq.var (E := L.E) (Γ := (.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega))))
        (v := ⟨0, Nat.zero_lt_one⟩) (by simpa [Metalean.Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename] using hsort1)
      simpa [Metalean.Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename] using h
    have hLamTy : L.E[.nil] ⊢ .lam (.sort (ls[0]'(by omega))) (.var ⟨0, Nat.zero_lt_one⟩) :
        .forallE (.sort (ls[0]'(by omega))) (.sort (ls[0]'(by omega))) :=
      .lamDF hsort0 hsort1 hsort1 hvar0 hvar0
    have hTyEq : L.E[.nil] ⊢ ty₀{fun i : Param (declInfo d).params.length => ls[i.val]'(by have := i.isLt; omega)} ≡
        .forallE (.sort (ls[0]'(by omega))) (.sort (ls[0]'(by omega))) typ :=
      Defeq.uniqTy L.hE .nil hDelta.right hLamTy
    exact unary_gadget_beta L.hE hΓ (TypeEq.conv hTyEq hDelta) happ
  · -- Binary gadgets (`optParam`, `autoParam`)
    intro n hn
    obtain ⟨d, value, hints, sort, body, l, p, hrow, hkind, huns, hpart, hps,
      hvalC, hsortC, hlvlC, -, hbodyC⟩ := hOK.2 n hn
    obtain ⟨a, b, hlamC, hbndC⟩ := hbodyC rfl
    have hWd : W.decl n = some (declInfo d) := hRowW n d hrow
    have hSafe : (declInfo d).Safe := ⟨huns, hpart⟩
    obtain ⟨occ, hres⟩ := hL.resolvesSafeFoot n (declInfo d) (hFoot n (.inr hn)) hWd hSafe
    obtain ⟨rc, hnd', ty₀, u, hco, _, _, _, hdtTy, hdef, _, _, _, _⟩ :=
      hL.declSound n (declInfo d) occ hWd hres
    have hdk : (declInfo d).kind = .Definition value hints := by simp [declInfo, hkind]
    have hdps : (declInfo d).params = [p] := by simp [declInfo, hps]
    obtain ⟨v₀, hvD, _, hvTy, hdelta⟩ := hdef value hints hdk hSafe
    have hlen1 : (declInfo d).params.length = 1 := by simp [hdps]
    obtain ⟨tRef, htRef, _⟩ := hdtTy ([Level.zero] : List (Level 0)) (by simp [hlen1])
    refine ⟨occ, rc, hres, hco, ?_⟩
    intro ℓ m Γ ls t₀ A y uApp hΓ hdt happ2
    have hlsLen : ls.length = (declInfo d).params.length := by
      have h1 := denoteCoord_level_arity_unique hdt htRef
      simp only [List.length_singleton] at h1
      omega
    have hDelta := hdelta ls hlsLen t₀ hdt
    obtain ⟨B, hvEq⟩ := binary_gadget_inst hdps (hnd ▸ hvalC) (hnd ▸ hsortC)
      ((hlv l.val).trans hlvlC) (hnd ▸ hlamC) (hnd ▸ hbndC) hvD hlsLen
    rw [hvEq] at hDelta
    have hsort0 : L.E[.nil] ⊢ .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hsort1 : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hsort2 : L.E[((.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))).snoc B] ⊢
        .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    obtain ⟨_, hInnerTy, _⟩ := Defeq.lam_inv hDelta.right .nil
    obtain ⟨_, _, hPi2⟩ := Defeq.lam_inv hInnerTy (.snoc .nil ⟨_, hsort0⟩)
    obtain ⟨_, hPi2Ty⟩ := hPi2.right
    obtain ⟨⟨uB, hBsort⟩, _⟩ := Defeq.forallE_inv hPi2Ty
    have hPiB : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .forallE B (.sort (ls[0]'(by omega))) : .sort (uB.imax (.succ (ls[0]'(by omega)))) :=
      .forallEDF hBsort hsort2 hsort2
    have hvar0 : L.E[((.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))).snoc B] ⊢
        .var ⟨0, by decide⟩ : .sort (ls[0]'(by omega)) := by
      have h := Defeq.var (E := L.E)
        (Γ := ((.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))).snoc B)
        (v := ⟨0, by decide⟩)
        (by simpa [Metalean.Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename] using hsort2)
      simpa [Metalean.Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename] using h
    have hInnerLam : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .lam B (.var ⟨0, by decide⟩) : .forallE B (.sort (ls[0]'(by omega))) :=
      .lamDF hBsort hsort2 hsort2 hvar0 hvar0
    have hOuterLam : L.E[.nil] ⊢ .lam (.sort (ls[0]'(by omega))) (.lam B (.var ⟨0, by decide⟩)) :
        .forallE (.sort (ls[0]'(by omega))) (.forallE B (.sort (ls[0]'(by omega)))) :=
      .lamDF hsort0 hPiB hPiB hInnerLam hInnerLam
    have hTyEq : L.E[.nil] ⊢ ty₀{fun i : Param (declInfo d).params.length => ls[i.val]'(by have := i.isLt; omega)} ≡
        .forallE (.sort (ls[0]'(by omega))) (.forallE B (.sort (ls[0]'(by omega)))) typ :=
      Defeq.uniqTy L.hE .nil hDelta.right hOuterLam
    exact binary_gadget_beta L.hE hΓ (TypeEq.conv hTyEq hDelta) happ2

/-- Direct Rust-wired corollary: `inductive.Gadgets.find` produces a `GadgetsSound` table. -/
theorem gadgetsSound_of_gadgets_find {W : World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {e : env.Environment} {ctx : synthetic.Context} {t : term.Terms}
    {rows : U32 → Option env.Decl} {gad : inductive.Gadgets}
    (hL : WorldAgreesC W g K L)
    (hrows : EnvRows e rows)
    (hwn : InMemoryArenaWF t.scope.nodes) (hwl : InMemoryArenaWF t.u.levels)
    (hfind : inductive.Gadgets.find t e ctx = Result.ok gad)
    (hRowW : ∀ n d, rows n = some d → W.decl n = some (declInfo d))
    (hFoot : ∀ n, (some n ∈ gad.unary.val ∨ some n ∈ gad.binary.val) → CFootprint W g K n)
    (hnd : L.nodes = arenaCell t.scope.nodes)
    (hlv : ∀ k, L.srcLevels k = arenaCell t.u.levels k) :
    GadgetsSound L gad.unary.val gad.binary.val :=
  gadgetsSound_of_gadgetsOK hL (gadgets_find_ok hrows hwn hwl hfind) hRowW hFoot hnd hlv

/-- Direct `GadgetsInv` → `GadgetsSound` corollary for `generate_inner_ok`'s cached `ck1.gadgets`
(wiring `GadgetsInv ck1.en.t rows ck1.gadgets` directly into `FormerCert`'s pinned `g`). -/
theorem gadgetsSound_of_gadgetsInv {W : World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {t : term.Terms} {rows : U32 → Option env.Decl}
    {gs : Option inductive.Gadgets} {gad : inductive.Gadgets}
    (hL : WorldAgreesC W g K L)
    (hInv : GadgetsInv t rows gs)
    (hSome : gs = some gad)
    (hRowW : ∀ n d, rows n = some d → W.decl n = some (declInfo d))
    (hFoot : ∀ n, (some n ∈ gad.unary.val ∨ some n ∈ gad.binary.val) → CFootprint W g K n)
    (hnd : L.nodes = arenaCell t.scope.nodes)
    (hlv : ∀ k, L.srcLevels k = arenaCell t.u.levels k) :
    GadgetsSound L gad.unary.val gad.binary.val :=
  gadgetsSound_of_gadgetsOK hL (hInv gad hSome) hRowW hFoot hnd hlv

/-! ### 2. Universe, Elimination, K-Like, Admission & `SetSupported` Bridges -/

/-- Turns `FormerCert`'s strictly-increasing `VarOK` list (exported by `TypeFormers.former_pairwise`)
directly into `FormerCertClean`'s full pairwise binder distinctness across both params and indices. -/
theorem former_binders_distinct_of_pairwise {nodes : verified_arena.Arena expr_ast.Node}
    {locals : alloc.vec.Vec (U32 × Option U32)} {xs : List (U32 × U32)} {qs : List (U32 × RawTerm)}
    (hqs : List.Forall₂ (VarOK nodes locals) (xs.map (·.1)) qs)
    (hpw : ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' → (qs[k]'hk).1.val < (qs[k']'hk').1.val) :
    ∀ (k : Nat) (hk : k < xs.length),
      ∃ xi : U32, arenaCell nodes (xs[k]'hk).1.val = some (.Free xi) ∧
        (∀ (j : Nat) (hj : j < k),
          ∀ xj, arenaCell nodes (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
            xj ≠ xi) := by
  have hlen : xs.length = qs.length := by
    have := hqs.length_eq
    simpa using this
  intro k hk
  have hk' : k < qs.length := by omega
  have hvk : VarOK nodes locals ((xs.map (·.1))[k]'(by simp [hk])) (qs[k]'hk') :=
    hqs.get (i := k) (by simp [hk]) hk'
  obtain ⟨_, _, hck, _, _⟩ := hvk
  simp only [List.getElem_map] at hck
  refine ⟨(qs[k]'hk').1, hck, fun j hj xj hcj => ?_⟩
  have hj' : j < qs.length := by omega
  have hvj : VarOK nodes locals ((xs.map (·.1))[j]'(by simp; omega)) (qs[j]'hj') :=
    hqs.get (i := j) (by simp; omega) hj'
  obtain ⟨_, _, hcj', _, _⟩ := hvj
  simp only [List.getElem_map] at hcj'
  rw [hcj] at hcj'
  have hxjEq : xj = (qs[j]'hj').1 := expr_ast.Node.Free.inj (Option.some.inj hcj')
  have hlt := hpw j k hj' hk' hj
  intro heq
  rw [hxjEq] at heq
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

/-- Helper: build a `U32 → Nat` valuation matching `ν : Param ps.length → Nat` on duplicate-free `ps`. -/
private theorem exists_u32_valuation {ps : List U32} (hnd : ps.Nodup) (ν : Param ps.length → Nat) :
    ∃ φ : U32 → Nat, ∀ i : Param ps.length, φ (ps[i.val]'i.isLt) = ν i := by
  classical
  refine ⟨fun u => if h : ∃ i : Param ps.length, ps[i.val] = u then ν h.choose else 0, fun i => ?_⟩
  have hex : ∃ j : Param ps.length, ps[j.val] = ps[i.val] := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hex.choose_spec)

private theorem level_eval_cast {n m : Nat} (h : n = m) (l : Level n) (ν : Param n → Nat) :
    (h ▸ l).eval (fun i => ν (i.cast h.symm)) = l.eval ν := by
  subst h; rfl

/-- `universe.Terms.level_eq t res 0#u32 = ok true` certifies that the denoted `Metalean.Level`
evaluates to `0` under every valuation (`∀ ν, lv.eval ν = 0`). -/
theorem level_eq_zero_of_terms_level_eq {t : term.Terms} {res : U32} {ul : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv : Level ps.length}
    (hlw : LevelArenaWF t.u.levels)
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul lv)
    (hEq : universe.Terms.level_eq t res 0#u32 = Result.ok true) :
    ∀ ν : Param ps.length → Nat, lv.eval ν = 0 := by
  unfold universe.Terms.level_eq term.Universes.level_eq at hEq
  have h0Ev : LvlEval (arenaCell t.u.levels) 0#u32 Lvl.zero := .zero hlw.zeroAt0
  have hu0 : ul = Lvl.zero :=
    verified_universe_equivalent_sound_lvlEval hlw.mem hEv h0Ev hEq
  subst hu0
  intro ν
  obtain ⟨φ, hφ⟩ := exists_u32_valuation hnd ν
  have hev := hDen ν φ hφ
  simpa [Lvl.zero] using hev

/-- `term.Terms.positive t res = ok true` certifies that the denoted `Metalean.Level` is strictly
positive (`Level.one ≤ lv`). -/
theorem one_le_of_terms_positive {t : term.Terms} {res : U32} {ul : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv : Level ps.length}
    (hlw : LevelArenaWF t.u.levels)
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul lv)
    (hPos : term.Terms.positive t res = Result.ok true) :
    Level.one ≤ lv := by
  unfold term.Terms.positive term.Universes.positive at hPos
  have hgt : ul.Positive := definitely_positive_lvlEval hlw.mem hEv hPos
  intro ν
  obtain ⟨φ, hφ⟩ := exists_u32_valuation hnd ν
  have hev := hDen ν φ hφ
  have h1 : 0 < ul φ := hgt φ
  have h2 : 0 < lv.eval ν := by rw [← hev]; exact h1
  simpa [Level.one] using Nat.succ_le_of_lt h2

/-- Discharges `rowReadsAsC_new_recursor`'s K-like obligation directly from `generate_inner_ok`'s
K-like biconditional (`k = true ↔ inds.length = 1 ∧ level_eq res 0 = ok true ∧ ∃ c, ctors = [c] ∧ c.fields = 0`). -/
theorem kLike_of_generate_inner {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {t : term.Terms} {res : U32} {ul : Lvl} {ps : List U32} (hnd : ps.Nodup)
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {k : Bool}
    (h0 : ι.nnested = 0)
    (hnsorts : ι.nsorts = inds.val.length)
    (hnctors0 : ∀ (h : 0 < ι.nsorts) (c : inductive.Ctor),
      inds.val.length = 1 → ctors.val = [c] →
      ι.nctors ⟨0, h⟩ = 1 ∧
      ∀ hc0 : 0 < ι.nctors ⟨0, h⟩, ι.allCtorArity (.inl ⟨0, h⟩) ⟨0, hc0⟩ = c.fields.val)
    (hEqLen : ι.nlevels = ps.length)
    (hlw : LevelArenaWF t.u.levels)
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul (hEqLen ▸ I.level))
    (hkEq : k = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq t res 0#u32 = Result.ok true ∧
      ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) :
    k = true →
      (∀ ν, ((E₀.snoc (.inductive I)).get .here).block.level.eval ν = 0) ∧
      ι.nsorts = 1 ∧ ι.nnested = 0 ∧
      ∃ (h0' : 0 < ι.nsorts), ι.nctors ⟨0, h0'⟩ = 1 ∧
        ∃ (hc0 : 0 < ι.nctors ⟨0, h0'⟩), ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = 0 := by
  intro hkt
  obtain ⟨hind1, hleq, c, hctors1, hfields0⟩ := hkEq.mp hkt
  have hns1 : ι.nsorts = 1 := hnsorts.trans hind1
  have h0' : 0 < ι.nsorts := by omega
  obtain ⟨hnc1, harity⟩ := hnctors0 h0' c hind1 hctors1
  have hc0 : 0 < ι.nctors ⟨0, h0'⟩ := by omega
  have hzero : ∀ ν : Param ps.length → Nat, (hEqLen ▸ I.level).eval ν = 0 :=
    level_eq_zero_of_terms_level_eq hnd hlw hEv hDen hleq
  refine ⟨?_, hns1, h0, h0', hnc1, hc0, ?_⟩
  · intro ν
    change I.level.eval ν = 0
    rw [← level_eval_cast hEqLen I.level ν]
    exact hzero (fun i => ν (i.cast hEqLen.symm))
  · rw [harity hc0, hfields0]; rfl

/-- Discharges `I.RecAllowed ls l` across all elimination branches of `generate_phase3`
(`b = true` Prop elimination, `Terms.positive`, 0-constructor empty family, and single-constructor
subsingleton). -/
theorem recAllowed_of_generate_phase3 {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι)
    {t : term.Terms} {res : U32} {ul : Lvl} {ps : List U32} (hnd : ps.Nodup)
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {b : Bool}
    (h0 : ι.nnested = 0)
    (hEqLen : ι.nlevels = ps.length)
    (hlw : LevelArenaWF t.u.levels)
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul (hEqLen ▸ I.level))
    (hEmptyCtors : inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0)
    (hSingleSub : ∀ c0, inds.val.length = 1 → ctors.val = [c0] →
      (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
      (∀ s c (f : Fin (ι.ctors s c).nfields),
        ((I.ctors s c).ordinary f).level = .zero ∨
          ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
      (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero))
    (hb : b = false → term.Terms.positive t res = Result.ok true ∨
      (inds.val.length = 1 ∧ ctors.val = []) ∨
      (inds.val.length = 1 ∧ ∃ c0, ctors.val = [c0]))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (hPropOnly : b = true → l = .zero) :
    I.RecAllowed ls l := by
  cases b with
  | true =>
    rw [hPropOnly rfl]
    exact recAllowed_prop I ls
  | false =>
    rcases hb rfl with hpos | ⟨hind1, hct0⟩ | ⟨hind1, c0, hct1⟩
    · have h1 : Level.one ≤ I.level := by
        have h1' := one_le_of_terms_positive hnd hlw hEv hDen hpos
        intro ν
        rw [← level_eval_cast hEqLen I.level ν]
        exact h1' (fun i => ν (i.cast hEqLen.symm))
      exact recAllowed_of_largeElim (largeElim_of_one_le h1) ls l
    · exact recAllowed_of_largeElim
        (largeElim_of_subsingleton (subsingleton_of_zero_ctors h0 (hEmptyCtors hind1 hct0))) ls l
    · obtain ⟨huniq, hord, hrec⟩ := hSingleSub c0 hind1 hct1
      exact recAllowed_of_largeElim
        (largeElim_of_subsingleton (subsingleton_of_checks h0 huniq hord hrec)) ls l

/-- **Non-nested inductive block admission + `SetSupported` bundle:**
given the Stage-0/Stage-1 obligations produced by `formerCert_to_teleWF`, `mutual_params_ctxEquiv`,
`ctorTele_to_fields`, `posSteps_to_recField`, and `famAxTarget_whnfCert_to_typeEqNoRec`,
admits `I : Inductive ζ₀ ι` (`ι.nnested = 0`) into `E₀` with `InductiveBlockWF`, `EnvWF`, and
`Entry.SetSupported` (via `inductiveBlockWF_ordinary`, `setSmall_of_ordinary`, and
`setSupported_of_ordinary`). -/
theorem ordinary_block_admit_and_setSupported {ζ₀ : Sigs} {ι : IndSig}
    (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) (I : Inductive ζ₀ ι) (h0 : ι.nnested = 0)
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s : Fin ι.nsorts, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    (hord : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      FieldWF E₀ (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
        ((I.ctors s c).ordinary f))
    (hordLvl : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecTele : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele)
        ((I.ctors s c).recursive f).tele)
    (hrecIdx : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      ∃ idx₀ : Fin (ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f))) →
          Expr ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f),
        (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f)),
          ((I.ctors s c).recursive f).indices i =
            (idx₀ (i.cast (ι.allNindices_eq_nindices h0 _))).map (.step .refl)) ∧
        I.IdxWF E₀ ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele)
          (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f)) Level.param
          (fun p => .var ⟨p.val, by omega⟩) idx₀)
    (hrecIdxFam : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
      (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))),
      let Γ_rec := ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let targetTy := (E₀.snoc (.inductive I)).allIndexType .here Level.param
        ((ι.ctors s c).recursiveTarget f) (fun p => .var ⟨p.val, by omega⟩)
        ((I.ctors s c).recursive f).indices i
      ∃ (idxFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ι.nlevels
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)),
        (substFamAx E₀ I idxFam = ((I.ctors s c).recursive f).indices i ∨
          DefeqNoRec E₀ I Γ_rec (substFamAx E₀ I idxFam) (((I.ctors s c).recursive f).indices i)
            (substFamAx E₀ I tyFam)) ∧
        (substFamAx E₀ I tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_rec (substFamAx E₀ I tyFam) targetTy) ∧
        Defeq (famAxEnv E₀ I.params I.indices I.level)
          (((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
            (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
          idxFam idxFam tyFam)
    (htgt : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      I.IdxWF E₀ (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
        (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices) :
    InductiveBlockWF E₀ I ∧
    EnvWF (E₀.snoc (.inductive I)) ∧
    Entry.SetSupported E₀ (.inductive I) := by
  have hrecTeleT : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      TeleWF E₀ (fun _ => True) (I.params ++ (I.ctors s c).ordinaryTele)
        ((I.ctors s c).recursive f).tele :=
    fun s c f => (hrecTele s c f).mono (fun _ => trivial)
  have hBlock : InductiveBlockWF E₀ I :=
    inductiveBlockWF_ordinary E₀ I h0 hp hi hord hrecTeleT hrecIdxFam htgt
  have hSmall : I.SetSmall E₀ :=
    setSmall_of_ordinary h0 hordLvl hrecTele hrecIdx
  exact ⟨hBlock, envWF_snoc_inductive_of_famAx hE₀ I hBlock, setSupported_of_ordinary hSmall⟩

/-- Direct `Nat` fast-path admission + `SetSupported` witness (bypassing Stage-1 `reservedBuiltins`). -/
theorem nat_block_admit_and_setSupported {ζ₀ : Sigs} (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) :
    InductiveBlockWF E₀ (Metalean.Nat.block (ζ := ζ₀)) ∧
    EnvWF (E₀.snoc (.inductive (Metalean.Nat.block (ζ := ζ₀)))) ∧
    Entry.SetSupported E₀ (.inductive (Metalean.Nat.block (ζ := ζ₀))) :=
  ⟨nat_inductiveBlockWF E₀,
   envWF_snoc_inductive_of_famAx hE₀ _ (nat_inductiveBlockWF E₀),
   setSupported_of_ordinary (nat_setSmall E₀)⟩

/-- Direct `Bool` fast-path admission + `SetSupported` witness (bypassing Stage-1 `reservedBuiltins`). -/
theorem bool_block_admit_and_setSupported {ζ₀ : Sigs} (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) :
    InductiveBlockWF E₀ (Metalean.Bool.block (ζ := ζ₀)) ∧
    EnvWF (E₀.snoc (.inductive (Metalean.Bool.block (ζ := ζ₀)))) ∧
    Entry.SetSupported E₀ (.inductive (Metalean.Bool.block (ζ := ζ₀))) :=
  ⟨bool_inductiveBlockWF E₀,
   envWF_snoc_inductive_of_famAx hE₀ _ (bool_inductiveBlockWF E₀),
   setSupported_of_ordinary (bool_setSmall E₀)⟩

/-! ### 3. Primary Recursor ι-Rule Bridge (Wiring `publicRule_iota_sound_primary`) -/

/-- **Primary recursor `RowReadsAsC` wired directly through `publicRule_iota_sound_primary`:**
composes `rowReadsAsC_new_recursor` with `publicRule_iota_sound_primary` so each generated
computation rule only supplies `rhs₀.wkClosed.apps (fun v => .var v) ≡ B.iotaRhs ...` (the β-reduction
of the closed λ-telescope emitted by `recursor_declarations`) and the `iota`-redex typing obligations;
the actual ι-reduction equivalence to `publicRuleSaturatedRedex` is discharged automatically by
`publicRule_iota_sound_primary`. -/
theorem rowReadsAsC_new_recursor_primary_iota {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {hE₁ : EnvWF (E₀.snoc (.inductive I))}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {d : DeclInfo} {hnd : d.params.Nodup} {occ occInd : Occurrence}
    {s : Fin ι.nsorts} {dec : IndBlockDecor (E₀.snoc (.inductive I)) .here}
    {np ni nm nmin : Usize} {rules : alloc.vec.Vec env.Rule} {k : Bool} {ind : U32}
    {ty₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Recursor np ni nm nmin rules k ind)
    (hpsLen : d.params.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (hco : B₁.coord occ = some (.recr .here (.inl s)))
    (hdecSome : B₁.indDecor .here = some dec)
    (hIndRes : B₁.resolve ind = some occInd)
    (hIndCo : B₁.coord occInd = some (.ind .here s))
    (hArity : np.val = ι.nparams ∧ ni.val = ι.allNindices (.inl s) ∧
      nm.val = ι.nsorts + ι.nnested ∧ nmin.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors)
    (hkProp : k = true →
      (∀ ν, ((E₀.snoc (.inductive I)).get .here).block.level.eval ν = 0) ∧
      ι.nsorts = 1 ∧ ι.nnested = 0 ∧
      ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
        ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0)
    (hRulesIota :
      let E₁ := E₀.snoc (.inductive I)
      let B := (E₁.get .here).block
      let ls : Fin ι.nlevels → Level d.params.length := fun j =>
        if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
      let l : Level d.params.length :=
        if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩
      ∀ r ∈ rules.val,
        ∃ (c : Fin (ι.nctors s)) (occC : Occurrence)
          (rhs₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0),
          let Γ := Leap.EndStatement.publicRuleRedexCtx E₁ .here ls l dec (.inl s) c
          let arity := ι.allCtorArity (.inl s) c
          let p := dec.ctorPerm (.inl s) c
          let ps' : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) :=
            fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
          let ms' : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) := fun
            | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
            | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
          let fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) := fun f =>
            .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).val,
              by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).isLt; omega⟩
          let recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) := fun r =>
            .var ⟨ι.casesEnd + (p.toLean ⟨(ι.ctors s c).nfields + r.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val,
              by have := (p.toLean ⟨(ι.ctors s c).nfields + r.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).isLt; omega⟩
          let is := fun i => E₁.allTargetIndex .here ls ps' (.inl s) c fds i
          let ctorApp : Expr (ζ₀.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) := .ctor .here s c ls ps' fds recFds
          let prefixVars : Fin ι.casesEnd → Expr (ζ₀.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) :=
            fun v => .var ⟨v.val, by omega⟩
          let args : Fin (ι.recrEnd (.inl s)) → Expr (ζ₀.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) :=
            Fin.snoc (Fin.append prefixVars is) ctorApp
          let adaptMins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) :=
            fun t c₁ =>
              let nIhs := ι.allCtorNIhs t c₁
              let caseTele := E₁.allCaseTele .here ls
                (fun q => .var (IndSig.RecrBinder.param (s := .inl s) q).resolve)
                (fun t' => .var (IndSig.RecrBinder.motive (s := .inl s) t').resolve) t c₁
              let minorVar : Expr (ζ₀.snoc (.inductive ι)) d.params.length
                  (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) :=
                .var ⟨(IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.val,
                  by have h := (IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.isLt; omega⟩
              let pubFieldArgs : Fin (ι.allCtorArity t c₁) → Expr (ζ₀.snoc (.inductive ι)) d.params.length
                  (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun j =>
                let pos := (dec.ctorPerm t c₁).toMeta j
                .var ⟨ι.recrEnd (.inl s) + pos.val, by have := pos.isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
              let pubIhArgs : Fin nIhs → Expr (ζ₀.snoc (.inductive ι)) d.params.length
                  (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun k =>
                let coreIdx := Leap.EndStatement.publicIhCoreIdx dec t c₁ k
                .var ⟨ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + coreIdx.val,
                  by have := coreIdx.isLt; omega⟩
              (caseTele.lam ((minorVar.apps pubFieldArgs).apps pubIhArgs)).subst args
          r.nfields.val = ι.allCtorArity (.inl s) c ∧
          B₁.resolve r.ctor = some occC ∧
          B₁.coord occC = some (.ctor .here s c) ∧
          ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) r.rhs rhs₀ ∧
          ExprProjTeleOK E₁ B₁ nodes₁ r.rhs rhs₀ ∧
          (E₁[.nil] ⊢ rhs₀ : Leap.EndStatement.publicRuleRedexPiType E₁ .here ls l dec (.inl s) c) ∧
          (E₁[Γ] ⊢ ok) ∧
          B.RecAllowed ls l ∧
          (E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inl s) c :
            Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c) ∧
          (∀ q, E₁[Γ] ⊢ ps' q : B.paramType ls ps' q) ∧
          (∀ t, E₁[Γ] ⊢ ms' t : E₁.allMotiveType .here ls ps' l t) ∧
          (∀ t c₁, E₁[Γ] ⊢ adaptMins t c₁ : E₁.allCaseFnType .here ls ps' ms' t c₁) ∧
          (∀ f, E₁[Γ] ⊢ fds f :
            ((B.ctors s c).ordinary f).type{ls}.subst
              (Fin.append ps' fun prev : Fin f.val => fds (prev.castLE f.isLt.le))) ∧
          (∀ f, E₁[Γ] ⊢ recFds f :
            ((B.ctors s c).recursive f).instantiatedType B .here ls ps' (Fin.append ps' fds)) ∧
          (E₁[Γ] ⊢ Fin.append ps' fds ⊣ (B.params ++ (B.ctors s c).ordinaryTele){ls}) ∧
          (E₁[Γ] ⊢ B.iotaType .here ls ps' ms' s c fds recFds : .sort l) ∧
          (E₁[Γ] ⊢ rhs₀.wkClosed.apps (fun v => .var v) ≡
            B.iotaRhs .here ls l ps' ms' adaptMins s c fds recFds :
            Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c))
    (htyD : ExprDenotes (E₀.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ExprProjTeleOK (E₀.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀)
    (htyTy : (E₀.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u)
    (hRecSpecTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
      let E₁ := E₀.snoc (.inductive I)
      let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
      let lsI : Fin ι.nlevels → Level ℓ := fun j =>
        if hop : dec.onlyProp then ls[j.val]'(by have := j.isLt; simp [hop] at hpsLen; omega)
        else ls[j.val + 1]'(by have := j.isLt; simp [hop] at hpsLen; omega)
      let l : Level ℓ :=
        if hop : dec.onlyProp then .zero else ls[0]'(by simp [hop] at hpsLen; omega)
      let H := Leap.EndStatement.recrHeadSpecWithPerm E₁ .here (.inl s) lsI l dec
      (E₁[H.tele] ⊢ ok) ∧ (E₁[H.tele] ⊢ H.body : H.ret) ∧ (E₁[.nil] ⊢ H.type ≡ ty₀{lsFun} typ)) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.inductive ι))
      (E₀.snoc (.inductive I)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  refine rowReadsAsC_new_recursor (sSort := .inl s) (dec := dec)
    hKind hpsLen hco hdecSome hIndRes hIndCo hArity hkProp ?_ htyD htyP htyTy hRecSpecTy
  dsimp only
  intro r hr
  obtain ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsD, hrhsP, hrhsTy, hΓ, hallow, hRedexTy,
    hps', hms', hmins, hfds, hrecFds, hσ, hres, hRhsEq⟩ := hRulesIota r hr
  have hIota := publicRule_iota_sound_primary hE₁
    (fun j =>
      if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
      else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩)
    (if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩)
    dec s c hΓ hallow hRedexTy hps' hms' hmins hfds hrecFds hσ hres
  exact ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsD, hrhsP, hrhsTy, hRhsEq.trans hIota.symm⟩

/-! ### 4. End-to-End Non-Nested `inductive.add_typed` Soundness -/

/-- Helper: `staticWorld t ev synthetic.Context.LIVE kn` satisfies `WorldOf t ev kn`. -/
private theorem worldOf_staticWorld (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) :
    WorldOf t ev kn (staticWorld t ev synthetic.Context.LIVE kn) :=
  fun _ ht hev hctx hkn => engineWorld_eq_staticWorld ht hev hctx hkn

/-- Helper: any successful call to `inductive.generate_inner` witnesses an `nbe.Engine`
(hence a `limits.CancelToken` without extra axioms). -/
private theorem generate_inner_exists_engine {inp out : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {res : U32}
    {ils : alloc.vec.Vec U32}
    (h : inductive.generate_inner inp inds ctors recnames =
      Result.ok (.Ok (decls, recursive, reflexive, res, ils), out)) :
    Nonempty nbe.Engine := by
  unfold inductive.generate_inner at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨ck, -, _⟩ := bind_eq_ok h
  exact ⟨ck.en⟩

/-- **Outer-Refinement Composition (`add_typed` → `check_block` → `generate_inner`):**
chains `add_typed_block_ok`, `check_block_generated_ok`, and `generate_inner_ok` directly on the
actual extracted Rust function `inductive.add_typed` for any safe inductive block. All `DeclFacts`,
safety, and field-bound premises of `generate_inner_ok` are discharged automatically from
`IndFromBlock` / `CtorFromBlock`; when the nested pass produces an empty mapping
(`nst1.mapping.val = []`), exports the full non-nested `generate_inner_ok` certificates and `out`
physical invariants. -/
theorem inductive_add_typed_generate_inner
    (hF : NativeAuthorizedFrame) (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame) (hEH : ExposeHeadPreservesHpin) (hauth : AuthorizedMono)
    (hccr : ComputationRulesFrame) (hfu : FreshUniverseFrame) (hNR : AuthorizedNatReserved)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {block : declaration.InductiveBlock}
    {kn : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope)
    (hlwI : LevelArenaWF input.t.u.levels)
    (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks)
    (hntI : NameTablesOK input.env)
    (hpinA : PinD2At input.t input.env kn)
    (hSafeBlock : (∀ tyb ∈ block.types.val, tyb.unsafe_ = false) ∧
      (∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val, cb.unsafe_ = false))
    (hStrBlock : ∀ n, kn.string = some n →
      (∀ tyb ∈ block.types.val, tyb.signature.name = n → tyb.signature.params.val = []) ∧
      (∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val, cb.signature.name = n →
        cb.signature.params.val = []))
    (h : inductive.add_typed input block = Result.ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (inp2 out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (nst1.mapping.val = [] →
        (∀ (k : Nat) (m : scope_backend.Meta), arenaCell inp2.t.scope.«meta» k = some m → m.free.val = 0) →
        nested = 0#usize ∧
        ArenaExtends input.t.scope.nodes inp2.t.scope.nodes ∧
        ArenaExtends input.t.u.levels inp2.t.u.levels ∧
        ArenaExtends input.env.names inp2.env.names ∧
        EnvOK inp2.t inp2.env synthetic.Context.LIVE rows ∧
        inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
        ∃ (ck1 : check.Checker) (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (params : alloc.vec.Vec U32)
          (pqs : List (U32 × RawTerm)) (names levels : alloc.vec.Vec U32) (ds : List env.Decl)
          (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
          (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
          (ck5 : check.Checker) (G5 : Ghost) (Δ5 : Ctx) (b : Bool) (t7 : term.Terms),
          Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧
          WorldExtends (staticWorld inp2.t inp2.env synthetic.Context.LIVE kn) (engineWorld ck1.en) ∧
          LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
          (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
            i0.params.val ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
          GadgetsInv ck1.en.t rows ck1.gadgets ∧
          OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs ∧
          params.val.length = i0.params.val ∧
          List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
          Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧
          WorldExtends (engineWorld ck1.en) (engineWorld ck3.en) ∧
          List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
            ck0.en.context = synthetic.Context.LIVE ∧
            CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
              (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
              (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val ∧
          Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
          WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) ∧
          (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
            (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
              RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
              FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
          ((∀ (k : Nat) (m : scope_backend.Meta), arenaCell t7.scope.«meta» k = some m → m.free.val = 0) →
            ∃ (ck7 : check.Checker) (G7 : Ghost) (Δ7 : Ctx) (ck8 : check.Checker) (recps : alloc.vec.Vec U32)
              (kLike : Bool) (elim : U32),
              Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧
              WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧
              inductive.recursor_declarations ck7 inds.slice ctors.slice
                (alloc.vec.Vec.deref shapes) recnames.slice
                (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kLike elim = Result.ok (.Ok decls, ck8) ∧
              (kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
                ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
              (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
              (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
                recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
              ((∀ d ∈ decls.val, TermClosed ck8.en.t d.ty ∧ ∀ np ni nm nmin (rules : alloc.vec.Vec env.Rule) k ind,
                  d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, TermClosed ck8.en.t r.rhs) →
                ∃ dsMeta,
                  let rows4 := decls.val.foldl
                    (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                    (ctors.val.foldl
                      (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                        Function.update r c.d.name (some (ctorRow i0.params c)))
                      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
                  let rowsFinal := dsMeta.foldl
                    (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows4
                  List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta ∧
                  StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
                  NameTablesOK out.env ∧
                  ArenaExtends input.t.scope.nodes out.t.scope.nodes ∧
                  ArenaExtends input.t.u.levels out.t.u.levels ∧
                  ArenaExtends input.env.names out.env.names ∧
                  out.checks = out4.checks ∧
                  (∀ W', StoreInv W' Ghost.init out4.checks out4.env) ∧
                  EnvOK out.t out.env synthetic.Context.LIVE rowsFinal))) := by
  obtain ⟨inds, ctors, header, input1, hcb, hindsB, hctorsB, hnames, hnp, hinp1, hxN1, hxL1,
    hok1, hlw1, hinst1, hE1, hK1, hst1, hnt1, hpinA1⟩ :=
    add_typed_block_ok hF hokI hlwI hinstI hEI hKI hstI hntI hpinA h
  obtain ⟨input3, recnames, nst1, inp2, out4, decls, recursive, reflexive, nested, res, ils, i0,
    hi0, hcI, hcC, _, _, _, _, hrecLen, _, _, _, hxNm3, _, _, _, hNN, hMeta⟩ :=
    check_block_generated_ok hF hNP hRA hbv hok1 hlw1 hinst1 hE1 hK1 hst1 hnt1 hpinA1 hnp hcb
  refine ⟨inds, ctors, recnames, nst1, inp2, out4, decls, recursive, reflexive, nested, res, ils, i0,
    hi0, fun hnstNil hpin2 => ?_⟩
  obtain ⟨hnest0, hgen, hEnv2, hxN2, hxL2, hok2, hlw2, hinst2, hE2, hK2, hst2, hnt2, hpinA2,
    _, hrecBnd⟩ := hNN hnstNil
  have hxN12 : ArenaExtends input.t.scope.nodes inp2.t.scope.nodes := hxN1.trans hxN2
  have hxL12 : ArenaExtends input.t.u.levels inp2.t.u.levels := hxL1.trans hxL2
  have hxNm12 : ArenaExtends input.env.names inp2.env.names := by
    rw [hEnv2]
    have hEqNm : input1.env.names = input.env.names := by rw [hinp1]
    rwa [hEqNm] at hxNm3
  have hstr2 : ∀ n, kn.string = some n →
      (∀ i ∈ inds.slice.val, i.d.name = n → i.d.params.val = [] ∧ i.d.unsafe_ = false ∧ i.d.«partial» = false) ∧
      (∀ c ∈ ctors.slice.val, c.d.name = n → c.d.params.val = [] ∧ c.d.unsafe_ = false ∧ c.d.«partial» = false) := by
    intro n hn
    obtain ⟨hSI, hSC⟩ := hStrBlock n hn
    refine ⟨fun i hi hnm => ?_, fun c hc hnm => ?_⟩
    · obtain ⟨tyb, htyb, hif, _, _⟩ := hindsB i hi
      obtain ⟨hnm', hps', _, _, huns', hpart', _, _, _, _⟩ := hif
      exact ⟨by rw [hps']; exact hSI tyb htyb (hnm'.symm.trans hnm),
        huns'.trans (hSafeBlock.1 tyb htyb), hpart'⟩
    · obtain ⟨tyb, htyb, cb, hcb', hcf, _, _, _⟩ := hctorsB c hc
      obtain ⟨hnm', hps', _, _, huns', hpart', _, _, _, _⟩ := hcf
      exact ⟨by rw [hps']; exact hSC tyb htyb cb hcb' (hnm'.symm.trans hnm),
        huns'.trans (hSafeBlock.2 tyb htyb cb hcb'), hpart'⟩
  have hindF2 : ∀ i ∈ inds.slice.val, i.d.ty.val < arenaLen inp2.t.scope.nodes ∧ DeclFacts inp2.t inp2.env i.d := by
    intro i hi
    obtain ⟨tyb, htyb, hif, _, _⟩ := hindsB i hi
    obtain ⟨_, _, _, _, huns', hpart', ⟨xn, hxn⟩, _, _, ⟨xt, hxt⟩⟩ := hif
    obtain ⟨raw, hraw, hcl⟩ := hcI i hi
    have htyLt : i.d.ty.val < arenaLen inp2.t.scope.nodes :=
      arenaCell_some_lt hok2.terms.nodesWF (hxN12 _ _ hxt)
    have hnmLt : i.d.name.val < arenaLen inp2.env.names :=
      arenaCell_some_lt hE2.namesWF (hxNm12 _ _ hxn)
    exact ⟨htyLt, ⟨raw, hraw.mono hxN2, hcl⟩, fun _ _ _ => ⟨huns'.trans (hSafeBlock.1 tyb htyb), hpart'⟩, hnmLt⟩
  have hctorF2 : ∀ c ∈ ctors.slice.val, c.d.ty.val < arenaLen inp2.t.scope.nodes ∧
      (DeclFacts inp2.t inp2.env c.d ∧ c.fields.val ≤ 2 ^ 32) ∧ c.d.unsafe_ = false := by
    intro c hc
    obtain ⟨tyb, htyb, cb, hcb', hcf, _, _, hfl⟩ := hctorsB c hc
    obtain ⟨_, _, _, _, huns', hpart', ⟨xn, hxn⟩, _, _, ⟨xt, hxt⟩⟩ := hcf
    obtain ⟨raw, hraw, hcl⟩ := hcC c hc
    have htyLt : c.d.ty.val < arenaLen inp2.t.scope.nodes :=
      arenaCell_some_lt hok2.terms.nodesWF (hxN12 _ _ hxt)
    have hnmLt : c.d.name.val < arenaLen inp2.env.names :=
      arenaCell_some_lt hE2.namesWF (hxNm12 _ _ hxn)
    have huns0 : c.d.unsafe_ = false := huns'.trans (hSafeBlock.2 tyb htyb cb hcb')
    have hflLe : c.fields.val ≤ 2 ^ 32 := by
      rw [hfl]
      exact Nat.le_of_lt cb.fields.hBounds
    exact ⟨htyLt, ⟨⟨⟨raw, hraw.mono hxN2, hcl⟩, fun _ _ _ => ⟨huns0, hpart'⟩, hnmLt⟩, hflLe⟩, huns0⟩
  obtain ⟨en0⟩ := generate_inner_exists_engine hgen
  let en2 : nbe.Engine :=
    { en0 with t := inp2.t, env := inp2.env, context := synthetic.Context.LIVE, known := kn }
  have hW2 : WorldOf inp2.t inp2.env kn (staticWorld inp2.t inp2.env synthetic.Context.LIVE kn) :=
    worldOf_staticWorld inp2.t inp2.env kn
  have hEqW2 : engineWorld en2 = staticWorld inp2.t inp2.env synthetic.Context.LIVE kn :=
    hW2 en2 rfl rfl rfl rfl
  obtain ⟨G2, hst2'⟩ := hst2 en2 rfl rfl rfl rfl
  rw [hEqW2] at hst2'
  have hPin2' : PinD2StringFallback (staticWorld inp2.t inp2.env synthetic.Context.LIVE kn) := by
    have hp := hpinA2 en2 rfl rfl rfl rfl
    rwa [hEqW2] at hp
  have hEqDeref : ∀ {α : Type} (v : alloc.vec.Vec α), alloc.vec.Vec.deref v = v.slice :=
    fun v => Slice.ext _ _ (Slice.from_val v.val v.property)
  have hrlen2 : inds.slice.val.length ≤ recnames.slice.val.length := by
    change inds.val.length ≤ recnames.val.length
    rw [hrecLen, hnames, List.length_map]
  obtain ⟨i0', ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes,
    ck5, G5, Δ5, b, t7, hi0', hinv1, hX1, _, _, _, hlv1, _, hall1, hgI1, hrun1, hplen1, _, _, hds1, _,
    hinv3, hX3, _, _, _, hcerts3, hinv5, hX5, _, _, _, hb5, _, _, hPhase45⟩ :=
    generate_inner_ok hF hEH hauth hccr hfu hNR hok2 hlw2 hinst2 hpin2 hE2 hK2 hW2 hPin2' hst2' hnt2
      hstr2
      (fun i hi => (hindF2 i hi).1)
      (fun c hc => (hctorF2 c hc).1)
      (fun i hi => (hindF2 i hi).2)
      (fun c hc => (hctorF2 c hc).2.1)
      (fun c hc => (hctorF2 c hc).2.2)
      hrlen2
      (fun n hn => (hrecBnd n hn).1)
      (fun _ n _ hni _ text hc ht => absurd ht ((hrecBnd n (List.mem_of_getElem? hni)).2 text hc))
      (by simpa only [hEqDeref] using hgen)
  have hi0Eq : i0' = i0 := by
    have h1 : inds.val[0]? = some i0' := hi0'
    rw [hi0] at h1
    exact (Option.some.inj h1).symm
  subst hi0Eq
  refine ⟨hnest0, hxN12, hxL12, hxNm12, hE2, hgen,
    ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes, ck5, G5, Δ5, b, t7,
    hinv1, hX1, hlv1, hall1, hgI1, hrun1, hplen1, hds1,
    hinv3, hX3, hcerts3, hinv5, hX5, hb5, fun hpin7 => ?_⟩
  obtain ⟨ck7, G7, Δ7, ck8, recps, kLike, elim, hinv7, _, _, hX7, _, _, _, _, _, hrd, hkEq, hbt, hbf, hOut4⟩ :=
    hPhase45 hpin7
  refine ⟨ck7, G7, Δ7, ck8, recps, kLike, elim, hinv7, hX7, hrd, hkEq,
    hbt, hbf, fun hcl => ?_⟩
  obtain ⟨hok4, hlw4, hinst4, hresLt, hxN4, hxL4, hxNm4, hnt4, hst4, _, hE4⟩ := hOut4 hcl
  have hindF4 : ∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d := by
    intro i hi
    obtain ⟨tyb, htyb, hif, _, _⟩ := hindsB i hi
    obtain ⟨_, _, _, _, huns', hpart', ⟨xn, hxn⟩, _, _, _⟩ := hif
    obtain ⟨raw, hraw, hclI⟩ := hcI i hi
    exact ⟨⟨raw, hraw.mono (hxN2.trans hxN4), hclI⟩,
      fun _ _ _ => ⟨huns'.trans (hSafeBlock.1 tyb htyb), hpart'⟩,
      arenaCell_some_lt hE4.namesWF (hxNm4 _ _ (hxNm12 _ _ hxn))⟩
  obtain ⟨dsMeta, hMetaRows, hckOut, hnmOut, _, _, _, hntOut, hokOut, hlwOut, hinstOut,
    hxNOut, hxLOut, hEOut, _⟩ := hMeta _ hok4 hlw4 hinst4 hE4 hresLt hindF4
  exact ⟨dsMeta, hnest0 ▸ hMetaRows, hokOut, hlwOut, hinstOut, hntOut hnt4,
    (hxN12.trans hxN4).trans hxNOut, (hxL12.trans hxL4).trans hxLOut,
    hxNm12.trans (by rw [hnmOut]; exact hxNm4), hckOut, hst4, hEOut⟩

/-- **End-to-End Non-Nested `inductive.add_typed` Metalean Soundness Theorem:**
composes Opus's full extracted Rust pipeline (`inductive.add_typed` → `add_typed_block_ok` →
`check_block_generated_ok` → `generate_inner_ok`) with `ordinary_block_admit_and_setSupported`,
`rowReadsAsC_new_inductive`, `rowReadsAsC_new_constructor`, `rowReadsAsC_new_recursor_primary_iota`
(wiring `publicRule_iota_sound_primary`), and `worldAgrees_extend_step_lifted`.

Returns:
1. Full physical postconditions on `out` (`StoreOK`, `LevelArenaWF`, `InstOK`, `NameTablesOK`,
   arena extensions, fresh `StoreInv`, and `EnvOK`),
2. `InductiveBlockWF L₀.E I`, `EnvWF (L₀.E.snoc (.inductive I))`, and `Entry.SetSupported L₀.E (.inductive I)`,
3. Post-admission `WorldAgreesC W₁ g₁ K₁ L₁` at `E₁ = L₀.E.snoc (.inductive I)`, and
4. A coherent, set-supported `DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁, L₁⟩` whose `stepPre`
   satisfies `Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)`. -/
theorem inductive_add_typed_metalean_sound
    (hF : NativeAuthorizedFrame) (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame) (hEH : ExposeHeadPreservesHpin) (hauth : AuthorizedMono)
    (hccr : ComputationRulesFrame) (hfu : FreshUniverseFrame) (hNR : AuthorizedNatReserved)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {block : declaration.InductiveBlock}
    {kn : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope)
    (hlwI : LevelArenaWF input.t.u.levels)
    (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks)
    (hntI : NameTablesOK input.env)
    (hpinA : PinD2At input.t input.env kn)
    (hSafeBlock : (∀ tyb ∈ block.types.val, tyb.unsafe_ = false) ∧
      (∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val, cb.unsafe_ = false))
    (hStrBlock : ∀ n, kn.string = some n →
      (∀ tyb ∈ block.types.val, tyb.signature.name = n → tyb.signature.params.val = []) ∧
      (∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val, cb.signature.name = n →
        cb.signature.params.val = []))
    (h : inductive.add_typed input block = Result.ok (.Ok (), out))
    -- Logical world before and after admitting the non-nested inductive block `I`:
    {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {ι : IndSig} {I : Inductive L₀.ζ ι}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (h0 : ι.nnested = 0)
    -- Block admission obligations (discharged from `generate_inner` certs via `InductiveBridge`):
    (hp : TeleWF L₀.E (fun _ => True) .nil I.params)
    (hi : ∀ s : Fin ι.nsorts, TeleWF L₀.E (fun _ => True) I.params (I.indices s))
    (hord : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      FieldWF L₀.E (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
        ((I.ctors s c).ordinary f))
    (hordLvl : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecTele : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      TeleWF L₀.E I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele)
        ((I.ctors s c).recursive f).tele)
    (hrecIdx : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      ∃ idx₀ : Fin (ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f))) →
          Expr L₀.ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f),
        (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f)),
          ((I.ctors s c).recursive f).indices i =
            (idx₀ (i.cast (ι.allNindices_eq_nindices h0 _))).map (.step .refl)) ∧
        I.IdxWF L₀.E ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele)
          (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f)) Level.param
          (fun p => .var ⟨p.val, by omega⟩) idx₀)
    (hrecIdxFam : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
      (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))),
      let Γ_rec := ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let targetTy := (L₀.E.snoc (.inductive I)).allIndexType .here Level.param
        ((ι.ctors s c).recursiveTarget f) (fun p => .var ⟨p.val, by omega⟩)
        ((I.ctors s c).recursive f).indices i
      ∃ (idxFam tyFam : Expr (famAxSigs L₀.ζ ι.nlevels ι.nsorts) ι.nlevels
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)),
        (substFamAx L₀.E I idxFam = ((I.ctors s c).recursive f).indices i ∨
          DefeqNoRec L₀.E I Γ_rec (substFamAx L₀.E I idxFam) (((I.ctors s c).recursive f).indices i)
            (substFamAx L₀.E I tyFam)) ∧
        (substFamAx L₀.E I tyFam = targetTy ∨
          TypeEqNoRec L₀.E I Γ_rec (substFamAx L₀.E I tyFam) targetTy) ∧
        Defeq (famAxEnv L₀.E I.params I.indices I.level)
          (((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
            (famAxPrefix L₀.ζ ι.nlevels ι.nsorts))
          idxFam idxFam tyFam)
    (htgt : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      I.IdxWF L₀.E (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
        (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices)
    -- Extended logical world data & `BindingTable` after `inductive.add_typed`:
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨
      (∃ (s : Fin ι.nsorts) (hnd : d.params.Nodup) (np ni : Usize) (ctors : alloc.vec.Vec U32)
        (rec refl : Bool) (nst : Usize) (all : alloc.vec.Vec U32) (res idx : U32)
        (ty₀ : Expr (L₀.ζ.snoc (.inductive ι)) d.params.length 0) (u : Level d.params.length),
        d.kind = .Inductive np ni ctors rec refl nst all res idx ∧
        B₁.coord occ = some (.ind .here s) ∧
        (∃ dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here,
          B₁.indDecor .here = some dec ∧
          ∀ c : Fin (ι.nctors s),
            (dec.ctorPerm (.inl s) c).TeleMatch
              (((((L₀.E.snoc (.inductive I)).get .here).block.ctors s c).fieldTele
                ((L₀.E.snoc (.inductive I)).get .here).block .here Level.param .var).castEnd (Nat.add_assoc ..))
              (dec.srcFields (.inl s) c)) ∧
        (np.val = ι.nparams ∧ ni.val = ι.nindices s ∧ all.val.length = ι.nsorts) ∧
        (∃ hct : ctors.val.length = ι.nctors s,
          ∀ (j : Nat) (hj : j < ctors.val.length),
            ∃ occC, B₁.resolve (ctors.val[j]'hj) = some occC ∧
              B₁.coord occC = some (.ctor .here s ⟨j, hct ▸ hj⟩)) ∧
        (rec = false →
          ι.nnested = 0 ∧ ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
        (((L₀.E.snoc (.inductive I)).get .here).block.level ≠ .zero →
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
            ((((L₀.E.snoc (.inductive I)).get .here).block.ctors s' c).ordinary f).level ≤
              ((L₀.E.snoc (.inductive I)).get .here).block.level) ∧
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
            ∃ u_r : Level ι.nlevels,
              ((L₀.E.snoc (.inductive I))[((L₀.E.snoc (.inductive I)).get .here).block.params ++
                (((L₀.E.snoc (.inductive I)).get .here).block.ctors s' c).ordinaryTele] ⊢
                  Metalean.Checker.Value.recFieldBaseType (L₀.E.snoc (.inductive I)) .here s' c r : .sort u_r) ∧
              u_r ≤ ((L₀.E.snoc (.inductive I)).get .here).block.level)) ∧
        (∃ (u_res : Lvl) (hEq : ι.nlevels = d.params.length),
          RawUnivEval srcLevels₁ res u_res ∧
          LvlDenotes d.params u_res (hEq ▸ ((L₀.E.snoc (.inductive I)).get .here).block.level)) ∧
        ExprDenotes (L₀.E.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀ ∧
        ExprProjTeleOK (L₀.E.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀ ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u) ∧
        (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
          let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
          ∃ hnl : ls.length = ι.nlevels,
            (L₀.E.snoc (.inductive I))[.nil] ⊢
              (indHeadSpec (L₀.E.snoc (.inductive I)) .here s (fun i => ls[i.val]'(by have := i.isLt; omega))).type ≡
              ty₀{lsFun} typ)) ∨
      (∃ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hnd : d.params.Nodup) (occInd : Occurrence)
        (ind : U32) (np nf : Usize)
        (ty₀ : Expr (L₀.ζ.snoc (.inductive ι)) d.params.length 0) (u : Level d.params.length),
        d.kind = .Constructor ind np nf ∧
        B₁.coord occ = some (.ctor .here s c) ∧
        B₁.resolve ind = some occInd ∧
        B₁.coord occInd = some (.ind .here s) ∧
        (np.val = ι.nparams ∧ nf.val = ι.allCtorArity (.inl s) c) ∧
        (∃ dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here,
          B₁.indDecor .here = some dec ∧
          ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
            let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
            ∃ hnl : ls.length = ι.nlevels,
              let lsI : Fin ι.nlevels → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
              ((L₀.E.snoc (.inductive I))[((L₀.E.snoc (.inductive I)).get .here).block.params{lsI} ++
                (dec.srcFields (.inl s) c){lsI}] ⊢ ok) ∧
              (dec.ctorPerm (.inl s) c).TeleMatch
                (((((L₀.E.snoc (.inductive I)).get .here).block.ctors s c).fieldTele
                  ((L₀.E.snoc (.inductive I)).get .here).block .here lsI .var).castEnd (Nat.add_assoc ..))
                ((dec.srcFields (.inl s) c){lsI}) ∧
              ((L₀.E.snoc (.inductive I))[.nil] ⊢
                (ctorHeadSpec (L₀.E.snoc (.inductive I)) .here s c lsI
                  (dec.ctorPerm (.inl s) c) ((dec.srcFields (.inl s) c){lsI})).type ≡
                ty₀{lsFun} typ)) ∧
        (((L₀.E.snoc (.inductive I)).get .here).block.level = .zero →
          (∀ c' : Fin (ι.nctors s), c' = c) →
          (hiEmpty : IsEmpty (Fin (ι.nindices s))) →
          ∀ dec, B₁.indDecor .here = some dec →
            ∃ (hEq : ι.nlevels = d.params.length),
              let ret : Expr (L₀.ζ.snoc (.inductive ι)) ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c) :=
                .ind .here s Level.param (fun p => .var ⟨p.val, by omega⟩) hiEmpty.elim
              ty₀ = hEq ▸ (((L₀.E.snoc (.inductive I)).get .here).block.params ++ dec.srcFields (.inl s) c).pi ret ∧
              ∀ (f : Nat) (_ : f < ι.allCtorArity (.inl s) c) (b : U32),
                PiBodyAt nodes₁ d.ty (ι.nparams + f) b →
                SrcFieldUsed dec s c f →
                ¬ NodesAvoids nodes₁ b 0) ∧
        ExprDenotes (L₀.E.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀ ∧
        ExprProjTeleOK (L₀.E.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀ ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u)) ∨
      (∃ (s : Fin ι.nsorts) (hnd : d.params.Nodup) (occInd : Occurrence)
        (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here)
        (np ni nm nmin : Usize) (rules : alloc.vec.Vec env.Rule) (k : Bool) (ind : U32)
        (ty₀ : Expr (L₀.ζ.snoc (.inductive ι)) d.params.length 0) (u : Level d.params.length)
        (hpsLen : d.params.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)),
        d.kind = .Recursor np ni nm nmin rules k ind ∧
        B₁.coord occ = some (.recr .here (.inl s)) ∧
        B₁.indDecor .here = some dec ∧
        B₁.resolve ind = some occInd ∧
        B₁.coord occInd = some (.ind .here s) ∧
        (np.val = ι.nparams ∧ ni.val = ι.allNindices (.inl s) ∧
          nm.val = ι.nsorts + ι.nnested ∧ nmin.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors) ∧
        (k = true →
          (∀ ν, ((L₀.E.snoc (.inductive I)).get .here).block.level.eval ν = 0) ∧
          ι.nsorts = 1 ∧ ι.nnested = 0 ∧
          ∃ (h0' : 0 < ι.nsorts), ι.nctors ⟨0, h0'⟩ = 1 ∧
            ∃ (hc0 : 0 < ι.nctors ⟨0, h0'⟩), ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = 0) ∧
        (let E₁ := L₀.E.snoc (.inductive I)
         let B := (E₁.get .here).block
         let ls : Fin ι.nlevels → Level d.params.length := fun j =>
           if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
           else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
         let l : Level d.params.length :=
           if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩
         ∀ r ∈ rules.val,
           ∃ (c : Fin (ι.nctors s)) (occC : Occurrence)
             (rhs₀ : Expr (L₀.ζ.snoc (.inductive ι)) d.params.length 0),
             let Γ := Leap.EndStatement.publicRuleRedexCtx E₁ .here ls l dec (.inl s) c
             let arity := ι.allCtorArity (.inl s) c
             let p := dec.ctorPerm (.inl s) c
             let ps' : Fin ι.nparams → Expr (L₀.ζ.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) :=
               fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
             let ms' : ι.SortIdx → Expr (L₀.ζ.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) := fun
               | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
               | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
             let fds : Fin (ι.ctors s c).nfields → Expr (L₀.ζ.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) := fun f =>
               .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).val,
                 by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).isLt; omega⟩
             let recFds : Fin (ι.ctors s c).nrecFields → Expr (L₀.ζ.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) := fun r =>
               .var ⟨ι.casesEnd + (p.toLean ⟨(ι.ctors s c).nfields + r.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val,
                 by have := (p.toLean ⟨(ι.ctors s c).nfields + r.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).isLt; omega⟩
             let is := fun i => E₁.allTargetIndex .here ls ps' (.inl s) c fds i
             let ctorApp : Expr (L₀.ζ.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) := .ctor .here s c ls ps' fds recFds
             let prefixVars : Fin ι.casesEnd → Expr (L₀.ζ.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) :=
               fun v => .var ⟨v.val, by omega⟩
             let args : Fin (ι.recrEnd (.inl s)) → Expr (L₀.ζ.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) :=
               Fin.snoc (Fin.append prefixVars is) ctorApp
             let adaptMins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (L₀.ζ.snoc (.inductive ι)) d.params.length (ι.casesEnd + arity) :=
               fun t c₁ =>
                 let nIhs := ι.allCtorNIhs t c₁
                 let caseTele := E₁.allCaseTele .here ls
                   (fun q => .var (IndSig.RecrBinder.param (s := .inl s) q).resolve)
                   (fun t' => .var (IndSig.RecrBinder.motive (s := .inl s) t').resolve) t c₁
                 let minorVar : Expr (L₀.ζ.snoc (.inductive ι)) d.params.length
                     (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) :=
                   .var ⟨(IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.val,
                     by have h := (IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.isLt; omega⟩
                 let pubFieldArgs : Fin (ι.allCtorArity t c₁) → Expr (L₀.ζ.snoc (.inductive ι)) d.params.length
                     (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun j =>
                   let pos := (dec.ctorPerm t c₁).toMeta j
                   .var ⟨ι.recrEnd (.inl s) + pos.val, by have := pos.isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
                 let pubIhArgs : Fin nIhs → Expr (L₀.ζ.snoc (.inductive ι)) d.params.length
                     (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun k =>
                   let coreIdx := Leap.EndStatement.publicIhCoreIdx dec t c₁ k
                   .var ⟨ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + coreIdx.val,
                     by have := coreIdx.isLt; omega⟩
                 (caseTele.lam ((minorVar.apps pubFieldArgs).apps pubIhArgs)).subst args
             r.nfields.val = ι.allCtorArity (.inl s) c ∧
             B₁.resolve r.ctor = some occC ∧
             B₁.coord occC = some (.ctor .here s c) ∧
             ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) r.rhs rhs₀ ∧
             ExprProjTeleOK E₁ B₁ nodes₁ r.rhs rhs₀ ∧
             (E₁[.nil] ⊢ rhs₀ : Leap.EndStatement.publicRuleRedexPiType E₁ .here ls l dec (.inl s) c) ∧
             (E₁[Γ] ⊢ ok) ∧
             B.RecAllowed ls l ∧
             (E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inl s) c :
               Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c) ∧
             (∀ q, E₁[Γ] ⊢ ps' q : B.paramType ls ps' q) ∧
             (∀ t, E₁[Γ] ⊢ ms' t : E₁.allMotiveType .here ls ps' l t) ∧
             (∀ t c₁, E₁[Γ] ⊢ adaptMins t c₁ : E₁.allCaseFnType .here ls ps' ms' t c₁) ∧
             (∀ f, E₁[Γ] ⊢ fds f :
               ((B.ctors s c).ordinary f).type{ls}.subst
                 (Fin.append ps' fun prev : Fin f.val => fds (prev.castLE f.isLt.le))) ∧
             (∀ f, E₁[Γ] ⊢ recFds f :
               ((B.ctors s c).recursive f).instantiatedType B .here ls ps' (Fin.append ps' fds)) ∧
             (E₁[Γ] ⊢ Fin.append ps' fds ⊣ (B.params ++ (B.ctors s c).ordinaryTele){ls}) ∧
             (E₁[Γ] ⊢ B.iotaType .here ls ps' ms' s c fds recFds : .sort l) ∧
             (E₁[Γ] ⊢ rhs₀.wkClosed.apps (fun v => .var v) ≡
               B.iotaRhs .here ls l ps' ms' adaptMins s c fds recFds :
               Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c)) ∧
        ExprDenotes (L₀.E.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀ ∧
        ExprProjTeleOK (L₀.E.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀ ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u) ∧
        (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
          let E₁ := L₀.E.snoc (.inductive I)
          let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
          let lsI : Fin ι.nlevels → Level ℓ := fun j =>
            if hop : dec.onlyProp then ls[j.val]'(by have := j.isLt; simp [hop] at hpsLen; omega)
            else ls[j.val + 1]'(by have := j.isLt; simp [hop] at hpsLen; omega)
          let l : Level ℓ :=
            if hop : dec.onlyProp then .zero else ls[0]'(by simp [hop] at hpsLen; omega)
          let H := Leap.EndStatement.recrHeadSpecWithPerm E₁ .here (.inl s) lsI l dec
          (E₁[H.tele] ⊢ ok) ∧ (E₁[H.tele] ⊢ H.body : H.ret) ∧ (E₁[.nil] ⊢ H.type ≡ ty₀{lsFun} typ))))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hCtorNew : ∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
      (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
      W₁.decl n = some d → B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
      ¬ (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) →
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hNatNew : ∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧
          ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT)))
    (hNatZeroNew : ∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t)
    (hNatSuccNew : ∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t)
    (hBoolNew : ∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Bool = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT))
    (hStrNew : ∀ ofL : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
      litC (L₀.E.snoc (.inductive I)) B₁ `String.ofList List.nil = some ofL →
      (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
        ofL = ofL₀.map (.step .refl)) ∨
      ∃ strT A : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `String List.nil = some strT ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ ofL : .forallE A strT.wk))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl))
    (hReflect : ∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
      (c : Fin (ι'.nctors sSort)) (hiEmpty : IsEmpty (Fin (ι'.nindices sSort)))
      {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
      GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl))
        (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs) sSort c hiEmpty ls
        (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
      GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hiEmpty ls
        ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j))
    (hPropNew : ∀ (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
      (hiEmpty : IsEmpty (Fin (ι.nindices sSort))) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
      (fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields),
      ((L₀.E.snoc (.inductive I)).get .here).block.level = .zero →
      (∀ c' : Fin (ι.nctors sSort), c' = c) →
      match fieldIdx with
      | .inl f =>
        (∀ (j : Fin (ι.ctors sSort c).nfields) (_ : j.val < f.val),
          ((((L₀.E.snoc (.inductive I)).get .here).block.ctors sSort c).ordinary f).type.mentions
            ⟨ι.nparams + j.val, by omega⟩ = true →
          GenericProjOK (L₀.E.snoc (.inductive I)) .here
            (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs) sSort c hiEmpty ls
            (((((L₀.E.snoc (.inductive I)).get .here).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
        (L₀.E.snoc (.inductive I))[((L₀.E.snoc (.inductive I)).get .here).block.params{ls}.snoc
          (.ind .here sSort ls Subst.id hiEmpty.elim)] ⊢
          canonicalProjMotive (L₀.E.snoc (.inductive I)) .here
            (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs) sSort c hiEmpty ls
            Subst.id (.inl f) :
          .sort (((((L₀.E.snoc (.inductive I)).get .here).block.ctors sSort c).ordinary f).level{ls})
      | .inr r =>
        (∀ (j : Fin (ι.ctors sSort c).nfields),
          (recFieldBaseType (L₀.E.snoc (.inductive I)) .here sSort c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true →
          GenericProjOK (L₀.E.snoc (.inductive I)) .here
            (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs) sSort c hiEmpty ls
            (((((L₀.E.snoc (.inductive I)).get .here).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
        ∃ u_r : Level ℓ,
          (L₀.E.snoc (.inductive I))[((L₀.E.snoc (.inductive I)).get .here).block.params{ls}.snoc
            (.ind .here sSort ls Subst.id hiEmpty.elim)] ⊢
            canonicalProjMotive (L₀.E.snoc (.inductive I)) .here
              (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs) sSort c hiEmpty ls
              Subst.id (.inr r) :
            .sort u_r) :
    ∃ (hBlock : InductiveBlockWF L₀.E I)
      (hE₁ : EnvWF (L₀.E.snoc (.inductive I)))
      (hSupp : Entry.SetSupported L₀.E (.inductive I)),
      let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
        hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
      WorldAgreesC W₁ g₁ K₁ L₁ ∧
      (∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁, L₁⟩,
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) ∧
      (∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
         (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (inp2 out4 : parse.Input)
         (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
         (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
         inds.val[0]? = some i0 ∧
         (nst1.mapping.val = [] →
           (∀ (k : Nat) (m : scope_backend.Meta), arenaCell inp2.t.scope.«meta» k = some m → m.free.val = 0) →
           nested = 0#usize ∧
           inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
             (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4))) := by
  -- 1. Extract the verified Rust `generate_inner` execution from `inductive.add_typed`
  obtain ⟨inds, ctors, recnames, nst1, inp2, out4, decls, recursive, reflexive, nested, res, ils, i0,
    hi0, hgenCond⟩ :=
    inductive_add_typed_generate_inner hF hNP hRA hbv hEH hauth hccr hfu hNR
      hokI hlwI hinstI hEI hKI hstI hntI hpinA hSafeBlock hStrBlock h
  -- 2. Admit `I` into `L₀.E` with `InductiveBlockWF`, `EnvWF`, and `Entry.SetSupported`
  obtain ⟨hBlock, hE₁, hSupp⟩ :=
    ordinary_block_admit_and_setSupported L₀.E L₀.hE I h0 hp hi hord hordLvl hrecTele hrecIdx hrecIdxFam htgt
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  -- 3. Extend `WorldAgreesC` from `L₀` to `L₁` via `worldAgrees_extend_step_lifted` +
  --    `rowReadsAsC_new_{inductive,constructor}` + `rowReadsAsC_new_recursor_primary_iota`
  have hL₁ : WorldAgreesC W₁ g₁ K₁ L₁ := by
    refine worldAgrees_extend_step_lifted (L₁ := L₁) hL₀ (.step .refl) hext hndMono hlevMono hdecInj
      ?_ hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv hSrcLevels hLevels
      ?_ hNatNew hNatZeroNew hNatSuccNew hBoolNew hStrNew
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6))
      hReflect ?_
    · -- `hDeclNew`: dispatch old rows vs newly admitted former / constructor / recursor rows
      intro n d occ hd hres
      rcases hDeclNew n d occ hd hres with hOld | hInd | hCtor | hRecr
      · exact .inl hOld
      · obtain ⟨s, hnd, _, _, _, _, _, _, _, _, _, _, _, hKind, hco, hdec, hArity, hCtors, hNoRec, hNonProp, hResLvl, htyD, htyP, htyTy, hTypeEq⟩ := hInd
        exact .inr (rowReadsAsC_new_inductive (hnd := hnd) hKind hco hdec hArity hCtors hNoRec
          hNonProp hResLvl htyD htyP htyTy hTypeEq)
      · obtain ⟨s, c, hnd, occInd, _, _, _, _, _, hKind, hco, hIndRes, hIndCo, hArity, hDec, hPropCtor, htyD, htyP, htyTy⟩ := hCtor
        exact .inr (rowReadsAsC_new_constructor (hnd := hnd) hKind hco hIndRes hIndCo hArity hDec
          hPropCtor htyD htyP htyTy)
      · obtain ⟨s, hnd, occInd, dec, _, _, _, _, _, _, _, _, _, hpsLen, hKind, hco, hdecSome, hIndRes, hIndCo, hArity, hkProp,
          hRulesIota, htyD, htyP, htyTy, hRecSpecTy⟩ := hRecr
        exact .inr (rowReadsAsC_new_recursor_primary_iota (hnd := hnd) hKind hpsLen hco hdecSome
          hIndRes hIndCo hArity hkProp hRulesIota htyD htyP htyTy hRecSpecTy)
    · -- `hCtorSplit`: old constructor rows lift automatically via `hL₀.declSound`
      intro n d occ ι' η sSort c hd hres hco
      by_cases hold : W₀.decl n = some d ∧ L₀.B.resolve n = some occ
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hold.1 hold.2
        exact .inl ⟨hold.1, hold.2, rc₀, hco0⟩
      · exact .inr (hCtorNew n d occ η sSort c hd hres hco hold)
    · -- `hPropSplit`: old inductive heads lift via `Head.there`, new head `.here` uses `hPropNew`
      intro ι' η sSort c hiEmpty ℓ ls fieldIdx hlv0 huniq
      cases η with
      | here => exact .inr (hPropNew sSort c hiEmpty ls fieldIdx hlv0 huniq)
      | there η₀ => exact .inl ⟨η₀, rfl⟩
  -- 4. Package coherent set-supported `DeclStreamStep`
  have hStepOK : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)
      (Env.Prefix.step Env.Prefix.refl : L₀.E.as ⟶ (L₀.E.snoc (.inductive I)).as) :=
    .step .refl hSupp
  exact ⟨hBlock, hE₁, hSupp, hL₁,
    ⟨⟨.step .refl, rfl, fun _ => hL₁⟩, hStepOK⟩,
    ⟨inds, ctors, recnames, nst1, inp2, out4, decls, recursive, reflexive, nested, res, ils, i0, hi0,
      fun h0 hp => let ⟨hn, _, _, _, _, hg, _⟩ := hgenCond h0 hp; ⟨hn, hg⟩⟩⟩

#print axioms denoteCoord_level_arity_unique
#print axioms unary_gadget_exprDenotes
#print axioms binary_gadget_exprDenotes
#print axioms gadgetsSound_of_gadgetsOK
#print axioms gadgetsSound_of_gadgets_find
#print axioms gadgetsSound_of_gadgetsInv
#print axioms former_binders_distinct_of_pairwise
#print axioms level_eq_zero_of_terms_level_eq
#print axioms one_le_of_terms_positive
#print axioms kLike_of_generate_inner
#print axioms recAllowed_of_generate_phase3
#print axioms ordinary_block_admit_and_setSupported
#print axioms nat_block_admit_and_setSupported
#print axioms bool_block_admit_and_setSupported
#print axioms rowReadsAsC_new_recursor_primary_iota
#print axioms inductive_add_typed_generate_inner
#print axioms inductive_add_typed_metalean_sound

end Layered.Check
