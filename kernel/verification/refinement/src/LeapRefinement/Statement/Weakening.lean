module

public import LeapRefinement.Statement.AnswerHolds
public import Metalean.Metatheory.SubjectReduction
public import Metalean.Metatheory.Injectivity
public import Metalean.Metatheory.Conversion
public import Metalean.Checker.Value.SubstCongr

/-!
# Reading coherence and environment-extension weakening (M5 proof helpers)

Proves coherence for `Leap.Statement.Reads` (any two readings of the same `Term` in a well-formed
environment and well-formed context are definitionally equal), and uses it to transport
`TypedReads`, `Declared`, `BlockOK`, `KindOK`, `PeelTeleReads`, `LocalTeleWF`,
`ReturnedDomainsMatch`, `OrientedRuleRhs`, and `RowMatchesE` along `EnvExtends`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Model (Name ULevel Term Signature Decl IndDecl CtorDecl QuotKind Row)

/-! ### `LocalTele` context well-formedness and prefix-mapping equations -/

/-- `LocalTeleWF` implies Metalean context well-formedness for `Ξ.toCtx`.
Proof idea: induction on `h`, applying `CtxWF.snoc` in `snocVar`. -/
theorem LocalTeleWF.toCtxWF {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
    {Ξ : LocalTele ζ ℓ n m} (h : LocalTeleWF E Ξ) :
    E[Ξ.toCtx] ⊢ ok := by
  sorry

/-- `localTeleMap` commutes with `LocalTele.toCtx`.
Proof idea: induction on `Ξ`. -/
theorem localTeleMap_toCtx {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) :
    (localTeleMap pre Ξ).toCtx = Ξ.toCtx.map pre := by
  sorry

/-- `localTeleMap` commutes pointwise with `LocalTele.letSubst`.
Proof idea: induction on `Ξ` and `Fin.lastCases` on `v`, using `Expr.map_wk` and `Expr.map_subst`. -/
theorem localTeleMap_letSubst {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) (v : Var n) :
    (localTeleMap pre Ξ).letSubst v = (Ξ.letSubst v).map pre := by
  sorry

/-- `Expr.subst` with a mapped `LocalTele` equals mapping after substitution.
Proof idea: rewrite via `Expr.map_subst` and `funext (localTeleMap_letSubst pre Ξ)`. -/
theorem expr_subst_localTeleMap {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) (e : Expr ζ₀ ℓ n) :
    (e.map pre).subst (localTeleMap pre Ξ).letSubst = (e.subst Ξ.letSubst).map pre := by
  sorry

/-! ### Context-equivalence and substitution-equivalence helpers for `Reads.coherent` -/

/-- Entrywise convertible contexts of the same length. -/
inductive CtxEquiv {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 n → Prop where
  | nil : CtxEquiv E .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} :
      CtxEquiv E Γ₁ Γ₂ → (E[Γ₁] ⊢ t₁ ≡ t₂ typ) → CtxEquiv E (Γ₁.snoc t₁) (Γ₂.snoc t₂)

/-- Pointwise equality-or-definitional-equality between two substitutions in `Γ`. -/
def SubstEquiv {ζ : Sigs} (E : Env ζ) {ℓ k n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (σ₁ σ₂ : Subst ζ ℓ k n) : Prop :=
  ∀ v : Var k, σ₁ v = σ₂ v ∨ ∃ T : Expr ζ ℓ n, E[Γ] ⊢ σ₁ v ≡ σ₂ v : T

/-- Reflexivity of `CtxEquiv` on well-formed contexts.
Proof idea: induction on `hΓ`. -/
theorem ctxEquiv_refl {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) : CtxEquiv E Γ Γ := by
  sorry

/-- Transport of `TypeEq` across contexts whose `Defeq` judgments translate.
Proof idea: `Relation.TransGen.trans_induction_on`. -/
theorem typeEq_map_ctx {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h12 : ∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t)
    {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ₁] ⊢ t₁ ≡ t₂ typ) : E[Γ₂] ⊢ t₁ ≡ t₂ typ := by
  sorry

/-- Weakening `TypeEq` across `Ctx.snoc`.
Proof idea: `Relation.TransGen.trans_induction_on` + `Defeq.wk`. -/
theorem typeEq_wk_snoc {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (D : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc D] ⊢ t₁.wk ≡ t₂.wk typ := by
  sorry

/-- Pointwise type equivalence of `Ctx.get` across `CtxEquiv`.
Proof idea: induction on `h` with `Fin.lastCases` and `typeEq_wk_snoc`. -/
theorem ctxEquiv_get_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxEquiv E Γ₁ Γ₂) :
    ∀ v : Var n, E[Γ₁] ⊢ Γ₁.get v ≡ Γ₂.get v typ := by
  sorry

/-- Mutual transport of `Defeq` and `CtxWF` in both directions across `CtxEquiv`.
Proof idea: induction on `h`; in the `snoc` step, apply `Defeq.snocConv` and `typeEq_map_ctx`. -/
theorem ctxEquiv_transport_all {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxEquiv E Γ₁ Γ₂) :
    (∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t) ∧
    (∀ {e₁ e₂ t}, E[Γ₂] ⊢ e₁ ≡ e₂ : t → E[Γ₁] ⊢ e₁ ≡ e₂ : t) ∧
    (E[Γ₁] ⊢ ok → E[Γ₂] ⊢ ok) ∧
    (E[Γ₂] ⊢ ok → E[Γ₁] ⊢ ok) := by
  sorry

/-- Symmetry of `SubstEquiv`.
Proof idea: pointwise `Or.imp Eq.symm (Exists.imp fun _ => Defeq.symm)`. -/
theorem substEquiv_symm {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ₁ σ₂ : Subst ζ ℓ k n} (h : SubstEquiv E Γ σ₁ σ₂) :
    SubstEquiv E Γ σ₂ σ₁ := by
  sorry

/-- Lifting `SubstEquiv` across a binder `D`.
Proof idea: `Fin.lastCases`; `.last` is `rfl`, `.cast j` weakens `h j` via `Defeq.wk`. -/
theorem substEquiv_lift {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {D : Expr ζ ℓ n} {σ₁ σ₂ : Subst ζ ℓ k n} (h : SubstEquiv E Γ σ₁ σ₂) :
    SubstEquiv E (Γ.snoc D) σ₁.lift σ₂.lift := by
  sorry

/-- Extending `SubstEquiv` across a `let`-binding `v₁ ≡ v₂ : T`.
Proof idea: `Fin.lastCases`; `.last` uses `hv`, `.cast j` uses `h j`. -/
theorem substEquiv_extend {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ₁ σ₂ : Subst ζ ℓ k n} {v₁ v₂ T : Expr ζ ℓ n}
    (hσ : SubstEquiv E Γ σ₁ σ₂) (hv : E[Γ] ⊢ v₁ ≡ v₂ : T) :
    SubstEquiv E Γ (σ₁.extend v₁) (σ₂.extend v₂) := by
  sorry

/-- Composing a lifted substitution with `Expr.inst` equals `Subst.extend`.
Proof idea: `Expr.subst_comp` + `Fin.lastCases` on variables. -/
theorem subst_lift_inst {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ (k + 1))
    (σ : Subst ζ ℓ k n) (v : Expr ζ ℓ n) :
    (e.subst σ.lift).inst v = e.subst (σ.extend v) := by
  sorry

/-- Congruence of typed application.
Proof idea: `Defeq.forallE_inv hf.regular` + `Defeq.appDF` + `Defeq.inst_congr`. -/
theorem app_typed_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f₁ f₂ a₁ a₂ D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE D B) (ha : E[Γ] ⊢ a₁ ≡ a₂ : D) :
    E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : B.inst a₁ := by
  sorry

/-- Typing inversion for `canonicalProjTerm`: extracts parameter typings and major-premise typing.
Proof idea: unfold `canonicalProjTerm`/`derivedProjTerm`, apply `Defeq.recr_inv`,
`(hE.inductiveWF η).paramType_congr`, and `Defeq.indDF`. -/
theorem canonicalProjTerm_typing_inv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    {maj T : Expr ζ ℓ n}
    (hE : EnvWF E)
    (ht : E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj : T) :
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) ∧
    (E[Γ] ⊢ maj : .ind η s ls ps hi.elim) := by
  sorry

/-- Generalized reading coherence for `Statement.Reads` across equivalent local telescopes and
equivalent substitutions (parallels `ModuleTheory.exprDenotes_unique_defeq_gen` directly on `Term`).
Proof idea: induction on `h1` generalizing `Γ, Ξ₂, sub₁, sub₂, e₂, T`; invert `h2`:
- `bound`: `SubstEquiv` + `Defeq.retype`.
- `sort`/`const`/`natLit`/`strLit`: `ULevel.Denotes.det` / `list_det` + determinism of `ρ.head`/`litN`/`litS`.
- `app`: `Defeq.app_inv` + `app_typed_congr` + `Defeq.retype`.
- `lam`/`pi`: `Defeq.lam_inv` / `forallE_inv`, `Defeq.subst_congr_or_eq`, `substEquiv_lift`, `Defeq.lamDF`/`forallEDF`.
- `letE`: `Defeq.letE_inv`, `subst_lift_inst`, `substEquiv_extend`, `Defeq.zeta`.
- `proj`: `canonicalProjTerm_typing_inv`, `Defeq.uniqTy` + `Defeq.ind_inj`, `TelescopeProjOK.level_unique`,
  and `TelescopeProjOK.congr`. -/
theorem Reads.coherent_gen {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ps : List Name}
    (hE : EnvWF E) (hnd : ps.Nodup) {k n : Nat}
    {Γ : Ctx ζ ps.length 0 n}
    {Ξ₁ Ξ₂ : LocalTele ζ ps.length k n}
    {sub₁ sub₂ : Subst ζ ps.length k n}
    {t : Term} {e₁ e₂ : Expr ζ ps.length k} {T : Expr ζ ps.length n}
    (hΓ : E[Γ] ⊢ ok)
    (hctx₁ : CtxEquiv E Ξ₁.toCtx Γ)
    (hctx₂ : CtxEquiv E Ξ₂.toCtx Γ)
    (hsub₁ : SubstEquiv E Γ sub₁ Ξ₁.letSubst)
    (hsub₂ : SubstEquiv E Γ sub₂ Ξ₂.letSubst)
    (hsub₁₂ : SubstEquiv E Γ sub₁ sub₂)
    (h1 : Reads E ρ ps Ξ₁ t e₁)
    (h2 : Reads E ρ ps Ξ₂ t e₂)
    (hty : E[Γ] ⊢ e₁.subst sub₁ : T) :
    E[Γ] ⊢ e₁.subst sub₁ ≡ e₂.subst sub₂ : T := by
  sorry

/-- Reading coherence for `Statement.Reads`: any two readings of `t` under the same well-formed
context are definitionally equal at any type of the first reading.
Proof idea: instantiate `Reads.coherent_gen` with `ctxEquiv_refl hΓ` and reflexivity of `SubstEquiv`. -/
theorem Reads.coherent {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ps : List Name}
    (hE : EnvWF E) (hnd : ps.Nodup) {k n : Nat}
    {Ξ : LocalTele ζ ps.length k n} {t : Term}
    {e₁ e₂ : Expr ζ ps.length k} {T : Expr ζ ps.length n}
    (hΓ : E[Ξ.toCtx] ⊢ ok)
    (h1 : Reads E ρ ps Ξ t e₁) (h2 : Reads E ρ ps Ξ t e₂)
    (hty : E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) :
    E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T := by
  sorry

/-! ### Weakening of `TypedReads`, `Realizes` clauses, and `AnswerHolds` helpers -/

/-- Weakening of `TypedReads` along an `Env.Prefix` extending `ρ₀` to `ρ₁`, given well-formedness
of the target environment and mapped context.
Proof idea:
1. `Reads.map hext hnd h.1`.
2. `HasType.map ext h.2.1`, rewritten with `localTeleMap_toCtx` and `expr_subst_localTeleMap`.
3. Coherence in `E₁` directly via `Reads.coherent hwf hnd hΓ`. -/
theorem TypedReads.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    {ext : Env.Prefix E₀ E₁} (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {Ξ : LocalTele ζ₀ ps.length n m}
    (hΓ : E₁[(localTeleMap ext.sigs Ξ).toCtx] ⊢ ok)
    {t : Term} {r : Expr ζ₀ ps.length n} {T : Expr ζ₀ ps.length m}
    (h : TypedReads E₀ ρ₀ ps Ξ t r T) :
    TypedReads E₁ ρ₁ ps (localTeleMap ext.sigs Ξ) t (r.map ext.sigs) (T.map ext.sigs) := by
  sorry

/-- Specialization of `TypedReads.map` at the empty telescope `.nil` (context WF is `.nil`).
Proof idea: `TypedReads.map hext hwf hnd .nil h`. -/
theorem TypedReads.map_nil {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    {ext : Env.Prefix E₀ E₁} (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {ps : List Name} (hnd : ps.Nodup)
    {t : Term} {r T : Expr ζ₀ ps.length 0}
    (h : TypedReads E₀ ρ₀ ps .nil t r T) :
    TypedReads E₁ ρ₁ ps .nil t (r.map ext.sigs) (T.map ext.sigs) := by
  sorry

/-- `Declared` is preserved under `EnvExtends` into a well-formed target environment.
Proof idea: transport `TypedReads` via `TypedReads.map_nil`, `ρ.head` via `Model.Roles.head_map`
and `roles_head_eq_model`, and typing/conversion judgments via `HasType.map` / `Defeq.map`. -/
theorem Declared.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) (hwf : EnvWF E₁)
    {s : Signature} {val : Option (Term × Bool)} {isThm : Bool}
    (h : Declared E₀ ρ₀ s val isThm) :
    Declared E₁ ρ₁ s val isThm := by
  sorry

/-- `BlockOK` is preserved under `EnvExtends`.
Proof idea: map `η` along `ext.sigs`, transport `indDecor` and every `ρ₀.coord` equation via
`hext`. -/
theorem BlockOK.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) {np : Nat} {types : List IndDecl}
    (h : BlockOK E₀ ρ₀ np types) :
    BlockOK E₁ ρ₁ np types := by
  sorry

/-- `KindOK` is preserved under `EnvExtends`.
Proof idea: cases on `d`; map each `Head` along `ext.sigs`, using `BlockOK.map` on `.inductive`. -/
theorem KindOK.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁} {ρ₁ : Roles E₁}
    (hext : EnvExtends E₀ ρ₀ E₁ ρ₁) {d : Decl} (h : KindOK E₀ ρ₀ d) :
    KindOK E₁ ρ₁ d := by
  sorry

/-- The seed environment `punitEnv` with empty role map realizes the empty declaration list `[]`.
Proof idea: witness `ρ := ⟨Env.Prefix.refl, fun _ => none, fun _ => none, ..., ...⟩`; all
universal clauses over `[]` are vacuous, `count : 1 = 1 + 0`, and `axioms` is vacuous because
`punitSigs` has no `.const .axiom` head. -/
theorem realizes_seed :
    ∃ ρ : Roles punitEnv, Realizes punitEnv ρ ([] : List Decl) := by
  sorry

/-- Proof idea: induction on `h`, using `Reads.map`. -/
theorem PeelTeleReads.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {bs : List (Term ⊕ (Term × Term))} {Ξ : LocalTele ζ₀ ps.length n m}
    (h : PeelTeleReads E₀ ρ₀ ps bs Ξ) :
    PeelTeleReads E₁ ρ₁ ps bs (localTeleMap ext.sigs Ξ) := by
  sorry

/-- Proof idea: induction on `h`, using `HasType.map`, `localTeleMap_toCtx`, and
`expr_subst_localTeleMap`. -/
theorem LocalTeleWF.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} (ext : Env.Prefix E₀ E₁)
    {ℓ n m : Nat} {Ξ : LocalTele ζ₀ ℓ n m} (h : LocalTeleWF E₀ Ξ) :
    LocalTeleWF E₁ (localTeleMap ext.sigs Ξ) := by
  sorry

/-- Weakening of `ReturnedDomainsMatch` along an environment prefix into a well-formed target
environment, given well-formedness of `Ξ` (providing `CtxWF` at every prefix telescope for
`TypedReads.map`).
Proof idea: induction on `h`, inverting `hΞ` at each step, using `LocalTeleWF.map`,
`LocalTeleWF.toCtxWF`, `TypedReads.map`, and `Defeq.map`. -/
theorem ReturnedDomainsMatch.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {Ξ : LocalTele ζ₀ ps.length n m} (hΞ : LocalTeleWF E₀ Ξ) {doms : List Term}
    (h : ReturnedDomainsMatch E₀ ρ₀ ps Ξ doms) :
    ReturnedDomainsMatch E₁ ρ₁ ps (localTeleMap ext.sigs Ξ) doms := by
  sorry

/-- Proof idea: transport `ρ₀.coord recName` along `hext.coord_mono`; `publicIhCoreIdx` and
`ctorPerm` are preserved by `IndBlockDecor.map`. -/
theorem OrientedRuleRhs.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {decor : IndBlockDecor E₀ η}
    {psRec : List Name} {idx : ι.SortIdx} {c : Fin (ι.allNctors idx)} {rhs : Term}
    (h : OrientedRuleRhs ρ₀ η decor psRec idx c rhs) :
    OrientedRuleRhs ρ₁ (η.map ext.sigs) (decor.map ext) psRec idx c rhs := by
  sorry

/-- Weakening of `RowMatchesE` along an environment prefix into a well-formed target environment.
Proof idea: case split on `row.kind`, applying `TypedReads.map_nil`, `HasType.map`, `Defeq.map`,
`OrientedRuleRhs.map`, and `recrHeadSpecWithPerm_map` / `publicRuleRedexPiType_map_env` /
`publicRuleSaturatedRedex_map_env`. -/
theorem RowMatchesE.map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ρ₀ : Roles E₀} {E₁ : Env ζ₁}
    {ρ₁ : Roles E₁} {ext : Env.Prefix E₀ E₁}
    (hext : Model.Roles.Extends ρ₀.toModel ρ₁.toModel ext)
    (hwf : EnvWF E₁) {row : Row} {rc : RoleCoord (ζ := ζ₀)}
    (h : RowMatchesE E₀ ρ₀ row rc) :
    RowMatchesE E₁ ρ₁ row (rc.map ext.sigs) := by
  sorry

end Leap.Statement
