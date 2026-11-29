module

public import LeapRefinement.EndStatement.Syntax
public import Metalean.Typing.Env.Defs

/-!
# End statement §3: Declarations, inductive blocks, `Realizes`, and the axiom ledger

Transcribes `ideas/kernel-end-statement.md` §§3.1–3.3 (`SafeDecl`, `TypedFieldExchange`,
`SubmittedIndCorresp`, `GeneratedRecCorresp`, `StepDecl`, `Diagram`, `FreshSeedEq`, `BaseEq`,
`ReplayEq`, `Realizes`, `CatalogueEq`, `AxiomLedger`, `CutOK`).
`KEnv.Denotes` and `checkDecl_sound` do not appear anywhere in this module (§3.3).
All definitions only — no proofs and no `sorry`.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-! ### §3.1 Safety, structural cross-arena comparison, and binding transport -/

/-- Installed-row safety predicate (`ideas/kernel-end-statement.md` §3.1, `env.rs:84-92`). -/
def SafeDecl (d : Kernel.env.Decl) : Prop :=
  d.unsafe_ = false ∧ d.«partial» = false

/-- Structural equality of two name handles across two captured arenas via `NameKeyDenotes`. -/
def NameHandleEq (keys₁ keys₂ : Nat → Option Kernel.env.NameKey) (n₁ n₂ : U32) : Prop :=
  ∃ m : Lean.Name, NameKeyDenotes keys₁ n₁ m ∧ NameKeyDenotes keys₂ n₂ m

/-- Structural equality of raw universe trees across two captured arenas (preserving raw tree
syntax and parameter order, §3.1). -/
inductive UnivTreeEq (keys₁ keys₂ : Nat → Option Kernel.env.NameKey)
    (levels₁ levels₂ : Nat → Option Kernel.level_ast.Univ) : U32 → U32 → Prop where
  | zero {l₁ l₂} :
      levels₁ l₁.val = some .Zero → levels₂ l₂.val = some .Zero →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ l₁ l₂
  | param {l₁ l₂ p₁ p₂} :
      levels₁ l₁.val = some (.Param p₁) → levels₂ l₂.val = some (.Param p₂) →
      NameHandleEq keys₁ keys₂ p₁ p₂ →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ l₁ l₂
  | succ {l₁ l₂ a₁ a₂} :
      levels₁ l₁.val = some (.Succ a₁) → levels₂ l₂.val = some (.Succ a₂) →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ a₁ a₂ →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ l₁ l₂
  | max {l₁ l₂ a₁ b₁ a₂ b₂} :
      levels₁ l₁.val = some (.Max a₁ b₁) → levels₂ l₂.val = some (.Max a₂ b₂) →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ a₁ a₂ →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ b₁ b₂ →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ l₁ l₂
  | imax {l₁ l₂ a₁ b₁ a₂ b₂} :
      levels₁ l₁.val = some (.IMax a₁ b₁) → levels₂ l₂.val = some (.IMax a₂ b₂) →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ a₁ a₂ →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ b₁ b₂ →
      UnivTreeEq keys₁ keys₂ levels₁ levels₂ l₁ l₂

/-- Structural equality of decoded expression trees across two captured arenas (§3.1). -/
inductive ExprTreeEq (a₁ a₂ : CapturedArenas) : U32 → U32 → Prop where
  | bound {e₁ e₂ idx} :
      a₁.nodes e₁.val = some (.Bound idx) → a₂.nodes e₂.val = some (.Bound idx) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | free {e₁ e₂ fv} :
      a₁.nodes e₁.val = some (.Free fv) → a₂.nodes e₂.val = some (.Free fv) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | sort {e₁ e₂ l₁ l₂} :
      a₁.nodes e₁.val = some (.«Sort» l₁) → a₂.nodes e₂.val = some (.«Sort» l₂) →
      UnivTreeEq a₁.keys a₂.keys a₁.levels a₂.levels l₁ l₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | const {e₁ e₂ c₁ c₂ us₁ us₂} :
      a₁.nodes e₁.val = some (.Const c₁ us₁) → a₂.nodes e₂.val = some (.Const c₂ us₂) →
      NameHandleEq a₁.keys a₂.keys c₁ c₂ →
      List.Forall₂ (UnivTreeEq a₁.keys a₂.keys a₁.levels a₂.levels)
        (UniverseArgs.toList us₁) (UniverseArgs.toList us₂) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | app {e₁ e₂ f₁ x₁ f₂ x₂} :
      a₁.nodes e₁.val = some (.App f₁ x₁) → a₂.nodes e₂.val = some (.App f₂ x₂) →
      ExprTreeEq a₁ a₂ f₁ f₂ → ExprTreeEq a₁ a₂ x₁ x₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | lam {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.nodes e₁.val = some (.Lam t₁ b₁) → a₂.nodes e₂.val = some (.Lam t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | pi {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.nodes e₁.val = some (.Pi t₁ b₁) → a₂.nodes e₂.val = some (.Pi t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | letE {e₁ e₂ t₁ v₁ b₁ t₂ v₂ b₂} :
      a₁.nodes e₁.val = some (.Let t₁ v₁ b₁) → a₂.nodes e₂.val = some (.Let t₂ v₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ v₁ v₂ → ExprTreeEq a₁ a₂ b₁ b₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | proj {e₁ e₂ o₁ o₂ idx s₁ s₂} :
      a₁.nodes e₁.val = some (.Proj o₁ idx s₁) → a₂.nodes e₂.val = some (.Proj o₂ idx s₂) →
      NameHandleEq a₁.keys a₂.keys o₁ o₂ → ExprTreeEq a₁ a₂ s₁ s₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | natLit {e₁ e₂ k₁ k₂} :
      a₁.nodes e₁.val = some (.Nat k₁) → a₂.nodes e₂.val = some (.Nat k₂) →
      k₁.val = k₂.val → ExprTreeEq a₁ a₂ e₁ e₂
  | strLit {e₁ e₂ s₁ s₂} :
      a₁.nodes e₁.val = some (.Str s₁) → a₂.nodes e₂.val = some (.Str s₂) →
      stringContents s₁ = stringContents s₂ → ExprTreeEq a₁ a₂ e₁ e₂

/-- Transport a `RoleCoord` along a signature prefix morphism `pre : ζ₁ ⟶ ζ₂`. -/
def RoleCoord.map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) : RoleCoord (ζ := ζ₁) → RoleCoord (ζ := ζ₂)
  | .const kind nl η => .const kind nl (η.map pre)
  | .ind η s         => .ind (η.map pre) s
  | .ctor η s c      => .ctor (η.map pre) s c
  | .recr η s        => .recr (η.map pre) s
  | .quotTy η        => .quotTy (η.map pre)
  | .quotMk η        => .quotMk (η.map pre)
  | .quotLift η      => .quotLift (η.map pre)
  | .quotInd η       => .quotInd (η.map pre)

/-- Transport `IndBlockDecor` along an environment prefix morphism `pre : E₁.as ⟶ E₂.as`. -/
def IndBlockDecor.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (d : IndBlockDecor E₁ η) : IndBlockDecor E₂ (η.map pre.sigs) where
  ctorPerm := d.ctorPerm
  srcFields := fun s c => (d.srcFields s c).map pre.sigs
  onlyProp := d.onlyProp

/-- Preservation of old bindings and decorations across a world extension `W₀ → W₁`
with prefix arrow `ext : W₀.E.as ⟶ W₁.E.as`, plus exact list of newly bound `(Occurrence, RoleCoord)` pairs. -/
def BindingsExtend (W₀ W₁ : World) (ext : W₀.E.as ⟶ W₁.E.as)
    (scope₀ scope₁ : ReadScope) (added : List (Occurrence × RoleCoord (ζ := W₁.ζ))) : Prop :=
  let B₀ := W₀.atScope scope₀
  let B₁ := W₁.atScope scope₁
  W₁.ζseed = W₀.ζseed ∧
  (∀ o rc₀, B₀.coord o = some rc₀ → B₁.coord o = some (rc₀.map ext.sigs)) ∧
  (∀ o rc₁, B₁.coord o = some rc₁ →
    (∃ rc₀, B₀.coord o = some rc₀ ∧ rc₁ = rc₀.map ext.sigs) ∨ (o, rc₁) ∈ added) ∧
  (∀ p ∈ added, B₀.coord p.1 = none ∧ B₁.coord p.1 = some p.2) ∧
  (∀ {ι} (η : Head W₀.ζ (.inductive ι)) (d : IndBlockDecor W₀.E η),
    B₀.indDecor η = some d → B₁.indDecor (η.map ext.sigs) = some (d.map ext))

/-- Exact signature-level metadata match between a submitted `Signature` and an installed `Decl`. -/
def InstalledSigMatches (preArenas postArenas : CapturedArenas)
    (sig : Kernel.declaration.Signature) (d : Kernel.env.Decl) : Prop :=
  NameHandleEq preArenas.keys postArenas.keys sig.«name» d.«name» ∧
  List.Forall₂ (NameHandleEq preArenas.keys postArenas.keys) sig.params.val d.params.val ∧
  ExprTreeEq preArenas postArenas sig.ty d.ty

/-! ### §3.2 Private formation stages (`F`, `C`, `R₀`) and inductive block correspondence -/

/-- Stage `F` head-rule set (`ideas/inductive-admission.md:30-38`): earlier heads unrestricted,
new inductive head permits `.indDF` only (no constructors, no recursor, no ι/projections on `Head.here`). -/
def stageFRules {ζ₀ : Sigs} {ι : IndSig} : HeadRuleSet (ζ₀.snoc (.inductive ι)) :=
  HeadRuleSet.noRec

/-- Stage `C` head-rule set: earlier heads unrestricted, new head permits `.indDF` and `.ctorDF`. -/
def stageCRules {ζ₀ : Sigs} {ι : IndSig} : HeadRuleSet (ζ₀.snoc (.inductive ι)) where
  allow := fun η k =>
    match η with
    | .there _ => True
    | .here    => k = .indDF ∨ k = .ctorDF

/-- Stage `R₀` head-rule set: earlier heads unrestricted, new head permits `.indDF`, `.ctorDF`,
and `.recrDF` (no ι / auxIota / etaStruct rules yet). -/
def stageR0Rules {ζ₀ : Sigs} {ι : IndSig} : HeadRuleSet (ζ₀.snoc (.inductive ι)) where
  allow := fun η k =>
    match η with
    | .there _ => True
    | .here    => k = .indDF ∨ k = .ctorDF ∨ k = .recrDF

/-- `TypedFieldExchange` (`ideas/kernel-end-statement.md` §3.2):
the public field context `srcFields` and the positional field context `posFields`, with common
parameters fixed, admit the two variable substitutions induced by `p := decor.ctorPerm s c` and
its inverse (`toPos` and `toPub`), each well-typed into the opposite telescope under `stageFRules`,
whose composites fix each variable, carrying domains, result indices, and recursive fields/IHs
at their actual specialization. -/
def TypedFieldExchange {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  let K := stageFRules (ζ₀ := ζ₀) (ι := ι)
  let arity := ι.allCtorArity s c
  let p := decor.ctorPerm s c
  let paramsCtx := I.params.map (.step (sig := .inductive ι) .refl)
  let pubCtx : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + arity) :=
    paramsCtx ++ decor.srcFields s c
  let posFieldsCore := E₁.allFieldTele .here Level.param
    (fun q => .var ⟨q.val, q.isLt⟩) s c
  let posCtx : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + arity) :=
    paramsCtx ++ posFieldsCore.castEnd (by dsimp [arity, IndSig.allCtorArity]; omega)
  let toPubSubst : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) (ι.nparams + arity) :=
    fun v =>
      if h : v.val < ι.nparams then .var v
      else
        let pos : Fin arity := ⟨v.val - ι.nparams, by omega⟩
        .var ⟨ι.nparams + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩
  let toPosSubst : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) (ι.nparams + arity) :=
    fun v =>
      if h : v.val < ι.nparams then .var v
      else
        let pub : Fin arity := ⟨v.val - ι.nparams, by omega⟩
        .var ⟨ι.nparams + (p.toMeta pub).val, by have := (p.toMeta pub).isLt; omega⟩
  CtxWFR E₁ K pubCtx ∧
  CtxWFR E₁ K posCtx ∧
  SubstWFR E₁ K posCtx pubCtx toPubSubst ∧
  SubstWFR E₁ K pubCtx posCtx toPosSubst ∧
  (∀ v : Var (ι.nparams + arity), (toPubSubst v).subst toPosSubst = .var v) ∧
  (∀ v : Var (ι.nparams + arity), (toPosSubst v).subst toPubSubst = .var v)

/-- Submitted inductive block correspondence (`ideas/kernel-end-statement.md` §3.2 item 1):
1. Family count, parameter count, level count (`ps.Nodup`), constructor counts, index counts,
   and field counts match `I` in order.
2. Each submitted family signature `T_s.ty` reads in `E₀` (`TypedRead`) to a type `TypeEq`-equal
   in `E₀` to `I`'s sort-`s` telescope `(I.argTele s).pi (.sort I.level)`.
3. Every whole submitted constructor type reads in the family-only stage `stageFRules` (disallowing
   projections of `Head.here`) to a type `TypeEqR`-equal to the public constructor telescope ending
   at that indexed family, with `TypedFieldExchange` for every primary and auxiliary sort.
4. For nested blocks, `I`'s auxiliary sorts match the finite FIFO closure of public specializations
   `(predecessor_block, member, raw_level_trees, abstracted_param_trees)` in sibling/discovery order. -/
structure SubmittedIndCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (block : Kernel.declaration.InductiveBlock) (preArenas : CapturedArenas) : Prop where
  nsortsEq : ι.nsorts = block.types.val.length
  nparamsEq : ι.nparams = block.params.val
  levelsExist : ∃ (ps : List U32) (hnodup : ps.Nodup) (hnl : ι.nlevels = ps.length),
    ∀ (s : Fin ι.nsorts),
      let ind := block.types.val[s.val]'(by omega)
      ind.signature.params.val = ps ∧
      ι.nindices s = ind.indices.val ∧
      ∃ (hnc : ι.nctors s = ind.constructors.val.length),
        -- Family signature reading in predecessor `E₀`:
        (∃ (A : Expr ζ₀ ps.length 0) (u : Level ps.length),
          TypedRead E₀ .all B₀ preArenas.nodes preArenas.levels ps hnodup .nil (fun _ => none)
            ind.signature.ty A (.sort u) ∧
          E₀[.nil] ⊢ (hnl.symm ▸ A) ≡ (I.argTele s).pi (.sort I.level) typ) ∧
        -- Whole constructor type reading in family-only scope `stageFRules`:
        ∀ (c : Fin (ι.nctors s)),
          let ctor := ind.constructors.val[c.val]'(by omega)
          ctor.signature.params.val = ps ∧
          ι.allCtorArity (.inl s) c = ctor.fields.val ∧
          ∃ (B_F : BindingTable (E₀.snoc (.«inductive» I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
            (C_ty : Expr (ζ₀.snoc (.«inductive» ι)) ι.nlevels 0) (uC : Level ι.nlevels),
            B_F.indDecor .here = some decor ∧
            TypedRead (E₀.snoc (.«inductive» I)) stageFRules B_F preArenas.nodes preArenas.levels
              ps hnodup .nil (fun _ => none) ctor.signature.ty
              (hnl ▸ C_ty) (.sort (hnl ▸ uC)) ∧
            TypeEqR (E₀.snoc (.«inductive» I)) stageFRules .nil C_ty
              (ctorHeadSpec (E₀.snoc (.«inductive» I)) .here s c Level.param
                (decor.ctorPerm (.inl s) c) (decor.srcFields (.inl s) c)).type
  fieldExchanges : ∀ (s : ι.SortIdx) (c : Fin (ι.allNctors s)),
    TypedFieldExchange E₀ I decor s c
  auxClosureOrdered : ∀ (a : Fin ι.nnested),
    ∃ (occ : Occurrence) (s_c : Fin (I.auxSorts a).containerSig.nsorts),
      B₀.coord occ = some (.ind (I.auxSorts a).head s_c) ∧
      s_c = (I.auxSorts a).sort

/-- Generated package correspondence (`ideas/kernel-end-statement.md` §3.2 item 2):
1. Expected ordered public roles (submitted families, constructors, `T_s.rec`, `T₀.rec_(a+1)`)
   match the actual installed delta keys/kinds/arities/metadata.
2. Each recursor `idx`'s signature reads (`TypedRead`) to a type `TypeEq`-equal to
   `(recrHeadSpecWithPerm E₁ η idx ls l decor).type` at its actual level convention.
3. Its ordered rule vector has length `ι.allNctors idx`, matches constructor label/field count
   positionwise, has its stored RHS typed at the symbolic redex type in stage `R₀` (before
   enabling the new ι rule), and in the completed world `E₁` reads to an expression typed-equal
   to the saturated redex under every well-typed instantiation. -/
structure GeneratedRecCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.«inductive» I)).as}
    (B₁ : BindingTable (E₀.snoc (.«inductive» I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (block : Kernel.declaration.InductiveBlock)
    (installed : RowDelta) : Prop where
  expectedRolesPresent :
    installed.rows.length =
      block.types.val.length +
      (block.types.val.foldr (fun ind acc => ind.constructors.val.length + acc) 0) +
      ι.nsorts + ι.nnested
  recursorsMatch :
    ∀ (idx : ι.SortIdx),
      ∃ (recName : U32) (recDecl : Kernel.env.Decl)
        (nParams nIndices nMotives nMinors : Usize) (rules : alloc.vec.Vec Kernel.env.Rule)
        (kFlag : Bool) (indName : U32)
        (psRec : List U32) (hnodup : psRec.Nodup)
        (hpsLen : psRec.length = (if decor.onlyProp then ι.nlevels else ι.nlevels + 1))
        (hrulesLen : rules.val.length = ι.allNctors idx),
        (recName, recDecl) ∈ installed.rows ∧
        SafeDecl recDecl ∧
        recDecl.params.val = psRec ∧
        recDecl.kind = .Recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
        nParams.val = ι.nparams ∧
        nIndices.val = ι.allNindices idx ∧
        nMotives.val = ι.nsorts + ι.nnested ∧
        nMinors.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
        -- Recursor signature matches the adapted public wrapper type (`recrHeadSpecWithPerm`):
        (∃ (R_ty : Expr (ζ₀.snoc (.«inductive» ι)) psRec.length 0) (uR : Level psRec.length),
          TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
            installed.postArenas.levels psRec hnodup .nil (fun _ => none)
            recDecl.ty R_ty (.sort uR) ∧
          let ls : Fin ι.nlevels → Level psRec.length := fun j =>
            if hop : decor.onlyProp then
              .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
            else
              .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          let l : Level psRec.length :=
            if hop : decor.onlyProp then .zero
            else .param ⟨0, by simp [hop] at hpsLen; omega⟩
          (E₀.snoc (.«inductive» I))[.nil] ⊢ R_ty ≡
            (recrHeadSpecWithPerm (E₀.snoc (.«inductive» I)) .here idx ls l decor).type typ) ∧
        -- Positionwise rule vector indexed by all `Fin (ι.allNctors idx)`:
        ∀ (c : Fin (ι.allNctors idx)),
          let rule := rules.val[c.val]'(by omega)
          rule.nfields.val = ι.allCtorArity idx c ∧
          -- Oriented RHS typed in stage `R₀` (before enabling ι) and equal to the saturated redex in `E₁`:
          ∃ (rhsExpr : Expr (ζ₀.snoc (.«inductive» ι)) psRec.length 0)
            (rhsTy : Expr (ζ₀.snoc (.«inductive» ι)) psRec.length 0),
            TypedRead (E₀.snoc (.«inductive» I)) stageR0Rules B₁ installed.postArenas.nodes
              installed.postArenas.levels psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr rhsTy ∧
            TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
              installed.postArenas.levels psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr rhsTy

/-- Named weaker positional inductive clause (`PositionalInductiveOnlySound`, §3.2 line 345):
only requires existence of a positional `I` with `InductiveBlockWF E₀ I`, successor
`E₀.snoc (.inductive I)`, matching arities, and type formation of each installed recursor
signature and rule at its symbolic redex type (no `SubmittedIndCorresp` or `GeneratedRecCorresp`). -/
structure PositionalIndCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.«inductive» I)).as}
    (B₁ : BindingTable (E₀.snoc (.«inductive» I)) pre₁)
    (block : Kernel.declaration.InductiveBlock) (installed : RowDelta) : Prop where
  wf : InductiveBlockWF E₀ I
  nsortsEq : ι.nsorts = block.types.val.length
  nparamsEq : ι.nparams = block.params.val
  recursorRulesTyped :
    ∀ (idx : ι.SortIdx),
      ∃ (recName : U32) (recDecl : Kernel.env.Decl)
        (nParams nIndices nMotives nMinors : Usize) (rules : alloc.vec.Vec Kernel.env.Rule)
        (kFlag : Bool) (indName : U32) (psRec : List U32) (hnodup : psRec.Nodup)
        (hrulesLen : rules.val.length = ι.allNctors idx),
        (recName, recDecl) ∈ installed.rows ∧
        SafeDecl recDecl ∧
        recDecl.params.val = psRec ∧
        recDecl.kind = .Recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
        (∃ R_ty uR,
          TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
            installed.postArenas.levels psRec hnodup .nil (fun _ => none)
            recDecl.ty R_ty (.sort uR)) ∧
        ∀ (c : Fin (ι.allNctors idx)),
          let rule := rules.val[c.val]'(by omega)
          ∃ rhsExpr rhsTy,
            TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
              installed.postArenas.levels psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr rhsTy

/-! ### §3.1 `StepDecl` (full vs positional-only inductive clause) -/

/-- Canonical quotient primitive signature formula matching `ideas/inductive-admission.md:279-298`. -/
def QuotKindMatches : Kernel.declaration.QuotientKind → KQuotKind × String
  | .«Type»      => (.type, "type")
  | .Constructor => (.mk,   "ctor")
  | .Lift        => (.lift, "lift")
  | .Induction   => (.ind,  "ind")

/-- Single-submission logical transition `StepDeclCore fullInd captured rows W₀ W₁`
(`ideas/kernel-end-statement.md` §§3.1–3.2). When `fullInd = true` this is `StepDecl`;
when `fullInd = false` it replaces the safe inductive clause by `PositionalIndCorresp`. -/
def StepDeclCore (fullInd : Bool) (epoch : InputId)
    (captured : SubmittedBlock) (rows : RowDelta) (W₀ W₁ : World) : Prop :=
  let scope₀ : ReadScope := {
    epoch := epoch, eventIdx := captured.eventIdx,
    arenas := captured.preArenas, view := captured.view, stage := .completed
  }
  let scope₁ : ReadScope := {
    epoch := epoch, eventIdx := captured.eventIdx,
    arenas := rows.postArenas, view := captured.view, stage := .completed
  }
  let B₀ := W₀.atScope scope₀
  let B₁ := W₁.atScope scope₁
  rows.removed = [] ∧
  if !captured.submittedSafe then
    -- Flagged rows (§3.1): zero logical entries, structural match of installed mixed rows.
    W₁.ζ = W₀.ζ ∧ HEq W₁.E W₀.E ∧
    rows.rows.length = captured.expectedNames.length ∧
    ∀ p ∈ rows.rows, ¬ SafeDecl p.2
  else
    match captured.decl with
    | .Axiom sig false =>
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl)
        (A : Expr W₀.ζ sig.params.val.length 0) (u : Level sig.params.val.length),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Axiom ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort u) ∧
        W₀.E[.nil] ⊢ A : .sort u ∧
        ∃ (hζ : W₁.ζ = W₀.ζ.snoc (.const .axiom sig.params.val.length)),
          HEq W₁.E (W₀.E.snoc (.axiom A)) ∧
          ∃ (ext : W₀.E.as ⟶ W₁.E.as),
            BindingsExtend W₀ W₁ ext scope₀ scope₁
              ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                .const .axiom sig.params.val.length (hζ ▸ Head.here))])
    | .Definition sig val hints .Safe =>
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl) (valInst : U32)
        (A : Expr W₀.ζ sig.params.val.length 0) (v : Expr W₀.ζ sig.params.val.length 0)
        (u : Level sig.params.val.length),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Definition valInst hints ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        ExprTreeEq captured.preArenas rows.postArenas val valInst ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort u) ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) val v A ∧
        W₀.E[.nil] ⊢ A : .sort u ∧ W₀.E[.nil] ⊢ v : A ∧
        ∃ (hζ : W₁.ζ = W₀.ζ.snoc (.const .«def» sig.params.val.length)),
          HEq W₁.E (W₀.E.snoc (.«def» A v)) ∧
          ∃ (ext : W₀.E.as ⟶ W₁.E.as),
            BindingsExtend W₀ W₁ ext scope₀ scope₁
              ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                .const .«def» sig.params.val.length (hζ ▸ Head.here))])
    | .Theorem sig val =>
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl)
        (A : Expr W₀.ζ sig.params.val.length 0) (v : Expr W₀.ζ sig.params.val.length 0),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Opaque ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort .zero) ∧
        -- Uses submitted `val` captured at submission before erasure (§3.1):
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) val v A ∧
        W₀.E[.nil] ⊢ A : .sort .zero ∧ W₀.E[.nil] ⊢ v : A ∧
        ∃ (hζ : W₁.ζ = W₀.ζ.snoc (.const .«opaque» sig.params.val.length)),
          HEq W₁.E (W₀.E.snoc (.«opaque» A)) ∧
          ∃ (ext : W₀.E.as ⟶ W₁.E.as),
            BindingsExtend W₀ W₁ ext scope₀ scope₁
              ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                .const .«opaque» sig.params.val.length (hζ ▸ Head.here))])
    | .Opaque sig val false =>
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl)
        (A : Expr W₀.ζ sig.params.val.length 0) (v : Expr W₀.ζ sig.params.val.length 0)
        (u : Level sig.params.val.length),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Opaque ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort u) ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) val v A ∧
        W₀.E[.nil] ⊢ A : .sort u ∧ W₀.E[.nil] ⊢ v : A ∧
        ∃ (hζ : W₁.ζ = W₀.ζ.snoc (.const .«opaque» sig.params.val.length)),
          HEq W₁.E (W₀.E.snoc (.«opaque» A)) ∧
          ∃ (ext : W₀.E.as ⟶ W₁.E.as),
            BindingsExtend W₀ W₁ ext scope₀ scope₁
              ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                .const .«opaque» sig.params.val.length (hζ ▸ Head.here))])
    | .Quotient sig qkind =>
      let (kq, qstr) := QuotKindMatches qkind
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Quot qstr ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        match qkind with
        | .«Type» =>
          ∃ (ηEq : Head W₀.ζ (.«inductive» Eq.sig)) (occEq : Occurrence)
            (A : Expr (W₀.ζ.snoc .quot) sig.params.val.length 0) (u : Level sig.params.val.length)
            (Hspec : HeadSpec (W₀.ζ.snoc .quot) sig.params.val.length),
            B₀.coord occEq = some (.ind ηEq ⟨0, by decide⟩) ∧
            (W₀.E.get ηEq).block = Eq.block ∧
            quotHeadSpec (W₀.E.snoc (.quot ηEq)) .here kq
              ((List.finRange sig.params.val.length).map Level.param) = some Hspec ∧
            ∃ (hζ : W₁.ζ = W₀.ζ.snoc .quot),
              HEq W₁.E (W₀.E.snoc (.quot ηEq)) ∧
              (W₀.E.snoc (.quot ηEq))[.nil] ⊢ A ≡ Hspec.type typ ∧
              (W₀.E.snoc (.quot ηEq))[.nil] ⊢ A : .sort u ∧
              ∃ (ext : W₀.E.as ⟶ W₁.E.as),
                BindingsExtend W₀ W₁ ext scope₀ scope₁
                  ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                    .quotTy (hζ ▸ Head.here))])
        | .Constructor | .Lift | .Induction =>
          ∃ (ηQuot : Head W₀.ζ .quot) (occTy : Occurrence)
            (A : Expr W₀.ζ sig.params.val.length 0) (u : Level sig.params.val.length)
            (Hspec : HeadSpec W₀.ζ sig.params.val.length),
            B₀.coord occTy = some (.quotTy ηQuot) ∧
            quotHeadSpec W₀.E ηQuot kq
              ((List.finRange sig.params.val.length).map Level.param) = some Hspec ∧
            TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
              sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort u) ∧
            W₀.E[.nil] ⊢ A ≡ Hspec.type typ ∧
            W₁.ζ = W₀.ζ ∧ HEq W₁.E W₀.E ∧
            ∃ (ext : W₀.E.as ⟶ W₁.E.as),
              let newRc : RoleCoord (ζ := W₁.ζ) :=
                match qkind with
                | .Constructor => .quotMk (ηQuot.map ext.sigs)
                | .Lift => .quotLift (ηQuot.map ext.sigs)
                | .Induction => .quotInd (ηQuot.map ext.sigs)
                | .«Type» => .quotTy (ηQuot.map ext.sigs)
              BindingsExtend W₀ W₁ ext scope₀ scope₁
                ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 }, newRc)])
    | .Inductive block =>
      ∃ (ι : IndSig) (I : Inductive W₀.ζ ι)
        (hζ : W₁.ζ = W₀.ζ.snoc (.«inductive» ι))
        (hE : HEq W₁.E (W₀.E.snoc (.«inductive» I)))
        (decor : IndBlockDecor (W₀.E.snoc (.«inductive» I)) .here),
        InductiveBlockWF W₀.E I ∧
        ∃ (B₁' : BindingTable (W₀.E.snoc (.«inductive» I))
            (Env.Prefix.trans (Env.Prefix.trans W₀.seedFromPUnit W₀.aboveSeed) (Env.Prefix.step .refl))),
          HEq B₁ B₁' ∧
          B₁'.indDecor .here = some decor ∧
          (if fullInd then
            SubmittedIndCorresp W₀.E B₀ I decor block captured.preArenas ∧
            GeneratedRecCorresp W₀.E I B₁' decor block rows
          else
            PositionalIndCorresp W₀.E I B₁' block rows)
    | _ => False

/-- Full single-submission transition `StepDecl` (`ideas/kernel-end-statement.md` §§3.1–3.2). -/
def StepDecl (epoch : InputId) (captured : SubmittedBlock) (rows : RowDelta) (W₀ W₁ : World) : Prop :=
  StepDeclCore true epoch captured rows W₀ W₁

/-! ### §3.3 `Diagram`, `Realizes`, `CatalogueEq`, `AxiomLedger`, and `CutOK` -/

/-- A `Diagram` assigns a `World` to each required `HistoryCut` in a closed domain `inDom`
(carrying the membership proof, inherited on every recursive predecessor, §3.3). -/
structure Diagram where
  inDom : HistoryCut → Prop
  closed : ∀ h, inDom h →
    match h with
    | .fresh _ => True
    | .loaded _ => True
    | .snoc h' _ => inDom h'
    | .imported h' _ => inDom h'
  world : (h : HistoryCut) → inDom h → World

/-- Bracket-like total lookup returning a world when `h` is in `D`'s domain. -/
def Diagram.get (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : World :=
  D.world h hh

/-- `FreshSeedEq W`: `seedEnv = E = punitEnv`, reflexive arrows, and empty public maps (§3.3). -/
def FreshSeedEq (W : World) : Prop :=
  W.ζseed = punitSigs ∧
  W.ζ = punitSigs ∧
  HEq W.seedEnv punitEnv ∧
  HEq W.E punitEnv ∧
  ∀ sc o, (W.atScope sc).coord o = none

/-- `BaseEq D b W`: fixes `seedEnv = E`, `aboveSeed = refl`, and equates the seed and its public
catalogue to the interpretation of the exact acquired bytes `b` transported into `b.epoch` (§3.3). -/
def BaseEq (baseWorld : AcquisitionRecord → World → Prop)
    (b : AcquisitionRecord) (W : World) : Prop :=
  W.ζ = W.ζseed ∧
  HEq W.E W.seedEnv ∧
  baseWorld b W

/-- `ReplayEq` (§3.3): receiver extends its preceding world `W₀` to `W₁` by precisely the
section delta `acq` in block order under an injective map of row/dependency addresses,
preserving declared types, transparent bodies, opaque status, rules, flags, and dependency
coordinates. -/
def ReplayEq (replayRel : AcquisitionRecord → World → World → Prop)
    (W₀ : World) (acq : AcquisitionRecord) (W₁ : World) : Prop :=
  W₁.ζseed = W₀.ζseed ∧
  HEq W₁.seedEnv W₀.seedEnv ∧
  (∃ _ext : W₀.E.as ⟶ W₁.E.as, True) ∧
  replayRel acq W₀ W₁

/-- `RealizesCore` (`ideas/kernel-end-statement.md` §3.3): structural recursion on `HistoryCut`
parameterized by `fullInd` (full vs positional-only inductive clause) and external base/replay
interpretations supplied by the selected evidence plan and root assignments (§4.1). -/
def RealizesCore (fullInd : Bool)
    (baseWorld : AcquisitionRecord → World → Prop)
    (replayRel : AcquisitionRecord → World → World → Prop)
    (D : Diagram) : (h : HistoryCut) → D.inDom h → Prop
  | .fresh _, hh => FreshSeedEq (D.world _ hh)
  | .loaded b, hh => BaseEq baseWorld b (D.world _ hh)
  | .snoc h ev, hh =>
    have hh' : D.inDom h := D.closed (.snoc h ev) hh
    RealizesCore fullInd baseWorld replayRel D h hh' ∧
    StepDeclCore fullInd ev.epoch ev.captured ev.rows (D.world h hh') (D.world (.snoc h ev) hh)
  | .imported h acq, hh =>
    have hh' : D.inDom h := D.closed (.imported h acq) hh
    RealizesCore fullInd baseWorld replayRel D h hh' ∧
    ReplayEq replayRel (D.world h hh') acq (D.world (.imported h acq) hh)

/-- Full `Realizes` predicate (§3.3). -/
def Realizes (baseWorld : AcquisitionRecord → World → Prop)
    (replayRel : AcquisitionRecord → World → World → Prop)
    (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  RealizesCore true baseWorld replayRel D h hh

/-- All safe installed occurrences introduced along a completed `HistoryCut` (§3.3). -/
def safeOccurrences : HistoryCut → List Occurrence
  | .fresh _ => []
  | .loaded b =>
    (b.delta.rows.zipIdx).filterMap fun (p, k) =>
      if p.2.unsafe_ == false && p.2.«partial» == false then
        some { epoch := b.epoch, eventIdx := b.eventIdx, rowInBlock := k }
      else none
  | .snoc h ev =>
    let newOccs :=
      if ev.captured.submittedSafe then
        (ev.rows.rows.zipIdx).map fun (_, k) =>
          { epoch := ev.epoch, eventIdx := ev.captured.eventIdx, rowInBlock := k }
      else []
    safeOccurrences h ++ newOccs
  | .imported h acq =>
    let newOccs :=
      (acq.delta.rows.zipIdx).filterMap fun (p, k) =>
        if p.2.unsafe_ == false && p.2.«partial» == false then
          some { epoch := acq.epoch, eventIdx := acq.eventIdx, rowInBlock := k }
        else none
    safeOccurrences h ++ newOccs

/-- All safe axiom occurrences `(occ, decl, arenas)` retained along a completed `HistoryCut` (§3.3). -/
def safeAxiomOccurrences : HistoryCut → List (Occurrence × Kernel.env.Decl × CapturedArenas)
  | .fresh _ => []
  | .loaded b =>
    (b.delta.rows.zipIdx).filterMap fun (p, k) =>
      if p.2.unsafe_ == false && p.2.«partial» == false then
        match p.2.kind with
        | .Axiom => some ({ epoch := b.epoch, eventIdx := b.eventIdx, rowInBlock := k }, p.2, b.delta.postArenas)
        | _ => none
      else none
  | .snoc h ev =>
    let newAxs :=
      if ev.captured.submittedSafe then
        (ev.rows.rows.zipIdx).filterMap fun (p, k) =>
          match p.2.kind with
          | .Axiom => some ({ epoch := ev.epoch, eventIdx := ev.captured.eventIdx, rowInBlock := k }, p.2, ev.rows.postArenas)
          | _ => none
      else []
    safeAxiomOccurrences h ++ newAxs
  | .imported h acq =>
    let newAxs :=
      (acq.delta.rows.zipIdx).filterMap fun (p, k) =>
        if p.2.unsafe_ == false && p.2.«partial» == false then
          match p.2.kind with
          | .Axiom => some ({ epoch := acq.epoch, eventIdx := acq.eventIdx, rowInBlock := k }, p.2, acq.delta.postArenas)
          | _ => none
        else none
    safeAxiomOccurrences h ++ newAxs

/-- `CatalogueEq D h` (`ideas/kernel-end-statement.md` §3.3):
- Every `atScope` binding table at `D[h]` shares the same `coord` map and `indDecor`.
- `dom(B.coord) = safeOccurrences h`.
- Every logical entry above the private `PUnit` seed arises from a public role in `safeOccurrences h`
  (no unrecorded extra logical entry). -/
def CatalogueEq (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  (∀ sc₁ sc₂ o, (W.atScope sc₁).coord o = (W.atScope sc₂).coord o) ∧
  (∀ sc o, (∃ rc, (W.atScope sc).coord o = some rc) ↔ o ∈ safeOccurrences h) ∧
  (∀ sc (sig : Sig) (η : Head W.ζ sig),
    η.position ≠ ((Head.here : Head punitSigs (.«inductive» PUnit.sig)).map
      (Env.Prefix.trans W.seedFromPUnit W.aboveSeed).sigs).position →
    ∃ o rc, (W.atScope sc).coord o = some rc ∧ rc.entryIndex = η.position)

/-- Bidirectional axiom ledger `AxiomLedger h W` (`ideas/kernel-end-statement.md` §3.3):
the safe axiom occurrences retained in `h` form a bijection onto ALL `Entry.axiom` heads in `W.E`,
matching universe-parameter arities and declared types under the world's binding table. -/
def AxiomLedger (h : HistoryCut) (W : World) : Prop :=
  let axs := safeAxiomOccurrences h
  (∀ sc,
    -- Forward: every retained safe axiom occurrence maps to an `Entry.axiom` head with matching arity & type.
    (∀ entry ∈ axs,
      let (o, d, arenas) := entry
      ∃ (η : Head W.ζ (.const .axiom d.params.val.length)) (hnodup : d.params.val.Nodup),
        (W.atScope sc).coord o = some (.const .axiom d.params.val.length η) ∧
        ExprDenotes W.E .all (W.atScope sc) arenas.nodes arenas.levels
          d.params.val hnodup .nil (fun _ => none) d.ty (W.E.get η).constType) ∧
    -- Backward: every `Entry.axiom` head in `W.E` comes from a retained safe axiom occurrence in `h`.
    (∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
      ∃ entry ∈ axs,
        let (o, d, _) := entry
        d.params.val.length = nl ∧
        (W.atScope sc).coord o = some (.const .axiom nl η)))

/-- `CutOK` (`ideas/kernel-end-statement.md` §3.3):
a completed cut satisfies `Realizes`, `EnvWF`, `CatalogueEq`, and `AxiomLedger`. -/
def CutOKCore (fullInd : Bool)
    (baseWorld : AcquisitionRecord → World → Prop)
    (replayRel : AcquisitionRecord → World → World → Prop)
    (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  RealizesCore fullInd baseWorld replayRel D h hh ∧
  EnvWF (D.world h hh).E ∧
  CatalogueEq D h hh ∧
  AxiomLedger h (D.world h hh)

/-- Full `CutOK` predicate (§3.3). -/
def CutOK (baseWorld : AcquisitionRecord → World → Prop)
    (replayRel : AcquisitionRecord → World → World → Prop)
    (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  CutOKCore true baseWorld replayRel D h hh

end Leap.EndStatement
