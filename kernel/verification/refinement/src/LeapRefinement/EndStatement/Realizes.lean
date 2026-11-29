module

public import LeapRefinement.EndStatement.Syntax

/-!
# End Statement §3: Declarations, Inductive Blocks, `Realizes`, `CatalogueEq`, and `AxiomLedger`

Transcribes `ideas/kernel-end-statement.md` §§3.1–3.3 for M1–M3 (`HistoryCut` has `.fresh`
and `.snoc` only; M4 `.loaded`/`.imported` cuts and `BaseEq`/`ReplayEq` are deferred until
M4 enters Lean).

Repairs included here (Batch B):
- Item 2: `ScopeResolveEq` ties `BindingTable.resolve` and `BindingTable.support` to physical
  `NameKeyDenotes` placements in `cutNamedRows h`; `BindingsExtend` enforces seed identity,
  `aboveSeed` prefix composition, and all-scope `coord`/`indDecor` preservation; `CatalogueEq`
  enforces scope invariance of both `coord` and `indDecor`, `ScopeResolveEq`, and full per-role
  surjectivity above private `PUnit`; `FreshSeedEq` clears `coord`, `resolve`, `support`, and
  `indDecor`.
- Item 6: removes existential `baseWorld`/`replayRel` parameters from `RealizesCore`/`CutOKCore`.
- Item 8 (core): `AxiomLedger` reads each safe axiom's type at its introducing predecessor world
  and transports it along the prefix arrow (fixing `∀ sc` once `resolve` is constrained);
  `StepDeclCore` flagged branch preserves `BindingsExtend`, rejects fresh `MutualDefinitions _ .Safe`,
  and accounts for generated recursors on `unsafe inductive`.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-! ### §3.1 Structural syntax comparison across arenas -/

/-- Installed-row safety predicate `SafeDecl(d) := ¬d.unsafe_ ∧ ¬d.partial` (`env.rs:84-92`). -/
def SafeDecl (d : Kernel.env.Decl) : Prop :=
  d.unsafe_ = false ∧ d.«partial» = false

/-- Two name handles in possibly distinct arenas denote the exact same structural `Lean.Name`. -/
def NameHandleEq (keys₁ keys₂ : Nat → Option Kernel.env.NameKey) (n₁ n₂ : U32) : Prop :=
  ∃ nm : Lean.Name, NameKeyDenotes keys₁ n₁ nm ∧ NameKeyDenotes keys₂ n₂ nm

/-- Raw ordered universe-tree comparison across arenas (before quotienting into `Metalean.Level`),
comparing parameter names structurally via `NameHandleEq`. -/
inductive UnivTreeEq (a₁ a₂ : CapturedArenas) : U32 → U32 → Prop where
  | zero {l₁ l₂} :
      a₁.levels l₁.val = some .Zero → a₂.levels l₂.val = some .Zero →
      UnivTreeEq a₁ a₂ l₁ l₂
  | param {l₁ l₂ p₁ p₂} :
      a₁.levels l₁.val = some (.Param p₁) → a₂.levels l₂.val = some (.Param p₂) →
      NameHandleEq a₁.keys a₂.keys p₁ p₂ →
      UnivTreeEq a₁ a₂ l₁ l₂
  | succ {l₁ l₂ x₁ x₂} :
      a₁.levels l₁.val = some (.Succ x₁) → a₂.levels l₂.val = some (.Succ x₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ l₁ l₂
  | max {l₁ l₂ x₁ y₁ x₂ y₂} :
      a₁.levels l₁.val = some (.Max x₁ y₁) → a₂.levels l₂.val = some (.Max x₂ y₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ y₁ y₂ → UnivTreeEq a₁ a₂ l₁ l₂
  | imax {l₁ l₂ x₁ y₁ x₂ y₂} :
      a₁.levels l₁.val = some (.IMax x₁ y₁) → a₂.levels l₂.val = some (.IMax x₂ y₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ y₁ y₂ → UnivTreeEq a₁ a₂ l₁ l₂

/-- Raw structural expression-tree comparison across captured and installed arenas, preserving
raw universe order, binder annotations, constant names, projection owners, and literal contents. -/
inductive ExprTreeEq (a₁ a₂ : CapturedArenas) : U32 → U32 → Prop where
  | bound {e₁ e₂ idx} :
      a₁.nodes e₁.val = some (.Bound idx) → a₂.nodes e₂.val = some (.Bound idx) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | free {e₁ e₂ fv} :
      a₁.nodes e₁.val = some (.Free fv) → a₂.nodes e₂.val = some (.Free fv) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | sort {e₁ e₂ l₁ l₂} :
      a₁.nodes e₁.val = some (.«Sort» l₁) → a₂.nodes e₂.val = some (.«Sort» l₂) →
      UnivTreeEq a₁ a₂ l₁ l₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | const {e₁ e₂ c₁ c₂ us₁ us₂} :
      a₁.nodes e₁.val = some (.Const c₁ us₁) → a₂.nodes e₂.val = some (.Const c₂ us₂) →
      NameHandleEq a₁.keys a₂.keys c₁ c₂ →
      List.Forall₂ (UnivTreeEq a₁ a₂) (UniverseArgs.toList us₁) (UniverseArgs.toList us₂) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | app {e₁ e₂ f₁ a₁' f₂ a₂'} :
      a₁.nodes e₁.val = some (.App f₁ a₁') → a₂.nodes e₂.val = some (.App f₂ a₂') →
      ExprTreeEq a₁ a₂ f₁ f₂ → ExprTreeEq a₁ a₂ a₁' a₂' → ExprTreeEq a₁ a₂ e₁ e₂
  | lam {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.nodes e₁.val = some (.Lam t₁ b₁) → a₂.nodes e₂.val = some (.Lam t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | pi {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.nodes e₁.val = some (.Pi t₁ b₁) → a₂.nodes e₂.val = some (.Pi t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ → ExprTreeEq a₁ a₂ e₁ e₂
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
      s₁ = s₂ → ExprTreeEq a₁ a₂ e₁ e₂

/-! ### Physical cut placements and exact `resolve` / `support` binding equations (Item 2) -/

/-- All installed `(rowKey, occurrence, decl, postArenas)` rows accumulated along an M1–M3
`HistoryCut` in installation order. -/
def cutNamedRows : HistoryCut → List (U32 × Occurrence × Kernel.env.Decl × CapturedArenas)
  | .fresh _ => []
  | .snoc h ev =>
    cutNamedRows h ++
    (ev.rows.rows.zipIdx).map fun ((k, d), pos) =>
      (k, { epoch := ev.epoch, eventIdx := ev.captured.eventIdx, rowInBlock := pos },
        d, ev.rows.postArenas)

/-- Exact physical resolution and reserved-spelling support equations for every completed
`ReadScope` at cut `h` (`ideas/kernel-end-statement.md` §2.1 & `a69404a364`):
- `(W.atScope sc).resolve slot = some occ` iff `occ` is an installed placement in `cutNamedRows h`
  whose structural name equals `slot`'s `NameKeyDenotes` in `sc.arenas`.
- `(W.atScope sc).support k = some occ` iff `occ` is an installed placement in `cutNamedRows h`
  whose exact structural name is `k` (never aliasing another name). -/
def ScopeResolveEq (h : HistoryCut) (W : World) : Prop :=
  ∀ (sc : ReadScope), sc.stage = .completed →
    (∀ (slot : U32) (occ : Occurrence),
      (W.atScope sc).resolve slot = some occ ↔
        ∃ (rowKey : U32) (d : Kernel.env.Decl) (rowArenas : CapturedArenas),
          (rowKey, occ, d, rowArenas) ∈ cutNamedRows h ∧
          NameHandleEq sc.arenas.keys rowArenas.keys slot rowKey) ∧
    (∀ (k : Lean.Name) (occ : Occurrence),
      (W.atScope sc).support k = some occ ↔
        ∃ (rowKey : U32) (d : Kernel.env.Decl) (rowArenas : CapturedArenas),
          (rowKey, occ, d, rowArenas) ∈ cutNamedRows h ∧
          NameKeyDenotes rowArenas.keys rowKey k)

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

/-- Preservation of epoch seed, composed `aboveSeed` prefix arrow, old coordinates, and old
decorations across a world extension `W₀ → W₁` with prefix arrow `ext : W₀.E.as ⟶ W₁.E.as`,
uniformly across all read scopes (§3.1 & §3.3). -/
def BindingsExtend (W₀ W₁ : World) (ext : W₀.E.as ⟶ W₁.E.as)
    (added : List (Occurrence × RoleCoord (ζ := W₁.ζ))) : Prop :=
  W₁.ζseed = W₀.ζseed ∧
  HEq W₁.seedEnv W₀.seedEnv ∧
  HEq (Env.Prefix.trans W₀.aboveSeed ext) W₁.aboveSeed ∧
  ∀ (sc₀ sc₁ : ReadScope),
    let B₀ := W₀.atScope sc₀
    let B₁ := W₁.atScope sc₁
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

/-- `TypedFieldExchange` (`ideas/kernel-end-statement.md` §3.2; expanded in Batch C Item 7). -/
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

/-- Submitted inductive block correspondence (`ideas/kernel-end-statement.md` §3.2 item 1;
Item 7 refinements for `B_F` and nested FIFO closure follow in Batch C). -/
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
        (∃ (A : Expr ζ₀ ps.length 0) (u : Level ps.length),
          TypedRead E₀ .all B₀ preArenas.nodes preArenas.levels ps hnodup .nil (fun _ => none)
            ind.signature.ty A (.sort u) ∧
          E₀[.nil] ⊢ (hnl.symm ▸ A) ≡ (I.argTele s).pi (.sort I.level) typ) ∧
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

/-- Generated package correspondence (`ideas/kernel-end-statement.md` §3.2 item 2;
Item 7 refinements for ordered roles, constructor labels, pre-conversion oriented RHS syntax,
and saturated redex equality follow in Batch C). -/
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
        ∀ (c : Fin (ι.allNctors idx)),
          let rule := rules.val[c.val]'(by omega)
          rule.nfields.val = ι.allCtorArity idx c ∧
          ∃ (rhsExpr : Expr (ζ₀.snoc (.«inductive» ι)) psRec.length 0)
            (rhsTy : Expr (ζ₀.snoc (.«inductive» ι)) psRec.length 0),
            TypedRead (E₀.snoc (.«inductive» I)) stageR0Rules B₁ installed.postArenas.nodes
              installed.postArenas.levels psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr rhsTy ∧
            TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
              installed.postArenas.levels psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr rhsTy

/-- Named weaker positional inductive clause (`PositionalInductiveOnlySound`, §3.2 line 345;
Item 7 refinements for `KInductive.Denotes` and symbolic redex type follow in Batch C). -/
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

/-- Single-submission logical transition `StepDeclCore fullInd h ev W₀ W₁`
(`ideas/kernel-end-statement.md` §§3.1–3.2):
- Ties both `W₀` and `W₁` to their exact physical resolution/support tables via `ScopeResolveEq`.
- Refuses fresh `MutualDefinitions _ .Safe` (`False`).
- Flagged branch preserves `W₁.E = W₀.E` AND `BindingsExtend W₀ W₁ ext []` (preventing seed reset
  or rebinding), structurally matches flagged installed rows, and allows generated recursors on
  `unsafe inductive` (`inductive.rs:573-589`).
- Safe ordinary branches enforce `InstalledSigMatches`, `TypedRead`, and `BindingsExtend`. -/
def StepDeclCore (fullInd : Bool) (h : HistoryCut) (ev : SubmittedRecord) (W₀ W₁ : World) : Prop :=
  let epoch := ev.epoch
  let captured := ev.captured
  let rows := ev.rows
  let scope₀ : ReadScope := {
    epoch := epoch, eventIdx := captured.eventIdx,
    arenas := captured.preArenas, stage := .completed
  }
  let scope₁ : ReadScope := {
    epoch := epoch, eventIdx := captured.eventIdx,
    arenas := rows.postArenas, stage := .completed
  }
  let B₀ := W₀.atScope scope₀
  let B₁ := W₁.atScope scope₁
  rows.removed = [] ∧
  ScopeResolveEq h W₀ ∧
  ScopeResolveEq (.snoc h ev) W₁ ∧
  if isRefusedSafeMutual captured.decl then
    False
  else if !captured.submittedSafe then
    -- Flagged rows (§3.1): zero logical entries, preserve seed/aboveSeed/bindings/decorations,
    -- structurally match installed flagged rows (unsafe inductives also install generated recursors).
    ∃ (hζ : W₁.ζ = W₀.ζ) (hE : HEq W₁.E W₀.E) (ext : W₀.E.as ⟶ W₁.E.as),
      HEq (Env.Prefix.refl (E := W₀.E)) ext ∧
      BindingsExtend W₀ W₁ ext List.nil ∧
      (∀ p ∈ rows.rows, ¬ SafeDecl p.2) ∧
      match captured.decl with
      | .Axiom sig true =>
        ∃ d, rows.rows = [(sig.«name», d)] ∧ d.unsafe_ = true ∧ d.kind = .Axiom ∧
          InstalledSigMatches captured.preArenas rows.postArenas sig d
      | .Definition sig val hints .Unsafe =>
        ∃ d valInst, rows.rows = [(sig.«name», d)] ∧ d.unsafe_ = true ∧
          d.kind = .Definition valInst hints ∧
          InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
          ExprTreeEq captured.preArenas rows.postArenas val valInst
      | .Definition sig val hints .Partial =>
        ∃ d valInst, rows.rows = [(sig.«name», d)] ∧ d.«partial» = true ∧
          d.kind = .Definition valInst hints ∧
          InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
          ExprTreeEq captured.preArenas rows.postArenas val valInst
      | .Opaque sig _ true =>
        ∃ d, rows.rows = [(sig.«name», d)] ∧ d.unsafe_ = true ∧ d.kind = .Opaque ∧
          InstalledSigMatches captured.preArenas rows.postArenas sig d
      | .MutualDefinitions defs safety =>
        (safety = .Unsafe ∨ safety = .Partial) ∧
        rows.rows.length = defs.val.length ∧
        List.Forall₂ (fun md r =>
          ∃ valInst,
            r.1 = md.signature.«name» ∧
            r.2.kind = .Definition valInst md.hints ∧
            (safety = .Unsafe → r.2.unsafe_ = true) ∧
            (safety = .Partial → r.2.«partial» = true) ∧
            InstalledSigMatches captured.preArenas rows.postArenas md.signature r.2 ∧
            ExprTreeEq captured.preArenas rows.postArenas md.value valInst)
          defs.val rows.rows
      | .Inductive blk =>
        -- Unsafe inductive blocks install every submitted former, constructor, and generated recursor.
        rows.rows.length ≥ captured.expectedNames.length + blk.types.val.length ∧
        (∀ nm ∈ captured.expectedNames, ∃ d, (nm, d) ∈ rows.rows ∧ d.unsafe_ = true) ∧
        (∀ r ∈ rows.rows, r.2.unsafe_ = true)
      | _ => False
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
            BindingsExtend W₀ W₁ ext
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
            BindingsExtend W₀ W₁ ext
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
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) val v A ∧
        W₀.E[.nil] ⊢ A : .sort .zero ∧ W₀.E[.nil] ⊢ v : A ∧
        ∃ (hζ : W₁.ζ = W₀.ζ.snoc (.const .«opaque» sig.params.val.length)),
          HEq W₁.E (W₀.E.snoc (.«opaque» A)) ∧
          ∃ (ext : W₀.E.as ⟶ W₁.E.as),
            BindingsExtend W₀ W₁ ext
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
            BindingsExtend W₀ W₁ ext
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
                BindingsExtend W₀ W₁ ext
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
              BindingsExtend W₀ W₁ ext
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
def StepDecl (h : HistoryCut) (ev : SubmittedRecord) (W₀ W₁ : World) : Prop :=
  StepDeclCore true h ev W₀ W₁

/-! ### §3.3 `Diagram`, `Realizes`, `CatalogueEq`, `AxiomLedger`, and `CutOK` -/

/-- A `Diagram` assigns a `World` to each required M1–M3 `HistoryCut` in a predecessor-closed
domain `inDom` (carrying the membership proof, inherited on every recursive predecessor, §3.3). -/
structure Diagram where
  inDom : HistoryCut → Prop
  closed : ∀ h, inDom h →
    match h with
    | .fresh _ => True
    | .snoc h' _ => inDom h'
  world : (h : HistoryCut) → inDom h → World

/-- Bracket-like total lookup returning a world when `h` is in `D`'s domain. -/
def Diagram.get (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : World :=
  D.world h hh

/-- `FreshSeedEq W`: `seedEnv = E = punitEnv`, reflexive arrows, and completely empty public
binding tables (`coord`, `resolve`, `support`, `indDecor` all `none` at every scope, §3.3). -/
def FreshSeedEq (W : World) : Prop :=
  W.ζseed = punitSigs ∧
  W.ζ = punitSigs ∧
  HEq W.seedEnv punitEnv ∧
  HEq W.E punitEnv ∧
  ∀ sc,
    (∀ o, (W.atScope sc).coord o = none) ∧
    (∀ slot, (W.atScope sc).resolve slot = none) ∧
    (∀ k, (W.atScope sc).support k = none) ∧
    (∀ {ι} (η : Head W.ζ (.«inductive» ι)), (W.atScope sc).indDecor η = none)

/-- `RealizesCore` (`ideas/kernel-end-statement.md` §3.3) for M1–M3: structural recursion on
`HistoryCut` parameterized solely by `fullInd` (zero existential `baseWorld`/`replayRel`
predicates, Item 6). -/
def RealizesCore (fullInd : Bool) (D : Diagram) : (h : HistoryCut) → D.inDom h → Prop
  | .fresh _, hh => FreshSeedEq (D.world _ hh)
  | .snoc h ev, hh =>
    have hh' : D.inDom h := D.closed (.snoc h ev) hh
    RealizesCore fullInd D h hh' ∧
    StepDeclCore fullInd h ev (D.world h hh') (D.world (.snoc h ev) hh)

/-- Full `Realizes` predicate (§3.3). -/
def Realizes (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  RealizesCore true D h hh

/-- All safe installed occurrences introduced along a completed M1–M3 `HistoryCut` (§3.3). -/
def safeOccurrences : HistoryCut → List Occurrence
  | .fresh _ => []
  | .snoc h ev =>
    let newOccs :=
      if ev.captured.submittedSafe then
        (ev.rows.rows.zipIdx).map fun (_, k) =>
          { epoch := ev.epoch, eventIdx := ev.captured.eventIdx, rowInBlock := k }
      else []
    safeOccurrences h ++ newOccs

/-- Safe axiom record retaining the exact introducing predecessor cut `introCut` and arenas so
`AxiomLedger` evaluates each axiom's type at its introduction scope rather than under `∀ sc`. -/
structure SafeAxiomEntry where
  occ : Occurrence
  introCut : HistoryCut
  decl : Kernel.env.Decl
  postArenas : CapturedArenas

/-- All safe axiom entries retained along a completed M1–M3 `HistoryCut` (§3.3). -/
def safeAxiomOccurrences : HistoryCut → List SafeAxiomEntry
  | .fresh _ => []
  | .snoc h ev =>
    let newAxs :=
      if ev.captured.submittedSafe then
        (ev.rows.rows.zipIdx).filterMap fun (p, k) =>
          match p.2.kind with
          | .Axiom =>
            some {
              occ := { epoch := ev.epoch, eventIdx := ev.captured.eventIdx, rowInBlock := k }
              introCut := h
              decl := p.2
              postArenas := ev.rows.postArenas
            }
          | _ => none
      else []
    safeAxiomOccurrences h ++ newAxs

/-- `CatalogueEq D h` (`ideas/kernel-end-statement.md` §3.3, Item 2):
- Every `atScope` binding table at `D[h]` shares the same `coord` AND `indDecor` maps.
- `ScopeResolveEq h W`: `resolve` and `support` match the physical placements of `cutNamedRows h`.
- `dom(B.coord) = safeOccurrences h`.
- Full per-role surjectivity above the private `PUnit` seed: every `.const`, every primary sort,
  constructor, primary/auxiliary recursor of every non-`PUnit` `.inductive` head (with `indDecor`
  present on every public inductive and absent on `PUnit`), and every `.quot` type head is bound
  to an occurrence in `coord`. -/
def CatalogueEq (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  let punitPos :=
    ((Head.here : Head punitSigs (.«inductive» PUnit.sig)).map
      (Env.Prefix.trans W.seedFromPUnit W.aboveSeed).sigs).position
  -- Scope invariance of `coord` AND `indDecor`:
  (∀ sc₁ sc₂ o, (W.atScope sc₁).coord o = (W.atScope sc₂).coord o) ∧
  (∀ sc₁ sc₂ {ι} (η : Head W.ζ (.«inductive» ι)),
    (W.atScope sc₁).indDecor η = (W.atScope sc₂).indDecor η) ∧
  -- Exact physical `resolve` and `support` graphs:
  ScopeResolveEq h W ∧
  -- Exact domain of `coord`:
  (∀ sc o, (∃ rc, (W.atScope sc).coord o = some rc) ↔ o ∈ safeOccurrences h) ∧
  -- Full per-role surjectivity and decoration presence above the private `PUnit` seed:
  (∀ sc (sig : Sig) (η : Head W.ζ sig),
    match sig, η with
    | .const kind nl, η =>
      ∃ o, (W.atScope sc).coord o = some (.const kind nl η)
    | .«inductive» ι, η =>
      if η.position = punitPos then
        (W.atScope sc).indDecor η = none
      else
        (∃ d, (W.atScope sc).indDecor η = some d) ∧
        (∀ s : Fin ι.nsorts, ∃ o, (W.atScope sc).coord o = some (.ind η s)) ∧
        (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
          ∃ o, (W.atScope sc).coord o = some (.ctor η s c)) ∧
        (∀ s : ι.SortIdx, ∃ o, (W.atScope sc).coord o = some (.recr η s))
    | .quot, η =>
      ∃ o, (W.atScope sc).coord o = some (.quotTy η))

/-- Bidirectional axiom ledger `AxiomLedger D h hh` (`ideas/kernel-end-statement.md` §3.3, Fable B6):
- Forward: every retained safe axiom entry `entry ∈ safeAxiomOccurrences h` corresponds to an
  `Entry.axiom` head `η` in `W.E` with matching arity, whose type equals the transport along
  `preIntro : WIntro.E.as ⟶ W.E.as` of its reading at its introducing predecessor world `WIntro`.
- Backward: every `Entry.axiom` head in `W.E` comes from a retained safe axiom entry in `h`. -/
def AxiomLedger (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  let axs := safeAxiomOccurrences h
  (∀ (entry : SafeAxiomEntry), entry ∈ axs →
    ∃ (hhIntro : D.inDom entry.introCut)
      (preIntro : (D.world entry.introCut hhIntro).E.as ⟶ W.E.as)
      (η : Head W.ζ (.const .axiom entry.decl.params.val.length))
      (hnodup : entry.decl.params.val.Nodup)
      (A₀ : Expr (D.world entry.introCut hhIntro).ζ entry.decl.params.val.length 0),
      (∀ sc, (W.atScope sc).coord entry.occ =
        some (.const .axiom entry.decl.params.val.length η)) ∧
      let WIntro := D.world entry.introCut hhIntro
      let scIntro : ReadScope := {
        epoch := entry.occ.epoch, eventIdx := entry.occ.eventIdx,
        arenas := entry.postArenas, stage := .completed
      }
      ExprDenotes WIntro.E .all (WIntro.atScope scIntro)
        entry.postArenas.nodes entry.postArenas.levels
        entry.decl.params.val hnodup .nil (fun _ => none) entry.decl.ty A₀ ∧
      (W.E.get η).constType = A₀.map preIntro.sigs) ∧
  (∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    ∃ entry ∈ axs,
      entry.decl.params.val.length = nl ∧
      ∀ sc, (W.atScope sc).coord entry.occ = some (.const .axiom nl η))

/-- `CutOK` (`ideas/kernel-end-statement.md` §3.3):
a completed cut satisfies `Realizes`, `EnvWF`, `CatalogueEq`, and `AxiomLedger`. -/
def CutOKCore (fullInd : Bool) (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  RealizesCore fullInd D h hh ∧
  EnvWF (D.world h hh).E ∧
  CatalogueEq D h hh ∧
  AxiomLedger D h hh

/-- Full `CutOK` predicate (§3.3). -/
def CutOK (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  CutOKCore true D h hh

end Leap.EndStatement
