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

/-- Exact physical resolution and reserved-spelling support equations `BindingTableAt`
(`ideas/kernel-end-statement.md` §2.1 lines 190–199, Item 2):
- `B.resolve slot = some occ` iff `occ` is an installed placement in `cutNamedRows h` whose
  structural name equals `slot`'s `NameKeyDenotes` in `sc.arenas`.
- `B.support k = some occ` iff `k ∈ fixedSpellings` and `occ` is an installed placement in
  `cutNamedRows h` whose exact structural name is `k` (never aliasing another name or non-fixed spelling).
(For M1–M3 there are no restricting module views, so `visible = True` and `route = id`.) -/
def BindingTableAt (h : HistoryCut) (sc : ReadScope) {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre) : Prop :=
  (∀ (slot : U32) (occ : Occurrence),
    B.resolve slot = some occ ↔
      ∃ (rowKey : U32) (d : Kernel.env.Decl) (rowArenas : CapturedArenas),
        (rowKey, occ, d, rowArenas) ∈ cutNamedRows h ∧
        NameHandleEq sc.arenas.keys rowArenas.keys slot rowKey) ∧
  (∀ (k : Lean.Name) (occ : Occurrence),
    B.support k = some occ ↔
      k ∈ fixedSpellings ∧
      ∃ (rowKey : U32) (d : Kernel.env.Decl) (rowArenas : CapturedArenas),
        (rowKey, occ, d, rowArenas) ∈ cutNamedRows h ∧
        NameKeyDenotes rowArenas.keys rowKey k)

/-- `ScopeResolveEq h W`: every completed read scope of `W` satisfies `BindingTableAt h sc`. -/
def ScopeResolveEq (h : HistoryCut) (W : World) : Prop :=
  ∀ (sc : ReadScope), sc.stage = .completed → BindingTableAt h sc (W.atScope sc)

/-! ### §3.1 Duplicate comparator (`sigEq`, `formerEq`, `ctorEq`, `single`, `duplicate`, lines 349–373) -/

/-- Safety `(unsafe, partial)` flag pair for a submitted `declaration.Safety`. -/
def safetyFlags : Kernel.declaration.Safety → Bool × Bool
  | .Safe    => (false, false)
  | .Unsafe  => (true, false)
  | .Partial => (false, true)

/-- Installed row `(unsafe, partial)` flag pair. -/
def declFlags (r : Kernel.env.Decl) : Bool × Bool :=
  (r.unsafe_, r.«partial»)

/-- Extract `(induct, nparams, nfields, unsafe)` for `ctorEq` (`ideas/kernel-end-statement.md` line 373):
from `r.identity` when it is `.Constructor`, otherwise from `r.kind` when `.Constructor` and `r.unsafe_`. -/
def constructorFields (r : Kernel.env.Decl) : Option (U32 × Usize × Usize × Bool) :=
  match r.identity with
  | some (.Constructor ind np nf u) => some (ind, np, nf, u)
  | _ =>
    match r.kind with
    | .Constructor ind np nf => some (ind, np, nf, r.unsafe_)
    | _ => none

/-- Exact `sigEq` for duplicate comparison (`ideas/kernel-end-statement.md` line 350). -/
def dupSigEq (arenas : CapturedArenas) (s : Kernel.declaration.Signature)
    (r : Kernel.env.Decl) : Prop :=
  s.«name» = r.«name» ∧
  s.params.val = r.params.val ∧
  ExprTreeEq arenas arenas s.ty r.ty

/-- Canonical quotient primitive signature formula matching `ideas/inductive-admission.md:279-298`. -/
def QuotKindMatches : Kernel.declaration.QuotientKind → KQuotKind × String
  | .«Type»      => (.type, "type")
  | .Constructor => (.mk,   "ctor")
  | .Lift        => (.lift, "lift")
  | .Induction   => (.ind,  "ind")

/-- Exact `formerEq` for duplicate inductive comparison (`ideas/kernel-end-statement.md` lines 351–353). -/
def dupFormerEq (arenas : CapturedArenas) (b : Kernel.declaration.InductiveBlock)
    (i : Kernel.declaration.Inductive) (r : Kernel.env.Decl) : Prop :=
  dupSigEq arenas i.signature r ∧
  r.«partial» = false ∧
  ∃ (np ni nested : Usize) (recursive reflexive : Bool) (ctorsVec allVec : alloc.vec.Vec U32),
    np.val = b.params.val ∧
    ni.val = i.indices.val ∧
    ctorsVec.val = (i.constructors.val.map fun c => c.signature.«name») ∧
    allVec.val = (b.types.val.map fun t => t.signature.«name») ∧
    r.identity = some (.Inductive np ni ctorsVec allVec nested recursive reflexive i.unsafe_)

/-- Exact `ctorEq` for duplicate inductive comparison (`ideas/kernel-end-statement.md` lines 354–355). -/
def dupCtorEq (arenas : CapturedArenas) (b : Kernel.declaration.InductiveBlock)
    (i : Kernel.declaration.Inductive) (c : Kernel.declaration.Constructor)
    (r : Kernel.env.Decl) : Prop :=
  dupSigEq arenas c.signature r ∧
  r.«partial» = false ∧
  ∃ (np nf : Usize),
    np.val = b.params.val ∧
    nf.val = c.fields.val ∧
    constructorFields r = some (i.signature.«name», np, nf, c.unsafe_)

/-- Exact `single` comparator for non-block duplicate declarations (`ideas/kernel-end-statement.md`
lines 356–364). `fpRel v f` states that the 128-bit structural fingerprint of `v` in the pre-call
input equals `f`. -/
def dupSingle (arenas : CapturedArenas) (fpRel : U32 → U128 → Prop)
    (d : Kernel.declaration.Declaration) (r : Kernel.env.Decl) : Prop :=
  match d with
  | .Axiom sig u =>
    dupSigEq arenas sig r ∧
    r.kind = .Axiom ∧ r.identity = none ∧ declFlags r = (u, false)
  | .Definition sig v h s =>
    dupSigEq arenas sig r ∧
    ∃ w, r.kind = .Definition w h ∧ ExprTreeEq arenas arenas v w ∧ declFlags r = safetyFlags s
  | .Theorem sig v =>
    dupSigEq arenas sig r ∧
    r.kind = .Opaque ∧ declFlags r = (false, false) ∧
    ((∃ w, r.identity = some (.Body w true) ∧ ExprTreeEq arenas arenas v w) ∨
     (∃ f, r.identity = some (.Theorem f) ∧ fpRel v f))
  | .Opaque sig v u =>
    dupSigEq arenas sig r ∧
    r.kind = .Opaque ∧ declFlags r = (u, false) ∧
    ∃ w, r.identity = some (.Body w false) ∧ ExprTreeEq arenas arenas v w
  | .Quotient sig k =>
    dupSigEq arenas sig r ∧
    r.kind = .Quot (QuotKindMatches k).2 ∧ declFlags r = (false, false)
  | .Inductive _ | .MutualDefinitions _ _ => False

/-- Exact pre-call membership and pending/settled status check for one duplicate `InstalledEntry`
against settled history `H` and pending queue `Q` (`ideas/kernel-end-statement.md` §3.1 & §4.1). -/
def EntryStatusInCut (H : HistoryCut) (Q : List SubmittedRecord) (e : InstalledEntry) : Prop :=
  if e.settled then
    ∃ arenas, (e.key, e.occ, e.decl, arenas) ∈ cutNamedRows H
  else
    ∃ sub ∈ Q, ∃ pos,
      sub.rows.rows[pos]? = some (e.key, e.decl) ∧
      e.occ = { epoch := sub.epoch, eventIdx := sub.captured.eventIdx, rowInBlock := pos }

/-- Exact `duplicate(P, d, os)` comparator (`ideas/kernel-end-statement.md` lines 365–371):
- nonempty duplicate-free submitted member keys `ks = submittedPrimaryNames d`;
- exact ordered full membership `existing.map InstalledEntry.key = ks` (refuting partial overlaps
  and omissions);
- exact pre-call settled/pending status against `(H, Q)` (refuting flipping pending ↔ settled);
- kind-specific signature/flags/body/fingerprint agreement (`dupSingle` / `dupFormerEq` / `dupCtorEq`). -/
def DuplicateMatches (H : HistoryCut) (Q : List SubmittedRecord) (arenas : CapturedArenas)
    (fpRel : U32 → U128 → Prop) (d : Kernel.declaration.Declaration)
    (existing : List InstalledEntry) : Prop :=
  let ks := submittedPrimaryNames d
  ks ≠ [] ∧
  ks.Nodup ∧
  existing.map InstalledEntry.key = ks ∧
  (∀ e ∈ existing, EntryStatusInCut H Q e) ∧
  match d with
  | .MutualDefinitions defs s =>
    List.Forall₂ (fun a e =>
      dupSingle arenas fpRel (.Definition a.signature a.value a.hints s) e.decl) defs.val existing
  | .Inductive b =>
    (∀ i ∈ b.types.val,
      ∃ eI ∈ existing, eI.key = i.signature.«name» ∧ dupFormerEq arenas b i eI.decl ∧
      ∀ c ∈ i.constructors.val,
        ∃ eC ∈ existing, eC.key = c.signature.«name» ∧ dupCtorEq arenas b i c eC.decl)
  | _ =>
    ∃ e, existing = [e] ∧ dupSingle arenas fpRel d e.decl

/-- Exact signature-level metadata match between a submitted `Signature` and an installed `Decl`. -/
def InstalledSigMatches (preArenas postArenas : CapturedArenas)
    (sig : Kernel.declaration.Signature) (d : Kernel.env.Decl) : Prop :=
  NameHandleEq preArenas.keys postArenas.keys sig.«name» d.«name» ∧
  List.Forall₂ (NameHandleEq preArenas.keys postArenas.keys) sig.params.val d.params.val ∧
  ExprTreeEq preArenas postArenas sig.ty d.ty

/-- Exact structural fresh-row check `ExactFreshRows` (`ideas/kernel-end-statement.md` §4.1
lines 485 & 495, §3.2 ordinals lines 390–395):
nonempty distinct submitted keys, empty `removed`, canonical §3.2 role order with every expected
public role occupied once and zero extra keys. -/
def ExactFreshRows (preArenas : CapturedArenas) (d : Kernel.declaration.Declaration)
    (delta : RowDelta) : Prop :=
  let ks := submittedPrimaryNames d
  ks ≠ [] ∧
  ks.Nodup ∧
  delta.removed = [] ∧
  CanonicalDeltaOrder d delta.rows ∧
  match d with
  | .Axiom sig u =>
    ∃ r, delta.rows = [(sig.«name», r)] ∧ r.kind = .Axiom ∧
      declFlags r = (u, false) ∧
      InstalledSigMatches preArenas delta.postArenas sig r
  | .Definition sig v h s =>
    ∃ r w, delta.rows = [(sig.«name», r)] ∧ r.kind = .Definition w h ∧
      declFlags r = safetyFlags s ∧
      InstalledSigMatches preArenas delta.postArenas sig r ∧
      ExprTreeEq preArenas delta.postArenas v w
  | .Theorem sig _ =>
    ∃ r, delta.rows = [(sig.«name», r)] ∧ r.kind = .Opaque ∧
      declFlags r = (false, false) ∧
      InstalledSigMatches preArenas delta.postArenas sig r
  | .Opaque sig _ u =>
    ∃ r, delta.rows = [(sig.«name», r)] ∧ r.kind = .Opaque ∧
      declFlags r = (u, false) ∧
      InstalledSigMatches preArenas delta.postArenas sig r
  | .Quotient sig k =>
    ∃ r, delta.rows = [(sig.«name», r)] ∧ r.kind = .Quot (QuotKindMatches k).2 ∧
      declFlags r = (false, false) ∧
      InstalledSigMatches preArenas delta.postArenas sig r
  | .MutualDefinitions defs s =>
    defs.val.length = delta.rows.length ∧
    List.Forall₂ (fun a p =>
      ∃ w, p.1 = a.signature.«name» ∧ p.2.kind = .Definition w a.hints ∧
        declFlags p.2 = safetyFlags s ∧
        InstalledSigMatches preArenas delta.postArenas a.signature p.2 ∧
        ExprTreeEq preArenas delta.postArenas a.value w)
      defs.val delta.rows
  | .Inductive blk =>
    let m := blk.types.val.length
    let C := indTotalCtors blk
    ∃ (hm : 0 < blk.types.val.length) (N : Nat),
      delta.rows.length = m + C + m + N ∧
      -- Ordinals `0 .. m-1`: primary formers `T_s`:
      (∀ (s : Fin m),
        let ind := blk.types.val[s.val]
        ∃ r, delta.rows[indFormerOrd s.val]? = some (ind.signature.«name», r) ∧
          InstalledSigMatches preArenas delta.postArenas ind.signature r ∧
          r.unsafe_ = ind.unsafe_ ∧ r.«partial» = false) ∧
      -- Ordinals `m .. m+C-1`: primary constructors `T_s.ctors[c]`:
      (∀ (s : Fin m) (c : Fin blk.types.val[s.val].constructors.val.length),
        let ind := blk.types.val[s.val]
        let ct := ind.constructors.val[c.val]
        ∃ r, delta.rows[indCtorOrd blk s.val c.val]? = some (ct.signature.«name», r) ∧
          InstalledSigMatches preArenas delta.postArenas ct.signature r ∧
          r.unsafe_ = ct.unsafe_ ∧ r.«partial» = false) ∧
      -- Ordinals `m+C .. m+C+m-1`: primary recursors `T_s.rec`:
      (∀ (s : Fin m),
        let ind := blk.types.val[s.val]
        ∃ recKey recDecl famName,
          delta.rows[indRecrOrd blk s.val]? = some (recKey, recDecl) ∧
          NameKeyDenotes preArenas.keys ind.signature.«name» famName ∧
          NameKeyDenotes delta.postArenas.keys recKey (.str famName "rec") ∧
          (match recDecl.kind with | .Recursor _ _ _ _ _ _ _ => True | _ => False)) ∧
      -- Ordinals `m+C+m .. m+C+m+N-1`: auxiliary recursors `T_0.rec_(a+1)`:
      (∀ (a : Fin N),
        let ind0 := blk.types.val[0]'(by omega)
        ∃ recKey recDecl fam0Name,
          delta.rows[indAuxRecrOrd blk a.val]? = some (recKey, recDecl) ∧
          NameKeyDenotes preArenas.keys ind0.signature.«name» fam0Name ∧
          NameKeyDenotes delta.postArenas.keys recKey (.str fam0Name s!"rec_{a.val + 1}") ∧
          (match recDecl.kind with | .Recursor _ _ _ _ _ _ _ => True | _ => False))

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

/-- `TypedFieldExchange` (`ideas/kernel-end-statement.md` §3.2 line 382, Item 7):
requires well-formed public and positional field contexts in `stageFRules`, well-typed inverse
variable substitutions `toPubSubst` / `toPosSubst` induced by `ctorPerm`, explicit `TypeEqR`
domain agreement for every ordinary and recursive field (carrying binder telescopes, target sorts,
and recursive indices), result-index well-typedness in `stageFRules`, and strict public-order
alignment of IH slots with their exact recursive fields. -/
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
  let psPub : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; omega⟩
  let fdsPub : Fin (ι.allCtorNfields s c) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) :=
    fun f => .var ⟨ι.nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  CtxWFR E₁ K pubCtx ∧
  CtxWFR E₁ K posCtx ∧
  SubstWFR E₁ K posCtx pubCtx toPubSubst ∧
  SubstWFR E₁ K pubCtx posCtx toPosSubst ∧
  (∀ v : Var (ι.nparams + arity), (toPubSubst v).subst toPosSubst = .var v) ∧
  (∀ v : Var (ι.nparams + arity), (toPosSubst v).subst toPubSubst = .var v) ∧
  -- Carry every ordinary and recursive field domain (including recursive target sort, binder
  -- telescope, and recursive indices) across `toPubSubst`:
  (∀ f : Fin arity,
    TypeEqR E₁ K pubCtx
      (pubCtx.get ⟨ι.nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩)
      ((posCtx.get ⟨ι.nparams + f.val, by have := f.isLt; omega⟩).subst toPubSubst)) ∧
  -- Carry result indices across `toPubSubst` into the index telescope in `stageFRules`:
  (∀ k : Fin (ι.allNindices s),
    ∃ ty, DefeqR E₁ K pubCtx
      (E₁.allTargetIndex .here Level.param psPub s c fdsPub k)
      (E₁.allTargetIndex .here Level.param psPub s c fdsPub k) ty) ∧
  -- Strict public-field order alignment of IH slots (`publicIhOrder` vs `allCtorIhFieldPos`):
  (∀ (q₁ q₂ : Fin (ι.allCtorNIhs s c)),
    q₁.val < q₂.val →
    let f₁ := publicIhCoreIdx decor s c q₁
    let f₂ := publicIhCoreIdx decor s c q₂
    (p.toLean (ι.allCtorIhFieldPos s c f₁)).val < (p.toLean (ι.allCtorIhFieldPos s c f₂)).val)

/-- Exact family-stage binding table `FamilyStageTable` (`ideas/kernel-end-statement.md` §2.1 & §3.2,
Item 7, Neon #8): pins the single shared stage-`F` binding table `B_F` to `B₀` extended **only**
by the submitted primary families `T_0, ..., T_{m-1}` at their §3.2 ordinals `0 .. m-1` (never
allowing `B_F` to rebind an existing name like `Bogus` to a new family). -/
def FamilyStageTable {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (block : Kernel.declaration.InductiveBlock)
    (hns : ι.nsorts = block.types.val.length)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (epoch eventIdx : Nat) (preArenas : CapturedArenas)
    (B_F : BindingTable (E₀.snoc (.«inductive» I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))) :
    Prop :=
  let famOcc (s : Fin ι.nsorts) : Occurrence := { epoch, eventIdx, rowInBlock := indFormerOrd s.val }
  let stepPre : E₀.as ⟶ (E₀.snoc (.«inductive» I)).as := Env.Prefix.step .refl
  B_F.indDecor .here = some decor ∧
  (∀ {ι'} (η' : Head ζ₀ (.«inductive» ι')),
    B_F.indDecor (.there η') = (B₀.indDecor η').map (IndBlockDecor.map stepPre)) ∧
  (∀ o rc, B_F.coord o = some rc ↔
    (∃ s : Fin ι.nsorts, o = famOcc s ∧ rc = .ind .here s) ∨
    (∃ rc₀, B₀.coord o = some rc₀ ∧ rc = rc₀.map stepPre.sigs)) ∧
  (∀ slot occ, B_F.resolve slot = some occ ↔
    (∃ s : Fin ι.nsorts,
      let ind := block.types.val[s.val]'(by omega)
      NameHandleEq preArenas.keys preArenas.keys slot ind.signature.«name» ∧ occ = famOcc s) ∨
    (¬ (∃ s : Fin ι.nsorts,
      let ind := block.types.val[s.val]'(by omega)
      NameHandleEq preArenas.keys preArenas.keys slot ind.signature.«name») ∧
      B₀.resolve slot = some occ)) ∧
  (∀ k occ, B_F.support k = some occ ↔
    k ∈ fixedSpellings ∧
    ((∃ s : Fin ι.nsorts,
      let ind := block.types.val[s.val]'(by omega)
      NameKeyDenotes preArenas.keys ind.signature.«name» k ∧ occ = famOcc s) ∨
     (¬ (∃ s : Fin ι.nsorts,
      let ind := block.types.val[s.val]'(by omega)
      NameKeyDenotes preArenas.keys ind.signature.«name» k) ∧
      B₀.support k = some occ)))

/-- Structural specialization key `(containerOcc, containerSort, rawLevels, abstractedParams)`
of an auxiliary nested sort (`ideas/inductive-admission.md` §7, `ideas/kernel-end-statement.md`
§3.2 line 383). Trailing index arguments are excluded from `abstractedParams`. -/
structure AuxSpecKey where
  containerOcc : Occurrence
  containerSort : Nat
  rawLevels : List U32
  abstractedParams : List U32

/-- Structural equality of two `AuxSpecKey`s in `arenas` (comparing raw level trees and abstracted
parameter expression trees structurally, never by conversion). -/
def AuxSpecKeyEq (arenas : CapturedArenas) (k₁ k₂ : AuxSpecKey) : Prop :=
  k₁.containerOcc = k₂.containerOcc ∧
  k₁.containerSort = k₂.containerSort ∧
  List.Forall₂ (UnivTreeEq arenas arenas) k₁.rawLevels k₂.rawLevels ∧
  List.Forall₂ (ExprTreeEq arenas arenas) k₁.abstractedParams k₂.abstractedParams

/-- Maximal raw `Node.App` spine `(hd, args)` in `nodes`, bounded by `fuel` (no partial_fixpoint). -/
def rawAppSpine (nodes : Nat → Option Kernel.expr_ast.Node) : Nat → U32 → U32 × List U32
  | 0, e => (e, [])
  | fuel + 1, e =>
    match nodes e.val with
    | some (.App f a) =>
      let (hd, args) := rawAppSpine nodes fuel f
      (hd, args ++ [a])
    | _ => (e, [])

/-- Peel exactly `k` consecutive raw `Node.Lam` binders in `nodes`, returning their body. -/
def peelRawLams (nodes : Nat → Option Kernel.expr_ast.Node) : Nat → U32 → Option U32
  | 0, e => some e
  | k + 1, e =>
    match nodes e.val with
    | some (.Lam _ b) => peelRawLams nodes k b
    | _ => none

/-- Syntactic occurrence of any constant name in `targets` inside a raw expression tree `e`
(up to `fuel`), matching `hasOcc` (`ideas/inductive-admission.md` §§5–6). -/
def rawMentionsAny (nodes : Nat → Option Kernel.expr_ast.Node) (keys : Nat → Option Kernel.env.NameKey)
    (targets : List U32) : Nat → U32 → Prop
  | 0, _ => False
  | fuel + 1, e =>
    match nodes e.val with
    | some (.Const c _) => ∃ t ∈ targets, NameHandleEq keys keys c t
    | some (.App f a) =>
      rawMentionsAny nodes keys targets fuel f ∨ rawMentionsAny nodes keys targets fuel a
    | some (.Lam t b) | some (.Pi t b) =>
      rawMentionsAny nodes keys targets fuel t ∨ rawMentionsAny nodes keys targets fuel b
    | some (.Let t v b) =>
      rawMentionsAny nodes keys targets fuel t ∨
      rawMentionsAny nodes keys targets fuel v ∨
      rawMentionsAny nodes keys targets fuel b
    | some (.Proj o _ s) =>
      (∃ t ∈ targets, NameHandleEq keys keys o t) ∨ rawMentionsAny nodes keys targets fuel s
    | _ => False

/-- Outermost nested container application `C.{ls} d_0..d_{q-1} ...` occurring in raw expression `e`
(under `nparams` outer parameters), where `C` is a prior inductive container in `B₀` and some
`d_i` mentions a primary family of `block` (`ideas/inductive-admission.md` §6). -/
inductive DirectNestedHit {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) (arenas : CapturedArenas) (primaryNames : List U32) :
    U32 → AuxSpecKey → Prop where
  | hit {e hd args c us occ ι η s_c} :
      rawAppSpine arenas.nodes arenas.nodeCount e = (hd, args) →
      arenas.nodes hd.val = some (.Const c us) →
      B₀.resolve c = some occ →
      B₀.coord occ = some (.ind (ι := ι) η s_c) →
      (UniverseArgs.toList us).length = ι.nlevels →
      ι.nparams ≤ args.length →
      (∃ d ∈ args.take ι.nparams,
        rawMentionsAny arenas.nodes arenas.keys primaryNames arenas.nodeCount d) →
      DirectNestedHit B₀ arenas primaryNames e
        { containerOcc := occ, containerSort := s_c.val,
          rawLevels := UniverseArgs.toList us, abstractedParams := args.take ι.nparams }
  | appL {e f a k} : arenas.nodes e.val = some (.App f a) →
      DirectNestedHit B₀ arenas primaryNames f k → DirectNestedHit B₀ arenas primaryNames e k
  | appR {e f a k} : arenas.nodes e.val = some (.App f a) →
      DirectNestedHit B₀ arenas primaryNames a k → DirectNestedHit B₀ arenas primaryNames e k
  | piDom {e t b k} : arenas.nodes e.val = some (.Pi t b) →
      DirectNestedHit B₀ arenas primaryNames t k → DirectNestedHit B₀ arenas primaryNames e k
  | piCod {e t b k} : arenas.nodes e.val = some (.Pi t b) →
      DirectNestedHit B₀ arenas primaryNames b k → DirectNestedHit B₀ arenas primaryNames e k
  | lamDom {e t b k} : arenas.nodes e.val = some (.Lam t b) →
      DirectNestedHit B₀ arenas primaryNames t k → DirectNestedHit B₀ arenas primaryNames e k
  | lamBody {e t b k} : arenas.nodes e.val = some (.Lam t b) →
      DirectNestedHit B₀ arenas primaryNames b k → DirectNestedHit B₀ arenas primaryNames e k
  | letTy {e t v b k} : arenas.nodes e.val = some (.Let t v b) →
      DirectNestedHit B₀ arenas primaryNames t k → DirectNestedHit B₀ arenas primaryNames e k
  | letVal {e t v b k} : arenas.nodes e.val = some (.Let t v b) →
      DirectNestedHit B₀ arenas primaryNames v k → DirectNestedHit B₀ arenas primaryNames e k
  | letBody {e t v b k} : arenas.nodes e.val = some (.Let t v b) →
      DirectNestedHit B₀ arenas primaryNames b k → DirectNestedHit B₀ arenas primaryNames e k

/-- Finite FIFO nested specialization closure (`ideas/kernel-end-statement.md` §3.2 line 383,
`ideas/inductive-admission.md` §§6–7, Astra M1·B5 closure separator):
- Assigns a list `auxKeys` of length `ι.nnested` matching `I.auxSorts` position-for-position
  (container head, member sort, raw level reading, abstracted parameter expressions).
- Pairwise distinct up to structural `AuxSpecKeyEq` (rejects duplicated keys!).
- Every direct nested container hit in any primary constructor of `block` appears in `auxKeys`
  (rejects omitted specializations such as dropping `List Tree` in `Tree.node : List Tree → Tree`!).
- Contiguous sibling registration in container family order. -/
def AuxDiscoverySpec {ζ₀ : Sigs} (E₀ : Env ζ₀) {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (block : Kernel.declaration.InductiveBlock) (preArenas : CapturedArenas)
    (ps : List U32) (hnodup : ps.Nodup) (hnl : ι.nlevels = ps.length) : Prop :=
  let primaryNames := block.types.val.map fun ty => ty.signature.«name»
  ∃ (auxKeys : List AuxSpecKey) (hlen : auxKeys.length = ι.nnested),
    -- Pairwise distinct structural keys (no duplicate specialization entries):
    (∀ (i j : Fin auxKeys.length), i ≠ j → ¬ AuxSpecKeyEq preArenas auxKeys[i] auxKeys[j]) ∧
    -- Position-for-position correspondence with `I.auxSorts`:
    (∀ (a : Fin ι.nnested),
      let k := auxKeys[a.val]'(by omega)
      B₀.coord k.containerOcc = some (.ind (I.auxSorts a).head (I.auxSorts a).sort) ∧
      k.containerSort = (I.auxSorts a).sort.val ∧
      k.abstractedParams.length = (I.auxSorts a).containerSig.nparams ∧
      ∃ (hrl : k.rawLevels.length = (I.auxSorts a).containerSig.nlevels),
        ∀ (j : Fin (I.auxSorts a).containerSig.nlevels),
          UnivDenotes preArenas.levels ps hnodup (k.rawLevels[j.val]'(by omega))
            (hnl ▸ (I.auxSorts a).levels j)) ∧
    -- Closure over all direct nested hits in submitted primary constructors (cannot omit `List Tree`):
    (∀ ind ∈ block.types.val, ∀ ctor ∈ ind.constructors.val, ∀ hit : AuxSpecKey,
      DirectNestedHit B₀ preArenas primaryNames ctor.signature.ty hit →
      ∃ a : Fin auxKeys.length, AuxSpecKeyEq preArenas auxKeys[a] hit) ∧
    -- Contiguous sibling registration in container family order:
    (∀ (a : Fin ι.nnested),
      let aux := I.auxSorts a
      let ns := aux.containerSig.nsorts
      ∃ (base : Nat) (hbase : base + ns ≤ auxKeys.length), a.val = base + aux.sort.val ∧
        ∀ (j : Fin ns),
          let kj := auxKeys[base + j.val]'(by omega)
          kj.containerSort = j.val ∧
          List.Forall₂ (UnivTreeEq preArenas preArenas) kj.rawLevels (auxKeys[a.val]'(by omega)).rawLevels ∧
          List.Forall₂ (ExprTreeEq preArenas preArenas) kj.abstractedParams (auxKeys[a.val]'(by omega)).abstractedParams)

/-- Submitted inductive block correspondence (`ideas/kernel-end-statement.md` §3.2 item 1, Item 7):
uses ONE pinned family-stage binding table `B_F` (`FamilyStageTable`) shared across all constructors,
`TypedFieldExchange`, and exact FIFO nested specialization closure `AuxDiscoverySpec`. -/
structure SubmittedIndCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (epoch eventIdx : Nat)
    (block : Kernel.declaration.InductiveBlock) (preArenas : CapturedArenas) : Prop where
  nsortsEq : ι.nsorts = block.types.val.length
  nparamsEq : ι.nparams = block.params.val
  levelsExist : ∃ (ps : List U32) (hnodup : ps.Nodup) (hnl : ι.nlevels = ps.length)
      (B_F : BindingTable (E₀.snoc (.«inductive» I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))),
    FamilyStageTable B₀ I block nsortsEq decor epoch eventIdx preArenas B_F ∧
    AuxDiscoverySpec E₀ B₀ I block preArenas ps hnodup hnl ∧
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
          ∃ (C_ty : Expr (ζ₀.snoc (.«inductive» ι)) ι.nlevels 0) (uC : Level ι.nlevels),
            TypedRead (E₀.snoc (.«inductive» I)) stageFRules B_F preArenas.nodes preArenas.levels
              ps hnodup .nil (fun _ => none) ctor.signature.ty
              (hnl ▸ C_ty) (.sort (hnl ▸ uC)) ∧
            TypeEqR (E₀.snoc (.«inductive» I)) stageFRules .nil C_ty
              (ctorHeadSpec (E₀.snoc (.«inductive» I)) .here s c Level.param
                (decor.ctorPerm (.inl s) c) (decor.srcFields (.inl s) c)).type
  fieldExchanges : ∀ (s : ι.SortIdx) (c : Fin (ι.allNctors s)),
    TypedFieldExchange E₀ I decor s c

/-- Global 0-based minor index of constructor `(idx, c)` across primary then auxiliary sorts. -/
def globalMinorIdx {ι : IndSig} (idx : ι.SortIdx) (c : Fin (ι.allNctors idx)) : Nat :=
  match idx with
  | .inl s => (Fin.encodeSigma ι.nctors ⟨s, c⟩).val
  | .inr a => Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val

/-- Pre-conversion oriented recursor rule RHS syntax check (`ideas/inductive-admission.md` §10
line 249, `ideas/kernel-end-statement.md` §3.2 line 386, Neon #4 & #5, Astra M1·B5):
`genRhs[idx, c] := λ P M m f, m_{mi} f (λ x : Δ_1, r_{t_1}.{recLvls} P M m k_1(x) (f_{h_1} x)) ...`
Checked directly on raw post-arena trees BEFORE conversion or use of the new ι rule:
- Peels exact `nBinders = nparams + nMotives + nMinors + arity` `Node.Lam` binders (refutes `Sort 0`).
- Spine head of the body is `Node.Bound minorDeBruijnIdx` targeting THAT constructor's minor `m_{mi}`
  (refutes self-redex `λ P M m => U.rec P M m U.mk`!).
- First `arity` spine arguments are the exact public field variables `Bound (arity - 1) .. Bound 0`.
- Remaining `nIhs` spine arguments are the exact IH terms in `publicIhOrder` order, each peeling
  `ihArity` `Lam`s and calling target recursor `r_{target}` at `psRec` on `P, M, m`, `allNindices target`
  index arguments, and major `f_{pubFieldIdx} x_0 .. x_{ihArity-1}` (refutes swapped IH slots!). -/
def OrientedRuleRhs {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (arenas : CapturedArenas)
    (recNameFor : ι.SortIdx → U32)
    (psRec : List U32)
    (idx : ι.SortIdx) (c : Fin (ι.allNctors idx)) (rhs : U32) : Prop :=
  let nMotives := ι.nsorts + ι.nnested
  let nMinors := Fin.sum ι.nctors + Fin.sum ι.auxNctors
  let arity := ι.allCtorArity idx c
  let nIhs := ι.allCtorNIhs idx c
  let nBinders := ι.nparams + nMotives + nMinors + arity
  let mi := globalMinorIdx idx c
  let minorDeBruijn := arity + (nMinors - 1 - mi)
  ∃ body,
    peelRawLams arenas.nodes nBinders rhs = some body ∧
    let (hd, args) := rawAppSpine arenas.nodes arenas.nodeCount body
    -- Head must be THAT constructor's bound minor `m_{mi}` (refutes self-redex & `Sort 0`):
    (∃ idxVal, arenas.nodes hd.val = some (.Bound idxVal) ∧ idxVal.val = minorDeBruijn) ∧
    args.length = arity + nIhs ∧
    -- First `arity` arguments are the exact public field variables `f_0 .. f_{arity-1}` in order:
    (∀ k : Fin arity,
      ∃ aVal idxVal,
        args[k.val]? = some aVal ∧
        arenas.nodes aVal.val = some (.Bound idxVal) ∧
        idxVal.val = arity - 1 - k.val) ∧
    -- Next `nIhs` arguments are the exact IH terms in `publicIhOrder` order:
    (∀ q : Fin nIhs,
      let coreIdx := publicIhCoreIdx decor idx c q
      let ihArity := ι.allCtorIhArity idx c coreIdx
      let target := ι.allCtorIhTarget idx c coreIdx
      let pubFieldIdx := ((decor.ctorPerm idx c).toLean (ι.allCtorIhFieldPos idx c coreIdx)).val
      ∃ ihNode ihBody,
        args[arity + q.val]? = some ihNode ∧
        peelRawLams arenas.nodes ihArity ihNode = some ihBody ∧
        let (rHd, rArgs) := rawAppSpine arenas.nodes arenas.nodeCount ihBody
        (∃ rName us,
          arenas.nodes rHd.val = some (.Const rName us) ∧
          NameHandleEq arenas.keys arenas.keys rName (recNameFor target) ∧
          (UniverseArgs.toList us).length = psRec.length ∧
          (∀ j : Fin psRec.length,
            ∃ lHandle pName,
              (UniverseArgs.toList us)[j.val]? = some lHandle ∧
              arenas.levels lHandle.val = some (.Param pName) ∧
              NameHandleEq arenas.keys arenas.keys pName psRec[j])) ∧
        rArgs.length = ι.nparams + nMotives + nMinors + ι.allNindices target + 1 ∧
        -- Parameters, motives, minors forwarded in exact order under `ihArity` extra binders:
        (∀ b : Fin (ι.nparams + nMotives + nMinors),
          ∃ argNode idxVal,
            rArgs[b.val]? = some argNode ∧
            arenas.nodes argNode.val = some (.Bound idxVal) ∧
            idxVal.val = ihArity + arity + (ι.nparams + nMotives + nMinors - 1 - b.val)) ∧
        -- Final major argument is `f_{pubFieldIdx} x_0 .. x_{ihArity-1}`:
        (∃ majNode,
          rArgs[ι.nparams + nMotives + nMinors + ι.allNindices target]? = some majNode ∧
          let (mHd, mArgs) := rawAppSpine arenas.nodes arenas.nodeCount majNode
          (∃ idxVal, arenas.nodes mHd.val = some (.Bound idxVal) ∧
            idxVal.val = ihArity + (arity - 1 - pubFieldIdx)) ∧
          mArgs.length = ihArity ∧
          ∀ x : Fin ihArity,
            ∃ xNode idxVal,
              mArgs[x.val]? = some xNode ∧
              arenas.nodes xNode.val = some (.Bound idxVal) ∧
              idxVal.val = ihArity - 1 - x.val))

/-- Generated package correspondence (`ideas/kernel-end-statement.md` §3.2 item 2 & public role
ordinals lines 390–395, Item 7):
- Exact §3.2 public role ordinals `[T_0..T_{m-1}, ctors..., T_0.rec..T_{m-1}.rec, T_0.rec_1..T_0.rec_N]`
  matching decoded names (`NameKeyDenotes`), kinds, arities, owner, metadata, and `SafeDecl`.
- Recursor signature checked in `stageCRules` and `.all`, matching `recrHeadSpecWithPerm`.
- Positionwise rule vector over `Fin (ι.allNctors idx)` matching constructor label (`rule.ctor`),
  `rule.nfields`, pre-conversion `OrientedRuleRhs`, `stageR0Rules` typing at `publicRuleRedexPiType`,
  and completed `.all` equality with `publicRuleSaturatedRedex`. -/
structure GeneratedRecCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.«inductive» I)).as}
    (B₁ : BindingTable (E₀.snoc (.«inductive» I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (block : Kernel.declaration.InductiveBlock) (preArenas : CapturedArenas)
    (installed : RowDelta) : Prop where
  exactRoles : ExactFreshRows preArenas (.Inductive block) installed
  roleCountEq :
    installed.rows.length = ι.nsorts + indTotalCtors block + ι.nsorts + ι.nnested
  nsortsEq : ι.nsorts = block.types.val.length
  recursorsMatch :
    ∃ (recNameFor : ι.SortIdx → U32),
      (∀ (s : Fin ι.nsorts),
        ∃ recDecl, installed.rows[indRecrOrd block s.val]? = some (recNameFor (.inl s), recDecl)) ∧
      (∀ (a : Fin ι.nnested),
        ∃ recDecl, installed.rows[indAuxRecrOrd block a.val]? = some (recNameFor (.inr a), recDecl)) ∧
      ∀ (idx : ι.SortIdx),
        let rowPos := match idx with
          | .inl s => indRecrOrd block s.val
          | .inr a => indAuxRecrOrd block a.val
        ∃ (recDecl : Kernel.env.Decl)
          (nParams nIndices nMotives nMinors : Usize) (rules : alloc.vec.Vec Kernel.env.Rule)
          (kFlag : Bool) (indName : U32)
          (psRec : List U32) (hnodup : psRec.Nodup)
          (hpsLen : psRec.length = (if decor.onlyProp then ι.nlevels else ι.nlevels + 1))
          (hrulesLen : rules.val.length = ι.allNctors idx),
          installed.rows[rowPos]? = some (recNameFor idx, recDecl) ∧
          SafeDecl recDecl ∧
          recDecl.params.val = psRec ∧
          recDecl.kind = .Recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
          nParams.val = ι.nparams ∧
          nIndices.val = ι.allNindices idx ∧
          nMotives.val = ι.nsorts + ι.nnested ∧
          nMinors.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
          (match idx with
           | .inl s =>
             let ind := block.types.val[s.val]'(by omega)
             NameHandleEq preArenas.keys installed.postArenas.keys ind.signature.«name» indName
           | .inr _ => True) ∧
          let ls : Fin ι.nlevels → Level psRec.length := fun j =>
            if hop : decor.onlyProp then
              .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
            else
              .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          let l : Level psRec.length :=
            if hop : decor.onlyProp then .zero
            else .param ⟨0, by simp [hop] at hpsLen; omega⟩
          (∃ (R_ty : Expr (ζ₀.snoc (.«inductive» ι)) psRec.length 0) (uR : Level psRec.length),
            TypedRead (E₀.snoc (.«inductive» I)) stageCRules B₁ installed.postArenas.nodes
              installed.postArenas.levels psRec hnodup .nil (fun _ => none)
              recDecl.ty R_ty (.sort uR) ∧
            TypeEqR (E₀.snoc (.«inductive» I)) stageCRules .nil R_ty
              (recrHeadSpecWithPerm (E₀.snoc (.«inductive» I)) .here idx ls l decor).type ∧
            (E₀.snoc (.«inductive» I))[.nil] ⊢ R_ty ≡
              (recrHeadSpecWithPerm (E₀.snoc (.«inductive» I)) .here idx ls l decor).type typ) ∧
          ∀ (c : Fin (ι.allNctors idx)),
            let rule := rules.val[c.val]'(by omega)
            rule.nfields.val = ι.allCtorArity idx c ∧
            -- Positionwise constructor label match (primary constructors match submitted ctor name):
            (match idx, c with
             | .inl s, c =>
               let ind := block.types.val[s.val]'(by omega)
               ∃ hc : c.val < ind.constructors.val.length,
                 NameHandleEq preArenas.keys installed.postArenas.keys
                   (ind.constructors.val[c.val]'hc).signature.«name» rule.ctor
             | .inr _, _ => True) ∧
            -- Pre-conversion oriented RHS syntax (refutes `Sort 0`, self-redex, swapped IHs):
            OrientedRuleRhs decor installed.postArenas recNameFor psRec idx c rule.rhs ∧
            -- Symbolic redex typing in `stageR0Rules` at `publicRuleRedexPiType` AND completed
            -- equality with `publicRuleSaturatedRedex`:
            let redexPi := publicRuleRedexPiType (E₀.snoc (.«inductive» I)) .here ls l decor idx c
            let redexCtx := publicRuleRedexCtx (E₀.snoc (.«inductive» I)) .here ls l decor idx c
            let redexRet := publicRuleRedexRet (E₀.snoc (.«inductive» I)) .here ls decor idx c
            let satRedex := publicRuleSaturatedRedex (E₀.snoc (.«inductive» I)) .here ls l decor idx c
            ∃ (rhsExpr : Expr (ζ₀.snoc (.«inductive» ι)) psRec.length 0),
              TypedRead (E₀.snoc (.«inductive» I)) stageR0Rules B₁ installed.postArenas.nodes
                installed.postArenas.levels psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
                installed.postArenas.levels psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              let allVars : Fin (ι.casesEnd + ι.allCtorArity idx c) →
                  Expr (ζ₀.snoc (.«inductive» ι)) psRec.length (ι.casesEnd + ι.allCtorArity idx c) :=
                fun v => .var v
              (E₀.snoc (.«inductive» I))[redexCtx] ⊢
                (rhsExpr.wkClosed.apps allVars) ≡ satRedex : redexRet

/-- Named weaker positional inductive clause (`PositionalInductiveOnlySound`, §3.2 line 399,
Item 7, Neon #4): requires `KInductive.Denotes`, recursor signature formation, and typing of each
actual rule RHS at its positional symbolic redex Π-type `posRuleRedexPiType` (refuting `Sort 0`
while intentionally omitting pre-conversion orientation). -/
structure PositionalIndCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.«inductive» I)).as}
    (B₁ : BindingTable (E₀.snoc (.«inductive» I)) pre₁)
    (block : Kernel.declaration.InductiveBlock) (installed : RowDelta) : Prop where
  wf : InductiveBlockWF E₀ I
  kIndDenotes :
    ∃ kI : KInductive,
      KInductive.Denotes (E₀.snoc (.«inductive» I)) .here kI
        ((E₀.snoc (.«inductive» I)).get .here).block
  nsortsEq : ι.nsorts = block.types.val.length
  nparamsEq : ι.nparams = block.params.val
  recursorRulesTyped :
    ∀ (idx : ι.SortIdx),
      ∃ (recName : U32) (recDecl : Kernel.env.Decl)
        (nParams nIndices nMotives nMinors : Usize) (rules : alloc.vec.Vec Kernel.env.Rule)
        (kFlag : Bool) (indName : U32) (psRec : List U32) (hnodup : psRec.Nodup)
        (onlyProp : Bool)
        (hpsLen : psRec.length = (if onlyProp then ι.nlevels else ι.nlevels + 1))
        (hrulesLen : rules.val.length = ι.allNctors idx),
        (recName, recDecl) ∈ installed.rows ∧
        SafeDecl recDecl ∧
        recDecl.params.val = psRec ∧
        recDecl.kind = .Recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
        (∃ R_ty uR,
          TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
            installed.postArenas.levels psRec hnodup .nil (fun _ => none)
            recDecl.ty R_ty (.sort uR)) ∧
        let ls : Fin ι.nlevels → Level psRec.length := fun j =>
          if hop : onlyProp then
            .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          else
            .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        let l : Level psRec.length :=
          if hop : onlyProp then .zero
          else .param ⟨0, by simp [hop] at hpsLen; omega⟩
        ∀ (c : Fin (ι.allNctors idx)),
          let rule := rules.val[c.val]'(by omega)
          let redexPi := posRuleRedexPiType (E₀.snoc (.«inductive» I)) .here ls l idx c
          ∃ rhsExpr,
            TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
              installed.postArenas.levels psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr redexPi

/-! ### §3.1 `StepDecl` (full vs positional-only inductive clause) -/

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
            (A₀ : Expr W₀.ζ sig.params.val.length 0) (u : Level sig.params.val.length)
            (Hspec : HeadSpec (W₀.ζ.snoc .quot) sig.params.val.length),
            B₀.coord occEq = some (.ind ηEq ⟨0, by decide⟩) ∧
            (W₀.E.get ηEq).block = Eq.block ∧
            -- Read submitted `sig.ty` in predecessor `W₀` (Neon #9 / Astra M1·H12):
            TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
              sig.params.val hnodup .nil (fun _ => none) sig.ty A₀ (.sort u) ∧
            quotHeadSpec (W₀.E.snoc (.quot ηEq)) .here kq
              ((List.finRange sig.params.val.length).map Level.param) = some Hspec ∧
            let A : Expr (W₀.ζ.snoc .quot) sig.params.val.length 0 :=
              A₀.map (Env.Prefix.step (E₁ := W₀.E) (entry := .quot ηEq) .refl).sigs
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
            -- Ctor must precede either eliminator (Neon #10):
            (qkind = .Lift ∨ qkind = .Induction →
              ∃ occMk, B₀.coord occMk = some (.quotMk ηQuot)) ∧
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
        (decor : IndBlockDecor (W₀.E.snoc (.«inductive» I)) .here)
        (ext : W₀.E.as ⟶ W₁.E.as),
        InductiveBlockWF W₀.E I ∧
        HEq (Env.Prefix.step (E₁ := W₀.E) (entry := .«inductive» I) .refl) ext ∧
        -- Bind all `m + C + m + N` installed public roles at their exact §3.2 ordinals:
        let η₁ : Head W₁.ζ (.«inductive» ι) := hζ ▸ Head.here
        let formerAdded : List (Occurrence × RoleCoord (ζ := W₁.ζ)) :=
          (List.finRange ι.nsorts).map fun s =>
            ({ epoch, eventIdx := captured.eventIdx, rowInBlock := indFormerOrd s.val }, .ind η₁ s)
        let ctorAdded : List (Occurrence × RoleCoord (ζ := W₁.ζ)) :=
          (List.finRange ι.nsorts).flatMap fun s =>
            (List.finRange (ι.nctors s)).map fun c =>
              ({ epoch, eventIdx := captured.eventIdx, rowInBlock := indCtorOrd block s.val c.val },
                .ctor η₁ s c)
        let primRecAdded : List (Occurrence × RoleCoord (ζ := W₁.ζ)) :=
          (List.finRange ι.nsorts).map fun s =>
            ({ epoch, eventIdx := captured.eventIdx, rowInBlock := indRecrOrd block s.val },
              .recr η₁ (.inl s))
        let auxRecAdded : List (Occurrence × RoleCoord (ζ := W₁.ζ)) :=
          (List.finRange ι.nnested).map fun a =>
            ({ epoch, eventIdx := captured.eventIdx, rowInBlock := indAuxRecrOrd block a.val },
              .recr η₁ (.inr a))
        BindingsExtend W₀ W₁ ext (formerAdded ++ ctorAdded ++ primRecAdded ++ auxRecAdded) ∧
        ∃ (B₁' : BindingTable (W₀.E.snoc (.«inductive» I))
            (Env.Prefix.trans (Env.Prefix.trans W₀.seedFromPUnit W₀.aboveSeed) (Env.Prefix.step .refl))),
          HEq B₁ B₁' ∧
          B₁'.indDecor .here = some decor ∧
          (if fullInd then
            SubmittedIndCorresp W₀.E B₀ I decor epoch captured.eventIdx block captured.preArenas ∧
            GeneratedRecCorresp W₀.E I B₁' decor block captured.preArenas rows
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
