# Session theorem, theory side: worlds, coupling and settlement arms

**Draft by the Fable reviewer for joint review with the Astra reviewer. Unsigned; no proof work is authorized from it.** It is proved against `session-interface.md` and uses its names: slot type `H` with `index : H → Nat`, `Cells H`, `SignatureView H`, `KindView H`, `RowView H`, `DeclView H`, `RecordView H`, `Cut H`, `Placement`, `NamedPlacement`, `atName`, `resolveAt`, `supportAt`, `onCoordinates`. Sections 1 and 2 are the parts of the interface this plan proposes; they move into `session-interface.md` once both reviewers agree.

## Scope

The theory library imports Metalean only. It defines the world at a cut, the two binding tables every scope reads through, the coupling `CutSem` that the checker's soundness consumes, and proves for each submission kind that a coupled world at a cut and that kind's local evidence give a coupled world at the next cut that realizes the step, keeps the catalogue equation and keeps the axiom ledger. It proves the seed case and passes query evidence through. It proves nothing about Rust, cells' provenance, spelling contexts or footprints.

The arms for safe inductive blocks, ordinary and nested, are a named interface `IndArm` here; the inductive milestone proves it. The native reductions are not carried by the coupling: the refinement derives them at each check from the coupling's row readings and the extraction milestone's native theorem.

Where this page uses a name of the signed statement (`TypedRead`, `ExprDenotes`, `BindingTable`, `RoleCoord`, `IndBlockDecor`, `denoteCoord`, `litC`, `litN`, `BindingsExtend`, `PropProjMotiveOKStable`) it means the pure counterpart over `H` and `Cells H` that the interface defines by moving the definition verbatim under the views. Source lines are those of `kernel/verification/refinement` at `kernel-metatheory` `835d327e5a`: E = `src/LeapRefinement/EndStatement`, IB = `layered/Layered/Check/InductiveBridge.lean`, FR = `layered/Layered/Check/FootprintRestrict.lean`, MO = `layered/Layered/Nbe/Motives.lean`.

## 1. Proposed interface: worlds, tables, well-formed cuts, coupling

Throughout, `variable {H : Type} [DecidableEq H] (index : H → Nat)`.

### 1.1 Rows of a cut

```lean
/-- An installed row with the name its key denotes, its placement and the cells at the end of the call that installed it. -/
structure PlacedRow (H : Type) where
  name : Lean.Name
  occ : Placement
  row : RowView H
  cells : Cells H
  safeRecord : Bool

def RowView.Safe (r : RowView H) : Prop := r.unsafeFlag = false ∧ r.partialFlag = false

/-- The name a key slot denotes in `c`, when its finite derivation exists. -/
noncomputable def decodeName (c : Cells H) (s : H) : Option Lean.Name :=
  open Classical in if h : ∃ nm, NameDenotes c.key (index s) nm then some h.choose else none

noncomputable def RecordView.placed (q : RecordView H) : List (PlacedRow H) :=
  q.rows.zipIdx.filterMap fun ((k, r), i) =>
    (decodeName index q.after k).map fun nm =>
      ⟨nm, ⟨q.epoch, q.eventIdx, i⟩, r, q.after, q.submittedSafe⟩

noncomputable def Cut.rows : Cut H → List (PlacedRow H)
  | .fresh _ => []
  | .snoc h q => h.rows ++ q.placed index

noncomputable def Cut.named (h : Cut H) : List NamedPlacement :=
  (h.rows index).map fun r => ⟨r.name, r.occ, decide r.row.Safe⟩

def Cut.safeOccs (h : Cut H) : List Placement :=
  ((h.rows index).filter (·.safeRecord)).map (·.occ)

/-- A retained safe axiom row with the cut it was introduced at. -/
structure AxiomRow (H : Type) where
  occ : Placement
  intro : Cut H
  row : RowView H
  cells : Cells H

noncomputable def Cut.safeAxioms : Cut H → List (AxiomRow H)
  | .fresh _ => []
  | .snoc h q => h.safeAxioms ++
      (if q.submittedSafe then
        (q.placed index).filterMap fun r =>
          match r.row.kind with
          | .axiomRow => some ⟨r.occ, h, r.row, r.cells⟩
          | _ => none
      else [])
```

`NameDenotes` is the interface's finite derivation relation on key cells (E/Realizes.lean:25 context). `decodeName_eq_some : decodeName index c s = some nm ↔ NameDenotes c.key (index s) nm` holds because the relation is functional (root rule and one parent edge per cell). The lookups `atName`, `resolveAt`, `supportAt` of the interface are used on the plain list `h.named` (the interface's `Catalogue` without its two proof fields; the proofs are fields of `CutWF` below, so that definitions never depend on proofs).

### 1.2 Worlds and tables

A theory world has no scope-indexed tables. Its tables at a scope are computed from the cut's rows and the scope's key cells, so `resolve` and `support` are the catalogue's by construction and `coord`, `indDecor` do not depend on the scope.

```lean
structure TWorld where
  ζseed : Sigs
  ζ : Sigs
  seedEnv : Env ζseed
  E : Env ζ
  seedFromPUnit : Env.Prefix punitEnv seedEnv
  aboveSeed : Env.Prefix seedEnv E
  coord : Placement → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ o₁ o₂ rc, coord o₁ = some rc → coord o₂ = some rc → o₁ = o₂
  seedPriv : ∀ o rc, coord o = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
      (Env.Prefix.trans seedFromPUnit aboveSeed).sigs).position

abbrev TWorld.pre (W : TWorld) : punitEnv.as ⟶ W.E.as := Env.Prefix.trans W.seedFromPUnit W.aboveSeed

/-- The public table: every installed row resolves, flagged rows included. The signed statement reads through it. -/
noncomputable def TWorld.pub (W : TWorld) (h : Cut H) (c : Cells H) : BindingTable H W.E W.pre where
  resolve s := resolveAt (h.named index) (decodeName index c) s
  coord := W.coord
  indDecor := W.indDecor
  coordInj := W.coordInj
  seedPriv := W.seedPriv
  support k := supportAt (h.named index) fixedSpellings k

/-- The checker table: the public table restricted to placements that have a coordinate. The checker's soundness reads through it. -/
noncomputable def TWorld.chk (W : TWorld) (h : Cut H) (c : Cells H) : BindingTable H W.E W.pre :=
  { W.pub index h c with
    resolve := fun s => onCoordinates W.coord ((W.pub index h c).resolve s)
    support := fun k => onCoordinates W.coord ((W.pub index h c).support k) }

/-- The logical world a row or a check reads in. -/
noncomputable def TWorld.logical (W : TWorld) (hE : EnvWF W.E) (h : Cut H) (c : Cells H)
    (ps : List H) (hnd : ps.Nodup) : LogicalWorld H :=
  ⟨W.ζ, W.E, hE, W.pre, W.chk index h c, c.node, c.level, ps, hnd, false, false⟩
```

`LogicalWorld H` is MO:65-76 under the views. The refinement's bridge defines the signed `World` of a cut as the pullback `atScope sc := W.pub index (view h) (view sc.arenas)` for every stage, so `ScopeResolveEq` and the two scope-invariance conjuncts of `CatalogueEq` hold by `atName`'s graph lemma and by definition; the theory states and proves only what is left of `CatalogueEq` (`CatOK` below).

### 1.3 Well-formed cuts

`CutWF` is pure and is proved by the refinement for every cut of a reachable prefix. The theory uses exactly these fields.

```lean
def CellsLe (a b : Cells H) : Prop :=
  (∀ i x, a.node i = some x → b.node i = some x) ∧
  (∀ i x, a.level i = some x → b.level i = some x) ∧
  (∀ i x, a.key i = some x → b.key i = some x)

/-- What the installed rows of a safe constant or quotient record are, relative to its submitted signature. -/
def SingleRowShape (q : RecordView H) (sig : SignatureView H) (kindOK : KindView H → Prop) : Prop :=
  ∃ r : RowView H, q.rows = [(sig.name, r)] ∧ r.name = sig.name ∧ r.params = sig.params ∧ r.ty = sig.ty ∧
    r.Safe ∧ kindOK r.kind ∧ ∃ nm, NameDenotes q.before.key (index sig.name) nm

def RecordShape (q : RecordView H) : Prop :=
  match q.submittedSafe, q.submitted with
  | false, _ => ∀ p ∈ q.rows, ¬ p.2.Safe
  | true, .axiomRow sig false => SingleRowShape index q sig (· = .axiomRow)
  | true, .definition d .safe => SingleRowShape index q d.sig (fun k => ∃ hints, k = .definition d.value hints)
  | true, .theoremRow sig _ => SingleRowShape index q sig (· = .opaqueRow)
  | true, .opaqueRow sig _ false => SingleRowShape index q sig (· = .opaqueRow)
  | true, .quotient sig kind => SingleRowShape index q sig (· = .quotient (quotTag kind)) ∧
      NameDenotes q.before.key (index sig.name) (quotName kind)
  | true, .block _ _ => True
  | true, _ => False

inductive CutWF : Cut H → Prop
  | fresh (e : Nat) : CutWF (.fresh e)
  | snoc {h : Cut H} {q : RecordView H} :
      CutWF h →
      ((h.snoc q).rows index).map (·.name) |>.Nodup →
      ((h.snoc q).rows index).map (·.occ) |>.Nodup →
      (q.placed index).length = q.rows.length →
      CellsLe q.before q.after →
      (∀ r ∈ h.rows index, CellsLe r.cells q.before) →
      RecordShape index q →
      CutWF (h.snoc q)
```

`quotTag` maps the four submitted kinds to the stored tags `"type"`, `"ctor"`, `"lift"`, `"ind"` and `quotName` to `` `Quot ``, `` `Quot.mk ``, `` `Quot.lift ``, `` `Quot.ind `` (E/Realizes.lean:156-160, 1570-1576). The fourth premise says every installed key denotes a name in the cells after the call. `r.params = sig.params` and `r.ty = sig.ty` are stronger than the signed `InstalledSigMatches` and true of the kernel: `Signature::into_decl` copies the three fields (`kernel/src/declaration.rs:167-189` at pin `55f09f3508`), so no tree comparison across cells is needed on the theory side. Block records carry no shape here; the inductive milestone states theirs.

### 1.4 The coupling

```lean
/-- The reserved facts the checker's soundness uses, stated on the tables, not on a spelling context. `B` is any `W.chk index h c`; `support`, `coord` and `indDecor` do not depend on `c`. -/
structure Reserved (W : TWorld) (B : BindingTable H W.E W.pre) : Prop where
  nat : ∀ occ, B.support `Nat = some occ →
    ∃ natT : Expr W.ζ 0 0, litC W.E B `Nat [] = some natT ∧
      ∀ k : Nat, ∃ t : Expr W.ζ 0 0, litN W.E B k = some t ∧ (W.E[.nil] ⊢ t : natT)
  zero : ∀ occ, B.support `Nat.zero = some occ → ∃ t : Expr W.ζ 0 0, litC W.E B `Nat.zero [] = some t
  succ : ∀ occ, B.support `Nat.succ = some occ → ∃ t : Expr W.ζ 0 0, litC W.E B `Nat.succ [] = some t
  bool : ∀ occ, B.support `Bool = some occ →
    ∃ boolT bt bf : Expr W.ζ 0 0, litC W.E B `Bool [] = some boolT ∧
      litC W.E B `Bool.true [] = some bt ∧ litC W.E B `Bool.false [] = some bf ∧
      (W.E[.nil] ⊢ bt : boolT) ∧ (W.E[.nil] ⊢ bf : boolT)
  eq : ∀ occ rc, B.support `Eq = some occ → B.coord occ = some rc →
    ∃ ηEq : Head W.ζ (.inductive Eq.sig), rc = .ind ηEq ⟨0, by decide⟩ ∧ (W.E.get ηEq).block = Eq.block

structure CutSem (h : Cut H) (W : TWorld) : Prop where
  /-- Every safe row reads, in the cells it was installed in, as the entry its placement is bound to. -/
  rows : ∀ (hE : EnvWF W.E) (r : PlacedRow H), r ∈ h.rows index → r.safeRecord = true →
    RowReads (W.logical index hE h r.cells [] .nil) r.row r.occ
  ctorKind : ∀ (r : PlacedRow H) {ι} (η : Head W.ζ (.inductive ι)) s c, r ∈ h.rows index →
    W.coord r.occ = some (.ctor η s c) → ∃ parent np nf, r.row.kind = .ctor parent np nf
  /-- A quotient role is bound only at the row of the primitive's name. -/
  quotName : ∀ (r : PlacedRow H) (η : Head W.ζ .quot), r ∈ h.rows index →
    (W.coord r.occ = some (.quotTy η) → r.name = `Quot) ∧
    (W.coord r.occ = some (.quotMk η) → r.name = `Quot.mk) ∧
    (W.coord r.occ = some (.quotLift η) → r.name = `Quot.lift) ∧
    (W.coord r.occ = some (.quotInd η) → r.name = `Quot.ind)
  quotOne : ∀ η₁ η₂ : Head W.ζ .quot, η₁ = η₂
  reserved : ∀ c : Cells H, Reserved W (W.chk index h c)
  propProj : PropProjMotiveOKStable W.E W.pre

/-- What is left of the signed `CatalogueEq` once tables are computed: the exact domain of `coord` and a bound occurrence for every public role. -/
structure CatOK (h : Cut H) (W : TWorld) : Prop where
  dom : ∀ o, (∃ rc, W.coord o = some rc) ↔ o ∈ h.safeOccs index
  roles : ∀ (sig : Sig) (η : Head W.ζ sig), RolesBound W sig η
```

`RowReads` is `RowReadsAsC` (MO:720-812) under the views. `RolesBound` is the last conjunct of the signed `CatalogueEq` (E/Realizes.lean:1754-1770) with `(W.atScope sc).coord` replaced by `W.coord`. `PropProjMotiveOKStable` is FR:420-427, already a statement about an environment and its seed prefix only. The `reserved` clauses are those of `WorldAgreesC.reservedBuiltins` (MO:890-905) with `g.resolve sp = some n` and the row's safety replaced by `support sp = some occ`; the refinement recovers the original form from `spellingsAgree`. The `String.ofList` clause is not part of the coupling: section 6 states what replaces it. `CutSem` constrains only worlds this theory builds; no theorem here takes an arbitrary realization as input.

## 2. Proposed interface: evidence per kind and what the arms return

### 2.1 Evidence the refinement supplies

Every item quantifies over all coupled worlds at the predecessor cut, so the producer chooses no world and supplies no global typing. `h` is the predecessor cut and `q` the record.

```lean
/-- Evidence for a safe axiom, definition, theorem or opaque record: the submitted type, and the submitted body when there is one, read coherently before the call. -/
def ConstEvidence (h : Cut H) (q : RecordView H) (sig : SignatureView H) (val : Option H) (isThm : Bool) : Prop :=
  ∀ (W : TWorld) (hE : EnvWF W.E), CatOK index h W → CutSem index h W →
    ∃ (hnd : sig.params.Nodup) (A : Expr W.ζ sig.params.length 0) (u : Level sig.params.length),
      TypedRead W.E .all (W.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
        (fun _ => none) sig.ty A (.sort u) ∧
      ProjTeleOK W.E (W.chk index h q.before) q.before.node sig.ty A ∧
      (isThm = true → u = .zero) ∧
      ∀ v, val = some v → ∃ v' : Expr W.ζ sig.params.length 0,
        TypedRead W.E .all (W.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
          (fun _ => none) v v' A ∧
        ProjTeleOK W.E (W.chk index h q.before) q.before.node v v'

/-- The names a constant record may not take: the reserved inductive, constructor and quotient names. -/
def ConstNameOK (q : RecordView H) (sig : SignatureView H) : Prop :=
  ∀ nm, NameDenotes q.before.key (index sig.name) nm →
    nm ∉ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind]

/-- Evidence for the quotient type: `Eq` is a safe row of the predecessor cut, and for the canonical `Eq` head the submitted type reads as, and converts to, the primitive's type in the one-entry extension. -/
def QuotTypeEvidence (h : Cut H) (q : RecordView H) (sig : SignatureView H) : Prop :=
  (∃ r ∈ h.rows index, r.name = `Eq ∧ r.safeRecord = true) ∧
  ∀ (W : TWorld) (hE : EnvWF W.E), CatOK index h W → CutSem index h W →
    ∀ ηEq : Head W.ζ (.inductive Eq.sig), (W.E.get ηEq).block = Eq.block →
      ∃ (hnd : sig.params.Nodup) (A₀ : Expr W.ζ sig.params.length 0) (u : Level sig.params.length)
        (Hspec : HeadSpec (W.ζ.snoc .quot) sig.params.length),
        TypedRead W.E .all (W.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
          (fun _ => none) sig.ty A₀ (.sort u) ∧
        ProjTeleOK W.E (W.chk index h q.before) q.before.node sig.ty A₀ ∧
        quotHeadSpec (W.E.snoc (.quot ηEq)) .here .type
          ((List.finRange sig.params.length).map Level.param) = some Hspec ∧
        ((W.E.snoc (.quot ηEq))[.nil] ⊢ A₀.map (Env.Prefix.step .refl).sigs ≡ Hspec.type typ) ∧
        ((W.E.snoc (.quot ηEq))[.nil] ⊢ A₀.map (Env.Prefix.step .refl).sigs : .sort u)

/-- Evidence for `Quot.mk`, `Quot.lift`, `Quot.ind`: the quotient type (and for the eliminators the constructor) is a safe row of the predecessor cut, and for the quotient head the submitted type reads as, and converts to, the primitive's type. -/
def QuotMemberEvidence (h : Cut H) (q : RecordView H) (sig : SignatureView H) (kq : KQuotKind) : Prop :=
  (∃ r ∈ h.rows index, r.name = `Quot ∧ r.safeRecord = true ∧ r.row.kind = .quotient "type") ∧
  (kq ≠ .mk → ∃ r ∈ h.rows index, r.name = `Quot.mk ∧ r.safeRecord = true ∧ r.row.kind = .quotient "ctor") ∧
  ∀ (W : TWorld) (hE : EnvWF W.E), CatOK index h W → CutSem index h W →
    ∀ ηQ : Head W.ζ .quot,
      ∃ (hnd : sig.params.Nodup) (A : Expr W.ζ sig.params.length 0) (u : Level sig.params.length)
        (Hspec : HeadSpec W.ζ sig.params.length),
        quotHeadSpec W.E ηQ kq ((List.finRange sig.params.length).map Level.param) = some Hspec ∧
        TypedRead W.E .all (W.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
          (fun _ => none) sig.ty A (.sort u) ∧
        ProjTeleOK W.E (W.chk index h q.before) q.before.node sig.ty A ∧
        (W.E[.nil] ⊢ A ≡ Hspec.type typ)

/-- Evidence for a successful query at settled cut `h`: the signed postcondition in every coupled world. -/
def QueryEvidence (h : Cut H) (obs : QueryView H) : Prop :=
  ∀ (W : TWorld) (hE : EnvWF W.E), CatOK index h W → CutSem index h W → QueryPostT index h W obs
```

`QueryView` collects the fields of the signed query observation under the views and `QueryPostT` is the signed `QueryPost` (E/Statement.lean:215-262) with `W.atScope scPre` and `W.atScope scPost` replaced by `W.pub index h obs.before` and `W.pub index h obs.after`. A flagged record needs no evidence beyond `RecordShape`.

### 2.2 The step relation and what an arm returns

The pure step relation is the signed `StepDeclCore` (E/Realizes.lean:1414-1643) with three kinds of conjunct removed, because the bridge adds them back from facts that are not about Metalean: the installed-row shape (`rows.rows = …`, `SafeDecl d`, `d.kind = …`, `InstalledSigMatches`, `ExprTreeEq`, `ExactFreshRows`, `rows.removed = []`), the two `ScopeResolveEq` conjuncts (tables are computed), and the `NameKeyDenotes` of a quotient's submitted name (it is `RecordShape`).

```lean
def BindingsExtendT (W₀ W₁ : TWorld) (ext : W₀.E.as ⟶ W₁.E.as)
    (added : List (Placement × RoleCoord (ζ := W₁.ζ))) : Prop :=
  W₁.ζseed = W₀.ζseed ∧ HEq W₁.seedEnv W₀.seedEnv ∧
  HEq (Env.Prefix.trans W₀.aboveSeed ext) W₁.aboveSeed ∧
  (∀ o rc₀, W₀.coord o = some rc₀ → W₁.coord o = some (rc₀.map ext.sigs)) ∧
  (∀ o rc₁, W₁.coord o = some rc₁ →
    (∃ rc₀, W₀.coord o = some rc₀ ∧ rc₁ = rc₀.map ext.sigs) ∨ (o, rc₁) ∈ added) ∧
  (∀ p ∈ added, W₀.coord p.1 = none ∧ W₁.coord p.1 = some p.2) ∧
  (∀ {ι} (η : Head W₀.ζ (.inductive ι)) (d : IndBlockDecor W₀.E η),
    W₀.indDecor η = some d → W₁.indDecor (η.map ext.sigs) = some (d.map ext))

/-- The step of a safe constant record that binds one head of kind `kind` with entry `mk A v`. -/
def StepConst (h : Cut H) (q : RecordView H) (sig : SignatureView H) (val : Option H) (isThm : Bool)
    (kind : ConstKind) (W₀ W₁ : TWorld) : Prop :=
  ∃ (hnd : sig.params.Nodup) (A : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (entry : Entry W₀.ζ (.const kind sig.params.length)),
    TypedRead W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
      (fun _ => none) sig.ty A (.sort u) ∧
    (W₀.E[.nil] ⊢ A : .sort u) ∧ (isThm = true → u = .zero) ∧
    (match val with
     | none => kind = .axiom ∧ HEq entry (Entry.axiom A)
     | some v => ∃ v' : Expr W₀.ζ sig.params.length 0,
         TypedRead W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
           (fun _ => none) v v' A ∧ (W₀.E[.nil] ⊢ v' : A) ∧
         ((kind = .def ∧ HEq entry (Entry.def A v')) ∨ (kind = .opaque ∧ HEq entry (Entry.opaque A)))) ∧
    ∃ hζ : W₁.ζ = W₀.ζ.snoc (.const kind sig.params.length), HEq W₁.E (W₀.E.snoc entry) ∧
      ∃ ext : W₀.E.as ⟶ W₁.E.as,
        BindingsExtendT W₀ W₁ ext
          [(⟨q.epoch, q.eventIdx, 0⟩, .const kind sig.params.length (hζ ▸ Head.here))]

def StepFlagged (W₀ W₁ : TWorld) : Prop :=
  ∃ (_ : W₁.ζ = W₀.ζ) (_ : HEq W₁.E W₀.E) (ext : W₀.E.as ⟶ W₁.E.as),
    HEq (Env.Prefix.refl (E := W₀.E)) ext ∧ BindingsExtendT W₀ W₁ ext []
```

`StepQuotType` and `StepQuotMember` are the two quotient arms of the signed text (E/Realizes.lean:1547-1602) under the same three removals; `StepInd fullInd` is the inductive arm (:1603-1642), stated by the inductive milestone. `StepT fullInd h q W₀ W₁` dispatches on `q.submittedSafe` and `q.submitted` exactly as the signed definition does, with `False` at a safe `mutualDefs`. `TDiagram H` is the signed `Diagram` over `Cut H` and `TWorld` with `Le`, `extend`, `extend_le`, `extend_self` (`src/LeapRefinement/Session/Diagram.lean:20-63`, copied). `RealizesT fullInd D h hh` is the signed recursion (E/Realizes.lean:1681-1686) with `FreshSeedEq` reduced to its first four conjuncts and `∀ o, W.coord o = none`, `∀ η, W.indDecor η = none`.

```lean
/-- The signed `AxiomLedger` over theory worlds. `Cut.safeAxioms` lists, for every row of kind `axiomRow` of a safe record, its placement, the predecessor cut it was introduced at, the row and its cells. -/
def LedgerT (D : TDiagram H) (h : Cut H) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  (∀ a ∈ h.safeAxioms index, ∃ (hhI : D.inDom a.intro)
      (preI : (D.world a.intro hhI).E.as ⟶ W.E.as) (η : Head W.ζ (.const .axiom a.row.params.length))
      (hnd : a.row.params.Nodup) (A₀ : Expr (D.world a.intro hhI).ζ a.row.params.length 0),
      W.coord a.occ = some (.const .axiom a.row.params.length η) ∧
      ExprDenotes (D.world a.intro hhI).E .all ((D.world a.intro hhI).pub index a.intro a.cells)
        a.cells.node a.cells.level a.row.params hnd .nil (fun _ => none) a.row.ty A₀ ∧
      (W.E.get η).constType = A₀.map preI.sigs) ∧
  (∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    ∃ a ∈ h.safeAxioms index, a.row.params.length = nl ∧ W.coord a.occ = some (.const .axiom nl η))

def CutOKT (fullInd : Bool) (D : TDiagram H) (h : Cut H) (hh : D.inDom h) : Prop :=
  RealizesT index fullInd D h hh ∧ EnvWF (D.world h hh).E ∧ CatOK index h (D.world h hh) ∧ LedgerT index D h hh

/-- What every arm proves: the next cut is realized, catalogued, ledgered and coupled. -/
def ArmGoal (fullInd : Bool) (D : TDiagram H) (h : Cut H) (q : RecordView H) (hh : D.inDom h) : Prop :=
  ∃ W₁ : TWorld,
    CutOKT index fullInd (D.extend (h.snoc q) W₁ hh) (h.snoc q) (D.extend_self _ _ _) ∧
    CutSem index (h.snoc q) W₁

/-- The interface the inductive milestone discharges, for a safe block record. -/
def IndArm (fullInd : Bool) : Prop :=
  ∀ (D : TDiagram H) (h : Cut H) (q : RecordView H) (hh : D.inDom h) params types,
    q.submittedSafe = true → q.submitted = .block params types → CutWF index (h.snoc q) →
    (∀ h' hh', CutOKT index fullInd D h' hh') → CutSem index h (D.world h hh) →
    IndEvidence index fullInd h q → ArmGoal index fullInd D h q hh
```

`IndEvidence` is the inductive milestone's deliverable from the refinement, ordinary and nested; this page fixes only its position in the quantifier order (it may not mention a world it does not quantify over).

## 3. Lemmas ported from the layered library

These are existing proofs whose statements mention only Metalean objects, tables, cell functions and row data. Each is restated over `H`, `Cells H`, `RowView H` and proved by the same script; the only edits are the view constructors in pattern matches.

| Pure lemma | Source | Used for |
| --- | --- | --- |
| `TableExt` (structure) | `BindingTableExtends`, IB:7620-7630 | every transport along a step |
| `reads_map` | `exprDenotes_map_env`, IB:8205 with its level lemma just above and the `denoteCoord`/`lit*`/head-spec map lemmas IB:7632-8200 | readings along an environment, table and cell extension |
| `projTeleOK_map` | `exprProjTeleOK_map_env`, IB (next to `exprDenotes_map_env`) | same, for the projection companion |
| `rowReads_lift` | `rowReadsAsC_lift_step`, IB:8393 | old rows after a step |
| `rowReads_new_axiom`, `_new_opaque`, `_new_def`, `_new_quot` | IB:9070, 9105, 9141, 9198 | the new row of an arm |
| `roleCoord_entryIndex_lt`, `roleCoord_entryIndex_map`, `roleCoord_map_step_inj`, `head_position_lt` | FR:534-556 | `coordInj`, `seedPriv` of an extended world |
| `propProjStable_punit`, `propProjStable_snoc_nonInd` | FR:434, 455 with `envMap_step` FR:448 | `CutSem.propProj` at the seed and across non-inductive steps |
| `litC_map`, `litN_map`, `denoteCoord_map` and `reserved_lift` | `litC_map_env`, `litN_map_env`, `denoteCoord_map_env` (IB, before :8205) and the first branch of each case of `reservedBuiltins_lift_step`, IB:8553-8635 | `CutSem.reserved` across a step |
| `TDiagram.Le` lemmas, `RealizesT.mono`, `CatOK` and `LedgerT` monotonicity | `src/LeapRefinement/Session/Diagram.lean:20-110` | old cuts in the extended diagram |

`reserved_lift` is stated on tables: `TableExt B₀ B₁ ext → Reserved W₀ B₀ → (new head is not bound to a reserved spelling) → Reserved W₁ B₁`; its proof is the `.inl` branch of each case of `reservedBuiltins_lift_step` (the literal maps along `ext` by `litC_map`, typing by `Defeq.map`).

## 4. New lemmas

### 4.1 Catalogue and tables

**T1 (`atName_graph`).** If `(rows.map (·.name)).Nodup` then `atName rows n = some o ↔ ∃ r ∈ rows, r.name = n ∧ r.occurrence = o`. Induction on `rows`; at a matching head the tail has no row of that name by `Nodup`.

**T2 (`atName_append`).** If `((rows ++ new).map (·.name)).Nodup` and `atName rows n = some o` then `atName (rows ++ new) n = some o`; and if `r ∈ new` then `atName (rows ++ new) r.name = some r.occurrence`. From T1 applied to both lists.

**T3 (`nameDenotes_mono`).** `CellsLe a b → NameDenotes a.key i nm → NameDenotes b.key i nm`. Induction on the derivation; each rule's cell premise moves by the third conjunct of `CellsLe`. Hence `decodeName index a s = some nm → decodeName index b s = some nm`.

**T4′ (`tableExt_cells`).** For one world and one cut, `CellsLe a b → TableExt (W.chk index h a) (W.chk index h b) .refl`, and the same for `pub`: T4's proof with `W₁ := W₀`, the same cut and no added pair (only T3 is used). This is the transport of a reading from the cells it was made in to any later cells; the refinement uses it to bring a row's reading to a check's cells.

**T4 (`tableExt_step`).** Let `CutWF index (h.snoc q)`, `BindingsExtendT W₀ W₁ ext added`, `CellsLe a b`. Then `TableExt (W₀.chk index h a) (W₁.chk index (h.snoc q) b) ext` and the same for `pub`. Proof, field by field. `pre_sigs`: unfold `TWorld.pre`; the third conjunct of `BindingsExtendT` rewrites `W₁.aboveSeed`, then `Env.Prefix.trans` is associative on `sigs`. `resolve_mono`: from `onCoordinates W₀.coord (resolveAt …) = some occ` get `decodeName index a s = some nm`, `atName (h.named) nm = some occ` and `W₀.coord occ = some rc`; T3 gives the decode in `b`, T2 gives `atName ((h.snoc q).named) nm = some occ` (`Cut.named` of a `snoc` is an append and names are `Nodup` by `CutWF`), the fourth conjunct of `BindingsExtendT` gives `W₁.coord occ = some (rc.map ext.sigs)`, so `onCoordinates W₁.coord … = some occ`. `coord_mono`: the fourth conjunct. `support_mono`: as `resolve_mono` without the decode. `indDecor_mono`: the last conjunct.

**T5 (`reads_pub_iff_chk`).** `ExprDenotes W.E K (W.pub index h c) nodes levels ps hnd Ξ φ e r ↔ ExprDenotes W.E K (W.chk index h c) nodes levels ps hnd Ξ φ e r`, and likewise `litC`, `litN`, `litL`, `litS` agree on the two tables. Proof: the literals first. `litC E B k us = B.support k >>= B.coord >>= fun rc => denoteCoord E B rc us`; `denoteCoord` reads only `B.indDecor`, equal on both tables, and `(onCoordinates W.coord o).bind W.coord = o.bind W.coord` is the interface's `onCoordinates_bind`; `litN`, `litL`, `litS` follow by their recursions. The iff is two inductions on the derivation. Only three constructors read the table. `const`: premises `B.resolve c = some occ`, `B.coord occ = some rc`; from `pub` to `chk`, `onCoordinates W.coord (some occ) = some occ` because `W.coord occ` is `some`; from `chk` to `pub`, `onCoordinates W.coord o = some occ` forces `o = some occ` by unfolding. `proj`: the same two premises and `indDecor`. `natLit`, `strLit`: the literal equalities. All other constructors pass their premises through the induction hypotheses.

**T6 (`typedRead_pub_iff_chk`).** `TypedRead` on the two tables is equivalent. Its three conjuncts are a reading, a typing judgment that mentions no table, and a universally quantified reading; apply T5 to the first and, in the direction opposite to the implication, to the third.

### 4.2 Extending a world

**T7 (`TWorld.snoc`).** For `W₀ : TWorld`, `entry : Entry W₀.ζ sig`, `occ : Placement`, `rc : RoleCoord (ζ := W₀.ζ.snoc sig)` with `hidx : rc.entryIndex = W₀.ζ.length`, and `dec : ∀ {ι}, sig = .inductive ι → …` (unused in this milestone: `none` at the new head), define

```lean
def TWorld.snoc (W₀ : TWorld) (entry : Entry W₀.ζ sig) (occ : Placement)
    (rc : RoleCoord (ζ := W₀.ζ.snoc sig)) (hidx : rc.entryIndex = W₀.ζ.length) : TWorld where
  ζseed := W₀.ζseed
  ζ := W₀.ζ.snoc sig
  seedEnv := W₀.seedEnv
  E := W₀.E.snoc entry
  seedFromPUnit := W₀.seedFromPUnit
  aboveSeed := W₀.aboveSeed.step
  coord o := if o = occ then some rc else (W₀.coord o).map (RoleCoord.map (Env.Prefix.step .refl).sigs)
  indDecor η := match η with
    | .here => none
    | .there η₀ => (W₀.indDecor η₀).map (IndBlockDecor.map (Env.Prefix.step .refl))
  coordInj := …
  seedPriv := …
```

`coordInj` and `seedPriv` are the two proofs of `extendBindingSnocSingle` (FR:646-690) verbatim: four cases on whether each occurrence is `occ`, using `roleCoord_entryIndex_lt`, `roleCoord_entryIndex_map`, `roleCoord_map_step_inj`, and for the seed `head_position_lt`.

**T8 (`snoc_extends`).** If `W₀.coord occ = none` then `BindingsExtendT W₀ (W₀.snoc entry occ rc hidx) (Env.Prefix.step .refl) [(occ, rc)]`. The first three conjuncts are `rfl`, `HEq.rfl` and `Env.Prefix.trans _ (.step .refl) = (·).step` by unfolding. Old coordinates: `o ≠ occ` because `W₀.coord occ = none`, so the `if` takes the `map` branch. Every new coordinate is the added pair or a mapped old one: case on `o = occ`. The added pair: the hypothesis and `if_pos rfl`. Decorations: `(η.map (.step .refl).sigs) = .there η` by unfolding `Head.map` on a one-step prefix, then the `there` branch.

**T9 (`TWorld.bindRole`).** For `rc : RoleCoord (ζ := W₀.ζ)` with `∀ o, W₀.coord o ≠ some rc` and `rc.entryIndex ≠` the seed position, `W₀.bindRole occ rc` keeps every field and sets `coord o := if o = occ then some rc else W₀.coord o`; proofs are those of `extendBindingRoleOnly` (FR:692-717). If `W₀.coord occ = none` then `BindingsExtendT W₀ (W₀.bindRole occ rc) .refl [(occ, rc)]`, using `RoleCoord.map` and `IndBlockDecor.map` along the identity being the identity.

### 4.3 The coupling across a step

**T10 (`cutSem_step`).** Assume `CutWF index (h.snoc q)`, `EnvWF W₁.E`, `BindingsExtendT W₀ W₁ ext added`, `CutSem index h W₀`, and:
1. (new rows) every `r ∈ q.placed index` with `r.safeRecord = true` has `RowReads (W₁.logical index hE₁ (h.snoc q) r.cells [] .nil) r.row r.occ`;
2. (decorations reflect) `∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ → ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext`;
3. (constructors) every pair of `added` with a `.ctor` coordinate belongs to a row of `q.placed index` of kind `ctor`;
4. (quotient) every pair of `added` with a quotient coordinate belongs to a row of `q.placed index` named by that role's primitive (`` `Quot ``, `` `Quot.mk ``, `` `Quot.lift ``, `` `Quot.ind ``), and `∀ η₁ η₂ : Head W₁.ζ .quot, η₁ = η₂`;
5. (reserved) `∀ c, Reserved W₁ (W₁.chk index (h.snoc q) c)`;
6. (projection motives) `PropProjMotiveOKStable W₁.E W₁.pre`.

Then `CutSem index (h.snoc q) W₁`. Proof. `rows`: a row of `(h.snoc q).rows` is in `h.rows` or in `q.placed`. For the second use 1. For the first, `CutSem.rows` gives the reading in `W₀.logical … h r.cells`; `rowReads_lift` with `stepPre := ext`, the table extension T4 at `a = b = r.cells` (`CellsLe` is reflexive), identity cell maps and hypothesis 2 gives it in `W₁.logical … (h.snoc q) r.cells`. `ctorKind`: by the fifth conjunct of `BindingsExtendT` a `.ctor` coordinate in `W₁` is a mapped old one, whose preimage is a `.ctor` coordinate (`RoleCoord.map` preserves the constructor of the coordinate), so `CutSem.ctorKind` of `W₀` applies; or it is an added pair, and 3 applies. `quotName`: the same split with 4. `quotOne`, `reserved`, `propProj`: 4, 5, 6.

**T11 (`reserved_step_const`).** If the step adds one head that is not an inductive, with a placement whose row name `nm` satisfies `nm ∉ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `Eq]`, then hypothesis 5 of T10 holds. Proof: fix `c`. For each clause, `(W₁.chk … c).support sp = some occ'` with `sp` one of the seven names. By T1 on `(h.snoc q).named`, `occ'` is the placement of the row named `sp`; that row is not the new one because `nm ≠ sp`, so it is a row of `h`, `supportAt (h.named) … sp = some occ'`, and its `W₀` coordinate is defined because its `W₁` coordinate is and is not the added pair. So the clause's hypothesis holds for `W₀.chk index h c`, `CutSem.reserved` gives the conclusion there, and `reserved_lift` along T4 moves it to `W₁`. For `eq` the head `ηEq` moves to `ηEq.map ext.sigs` and `(W₁.E.get (ηEq.map ext.sigs)).block = (W₀.E.get ηEq).block.map ext` by `Env.get_map`; `Eq.block` is closed (it mentions no head), so its map is itself.

**T12 (`propProj_step`).** If `sig` is not an inductive signature, `PropProjMotiveOKStable W₀.E W₀.pre → PropProjMotiveOKStable (W₀.E.snoc entry) (W₀.pre.step)`: this is `propProjStable_snoc_nonInd`. For a role-only step the environment is unchanged.

### 4.4 Catalogue equation and ledger across a step

**T13 (`catOK_step`).** Assume `CatOK index h W₀`, `BindingsExtendT W₀ W₁ ext added`, `CutWF index (h.snoc q)`, and
(a) the placements of `added` are exactly the placements of `q.placed index` when `q.submittedSafe`, and `added = []` otherwise;
(b) every head of `W₁.ζ` is `η.map ext.sigs` for a head of `W₀.ζ`, or is bound by `added` in the sense of `RolesBound`.
Then `CatOK index (h.snoc q) W₁`. Proof. `dom`: `(h.snoc q).safeOccs = h.safeOccs ++` (placements of `q.placed` if safe). `W₁.coord o` is defined iff `W₀.coord o` is (fourth and fifth conjuncts of `BindingsExtendT`) or `o` is added (sixth); rewrite with `CatOK.dom` of `W₀` and (a). `roles`: for a mapped head, `RolesBound W₀` gives occurrences whose coordinates map along `ext` (fourth conjunct); the test `η.position = punitPos` is unchanged because `Head.map` preserves `position` (inside `roleCoord_entryIndex_map`) and `W₁.pre.sigs = W₀.pre.sigs ≫ ext.sigs`; decorations by the last conjunct. For a new head, (b).

**T14 (`ledger_step`).** Assume `LedgerT index D h hh` with `W₀ := D.world h hh`, `D' := D.extend (h.snoc q) W₁ hh`, `BindingsExtendT W₀ W₁ ext added`, and for the new axiom rows:
(a) if `q` is a safe axiom record with row `r` at placement `occ`, then `added = [(occ, .const .axiom r.params.length η₁)]`, there are `hnd`, `A₀` with `ExprDenotes W₀.E .all (W₀.pub index h q.after) q.after.node q.after.level r.params hnd .nil (fun _ => none) r.ty A₀` and `(W₁.E.get η₁).constType = A₀.map ext.sigs`;
(b) otherwise no head of `W₁.ζ` of signature `.const .axiom nl` is outside the image of `ext`.
Then `LedgerT index D' (h.snoc q) (D.extend_self _ _ _)`. Proof. `D'.world (h.snoc q) = W₁` and `D'` keeps `D`'s worlds (`extend_le`; `h.snoc q` is not in `D`'s domain or, if it is, the statement is about the kept world and the arm is not invoked: the arms are used with `¬ D.inDom (h.snoc q)`, see T20). `(h.snoc q).safeAxioms = h.safeAxioms ++ new`. Forward, old entry `a`: from the hypothesis take `hhI`, `preI`, `η`, `hnd`, `A₀`; answer with `preI ≫ ext`, `η.map ext.sigs`; the coordinate by the fourth conjunct; the reading is unchanged (it is in the introduction world, kept by `D'`); `(W₁.E.get (η.map ext.sigs)).constType = ((W₀.E.get η).constType).map ext.sigs` by `Env.get_map` and `Entry.constType_map`, then the hypothesis and functoriality of `Expr.map`. Forward, new entry: (a) with `a.intro = h`, `preI := ext`. Backward: a head of `W₁.ζ` of axiom signature is mapped (use the old backward clause and the fourth conjunct) or new (then by (b) `q` is a safe axiom record and the new entry answers).

### 4.5 The arms

Each arm is `ArmGoal index fullInd D h q hh` from `hD : ∀ h' hh', CutOKT index fullInd D h' hh'`, `hS : CutSem index h (D.world h hh)`, `hwf : CutWF index (h.snoc q)`, `hnew : ¬ D.inDom (h.snoc q)`, the record's kind and its evidence. Write `W₀ := D.world h hh`, `occ := ⟨q.epoch, q.eventIdx, 0⟩`, and from `RecordShape` the single row `r` with `q.rows = [(sig.name, r)]`, `r.params = sig.params`, `r.ty = sig.ty`, name `nm`.

**T15 (`occ_fresh`).** `W₀.coord occ = none`. By `CatOK.dom`, a defined coordinate puts `occ` in `h.safeOccs`, so `occ` is the placement of a row of `h`; but `occ` is also the placement of the row of `q.placed` (index 0), contradicting the `Nodup` of placements in `CutWF index (h.snoc q)`.

**T16 (`arm_const`).** For a safe axiom (`kind := .axiom`, `val := none`), safe definition (`.def`, `some d.value`), theorem (`.opaque`, `some value`, `isThm := true`), safe opaque (`.opaque`, `some value`), given `ConstEvidence index h q sig val isThm` and `ConstNameOK index q sig`.
1. Apply the evidence to `W₀` with `EnvWF` and `CatOK` from `hD h hh` and `hS`: get `hnd`, `A`, `u`, the typed read of `sig.ty`, its `ProjTeleOK`, and for a body `v'` with its typed read and `ProjTeleOK`.
2. `W₀.E[.nil] ⊢ A : .sort u` is the second conjunct of the typed read at the empty telescope (`LocalTele.nil.letSubst` is the identity substitution and `Expr.subst_id`). Likewise `W₀.E[.nil] ⊢ v' : A`.
3. Choose `entry`: `.axiom A`, `.def A v'` or `.opaque A`. `EntryWF W₀.E entry` by `EntryWF.axiom ⟨u, _⟩`, `EntryWF.def`, `EntryWF.opaque` (`Metalean/Typing/Env/Defs.lean:20-53`), so `EnvWF (W₀.E.snoc entry)` by `EnvWF.snoc`.
4. `W₁ := W₀.snoc entry occ (.const kind sig.params.length .here) rfl` (T7; `Head.here.position = W₀.ζ.length` by `rfl`). `BindingsExtendT` by T8 and T15.
5. `StepConst index h q sig val isThm kind W₀ W₁`: the witnesses of 1 to 3, `hζ := rfl`, `HEq.rfl`, `ext := .step .refl`, and 4. `RealizesT` at the new cut: `RealizesT.mono` of `hD h hh` along `extend_le`, and the step.
6. `CatOK`: T13 with (a) from `RecordShape` (one row, placement `occ`) and (b) by cases on a head of `W₀.ζ.snoc _`: `here` is bound by the added pair, `there η` is `η.map (.step .refl).sigs`.
7. `LedgerT`: T14. For an axiom, the reading of `r.ty = sig.ty` in `q.after`: T5 turns the typed read's first conjunct into a `chk` reading at `q.before`, `reads_map` along the identity environment map and the table extension `TableExt (W₀.chk index h q.before) (W₀.chk index h q.after) .refl` (T4's proof with `W₁ := W₀`, `added := []`, `CellsLe q.before q.after` from `CutWF`) moves it to `q.after`, T5 back to `pub`; `(W₁.E.get .here).constType = A.map (.step .refl).sigs` by unfolding `Env.get`, `Entry.constType`, `Entry.map`. For the other kinds, (b): the new head has signature `.const .def _` or `.const .opaque _`.
8. `CutSem`: T10. Hypothesis 1: the new row's reading in `W₁.logical … (h.snoc q) q.after`. From 7's `chk` reading of `r.ty` at `q.after` in `W₀`, `reads_map` and `projTeleOK_map` along `.step .refl` with T4 (at `a = b = q.after`) give `ExprDenotes (W₀.E.snoc entry) .all (W₁.chk …) … r.ty (A.map (.step .refl).sigs)` and its companion; typing by `Defeq.map`. Then `rowReads_new_axiom`, `rowReads_new_opaque` or `rowReads_new_def` with `hco` from T8's added pair and the kind from `RecordShape` (for `.def` also the body's reading, moved the same way). Hypothesis 2: the `there` branch of `TWorld.snoc`'s `indDecor`, inverted. Hypotheses 3 and 4: the added coordinate is a `.const`; `W₁.ζ` has the quotient heads of `W₀.ζ` mapped, and `Head.map` along one step is injective. Hypothesis 5: T11 with `ConstNameOK` (the row's name is `nm`, the name `sig.name` denotes in `q.before` and, by T3, in `q.after`). Hypothesis 6: T12.

**T17 (`arm_flagged`).** For `q.submittedSafe = false`. `W₁ := W₀`. `StepFlagged`: `rfl`, `HEq.rfl`, `ext := .refl`, and `BindingsExtendT W₀ W₀ .refl []` (maps along the identity are the identity). `CatOK`: `(h.snoc q).safeOccs = h.safeOccs` because `q.placed` rows have `safeRecord = false`; roles unchanged. `LedgerT`: `safeAxioms` unchanged, T14 with `ext := .refl`. `CutSem`: T10 with no safe new row; old rows lift along T4 (the public and checker tables at the new cut resolve the new names too, but `rowReads_lift` needs only `resolve_mono`); `reserved`: a supported reserved spelling with a coordinate is a row of `h` (the new rows have no coordinate by `CatOK.dom`), so `reserved_lift` along the identity applies as in T11.

**T18 (`arm_quot_type`).** Given `QuotTypeEvidence index h q sig`.
1. From its first conjunct and `CatOK.dom`, the `Eq` row's placement `occEq` has a coordinate `rc` in `W₀`; `(W₀.chk index h q.before).support `Eq = some occEq` by T1 and `` `Eq ∈ fixedSpellings `` (E/Syntax.lean:308-320). `CutSem.reserved.eq` gives `ηEq` with `rc = .ind ηEq ⟨0, _⟩` and `(W₀.E.get ηEq).block = Eq.block`.
2. Apply the evidence's second conjunct to `W₀` and `ηEq`: `hnd`, `A₀`, `u`, `Hspec`, the typed read, the head-spec equation, the conversion and the typing in `W₀.E.snoc (.quot ηEq)`.
3. `EntryWF W₀.E (.quot ηEq)` by `EntryWF.quot` from the block equality; `EnvWF` by `EnvWF.snoc`.
4. No quotient head exists in `W₀.ζ`: if `η` did, `CatOK.roles` binds an occurrence to `.quotTy η`, `CatOK.dom` makes it the placement of a row of `h`, `CutSem.quotName` names that row `` `Quot ``, and the new row is also named `` `Quot `` (`RecordShape`), contradicting the `Nodup` of names in `CutWF index (h.snoc q)`.
5. `W₁ := W₀.snoc (.quot ηEq) occ (.quotTy .here) rfl`; `BindingsExtendT` by T8, T15. `StepQuotType`: the witnesses of 1 and 2. `CatOK`, `LedgerT` ((b): the new head is not an axiom) as in T16.
6. `CutSem` by T10: the new row by `rowReads_new_quot` with `q := "type"`, `η := .here`, `rc := .quotTy .here`, the reading of `r.ty` moved to `q.after` and to `W₁` as in T16.8, and `hHeadTy` from 2's head-spec equation and conversion instantiated at `ls` by `Defeq.instLevel` (the proof of `hHeadTy` inside `quot_decl_step_type_sound`, `layered/Layered/Check/ParseSoundness.lean:2516ff`, ported). Hypothesis 4: the added `.quotTy` coordinate belongs to the row named `` `Quot ``; uniqueness of the quotient head of `W₁.ζ` by 4 (the only one is `here`). Hypothesis 5 by T11 (`` `Quot `` is not one of the seven names). Hypothesis 6 by T12.

**T19 (`arm_quot_member`).** Given `QuotMemberEvidence index h q sig kq` with `kq ∈ {.mk, .lift, .ind}`.
1. The `Quot` row of `h` has a coordinate in `W₀` (`CatOK.dom`); `CutSem.rows` gives its `RowReads`, whose last clause (MO:808-811) at tag `"type"` gives `ηQ` with coordinate `.quotTy ηQ`. For an eliminator the `Quot.mk` row likewise has coordinate `.quotMk η'`, and `η' = ηQ` by `CutSem.quotOne`. Supports by T1 (`` `Quot ``, `` `Quot.mk `` are fixed spellings).
2. Apply the evidence to `W₀` and `ηQ`.
3. The new role `rcNew` (`.quotMk ηQ`, `.quotLift ηQ` or `.quotInd ηQ`) is bound to no occurrence in `W₀`: if `W₀.coord o = some rcNew`, then by `CatOK.dom` `o` is the placement of a row of `h`, `CutSem.quotName` names that row `quotName kq`, and the new row has that name too (`RecordShape`), contradicting the `Nodup` of names in `CutWF index (h.snoc q)`.
4. `W₁ := W₀.bindRole occ rcNew` (T9; the seed condition because `ηQ.position` is not the `PUnit` position: `W₀.seedPriv` at the `Quot` row's coordinate, which has the same `entryIndex`). `StepQuotMember` with `W₁.ζ = W₀.ζ` by `rfl`, `ext := .refl`.
5. `CatOK` by T13 ((b): no new head). `LedgerT` by T14 with `ext := .refl`. `CutSem` by T10, the new row by `rowReads_new_quot` with the tag of `kq` and `hHeadTy` from 2.

**T20 (`arm_ind`).** `IndArm fullInd` applied to the block's evidence.

All arms are invoked with `¬ D.inDom (h.snoc q)`. When the composition meets a cut already in the diagram (a branch re-entered after a rollback re-submits nothing: a re-submission is a new record with a new event index, so a `snoc` cut is new; a cut reached again is the same `Cut` value and keeps its world), it does not invoke an arm. The refinement's composition is `settle_chain` (`src/LeapRefinement/Session/Semantic.lean:63-88`); it extends at `ij.H.appendSubmitted pre ++ [q]`, whose record `q` carries the event index of its own `declare`, so the cut is new by the `Nodup` of placements. This freshness is a field of the refinement's use, stated here so the arms need not handle a pre-existing world.

### 4.6 Seed and queries

**T21 (`seed`).** `seedT` is the diagram with domain the fresh cuts and world `freshT` (`punitEnv`, both prefixes `refl`, `coord` and `indDecor` constantly `none`). `CutOKT index fullInd seedT (.fresh i) _`: `RealizesT` by `rfl`; `EnvWF` is `punitEnv_wf`; `CatOK.dom` both sides empty; `CatOK.roles`: the only head of `punitSigs` is the `PUnit` block at the seed position with no decoration (the proof of `cutOK_fresh`, `src/LeapRefinement/Session/Fresh.lean:33ff`, ported); `LedgerT`: no axiom rows and no axiom head. `CutSem index (.fresh i) freshT`: no rows; `quotOne` vacuous; every `Reserved` clause vacuous because `support` is `none` on the empty row list; `propProj` is `propProjStable_punit`.

**T22 (`query`).** `QueryEvidence index h obs` applied to `D.world h hh` with `EnvWF`, `CatOK` from `CutOKT` and `CutSem` gives `QueryPostT index h (D.world h hh) obs`. One line.

### 4.7 The theorem the refinement composes with

```lean
theorem session_arms (fullInd : Bool) (ind : IndArm index fullInd) :
    (∀ i, CutOKT index fullInd seedT (.fresh i) ⟨i, rfl⟩ ∧ CutSem index (.fresh i) freshT) ∧
    (∀ (D : TDiagram H) (h : Cut H) (q : RecordView H) (hh : D.inDom h),
      (∀ h' hh', CutOKT index fullInd D h' hh') → (∀ h' hh', CutSem index h' (D.world h' hh')) →
      CutWF index (h.snoc q) → ¬ D.inDom (h.snoc q) → RecordEvidence index fullInd h q →
      ArmGoal index fullInd D h q hh) ∧
    (∀ (D : TDiagram H) (h : Cut H) (hh : D.inDom h) obs,
      CutOKT index fullInd D h hh → CutSem index h (D.world h hh) → QueryEvidence index h obs →
      QueryPostT index h (D.world h hh) obs)
```

`RecordEvidence` is the disjunction by kind of `ConstEvidence ∧ ConstNameOK`, `QuotTypeEvidence`, `QuotMemberEvidence`, `IndEvidence` and `True` for a flagged record, matching `StepT`'s dispatch.

**T23 (`allSem_extend`).** If `∀ h' hh', CutSem index h' (D.world h' hh')`, `¬ D.inDom k` and `CutSem index k W`, then `∀ h' hh', CutSem index h' ((D.extend k W hcl).world h' hh')`: `extend`'s world at `h'` is `D`'s when `D.inDom h'` and `W` otherwise, and in the second case `h' = k`. The same holds for `CutOKT` by the monotonicity lemmas along `extend_le`.

With `session_arms` and T23 the refinement keeps a theory diagram `TD` next to the signed one, the signed diagram being its pullback, and instantiates the session skeleton's coupling `C p D` and cursor `M` as "`D` is the pullback of some `TD` whose every cut satisfies `CutOKT` and `CutSem`". Neither depends on the prefix, so the twelve coupling-step fields and `openSettle`, `closeSettle` are identities, the five settle fields are the arms, `init` is the seed and the three query fields are T22. The skeleton's `extend` on signed cuts and the theory's on their views agree only if distinct signed cuts have distinct views; the refinement plan either proves that injectivity or runs the composition (`settle_chain`, `step_sem`) on `TD` and pulls back at the end.

## 5. What this plan needs from the refinement plan

1. `CutWF index (view h)` for every cut of a reachable prefix (settled cuts, queued extensions at a settling call, frames), including the freshness of a queued record's placements.
2. The evidence of section 2.1 for every record settled by a returned call and every successful query, each derived from the run of the call that checked it and `agrees_of_ready`: a coupled world and the check's physical readiness give the layered `WorldAgreesC` for the check's physical world. That is where spelling contexts, footprints, `RowReads` at the check's cells (`rowReads_lift` along T4 from the row's cells), the conversion of the reserved clauses back to the `g`-form and the native clause live.
3. The bridge: the signed world of a cut is the pullback of the theory world; signed `StepDeclCore`, `CatalogueEq`, `AxiomLedger`, `QueryPost` follow from `StepT` plus the removed shape conjuncts, `CatOK` plus the computed tables, `LedgerT`, `QueryPostT`.
4. `ConstNameOK` from `builtins::validate`: an accepted declaration with a reserved inductive or constructor name has kind `Inductive` or `Constructor`, and one with a quotient name has kind `Quot` (`kernel/src/builtins.rs:68-116` at the pin).

## 6. String literals

The coupling carries no string clause. The pure statement is:

```lean
/-- The rows named by the ten string-schema spellings have the canonical signatures, read off the cut. -/
def StringSchema (h : Cut H) : Prop := …   -- `World.StringTypeSchema` (layered/Layered/Nbe/Judgments.lean:125-170) without its literal-node conjunct, on `h.rows`

theorem string_canon (hwf : CutWF index h) (hS : CutSem index h W) (hE : EnvWF W.E) (hC : CatOK index h W)
    (hsch : StringSchema index h) (c : Cells H) :
    ∀ ofL : Expr W.ζ 0 0, litC W.E (W.chk index h c) `String.ofList [] = some ofL →
      ∃ strT A : Expr W.ζ 0 0, litC W.E (W.chk index h c) `String [] = some strT ∧
        (W.E[.nil] ⊢ ofL : .forallE A strT.wk)
```

Proof: the schema gives safe rows named `String`, `String.ofList`, `List`, `Char` in `h` with `String.ofList`'s type cell a `Pi` from `List.{0} Char` to `String`; `CutSem.rows` reads that type, and the decoding lemmas of `sound_stringFullSchema` (`layered/Layered/Nbe/Sound/BuiltinAndConvRules.lean:246-570`: `known_row_litC`, `decode_schemaTypeOne`, `decode_schemaListType`) turn the reading of a schema-shaped cell into the stated type; the row's own clause of `RowReads` types the head at that reading. The engine-soundness change that consumes it is outside this milestone's theory library because it is about the engine's judgment rules: `WorldAgreesC.reservedBuiltins`' fifth clause (MO:906-910) becomes conditional on the physical schema predicate, `Derives.stringIO` (`layered/Layered/Nbe/Judgments.lean:494-495`) gains that predicate as a premise, and `sound_stringIO` (`layered/Layered/Nbe/Sound/StringNativeRules.lean:990-1053`) keeps its proof with the clause's hypothesis discharged by the new premise. The refinement supplies the premise where a literal is typed without checking: from the parser's package check for declared terms and from the queries' guard for query terms.

## 7. Dependencies and open points

- Inductive milestone: `IndArm`, `IndEvidence`, and the establishment of the `Reserved` clauses `nat`, `zero`, `succ`, `bool`, `eq` when the reserved blocks settle (the exact `Eq.block` is that arm's choice of block).
- Extraction milestone: the native theorem used inside `agrees_of_ready`; the query guard for string literals.
- Open for the co-reviewer: whether `Cut.named` should carry the flagged rows' safety as `decide r.row.Safe` or as the record's `submittedSafe` (the theory uses only `safeRecord`); whether the refinement prefers to prove view injectivity on cuts or to run the composition on theory diagrams (T23's remark); whether `ConstNameOK`'s list should be the validator's full reserved list (`layered/Layered/Builtins/Validate.lean:19-27`) rather than the eleven names the coupling's clauses mention.
