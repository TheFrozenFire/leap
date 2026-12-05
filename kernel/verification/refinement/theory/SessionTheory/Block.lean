module

public import SessionTheory.World

/-!
# Inductive block correspondences over views

The signed inductive correspondences (`FamilyStageTable`, nested discovery `AuxDiscoverySpec`,
`SubmittedIndCorresp`, `OrientedRuleRhs`, `GeneratedRecCorresp`, `PositionalIndCorresp`) with
the block argument replaced by its parameter count and family list, the installation delta by
the installed rows and the cells after the call, and the field `exactRoles` dropped
(`session-interface.md` §2.2).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

variable {H : Type} (index : H → Nat)

/-! ### Raw structure of submitted families -/

/-- The number of constructors of a list of submitted families. -/
def ctorCount (types : List (SubmittedFormer H)) : Nat :=
  types.foldl (fun acc t => acc + t.constructors.length) 0

/-- Public role ordinal of primary recursor `s`: `m + C + s`. -/
def recrOrd (types : List (SubmittedFormer H)) (s : Nat) : Nat :=
  types.length + ctorCount types + s

/-- Public role ordinal of auxiliary recursor `a`: `m + C + m + a`. -/
def auxRecrOrd (types : List (SubmittedFormer H)) (a : Nat) : Nat :=
  types.length + ctorCount types + types.length + a

/-- Two name slots in possibly distinct cells denote the same name. -/
def NameHandleEq (keys₁ keys₂ : Nat → Option (KeyView H)) (n₁ n₂ : H) : Prop :=
  ∃ nm : Lean.Name, NameDenotes index keys₁ n₁ nm ∧ NameDenotes index keys₂ n₂ nm

/-- Raw ordered universe-tree comparison across cells, comparing parameter names. -/
inductive UnivTreeEq (a₁ a₂ : Cells H) : H → H → Prop where
  | zero {l₁ l₂} :
      a₁.level (index l₁) = some .zero → a₂.level (index l₂) = some .zero →
      UnivTreeEq a₁ a₂ l₁ l₂
  | param {l₁ l₂ p₁ p₂} :
      a₁.level (index l₁) = some (.param p₁) → a₂.level (index l₂) = some (.param p₂) →
      NameHandleEq index a₁.key a₂.key p₁ p₂ →
      UnivTreeEq a₁ a₂ l₁ l₂
  | succ {l₁ l₂ x₁ x₂} :
      a₁.level (index l₁) = some (.succ x₁) → a₂.level (index l₂) = some (.succ x₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ l₁ l₂
  | max {l₁ l₂ x₁ y₁ x₂ y₂} :
      a₁.level (index l₁) = some (.max x₁ y₁) → a₂.level (index l₂) = some (.max x₂ y₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ y₁ y₂ → UnivTreeEq a₁ a₂ l₁ l₂
  | imax {l₁ l₂ x₁ y₁ x₂ y₂} :
      a₁.level (index l₁) = some (.imax x₁ y₁) → a₂.level (index l₂) = some (.imax x₂ y₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ y₁ y₂ → UnivTreeEq a₁ a₂ l₁ l₂

/-- Raw structural expression-tree comparison across cells. -/
inductive ExprTreeEq (a₁ a₂ : Cells H) : H → H → Prop where
  | bound {e₁ e₂ idx} :
      a₁.node (index e₁) = some (.bound idx) → a₂.node (index e₂) = some (.bound idx) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | free {e₁ e₂ fv} :
      a₁.node (index e₁) = some (.free fv) → a₂.node (index e₂) = some (.free fv) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | sort {e₁ e₂ l₁ l₂} :
      a₁.node (index e₁) = some (.sort l₁) → a₂.node (index e₂) = some (.sort l₂) →
      UnivTreeEq index a₁ a₂ l₁ l₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | const {e₁ e₂ c₁ c₂ us₁ us₂} :
      a₁.node (index e₁) = some (.const c₁ us₁) → a₂.node (index e₂) = some (.const c₂ us₂) →
      NameHandleEq index a₁.key a₂.key c₁ c₂ →
      List.Forall₂ (UnivTreeEq index a₁ a₂) us₁ us₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | app {e₁ e₂ f₁ a₁' f₂ a₂'} :
      a₁.node (index e₁) = some (.app f₁ a₁') → a₂.node (index e₂) = some (.app f₂ a₂') →
      ExprTreeEq a₁ a₂ f₁ f₂ → ExprTreeEq a₁ a₂ a₁' a₂' → ExprTreeEq a₁ a₂ e₁ e₂
  | lam {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.node (index e₁) = some (.lam t₁ b₁) → a₂.node (index e₂) = some (.lam t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | pi {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.node (index e₁) = some (.pi t₁ b₁) → a₂.node (index e₂) = some (.pi t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | letE {e₁ e₂ t₁ v₁ b₁ t₂ v₂ b₂} :
      a₁.node (index e₁) = some (.letE t₁ v₁ b₁) → a₂.node (index e₂) = some (.letE t₂ v₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ v₁ v₂ → ExprTreeEq a₁ a₂ b₁ b₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | proj {e₁ e₂ o₁ o₂ idx s₁ s₂} :
      a₁.node (index e₁) = some (.proj o₁ idx s₁) → a₂.node (index e₂) = some (.proj o₂ idx s₂) →
      NameHandleEq index a₁.key a₂.key o₁ o₂ → ExprTreeEq a₁ a₂ s₁ s₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | natLit {e₁ e₂ k} :
      a₁.node (index e₁) = some (.natLit k) → a₂.node (index e₂) = some (.natLit k) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | strLit {e₁ e₂ s} :
      a₁.node (index e₁) = some (.strLit s) → a₂.node (index e₂) = some (.strLit s) →
      ExprTreeEq a₁ a₂ e₁ e₂

/-! ### Family stage -/

/-- The stage-`F` binding table `B_F`: `B₀` extended only by the submitted primary families at
their role ordinals `0 .. m-1`. -/
def FamilyStageTable {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (types : List (SubmittedFormer H))
    (hns : ι.nsorts = types.length)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (epoch eventIdx : Nat) (before : Cells H)
    (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))) :
    Prop :=
  let famOcc (s : Fin ι.nsorts) : Placement := ⟨epoch, eventIdx, s.val⟩
  let stepPre : E₀.as ⟶ (E₀.snoc (.inductive I)).as := Env.Prefix.step .refl
  B_F.indDecor .here = some decor ∧
  (∀ {ι'} (η' : Head ζ₀ (.inductive ι')),
    B_F.indDecor (.there η') = (B₀.indDecor η').map (IndBlockDecor.map stepPre)) ∧
  (∀ o rc, B_F.coord o = some rc ↔
    (∃ s : Fin ι.nsorts, o = famOcc s ∧ rc = .ind .here s) ∨
    (∃ rc₀, B₀.coord o = some rc₀ ∧ rc = rc₀.map stepPre.sigs)) ∧
  (∀ slot occ, B_F.resolve slot = some occ ↔
    (∃ s : Fin ι.nsorts,
      let ind := types[s.val]'(by omega)
      NameHandleEq index before.key before.key slot ind.sig.name ∧ occ = famOcc s) ∨
    (¬ (∃ s : Fin ι.nsorts,
      let ind := types[s.val]'(by omega)
      NameHandleEq index before.key before.key slot ind.sig.name) ∧
      B₀.resolve slot = some occ)) ∧
  (∀ k occ, B_F.support k = some occ ↔
    k ∈ fixedSpellings ∧
    ((∃ s : Fin ι.nsorts,
      let ind := types[s.val]'(by omega)
      NameDenotes index before.key ind.sig.name k ∧ occ = famOcc s) ∨
     (¬ (∃ s : Fin ι.nsorts,
      let ind := types[s.val]'(by omega)
      NameDenotes index before.key ind.sig.name k) ∧
      B₀.support k = some occ)))

/-! ### Raw trees and nested discovery -/

/-- Decoding of a level cell into `RawUniv`. -/
inductive RawUnivTreeDenotes (c : Cells H) : H → RawUniv → Prop where
  | zero {l} : c.level (index l) = some .zero → RawUnivTreeDenotes c l .zero
  | param {l p nm} :
      c.level (index l) = some (.param p) →
      NameDenotes index c.key p nm →
      RawUnivTreeDenotes c l (.param nm)
  | succ {l a ua} :
      c.level (index l) = some (.succ a) →
      RawUnivTreeDenotes c a ua →
      RawUnivTreeDenotes c l (.succ ua)
  | max {l a b ua ub} :
      c.level (index l) = some (.max a b) →
      RawUnivTreeDenotes c a ua →
      RawUnivTreeDenotes c b ub →
      RawUnivTreeDenotes c l (.max ua ub)
  | imax {l a b ua ub} :
      c.level (index l) = some (.imax a b) →
      RawUnivTreeDenotes c a ua →
      RawUnivTreeDenotes c b ub →
      RawUnivTreeDenotes c l (.imax ua ub)

/-- Decoding of a node cell into `RawExpr`. -/
inductive RawExprTreeDenotes (c : Cells H) : H → RawExpr → Prop where
  | bound {e i} : c.node (index e) = some (.bound i) → RawExprTreeDenotes c e (.bound i)
  | sort {e l u} :
      c.node (index e) = some (.sort l) →
      RawUnivTreeDenotes index c l u →
      RawExprTreeDenotes c e (.sort u)
  | const {e k us nm rawUs} :
      c.node (index e) = some (.const k us) →
      NameDenotes index c.key k nm →
      List.Forall₂ (RawUnivTreeDenotes index c) us rawUs →
      RawExprTreeDenotes c e (.const nm rawUs)
  | app {e f a rf ra} :
      c.node (index e) = some (.app f a) →
      RawExprTreeDenotes c f rf →
      RawExprTreeDenotes c a ra →
      RawExprTreeDenotes c e (.app rf ra)
  | lam {e t b rt rb} :
      c.node (index e) = some (.lam t b) →
      RawExprTreeDenotes c t rt →
      RawExprTreeDenotes c b rb →
      RawExprTreeDenotes c e (.lam rt rb)
  | pi {e t b rt rb} :
      c.node (index e) = some (.pi t b) →
      RawExprTreeDenotes c t rt →
      RawExprTreeDenotes c b rb →
      RawExprTreeDenotes c e (.pi rt rb)
  | letE {e t v b rt rv rb} :
      c.node (index e) = some (.letE t v b) →
      RawExprTreeDenotes c t rt →
      RawExprTreeDenotes c v rv →
      RawExprTreeDenotes c b rb →
      RawExprTreeDenotes c e (.letE rt rv rb)
  | proj {e o i s nm rs} :
      c.node (index e) = some (.proj o i s) →
      NameDenotes index c.key o nm →
      RawExprTreeDenotes c s rs →
      RawExprTreeDenotes c e (.proj nm i rs)
  | natLit {e k} :
      c.node (index e) = some (.natLit k) →
      RawExprTreeDenotes c e (.natLit k)
  | strLit {e s} :
      c.node (index e) = some (.strLit s) →
      RawExprTreeDenotes c e (.strLit s)

/-- Structural specialization key of an auxiliary nested sort. -/
structure AuxSpecKey where
  containerOcc : Placement
  containerSort : Nat
  rawLevels : List RawUniv
  abstractedParams : List RawExpr
  deriving DecidableEq

/-- Predecessor container metadata used by nested discovery. -/
structure PriorContainerSpec where
  occ : Placement
  sortIdx : Nat
  nsorts : Nat
  nlevels : Nat
  nparams : Nat
  siblingOccs : List Placement
  levelParams : List Lean.Name
  siblingCtors : List (List RawExpr)

/-- Auxiliary member entry allocated during discovery. -/
structure DiscoverAuxEntry where
  key : AuxSpecKey
  privName : Lean.Name
  specializedCtorBodies : List RawExpr

/-- Worklist item: constructor bodies peeled past the outer parameters. -/
abbrev DiscoverWorkItem := List RawExpr

/-- Single-expression nested-occurrence scan. -/
inductive DiscoverExprStep
    (containers : Lean.Name → Option PriorContainerSpec)
    (primaryNames : List Lean.Name) (np : Nat) :
    Nat → RawExpr → List DiscoverAuxEntry → List DiscoverWorkItem →
    List DiscoverAuxEntry → List DiscoverWorkItem → Prop where
  | hitExisting {cb e cName ls args ci absDs reg q} :
      rawExprSpine e = (.const cName ls, args) →
      containers cName = some ci →
      ls.length = ci.nlevels →
      ci.nparams ≤ args.length →
      (args.take ci.nparams).any (rawExprMentions (primaryNames ++ reg.map (·.privName))) = true →
      (args.take ci.nparams).mapM (abstractRawParam np cb 0) = some absDs →
      (∃ ent ∈ reg, ent.key = ⟨ci.occ, ci.sortIdx, ls, absDs⟩) →
      DiscoverExprStep containers primaryNames np cb e reg q reg q
  | hitAlloc {cb e cName ls args ci absDs reg q newEntries} :
      rawExprSpine e = (.const cName ls, args) →
      containers cName = some ci →
      ls.length = ci.nlevels →
      ci.nparams ≤ args.length →
      (args.take ci.nparams).any (rawExprMentions (primaryNames ++ reg.map (·.privName))) = true →
      (args.take ci.nparams).mapM (abstractRawParam np cb 0) = some absDs →
      (∀ ent ∈ reg, ent.key ≠ ⟨ci.occ, ci.sortIdx, ls, absDs⟩) →
      (hso : ci.siblingOccs.length = ci.nsorts) →
      (hsc : ci.siblingCtors.length = ci.nsorts) →
      (hne : newEntries.length = ci.nsorts) →
      (∀ (j : Fin ci.nsorts),
        let ent := newEntries[j.val]'(by omega)
        let sibOcc := ci.siblingOccs[j.val]'(by omega)
        let sibCtorTys := ci.siblingCtors[j.val]'(by omega)
        ent.key = ⟨sibOcc, j.val, ls, absDs⟩ ∧
        ent.privName = .str .anonymous s!"_aux_{reg.length + j.val}" ∧
        List.Forall₂ (fun rawCtor specBody =>
          ∃ peeled, peelRawPis ci.nparams rawCtor = some peeled ∧
            specBody = rawExprInstParams ci.levelParams ls absDs 0 peeled)
          sibCtorTys ent.specializedCtorBodies) →
      DiscoverExprStep containers primaryNames np cb e reg q
        (reg ++ newEntries) (q ++ newEntries.map (·.specializedCtorBodies))
  | missApp {cb f a reg₀ q₀ reg₁ q₁ reg₂ q₂} :
      (¬ ∃ cName ls args ci,
        rawExprSpine (.app f a) = (.const cName ls, args) ∧
        containers cName = some ci ∧
        ls.length = ci.nlevels ∧
        ci.nparams ≤ args.length ∧
        (args.take ci.nparams).any (rawExprMentions (primaryNames ++ reg₀.map (·.privName))) = true) →
      DiscoverExprStep containers primaryNames np cb f reg₀ q₀ reg₁ q₁ →
      DiscoverExprStep containers primaryNames np cb a reg₁ q₁ reg₂ q₂ →
      DiscoverExprStep containers primaryNames np cb (.app f a) reg₀ q₀ reg₂ q₂
  | missPi {cb t b reg₀ q₀ reg₁ q₁ reg₂ q₂} :
      DiscoverExprStep containers primaryNames np cb t reg₀ q₀ reg₁ q₁ →
      DiscoverExprStep containers primaryNames np (cb + 1) b reg₁ q₁ reg₂ q₂ →
      DiscoverExprStep containers primaryNames np cb (.pi t b) reg₀ q₀ reg₂ q₂
  | missLam {cb t b reg₀ q₀ reg₁ q₁ reg₂ q₂} :
      DiscoverExprStep containers primaryNames np cb t reg₀ q₀ reg₁ q₁ →
      DiscoverExprStep containers primaryNames np (cb + 1) b reg₁ q₁ reg₂ q₂ →
      DiscoverExprStep containers primaryNames np cb (.lam t b) reg₀ q₀ reg₂ q₂
  | missLet {cb t v b reg₀ q₀ reg₁ q₁ reg₂ q₂ reg₃ q₃} :
      DiscoverExprStep containers primaryNames np cb t reg₀ q₀ reg₁ q₁ →
      DiscoverExprStep containers primaryNames np cb v reg₁ q₁ reg₂ q₂ →
      DiscoverExprStep containers primaryNames np (cb + 1) b reg₂ q₂ reg₃ q₃ →
      DiscoverExprStep containers primaryNames np cb (.letE t v b) reg₀ q₀ reg₃ q₃
  | missProj {cb o i s reg₀ q₀ reg₁ q₁} :
      DiscoverExprStep containers primaryNames np cb s reg₀ q₀ reg₁ q₁ →
      DiscoverExprStep containers primaryNames np cb (.proj o i s) reg₀ q₀ reg₁ q₁
  | missLeaf {cb e reg q} :
      (match e with
       | .bound _ | .sort _ | .natLit _ | .strLit _ => True
       | .const cName ls =>
         ¬ ∃ ci, containers cName = some ci ∧ ls.length = ci.nlevels ∧ ci.nparams = 0 ∧ False
       | _ => False) →
      DiscoverExprStep containers primaryNames np cb e reg q reg q

/-- Scan a list of constructor bodies in declaration order. -/
inductive DiscoverCtorsStep
    (containers : Lean.Name → Option PriorContainerSpec)
    (primaryNames : List Lean.Name) (np : Nat) :
    List RawExpr → List DiscoverAuxEntry → List DiscoverWorkItem →
    List DiscoverAuxEntry → List DiscoverWorkItem → Prop where
  | nil {reg q} : DiscoverCtorsStep containers primaryNames np List.nil reg q reg q
  | cons {c cs reg₀ q₀ reg₁ q₁ reg₂ q₂} :
      DiscoverExprStep containers primaryNames np 0 c reg₀ q₀ reg₁ q₁ →
      DiscoverCtorsStep containers primaryNames np cs reg₁ q₁ reg₂ q₂ →
      DiscoverCtorsStep containers primaryNames np (c :: cs) reg₀ q₀ reg₂ q₂

/-- The FIFO worklist run of discovery, to an empty queue. -/
inductive DiscoverQueueRun
    (containers : Lean.Name → Option PriorContainerSpec)
    (primaryNames : List Lean.Name) (np : Nat) :
    List DiscoverAuxEntry → List DiscoverWorkItem → List DiscoverAuxEntry → Prop where
  | done {reg} : DiscoverQueueRun containers primaryNames np reg List.nil reg
  | step {item rest reg₀ reg₁ q₁ regFinal} :
      DiscoverCtorsStep containers primaryNames np item reg₀ rest reg₁ q₁ →
      DiscoverQueueRun containers primaryNames np reg₁ q₁ regFinal →
      DiscoverQueueRun containers primaryNames np reg₀ (item :: rest) regFinal

/-- The predecessor container catalogue derived from the cut's rows, `B₀` and the cells. -/
def PriorContainerCatalogue {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (h : Cut H) (B₀ : BindingTable H E₀ pre₀) (before : Cells H)
    (containers : Lean.Name → Option PriorContainerSpec) : Prop :=
  ∀ nm,
    match containers nm with
    | some ci =>
      ∃ (slot : H) (ι_c : IndSig) (η_c : Head ζ₀ (.inductive ι_c)) (s_c : Fin ι_c.nsorts)
        (hso : ci.siblingOccs.length = ι_c.nsorts)
        (hsc : ci.siblingCtors.length = ι_c.nsorts),
        NameDenotes index before.key slot nm ∧
        B₀.resolve slot = some ci.occ ∧
        B₀.coord ci.occ = some (.ind (ι := ι_c) η_c s_c) ∧
        ci.sortIdx = s_c.val ∧
        ci.nsorts = ι_c.nsorts ∧
        ci.nlevels = ι_c.nlevels ∧
        ci.nparams = ι_c.nparams ∧
        ci.levelParams.length = ι_c.nlevels ∧
        (∀ j : Fin ι_c.nsorts,
          let sibOcc := ci.siblingOccs[j.val]'(by omega)
          B₀.coord sibOcc = some (.ind η_c j) ∧
          ∃ (sib : PlacedRow H) (pSz iSz : Nat) (ctorsV : List H) (recF reflF : Bool) (nSz : Nat)
            (allV : List H) (resL idxL : H),
            sib ∈ h.rows index ∧ sib.occ = sibOcc ∧
            sib.row.kind = .former pSz iSz ctorsV recF reflF nSz allV resL idxL ∧
            pSz = ι_c.nparams ∧
            List.Forall₂ (NameDenotes index sib.cells.key) sib.row.params ci.levelParams ∧
            ctorsV.length = ι_c.nctors j ∧
            List.Forall₂ (fun (_ctorKey : H) rawCtor =>
              ∃ (ctorRow : PlacedRow H) (cIdx : Fin (ι_c.nctors j)),
                ctorRow ∈ h.rows index ∧
                B₀.coord ctorRow.occ = some (.ctor η_c j cIdx) ∧
                RawExprTreeDenotes index ctorRow.cells ctorRow.row.ty rawCtor)
              ctorsV (ci.siblingCtors[j.val]'(by omega)))
    | none =>
      ∀ slot occ ι_c η_c s_c,
        NameDenotes index before.key slot nm →
        B₀.resolve slot = some occ →
        B₀.coord occ ≠ some (.ind (ι := ι_c) η_c s_c)

/-- Reading of a `RawExpr` abstracted over the block parameters. -/
inductive RawExprReadsIn {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ)
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable H E pre)
    (c : Cells H) (psNames : List Lean.Name) :
    {n m : Nat} → LocalTele ζ psNames.length n m → RawExpr → Expr ζ psNames.length n → Prop where
  | bound {n m} {Ξ : LocalTele ζ psNames.length n m} {idx : Nat} (h : idx < n) :
      RawExprReadsIn E K B c psNames Ξ (.bound idx) (.var ⟨n - 1 - idx, by omega⟩)
  | sort {n m} {Ξ : LocalTele ζ psNames.length n m} {ru l} :
      rawUnivToLevel psNames ru = some l →
      RawExprReadsIn E K B c psNames Ξ (.sort ru) (.sort l)
  | const {n m} {Ξ : LocalTele ζ psNames.length n m} {nm rus slot occ rc ls e} :
      NameDenotes index c.key slot nm →
      B.resolve slot = some occ →
      B.coord occ = some rc →
      rus.mapM (rawUnivToLevel psNames) = some ls →
      denoteCoord E B rc ls = some e →
      RawExprReadsIn E K B c psNames Ξ (.const nm rus) e.wkClosed
  | app {n m} {Ξ : LocalTele ζ psNames.length n m} {rf ra ef ea} :
      RawExprReadsIn E K B c psNames Ξ rf ef →
      RawExprReadsIn E K B c psNames Ξ ra ea →
      RawExprReadsIn E K B c psNames Ξ (.app rf ra) (.app ef ea)
  | lam {n m} {Ξ : LocalTele ζ psNames.length n m} {rt rb et eb} :
      RawExprReadsIn E K B c psNames Ξ rt et →
      RawExprReadsIn E K B c psNames (Ξ.snocVar et) rb eb →
      RawExprReadsIn E K B c psNames Ξ (.lam rt rb) (.lam et eb)
  | pi {n m} {Ξ : LocalTele ζ psNames.length n m} {rt rb et eb} :
      RawExprReadsIn E K B c psNames Ξ rt et →
      RawExprReadsIn E K B c psNames (Ξ.snocVar et) rb eb →
      RawExprReadsIn E K B c psNames Ξ (.pi rt rb) (.forallE et eb)
  | letE {n m} {Ξ : LocalTele ζ psNames.length n m} {rt rv rb et ev eb} :
      RawExprReadsIn E K B c psNames Ξ rt et →
      RawExprReadsIn E K B c psNames Ξ rv ev →
      RawExprReadsIn E K B c psNames (Ξ.snocLet et ev) rb eb →
      RawExprReadsIn E K B c psNames Ξ (.letE rt rv rb) (.letE et ev eb)
  | natLit {n m} {Ξ : LocalTele ζ psNames.length n m} {k t} :
      litN E B k = some t →
      RawExprReadsIn E K B c psNames Ξ (.natLit k) t.wkClosed
  | strLit {n m} {Ξ : LocalTele ζ psNames.length n m} {s t} :
      litS E B s = some t →
      RawExprReadsIn E K B c psNames Ξ (.strLit s) t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {n m}
      {Ξ : LocalTele ζ psNames.length n m}
      {o idx rs slot occ sSort ct hi ls v ps_raw fieldIdx d es} :
      NameDenotes index c.key slot o →
      B.resolve slot = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = ct) →
      (hlt : idx < ι.allCtorArity (.inl sSort) ct) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) ct).toMeta ⟨idx, hlt⟩) →
      RawExprReadsIn E K B c psNames Ξ rs es →
      E[Ξ.toCtx] ⊢[K] es.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η →
      TelescopeProjOK E η (Head.here.map pre.sigs) sSort ct hi ls v
        (d.ctorPerm (.inl sSort) ct) (d.srcFields (.inl sSort) ct) ⟨idx, hlt⟩ →
      RawExprReadsIn E K B c psNames Ξ (.proj o idx rs)
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort ct hi ls v ps_raw fieldIdx es)

/-- Nested discovery: the FIFO run over the submitted constructors ends in a registry matching
the block's auxiliary sorts position for position. -/
def AuxDiscoverySpec {ζ₀ : Sigs} (h : Cut H) (E₀ : Env ζ₀) {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (ps : List H) (hnl : ι.nlevels = ps.length) : Prop :=
  ∃ (primaryNames psNames : List Lean.Name)
    (hpsNames : List.Forall₂ (NameDenotes index before.key) ps psNames)
    (containers : Lean.Name → Option PriorContainerSpec)
    (seedQueue : List DiscoverWorkItem)
    (finalReg : List DiscoverAuxEntry)
    (hlen : finalReg.length = ι.nnested),
    List.Forall₂ (NameDenotes index before.key) (types.map fun ty => ty.sig.name) primaryNames ∧
    PriorContainerCatalogue index h B₀ before containers ∧
    List.Forall₂ (fun ty item =>
      List.Forall₂ (fun ct body =>
        ∃ rawTy, RawExprTreeDenotes index before ct.sig.ty rawTy ∧
          peelRawPis params rawTy = some body)
        ty.constructors item)
      types seedQueue ∧
    DiscoverQueueRun containers primaryNames params List.nil seedQueue finalReg ∧
    ∀ (a : Fin ι.nnested),
      let k := (finalReg[a.val]'(by omega)).key
      let aux := I.auxSorts a
      let hpsEq : ι.nlevels = psNames.length := by
        have := List.Forall₂.length_eq hpsNames; omega
      B₀.coord k.containerOcc = some (.ind aux.head aux.sort) ∧
      k.containerSort = aux.sort.val ∧
      (∃ (hrl : k.rawLevels.length = aux.containerSig.nlevels),
        ∀ (j : Fin aux.containerSig.nlevels),
          rawUnivToLevel psNames (k.rawLevels[j.val]'(by omega)) =
            some (hpsEq ▸ aux.levels j)) ∧
      (∃ (hap : k.abstractedParams.length = aux.containerSig.nparams),
        ∀ (q : Fin aux.containerSig.nparams),
          ∃ eParam,
            RawExprReadsIn index (E₀.snoc (.inductive I)) stageFRules B_F before psNames
              (LocalTele.ofCtx (hpsEq ▸ (I.params.map (.step .refl))))
              (k.abstractedParams[q.val]'(by omega)) eParam ∧
            HEq eParam (aux.params q))

/-- Maximal raw application spine, bounded by `fuel`. -/
def rawAppSpine (nodes : Nat → Option (NodeView H)) : Nat → H → H × List H
  | 0, e => (e, [])
  | fuel + 1, e =>
    match nodes (index e) with
    | some (.app f a) =>
      let (hd, args) := rawAppSpine nodes fuel f
      (hd, args ++ [a])
    | _ => (e, [])

/-- Peel exactly `k` raw λ binders, returning their domains and the body. -/
def peelRawLamsWithDoms (nodes : Nat → Option (NodeView H)) : Nat → H → Option (List H × H)
  | 0, e => some ([], e)
  | k + 1, e =>
    match nodes (index e) with
    | some (.lam d b) =>
      (peelRawLamsWithDoms nodes k b).map fun (ds, body) => (d :: ds, body)
    | _ => none

/-! ### The submitted, generated and positional correspondences -/

/-- Submitted inductive block correspondence. -/
structure SubmittedIndCorresp {ζ₀ : Sigs} (h : Cut H) (E₀ : Env ζ₀)
    {pre₀ : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (epoch eventIdx : Nat)
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H) : Prop where
  nsortsEq : ι.nsorts = types.length
  nparamsEq : ι.nparams = params
  levelsExist : ∃ (ps : List H) (hnodup : ps.Nodup) (hnl : ι.nlevels = ps.length)
      (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))),
    FamilyStageTable index B₀ I types nsortsEq decor epoch eventIdx before B_F ∧
    AuxDiscoverySpec index h E₀ B₀ I B_F params types before ps hnl ∧
    ∀ (s : Fin ι.nsorts),
      let ind := types[s.val]'(by omega)
      ind.sig.params = ps ∧
      ι.nindices s = ind.indices ∧
      ∃ (hnc : ι.nctors s = ind.constructors.length),
        (∃ (A : Expr ζ₀ ps.length 0) (u : Level ps.length),
          TypedRead index E₀ .all B₀ before.node before.level ps hnodup .nil (fun _ => none)
            ind.sig.ty A (.sort u) ∧
          E₀[.nil] ⊢ (hnl.symm ▸ A) ≡ (I.argTele s).pi (.sort I.level) typ) ∧
        ∀ (c : Fin (ι.nctors s)),
          let ctor := ind.constructors[c.val]'(by omega)
          ctor.sig.params = ps ∧
          ι.allCtorArity (.inl s) c = ctor.fields ∧
          ∃ (C_ty : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels 0) (uC : Level ι.nlevels),
            TypedRead index (E₀.snoc (.inductive I)) stageFRules B_F before.node before.level
              ps hnodup .nil (fun _ => none) ctor.sig.ty
              (hnl ▸ C_ty) (.sort (hnl ▸ uC)) ∧
            TypeEqR (E₀.snoc (.inductive I)) stageFRules .nil C_ty
              (ctorHeadSpec (E₀.snoc (.inductive I)) .here s c Level.param
                (decor.ctorPerm (.inl s) c) (decor.srcFields (.inl s) c)).type
  fieldExchanges : ∀ (s : ι.SortIdx) (c : Fin (ι.allNctors s)),
    TypedFieldExchange E₀ I decor s c

/-- Inspect an oriented rule and check the actual IH domains, index slices and
recursor operands selected by that inspection. -/
def OrientedRuleRhsWith {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (c₁ : Cells H)
    (psRec : List H)
    (idx : ι.SortIdx) (c : Fin (ι.allNctors idx))
    (domains indices : Fin (ι.allCtorNIhs idx c) → List H → Prop)
    (recHead : ι.SortIdx → H → Prop)
    (rhs : H) : Prop :=
  let nMotives := ι.nsorts + ι.nnested
  let nMinors := Fin.sum ι.nctors + Fin.sum ι.auxNctors
  let arity := ι.allCtorArity idx c
  let nIhs := ι.allCtorNIhs idx c
  let nBinders := ι.nparams + nMotives + nMinors + arity
  let mi := globalMinorIdx idx c
  let minorDeBruijn := arity + (nMinors - 1 - mi)
  ∃ outerDoms body,
    peelRawLamsWithDoms index c₁.node nBinders rhs = some (outerDoms, body) ∧
    let (hd, args) := rawAppSpine index c₁.node c₁.nodeCount body
    (∃ idxVal, c₁.node (index hd) = some (.bound idxVal) ∧ idxVal = minorDeBruijn) ∧
    args.length = arity + nIhs ∧
    (∀ k : Fin arity,
      ∃ aVal idxVal,
        args[k.val]? = some aVal ∧
        c₁.node (index aVal) = some (.bound idxVal) ∧
        idxVal = arity - 1 - k.val) ∧
    (∀ q : Fin nIhs,
      let coreIdx := publicIhCoreIdx decor idx c q
      let ihArity := ι.allCtorIhArity idx c coreIdx
      let target := ι.allCtorIhTarget idx c coreIdx
      let pubFieldIdx := ((decor.ctorPerm idx c).toLean (ι.allCtorIhFieldPos idx c coreIdx)).val
      ∃ ihNode ihDoms ihBody,
        args[arity + q.val]? = some ihNode ∧
        peelRawLamsWithDoms index c₁.node ihArity ihNode = some (ihDoms, ihBody) ∧
        domains q ihDoms ∧
        let (rHd, rArgs) := rawAppSpine index c₁.node c₁.nodeCount ihBody
        (∃ rName us,
          c₁.node (index rHd) = some (.const rName us) ∧
          recHead target rName ∧
          us.length = psRec.length ∧
          (∀ j : Fin psRec.length,
            ∃ lHandle pName,
              us[j.val]? = some lHandle ∧
              c₁.level (index lHandle) = some (.param pName) ∧
              NameHandleEq index c₁.key c₁.key pName psRec[j])) ∧
        rArgs.length = ι.nparams + nMotives + nMinors + ι.allNindices target + 1 ∧
        (∀ b : Fin (ι.nparams + nMotives + nMinors),
          ∃ argNode idxVal,
            rArgs[b.val]? = some argNode ∧
            c₁.node (index argNode) = some (.bound idxVal) ∧
            idxVal = ihArity + arity + (ι.nparams + nMotives + nMinors - 1 - b.val)) ∧
        indices q ((rArgs.drop (ι.nparams + nMotives + nMinors)).take (ι.allNindices target)) ∧
        (∃ majNode,
          rArgs[ι.nparams + nMotives + nMinors + ι.allNindices target]? = some majNode ∧
          let (mHd, mArgs) := rawAppSpine index c₁.node c₁.nodeCount majNode
          (∃ idxVal, c₁.node (index mHd) = some (.bound idxVal) ∧
            idxVal = ihArity + (arity - 1 - pubFieldIdx)) ∧
          mArgs.length = ihArity ∧
          ∀ x : Fin ihArity,
            ∃ xNode idxVal,
              mArgs[x.val]? = some xNode ∧
              c₁.node (index xNode) = some (.bound idxVal) ∧
              idxVal = ihArity - 1 - x.val))

/-- Pre-conversion oriented recursor rule right-hand side with the structural
comparisons to its recorded IH witnesses. -/
def OrientedRuleRhs {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here) (c₁ : Cells H)
    (recNameFor : ι.SortIdx → H) (psRec : List H) (idx : ι.SortIdx) (c : Fin (ι.allNctors idx))
    (ihSpecs : Fin (ι.allCtorNIhs idx c) → List H × List H) (rhs : H) : Prop :=
  OrientedRuleRhsWith index decor c₁ psRec idx c
    (fun q ds => List.Forall₂ (ExprTreeEq index c₁ c₁) ds (ihSpecs q).1)
    (fun q args => List.Forall₂ (ExprTreeEq index c₁ c₁) args (ihSpecs q).2)
    (fun target name => NameHandleEq index c₁.key c₁.key name (recNameFor target)) rhs

/-- Generated package correspondence: role counts, recursor rows, their signatures and rules. -/
structure GeneratedRecCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable H (E₀.snoc (.inductive I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (installed : List (H × RowView H)) (after : Cells H) : Prop where
  roleCountEq :
    installed.length = ι.nsorts + ctorCount types + ι.nsorts + ι.nnested
  nsortsEq : ι.nsorts = types.length
  recursorsMatch :
    ∃ (recNameFor : ι.SortIdx → H),
      (∀ (s : Fin ι.nsorts),
        ∃ recDecl, installed[recrOrd types s.val]? = some (recNameFor (.inl s), recDecl)) ∧
      (∀ (a : Fin ι.nnested),
        ∃ recDecl, installed[auxRecrOrd types a.val]? = some (recNameFor (.inr a), recDecl)) ∧
      ∀ (idx : ι.SortIdx),
        let rowPos := match idx with
          | .inl s => recrOrd types s.val
          | .inr a => auxRecrOrd types a.val
        ∃ (recDecl : RowView H)
          (nParams nIndices nMotives nMinors : Nat) (rules : List (RuleView H))
          (kFlag : Bool) (indName : H)
          (psRec : List H) (hnodup : psRec.Nodup)
          (hpsLen : psRec.length = (if decor.onlyProp then ι.nlevels else ι.nlevels + 1))
          (hrulesLen : rules.length = ι.allNctors idx),
          installed[rowPos]? = some (recNameFor idx, recDecl) ∧
          recDecl.Safe ∧
          recDecl.params = psRec ∧
          recDecl.kind = .recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
          nParams = ι.nparams ∧
          nIndices = ι.allNindices idx ∧
          nMotives = ι.nsorts + ι.nnested ∧
          nMinors = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
          (kFlag = true ↔
            ι.nsorts = 1 ∧ ι.nnested = 0 ∧ (∀ ν, I.level.eval ν = 0) ∧
            ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
              ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0) ∧
          (match idx with
           | .inl s =>
             let ind := types[s.val]'(by omega)
             NameHandleEq index before.key after.key ind.sig.name indName
           | .inr a =>
             ∃ auxOcc,
               B₁.resolve indName = some auxOcc ∧
               B₁.coord auxOcc = some (.ind (I.auxSorts a).head.there (I.auxSorts a).sort)) ∧
          let ls : Fin ι.nlevels → Level psRec.length := fun j =>
            if hop : decor.onlyProp then
              .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
            else
              .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          let l : Level psRec.length :=
            if hop : decor.onlyProp then .zero
            else .param ⟨0, by simp [hop] at hpsLen; omega⟩
          (∃ (R_ty : Expr (ζ₀.snoc (.inductive ι)) psRec.length 0) (uR : Level psRec.length),
            TypedRead index (E₀.snoc (.inductive I)) stageCRules B₁ after.node
              after.level psRec hnodup .nil (fun _ => none)
              recDecl.ty R_ty (.sort uR) ∧
            TypeEqR (E₀.snoc (.inductive I)) stageCRules .nil R_ty
              (recrHeadSpecWithPerm (E₀.snoc (.inductive I)) .here idx ls l decor).type ∧
            (E₀.snoc (.inductive I))[.nil] ⊢ R_ty ≡
              (recrHeadSpecWithPerm (E₀.snoc (.inductive I)) .here idx ls l decor).type typ) ∧
          ∀ (c : Fin (ι.allNctors idx)),
            let rule := rules[c.val]'(by omega)
            rule.nfields = ι.allCtorArity idx c ∧
            (match idx, c with
             | .inl s, c =>
               let ind := types[s.val]'(by omega)
               ∃ hc : c.val < ind.constructors.length,
                 NameHandleEq index before.key after.key
                   (ind.constructors[c.val]'hc).sig.name rule.ctor
             | .inr a, c =>
               ∃ ctorOcc,
                 B₁.resolve rule.ctor = some ctorOcc ∧
                 B₁.coord ctorOcc =
                   some (.ctor (I.auxSorts a).head.there (I.auxSorts a).sort
                     (c.cast (I.auxSorts a).nctors_eq.symm))) ∧
            (∃ ihSpecs,
              (∀ q : Fin (ι.allCtorNIhs idx c),
                let coreIdx := publicIhCoreIdx decor idx c q
                (ihSpecs q).1.length = ι.allCtorIhArity idx c coreIdx ∧
                (ihSpecs q).2.length = ι.allNindices (ι.allCtorIhTarget idx c coreIdx)) ∧
              OrientedRuleRhs index decor after recNameFor psRec idx c ihSpecs rule.rhs) ∧
            let redexPi := publicRuleRedexPiType (E₀.snoc (.inductive I)) .here ls l decor idx c
            let redexCtx := publicRuleRedexCtx (E₀.snoc (.inductive I)) .here ls l decor idx c
            let redexRet := publicRuleRedexRet (E₀.snoc (.inductive I)) .here ls decor idx c
            let satRedex := publicRuleSaturatedRedex (E₀.snoc (.inductive I)) .here ls l decor idx c
            ∃ (rhsExpr : Expr (ζ₀.snoc (.inductive ι)) psRec.length 0),
              TypedRead index (E₀.snoc (.inductive I)) stageR0Rules B₁ after.node
                after.level psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              TypedRead index (E₀.snoc (.inductive I)) .all B₁ after.node
                after.level psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              let allVars : Fin (ι.casesEnd + ι.allCtorArity idx c) →
                  Expr (ζ₀.snoc (.inductive ι)) psRec.length (ι.casesEnd + ι.allCtorArity idx c) :=
                fun v => .var v
              (E₀.snoc (.inductive I))[redexCtx] ⊢
                (rhsExpr.wkClosed.apps allVars) ≡ satRedex : redexRet

/-- The weaker positional inductive clause. -/
structure PositionalIndCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable H (E₀.snoc (.inductive I)) pre₁)
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (installed : List (H × RowView H)) (after : Cells H) : Prop where
  wf : InductiveBlockWF E₀ I
  nsortsEq : ι.nsorts = types.length
  nparamsEq : ι.nparams = params
  roleCountEq :
    installed.length = ι.nsorts + ctorCount types + ι.nsorts + ι.nnested
  kIndDenotes :
    ∃ (kI : KInductive)
      (hctSz : kI.ctors.size = types.length)
      (hidxSz : kI.indices.size = types.length),
      KInductive.Denotes (E₀.snoc (.inductive I)) .here kI
        ((E₀.snoc (.inductive I)).get .here).block ∧
      kI.nlevels = ι.nlevels ∧
      kI.params.size = params ∧
      kI.auxSorts.size = ι.nnested ∧
      (∀ (s : Fin ι.nsorts),
        let ind := types[s.val]'(by omega)
        (kI.indices[s.val]'(by omega)).size = ind.indices ∧
        (kI.ctors[s.val]'(by omega)).size = ind.constructors.length)
  recursorRulesTyped :
    ∀ (idx : ι.SortIdx),
      let rowPos := match idx with
        | .inl s => recrOrd types s.val
        | .inr a => auxRecrOrd types a.val
      ∃ (recName : H) (recDecl : RowView H)
        (nParams nIndices nMotives nMinors : Nat) (rules : List (RuleView H))
        (kFlag : Bool) (indName : H) (psRec : List H) (hnodup : psRec.Nodup)
        (onlyProp : Bool)
        (hpsLen : psRec.length = (if onlyProp then ι.nlevels else ι.nlevels + 1))
        (hrulesLen : rules.length = ι.allNctors idx),
        installed[rowPos]? = some (recName, recDecl) ∧
        recDecl.Safe ∧
        recDecl.params = psRec ∧
        recDecl.kind = .recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
        nParams = ι.nparams ∧
        nIndices = ι.allNindices idx ∧
        nMotives = ι.nsorts + ι.nnested ∧
        nMinors = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
        (∃ R_ty uR,
          TypedRead index (E₀.snoc (.inductive I)) .all B₁ after.node
            after.level psRec hnodup .nil (fun _ => none)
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
          let rule := rules[c.val]'(by omega)
          let redexPi := posRuleRedexPiType (E₀.snoc (.inductive I)) .here ls l idx c
          rule.nfields = ι.allCtorArity idx c ∧
          ∃ rhsExpr,
            TypedRead index (E₀.snoc (.inductive I)) .all B₁ after.node
              after.level psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr redexPi

end Leap.SessionTheory
