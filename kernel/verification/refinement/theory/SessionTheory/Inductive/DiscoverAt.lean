module

public import SessionTheory.Block

@[expose] public section

/-!
# Nested discovery over typed heads

The occurrence form of nested discovery: the trees it inspects are decoded trees whose declaration
heads are read through the instance's typed head, the predecessor container catalogue is keyed by
that head, and a private family allocated by the run is the head the instance gives its allocation
ordinal. The session instance reads heads as structural names and its private families as the
`_aux_k` spellings.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

namespace DExpr

variable {Hd : Type}

/-- Peel exactly `k` leading Π binders. -/
def peelPis : Nat → DExpr Hd → Option (DExpr Hd)
  | 0, e => some e
  | k + 1, .pi _ b => peelPis k b
  | _ + 1, _ => none

/-- Some constant or projection owner of the tree satisfies `T`. -/
def Mentions (T : Hd → Prop) : DExpr Hd → Prop
  | .const hd _ => T hd
  | .app f a => Mentions T f ∨ Mentions T a
  | .lam t b | .pi t b => Mentions T t ∨ Mentions T b
  | .letE t v b => Mentions T t ∨ Mentions T v ∨ Mentions T b
  | .proj o _ s => T o ∨ Mentions T s
  | _ => False

/-- Abstract a container parameter argument over the `np` outer block parameters, below
`ctorBinders` constructor-local and `innerBinders` internal binders; `none` when it refers to a
constructor-local binder or out of scope. -/
def abstractParam (np ctorBinders innerBinders : Nat) : DExpr Hd → Option (DExpr Hd)
  | .bound idx =>
    if idx < innerBinders then some (.bound idx)
    else if idx < innerBinders + ctorBinders then none
    else if idx < innerBinders + ctorBinders + np then some (.bound (idx - ctorBinders))
    else none
  | .sort u => some (.sort u)
  | .const hd us => some (.const hd us)
  | .app f a => do
    let f' ← abstractParam np ctorBinders innerBinders f
    let a' ← abstractParam np ctorBinders innerBinders a
    some (.app f' a')
  | .lam t b => do
    let t' ← abstractParam np ctorBinders innerBinders t
    let b' ← abstractParam np ctorBinders (innerBinders + 1) b
    some (.lam t' b')
  | .pi t b => do
    let t' ← abstractParam np ctorBinders innerBinders t
    let b' ← abstractParam np ctorBinders (innerBinders + 1) b
    some (.pi t' b')
  | .letE t v b => do
    let t' ← abstractParam np ctorBinders innerBinders t
    let v' ← abstractParam np ctorBinders innerBinders v
    let b' ← abstractParam np ctorBinders (innerBinders + 1) b
    some (.letE t' v' b')
  | .proj o i s => do
    let s' ← abstractParam np ctorBinders innerBinders s
    some (.proj o i s')
  | .natLit n => some (.natLit n)
  | .strLit s => some (.strLit s)

/-- Instantiate a container constructor body, its leading container parameters peeled, at the level
vector `ls` and the abstracted parameter trees `ds`, below `depth` constructor-local binders. -/
def instParams (pNames : List Lean.Name) (ls : List RawUniv) (ds : List (DExpr Hd)) (depth : Nat) :
    DExpr Hd → DExpr Hd
  | .bound idx =>
    if idx < depth then .bound idx
    else if idx < depth + ds.length then
      lift depth 0 (ds[ds.length - 1 - (idx - depth)]?.getD (.bound idx))
    else .bound idx
  | .sort u => .sort (rawUnivSubst pNames ls u)
  | .const hd us => .const hd (us.map (rawUnivSubst pNames ls))
  | .app f a => .app (instParams pNames ls ds depth f) (instParams pNames ls ds depth a)
  | .lam t b => .lam (instParams pNames ls ds depth t) (instParams pNames ls ds (depth + 1) b)
  | .pi t b => .pi (instParams pNames ls ds depth t) (instParams pNames ls ds (depth + 1) b)
  | .letE t v b =>
    .letE (instParams pNames ls ds depth t) (instParams pNames ls ds depth v)
      (instParams pNames ls ds (depth + 1) b)
  | .proj o i s => .proj o i (instParams pNames ls ds depth s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

end DExpr

/-- A predecessor container: its former placement and sort, its block's counts, sibling former
placements, ordered universe parameter names, and the sibling constructor trees. -/
structure ContainerAt (Hd : Type) where
  occ : Placement
  sortIdx : Nat
  nsorts : Nat
  nlevels : Nat
  nparams : Nat
  siblingOccs : List Placement
  levelParams : List Lean.Name
  siblingCtors : List (List (DExpr Hd))

/-- The registry key of an auxiliary sort: the container's placement and sort, its raw levels and
the abstracted parameter trees. -/
structure AuxKeyAt (Hd : Type) where
  containerOcc : Placement
  containerSort : Nat
  rawLevels : List RawUniv
  abstractedParams : List (DExpr Hd)

/-- An auxiliary member allocated by discovery: its key, its private family head and its specialized
constructor bodies. -/
structure AuxEntryAt (Hd : Type) where
  key : AuxKeyAt Hd
  priv : Hd
  specializedCtorBodies : List (DExpr Hd)

section Discover

variable {Hd : Type} (containers : Hd → Option (ContainerAt Hd)) (primary : List Hd)
  (privAt : Nat → Hd) (np : Nat)

/-- An application whose head is a container at full level arity, with at least its parameters, some
of which mention the active members. -/
def ContainerHit (reg : List (AuxEntryAt Hd)) (e : DExpr Hd) (hd : Hd) (ls : List RawUniv)
    (args : List (DExpr Hd)) (ci : ContainerAt Hd) : Prop :=
  e.spine = (.const hd ls, args) ∧ containers hd = some ci ∧ ls.length = ci.nlevels ∧
    ci.nparams ≤ args.length ∧
    ∃ d ∈ args.take ci.nparams, d.Mentions (fun x => x ∈ primary ∨ ∃ ent ∈ reg, ent.priv = x)

/-- Single-tree nested-occurrence scan. -/
inductive DiscoverExprAt : Nat → DExpr Hd → List (AuxEntryAt Hd) → List (List (DExpr Hd)) →
    List (AuxEntryAt Hd) → List (List (DExpr Hd)) → Prop where
  | hitExisting {cb e hd ls args ci absDs reg q} :
      ContainerHit containers primary reg e hd ls args ci →
      (args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some absDs →
      (∃ ent ∈ reg, ent.key = ⟨ci.occ, ci.sortIdx, ls, absDs⟩) →
      DiscoverExprAt cb e reg q reg q
  | hitAlloc {cb e hd ls args ci absDs reg q newEntries} :
      ContainerHit containers primary reg e hd ls args ci →
      (args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some absDs →
      (∀ ent ∈ reg, ent.key ≠ ⟨ci.occ, ci.sortIdx, ls, absDs⟩) →
      (hso : ci.siblingOccs.length = ci.nsorts) →
      (hsc : ci.siblingCtors.length = ci.nsorts) →
      (hne : newEntries.length = ci.nsorts) →
      (∀ (j : Fin ci.nsorts),
        let ent := newEntries[j.val]'(by omega)
        ent.key = ⟨ci.siblingOccs[j.val]'(by omega), j.val, ls, absDs⟩ ∧
        ent.priv = privAt (reg.length + j.val) ∧
        List.Forall₂ (fun ctor specBody => ∃ peeled, DExpr.peelPis ci.nparams ctor = some peeled ∧
            specBody = DExpr.instParams ci.levelParams ls absDs 0 peeled)
          (ci.siblingCtors[j.val]'(by omega)) ent.specializedCtorBodies) →
      DiscoverExprAt cb e reg q (reg ++ newEntries) (q ++ newEntries.map (·.specializedCtorBodies))
  | missApp {cb f a reg₀ q₀ reg₁ q₁ reg₂ q₂} :
      (¬ ∃ hd ls args ci, ContainerHit containers primary reg₀ (.app f a) hd ls args ci) →
      DiscoverExprAt cb f reg₀ q₀ reg₁ q₁ → DiscoverExprAt cb a reg₁ q₁ reg₂ q₂ →
      DiscoverExprAt cb (.app f a) reg₀ q₀ reg₂ q₂
  | missPi {cb t b reg₀ q₀ reg₁ q₁ reg₂ q₂} :
      DiscoverExprAt cb t reg₀ q₀ reg₁ q₁ → DiscoverExprAt (cb + 1) b reg₁ q₁ reg₂ q₂ →
      DiscoverExprAt cb (.pi t b) reg₀ q₀ reg₂ q₂
  | missLam {cb t b reg₀ q₀ reg₁ q₁ reg₂ q₂} :
      DiscoverExprAt cb t reg₀ q₀ reg₁ q₁ → DiscoverExprAt (cb + 1) b reg₁ q₁ reg₂ q₂ →
      DiscoverExprAt cb (.lam t b) reg₀ q₀ reg₂ q₂
  | missLet {cb t v b reg₀ q₀ reg₁ q₁ reg₂ q₂ reg₃ q₃} :
      DiscoverExprAt cb t reg₀ q₀ reg₁ q₁ → DiscoverExprAt cb v reg₁ q₁ reg₂ q₂ →
      DiscoverExprAt (cb + 1) b reg₂ q₂ reg₃ q₃ → DiscoverExprAt cb (.letE t v b) reg₀ q₀ reg₃ q₃
  | missProj {cb o i s reg₀ q₀ reg₁ q₁} :
      DiscoverExprAt cb s reg₀ q₀ reg₁ q₁ → DiscoverExprAt cb (.proj o i s) reg₀ q₀ reg₁ q₁
  | missLeaf {cb e reg q} :
      (match e with
       | .bound _ | .sort _ | .natLit _ | .strLit _ | .const _ _ => True
       | _ => False) →
      DiscoverExprAt cb e reg q reg q

/-- Scan a list of constructor bodies in declaration order. -/
inductive DiscoverCtorsAt : List (DExpr Hd) → List (AuxEntryAt Hd) → List (List (DExpr Hd)) →
    List (AuxEntryAt Hd) → List (List (DExpr Hd)) → Prop where
  | nil {reg q} : DiscoverCtorsAt List.nil reg q reg q
  | cons {c cs reg₀ q₀ reg₁ q₁ reg₂ q₂} :
      DiscoverExprAt containers primary privAt np 0 c reg₀ q₀ reg₁ q₁ →
      DiscoverCtorsAt cs reg₁ q₁ reg₂ q₂ → DiscoverCtorsAt (c :: cs) reg₀ q₀ reg₂ q₂

/-- The FIFO worklist run of discovery, to an empty queue. -/
inductive DiscoverQueueAt : List (AuxEntryAt Hd) → List (List (DExpr Hd)) → List (AuxEntryAt Hd) → Prop where
  | done {reg} : DiscoverQueueAt reg List.nil reg
  | step {item rest reg₀ reg₁ q₁ regFinal} :
      DiscoverCtorsAt containers primary privAt np item reg₀ rest reg₁ q₁ →
      DiscoverQueueAt reg₁ q₁ regFinal → DiscoverQueueAt reg₀ (item :: rest) regFinal

end Discover

variable {H : Type} (index : H → Nat)

/-- Reading of a decoded tree abstracted over the block parameters, the heads resolved by `HdAt`. -/
inductive DExprReadsIn {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ)
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable H E pre) {Hd : Type} (HdAt : Hd → Placement → Prop)
    (psNames : List Lean.Name) :
    {n m : Nat} → LocalTele ζ psNames.length n m → DExpr Hd → Expr ζ psNames.length n → Prop where
  | bound {n m} {Ξ : LocalTele ζ psNames.length n m} {idx : Nat} (h : idx < n) :
      DExprReadsIn E K B HdAt psNames Ξ (.bound idx) (.var ⟨n - 1 - idx, by omega⟩)
  | sort {n m} {Ξ : LocalTele ζ psNames.length n m} {ru l} :
      rawUnivToLevel psNames ru = some l →
      DExprReadsIn E K B HdAt psNames Ξ (.sort ru) (.sort l)
  | const {n m} {Ξ : LocalTele ζ psNames.length n m} {hd rus occ rc ls e} :
      HdAt hd occ → B.coord occ = some rc →
      rus.mapM (rawUnivToLevel psNames) = some ls →
      denoteCoord E B rc ls = some e →
      DExprReadsIn E K B HdAt psNames Ξ (.const hd rus) e.wkClosed
  | app {n m} {Ξ : LocalTele ζ psNames.length n m} {rf ra ef ea} :
      DExprReadsIn E K B HdAt psNames Ξ rf ef → DExprReadsIn E K B HdAt psNames Ξ ra ea →
      DExprReadsIn E K B HdAt psNames Ξ (.app rf ra) (.app ef ea)
  | lam {n m} {Ξ : LocalTele ζ psNames.length n m} {rt rb et eb} :
      DExprReadsIn E K B HdAt psNames Ξ rt et → DExprReadsIn E K B HdAt psNames (Ξ.snocVar et) rb eb →
      DExprReadsIn E K B HdAt psNames Ξ (.lam rt rb) (.lam et eb)
  | pi {n m} {Ξ : LocalTele ζ psNames.length n m} {rt rb et eb} :
      DExprReadsIn E K B HdAt psNames Ξ rt et → DExprReadsIn E K B HdAt psNames (Ξ.snocVar et) rb eb →
      DExprReadsIn E K B HdAt psNames Ξ (.pi rt rb) (.forallE et eb)
  | letE {n m} {Ξ : LocalTele ζ psNames.length n m} {rt rv rb et ev eb} :
      DExprReadsIn E K B HdAt psNames Ξ rt et → DExprReadsIn E K B HdAt psNames Ξ rv ev →
      DExprReadsIn E K B HdAt psNames (Ξ.snocLet et ev) rb eb →
      DExprReadsIn E K B HdAt psNames Ξ (.letE rt rv rb) (.letE et ev eb)
  | natLit {n m} {Ξ : LocalTele ζ psNames.length n m} {k t} :
      litN E B k = some t → DExprReadsIn E K B HdAt psNames Ξ (.natLit k) t.wkClosed
  | strLit {n m} {Ξ : LocalTele ζ psNames.length n m} {s t} :
      litS E B s = some t → DExprReadsIn E K B HdAt psNames Ξ (.strLit s) t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {n m}
      {Ξ : LocalTele ζ psNames.length n m}
      {o idx rs occ sSort ct hi ls v ps_raw fieldIdx d es} :
      HdAt o occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = ct) →
      (hlt : idx < ι.allCtorArity (.inl sSort) ct) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) ct).toMeta ⟨idx, hlt⟩) →
      DExprReadsIn E K B HdAt psNames Ξ rs es →
      E[Ξ.toCtx] ⊢[K] es.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η →
      TelescopeProjOK E η (Head.here.map pre.sigs) sSort ct hi ls v
        (d.ctorPerm (.inl sSort) ct) (d.srcFields (.inl sSort) ct) ⟨idx, hlt⟩ →
      DExprReadsIn E K B HdAt psNames Ξ (.proj o idx rs)
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort ct hi ls v ps_raw fieldIdx es)

end Leap.SessionTheory
