module

public import SessionTheory.World
public import SessionTheory.Decoded

@[expose] public section

/-!
# Nested discovery and replacement over typed heads

Nested discovery and replacement run over decoded trees whose declaration heads are read through a
typed head. The occurrence guards test the heads of the submitted primary families and of the private
families already allocated, a private family being the head the instance gives its allocation ordinal.
A container's sibling types are specialized by the nested level copy, which rebuilds every level above
a substituted parameter with stock Lean's level constructors, followed by the substitution of the
parameter trees. One run gives the registry and the expanded constructor bodies; the predecessor
container catalogue is keyed by the typed head and matches each container's constructors in order.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

/-! ### The nested level copy -/

/-- A level below its outer successors, and their number (stock's `to_offset`). -/
def univOffset : RawUniv → RawUniv × Nat
  | .succ a => ((univOffset a).1, (univOffset a).2 + 1)
  | l => (l, 0)

/-- Stock's `is_not_zero`: a successor, a maximum with a non-zero operand, or an `imax` with a non-zero
right operand. -/
def univIsNotZero : RawUniv → Bool
  | .succ _ => true
  | .max a b => univIsNotZero a || univIsNotZero b
  | .imax _ b => univIsNotZero b
  | _ => false

/-- One operand of a maximum. -/
def univMaxHas (l x : RawUniv) : Bool :=
  match l with
  | .max a b => decide (a = x) || decide (b = x)
  | _ => false

/-- Stock Lean's `mk_max`: two numerals give the larger; equal levels the one; a zero operand the other; a
maximum that has the other operand as an operand itself; two offsets of one base the larger; else the
maximum. -/
def univMkMax (l1 l2 : RawUniv) : RawUniv :=
  if (univOffset l1).1 = RawUniv.zero ∧ (univOffset l2).1 = RawUniv.zero then
    (if (univOffset l2).2 ≤ (univOffset l1).2 then l1 else l2)
  else if l1 = l2 then l1
  else if l1 = RawUniv.zero then l2
  else if l2 = RawUniv.zero then l1
  else if univMaxHas l2 l1 then l2
  else if univMaxHas l1 l2 then l1
  else if (univOffset l1).1 = (univOffset l2).1 then
    (if (univOffset l2).2 < (univOffset l1).2 then l1 else l2)
  else .max l1 l2

/-- Stock Lean's `mk_imax`: `mk_max` when the right operand is not zero; the right operand when it is zero
or the left is zero or one; the left when the two are equal; else the `imax`. -/
def univMkImax (l1 l2 : RawUniv) : RawUniv :=
  if univIsNotZero l2 then univMkMax l1 l2
  else if l2 = RawUniv.zero then l2
  else if (univOffset l1).1 = RawUniv.zero ∧ (univOffset l1).2 ≤ 1 then l2
  else if l1 = l2 then l1
  else .imax l1 l2

/-- The nested level copy of a level: the parameters `ps` replaced by `ls`, with whether a parameter was
replaced. A replaced parameter is replaced even by itself; a subtree without one is kept; every node
above one is rebuilt with the successor, `mkMax` and `mkImax`. `none` when a parameter of `ps` has no
level in `ls`. -/
def univCopy (ps : List Lean.Name) (ls : List RawUniv) : RawUniv → Option (RawUniv × Bool)
  | .zero => some (.zero, false)
  | .param p =>
    match ps.idxOf? p with
    | some i => ls[i]?.map fun l => (l, true)
    | none => some (.param p, false)
  | .succ a => (univCopy ps ls a).map fun (a', r) => if r then (.succ a', true) else (.succ a, false)
  | .max a b => (univCopy ps ls a).bind fun (a', ra) => (univCopy ps ls b).map fun (b', rb) =>
      if ra || rb then (univMkMax a' b', true) else (.max a b, false)
  | .imax a b => (univCopy ps ls a).bind fun (a', ra) => (univCopy ps ls b).map fun (b', rb) =>
      if ra || rb then (univMkImax a' b', true) else (.imax a b, false)


/-! ### Tree operations -/

namespace DExpr

variable {Hd : Type}

/-- Peel exactly `k` leading Π binders. -/
def peelPis : Nat → DExpr Hd → Option (DExpr Hd)
  | 0, e => some e
  | k + 1, .pi _ b => peelPis k b
  | _ + 1, _ => none

/-- Some constant or projection owner of the tree satisfies `T`, or a literal one of whose supporting
heads (`lit true` for a natural-number literal, `lit false` for a string literal) satisfies it. -/
def Mentions (T : Hd → Prop) (lit : Bool → Hd → Prop) : DExpr Hd → Prop
  | .const hd _ => T hd
  | .app f a => Mentions T lit f ∨ Mentions T lit a
  | .lam t b | .pi t b => Mentions T lit t ∨ Mentions T lit b
  | .letE t v b => Mentions T lit t ∨ Mentions T lit v ∨ Mentions T lit b
  | .proj o _ s => T o ∨ Mentions T lit s
  | .natLit _ => ∃ hd, lit true hd ∧ T hd
  | .strLit _ => ∃ hd, lit false hd ∧ T hd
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

/-- The nested level copy of every sort and constant level argument of a tree. -/
def copyLevels (ps : List Lean.Name) (ls : List RawUniv) : DExpr Hd → Option (DExpr Hd)
  | .bound i => some (.bound i)
  | .sort u => (univCopy ps ls u).map fun (u', _) => .sort u'
  | .const hd us => (us.mapM fun u => (univCopy ps ls u).map (·.1)).map (.const hd ·)
  | .app f a => do
    let f' ← copyLevels ps ls f
    let a' ← copyLevels ps ls a
    some (.app f' a')
  | .lam t b => do
    let t' ← copyLevels ps ls t
    let b' ← copyLevels ps ls b
    some (.lam t' b')
  | .pi t b => do
    let t' ← copyLevels ps ls t
    let b' ← copyLevels ps ls b
    some (.pi t' b')
  | .letE t v b => do
    let t' ← copyLevels ps ls t
    let v' ← copyLevels ps ls v
    let b' ← copyLevels ps ls b
    some (.letE t' v' b')
  | .proj o i s => (copyLevels ps ls s).map (.proj o i ·)
  | .natLit n => some (.natLit n)
  | .strLit s => some (.strLit s)

/-- Substitute the parameter trees `ds` for the container parameters bound just outside `depth`
constructor-local binders. -/
def instTerms (ds : List (DExpr Hd)) (depth : Nat) : DExpr Hd → DExpr Hd
  | .bound idx =>
    if h0 : idx < depth then .bound idx
    else if h : idx < depth + ds.length then lift depth 0 (ds[ds.length - 1 - (idx - depth)]'(by omega))
    else .bound idx
  | .sort u => .sort u
  | .const hd us => .const hd us
  | .app f a => .app (instTerms ds depth f) (instTerms ds depth a)
  | .lam t b => .lam (instTerms ds depth t) (instTerms ds (depth + 1) b)
  | .pi t b => .pi (instTerms ds depth t) (instTerms ds (depth + 1) b)
  | .letE t v b => .letE (instTerms ds depth t) (instTerms ds depth v) (instTerms ds (depth + 1) b)
  | .proj o i s => .proj o i (instTerms ds depth s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

end DExpr

/-! ### Containers, registry and replacement -/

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

/-- An auxiliary member allocated by discovery: its key and its specialized constructor bodies. -/
structure AuxEntryAt (Hd : Type) where
  key : AuxKeyAt Hd
  specializedCtorBodies : List (DExpr Hd)

/-- The run of nested discovery and replacement of a block: the primary family heads, the predecessor
container catalogue, the submitted constructor bodies below the parameters, the final registry and the
expanded constructor bodies of every member. -/
structure DiscoveryAt (Hd : Type) where
  primary : List Hd
  containers : Hd → Option (ContainerAt Hd)
  seeds : List (List (DExpr Hd))
  registry : List (AuxEntryAt Hd)
  outss : List (List (DExpr Hd))

section Replace

variable {Hd : Type} (containers : Hd → Option (ContainerAt Hd)) (primary : List Hd)
  (privAt : Nat → Hd) (litSupport : Bool → Hd → Prop) (np : Nat) (lsB : List RawUniv)

/-- An application whose head is a container at full level arity, with at least its parameters, some
of which mention a primary family or an allocated private family, a literal mentioning one when the
guard's observation `litSupport` of its supporting spellings gives one. -/
def ContainerHit (reg : List (AuxEntryAt Hd)) (e : DExpr Hd) (hd : Hd) (ls : List RawUniv)
    (args : List (DExpr Hd)) (ci : ContainerAt Hd) : Prop :=
  e.spine = (.const hd ls, args) ∧ containers hd = some ci ∧ ls.length = ci.nlevels ∧
    ci.nparams ≤ args.length ∧
    ∃ d ∈ args.take ci.nparams,
      d.Mentions (fun x => x ∈ primary ∨ ∃ a, a < reg.length ∧ privAt a = x) litSupport

/-- The siblings allocated at a new key, contiguously after the registry: each sibling's key, and its
constructor bodies specialized by the nested level copy and the parameter trees. -/
def SiblingsAt (ls : List RawUniv) (ci : ContainerAt Hd) (absDs : List (DExpr Hd))
    (entries : List (AuxEntryAt Hd)) : Prop :=
  ∃ (hso : ci.siblingOccs.length = ci.nsorts) (hsc : ci.siblingCtors.length = ci.nsorts)
    (hne : entries.length = ci.nsorts),
    ∀ (j : Fin ci.nsorts),
      let ent := entries[j.val]'(by omega)
      ent.key = ⟨ci.siblingOccs[j.val]'(by omega), j.val, ls, absDs⟩ ∧
      List.Forall₂ (fun ctor specBody => ∃ peeled copied, DExpr.peelPis ci.nparams ctor = some peeled ∧
          DExpr.copyLevels ci.levelParams ls peeled = some copied ∧ specBody = DExpr.instTerms absDs 0 copied)
        (ci.siblingCtors[j.val]'(by omega)) ent.specializedCtorBodies

/-- The private family of allocation ordinal `a` at the block parameters, followed by `tail`. -/
def privApp (cb a : Nat) (tail : List (DExpr Hd)) : DExpr Hd :=
  (List.ofFn (fun j : Fin np => DExpr.bound (cb + (np - 1 - j.val))) ++ tail).foldl .app
    (.const (privAt a) lsB)

/-- The registry and the queue of the run. -/
abbrev RunState (Hd : Type) := List (AuxEntryAt Hd) × List (List (DExpr Hd))

/-- Discovery with replacement on one tree: a hit is replaced by its private family applied to the
block parameters and the remaining arguments, allocating its siblings at a new key; a miss is rebuilt
from its children, visited left to right. -/
inductive ReplaceBodyAt : Nat → DExpr Hd → RunState Hd → DExpr Hd → RunState Hd → Prop where
  | existing {cb e hd ls args ci absDs σ} :
      ContainerHit containers primary privAt litSupport σ.1 e hd ls args ci →
      (args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some absDs →
      (a : Fin σ.1.length) → σ.1[a].key = ⟨ci.occ, ci.sortIdx, ls, absDs⟩ →
      ReplaceBodyAt cb e σ (privApp privAt np lsB cb a.val (args.drop ci.nparams)) σ
  | allocate {cb e hd ls args ci absDs σ entries} :
      ContainerHit containers primary privAt litSupport σ.1 e hd ls args ci →
      (args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some absDs →
      (∀ ent ∈ σ.1, ent.key ≠ ⟨ci.occ, ci.sortIdx, ls, absDs⟩) →
      SiblingsAt ls ci absDs entries → ci.sortIdx < entries.length →
      ReplaceBodyAt cb e σ (privApp privAt np lsB cb (σ.1.length + ci.sortIdx) (args.drop ci.nparams))
        (σ.1 ++ entries, σ.2 ++ entries.map (·.specializedCtorBodies))
  | app {cb f a f' a' σ τ υ} :
      (¬ ∃ hd ls args ci, ContainerHit containers primary privAt litSupport σ.1 (.app f a) hd ls args ci) →
      ReplaceBodyAt cb f σ f' τ → ReplaceBodyAt cb a τ a' υ → ReplaceBodyAt cb (.app f a) σ (.app f' a') υ
  | pi {cb A B A' B' σ τ υ} : ReplaceBodyAt cb A σ A' τ → ReplaceBodyAt (cb + 1) B τ B' υ →
      ReplaceBodyAt cb (.pi A B) σ (.pi A' B') υ
  | lam {cb A B A' B' σ τ υ} : ReplaceBodyAt cb A σ A' τ → ReplaceBodyAt (cb + 1) B τ B' υ →
      ReplaceBodyAt cb (.lam A B) σ (.lam A' B') υ
  | letE {cb A v B A' v' B' σ τ υ ω} : ReplaceBodyAt cb A σ A' τ → ReplaceBodyAt cb v τ v' υ →
      ReplaceBodyAt (cb + 1) B υ B' ω → ReplaceBodyAt cb (.letE A v B) σ (.letE A' v' B') ω
  | proj {cb n i x x' σ τ} : ReplaceBodyAt cb x σ x' τ → ReplaceBodyAt cb (.proj n i x) σ (.proj n i x') τ
  | leaf {cb e σ} :
      (match e with
       | .bound _ | .sort _ | .natLit _ | .strLit _ | .const _ _ => True
       | _ => False) →
      ReplaceBodyAt cb e σ e σ

/-- Replacement over the constructor bodies of one work item. -/
inductive ReplaceCtorsAt : List (DExpr Hd) → RunState Hd → List (DExpr Hd) → RunState Hd → Prop where
  | nil {σ} : ReplaceCtorsAt List.nil σ List.nil σ
  | cons {c cs c' cs' σ τ υ} : ReplaceBodyAt containers primary privAt litSupport np lsB 0 c σ c' τ →
      ReplaceCtorsAt cs τ cs' υ → ReplaceCtorsAt (c :: cs) σ (c' :: cs') υ

/-- The FIFO run of replacement to an empty queue, with the expanded constructor bodies of every
popped item. -/
inductive ReplaceQueueAt : List (AuxEntryAt Hd) → List (List (DExpr Hd)) → List (List (DExpr Hd)) →
    List (AuxEntryAt Hd) → Prop where
  | done {reg} : ReplaceQueueAt reg List.nil List.nil reg
  | step {item rest outs outss reg₀ reg₁ q₁ regF} :
      ReplaceCtorsAt containers primary privAt litSupport np lsB item (reg₀, rest) outs (reg₁, q₁) →
      ReplaceQueueAt reg₁ q₁ outss regF → ReplaceQueueAt reg₀ (item :: rest) (outs :: outss) regF

variable {containers primary privAt litSupport np lsB}

/-- Replacement only appends to the queue. -/
theorem ReplaceBodyAt.queue_prefix {cb e σ out τ}
    (h : ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ out τ) : σ.2 <+: τ.2 := by
  induction h with
  | existing => exact List.prefix_refl _
  | allocate => exact List.prefix_append _ _
  | app _ _ _ ih1 ih2 => exact ih1.trans ih2
  | pi _ _ ih1 ih2 => exact ih1.trans ih2
  | lam _ _ ih1 ih2 => exact ih1.trans ih2
  | letE _ _ _ ih1 ih2 ih3 => exact (ih1.trans ih2).trans ih3
  | proj _ ih => exact ih
  | leaf => exact List.prefix_refl _

/-- A constructor run has one output per input and only appends to the queue. -/
theorem ReplaceCtorsAt.length_prefix {cs σ outs τ}
    (h : ReplaceCtorsAt containers primary privAt litSupport np lsB cs σ outs τ) : outs.length = cs.length ∧ σ.2 <+: τ.2 := by
  induction h with
  | nil => exact ⟨rfl, List.prefix_refl _⟩
  | cons hb _ ih => exact ⟨by simp [ih.1], hb.queue_prefix.trans ih.2⟩

/-- The output list of a queue run has, at every position of its initial queue, the length of that
work item. -/
theorem ReplaceQueueAt.lengths {reg q outss regF}
    (h : ReplaceQueueAt containers primary privAt litSupport np lsB reg q outss regF) :
    ∀ j (hj : j < q.length), ∃ outs, outss[j]? = some outs ∧ outs.length = (q[j]'hj).length := by
  induction h with
  | done => intro j hj; simp at hj
  | @step item rest outs outss reg₀ reg₁ q₁ regF hc _ ih =>
    obtain ⟨hlen, hpre⟩ := hc.length_prefix
    intro j hj
    cases j with
    | zero => exact ⟨outs, rfl, hlen⟩
    | succ j =>
      have hj' : j < rest.length := by simpa using hj
      obtain ⟨tl, htl⟩ := hpre
      have hjq : j < q₁.length := by
        simp only at htl; rw [← htl, List.length_append]; omega
      obtain ⟨o, ho, hol⟩ := ih j hjq
      refine ⟨o, by simpa using ho, ?_⟩
      rw [hol]
      simp only at htl
      simp only [List.getElem_cons_succ]
      congr 1
      simp [← htl, List.getElem_append_left hj']

end Replace

/-! ### Readings at typed heads -/

variable {H : Type} (index : H → Nat)

/-- Reading of a decoded tree abstracted over the block parameters, each head resolved to a placement
by `HdAt`. -/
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

/-- The predecessor container catalogue keyed by the typed head: a head is a container when the
placement it resolves to (`hdAt`) is a former in `B₀`, whose sibling formers are the rows `rowAt` gives
at their placements; each sibling's constructors are matched in order, the `k`-th constructor key of
the former row resolving at that row's capture (`rowKey`) to the row of the `k`-th constructor, whose
type decodes at that row's head reading to the catalogue's `k`-th constructor tree. -/
def ContainerCatalogueAt {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable H E₀ pre₀)
    {Hd : Type} (hdAt : Hd → Placement → Prop) (rowAt : Placement → Option (PlacedRow H))
    (rowKey : PlacedRow H → H → Placement → Prop) (rowHead : PlacedRow H → H → Hd → Prop)
    (containers : Hd → Option (ContainerAt Hd)) : Prop :=
  ∀ hd,
    match containers hd with
    | some ci =>
      ∃ (ι_c : IndSig) (η_c : Head ζ₀ (.inductive ι_c)) (s_c : Fin ι_c.nsorts)
        (hso : ci.siblingOccs.length = ι_c.nsorts) (hsc : ci.siblingCtors.length = ι_c.nsorts),
        hdAt hd ci.occ ∧ B₀.coord ci.occ = some (.ind η_c s_c) ∧
        ci.sortIdx = s_c.val ∧ ci.nsorts = ι_c.nsorts ∧ ci.nlevels = ι_c.nlevels ∧ ci.nparams = ι_c.nparams ∧
        ci.levelParams.length = ι_c.nlevels ∧
        ∀ j : Fin ι_c.nsorts,
          let sibOcc := ci.siblingOccs[j.val]'(by omega)
          let ctorTrees := ci.siblingCtors[j.val]'(by omega)
          B₀.coord sibOcc = some (.ind η_c j) ∧
          ∃ (sib : PlacedRow H) (pSz iSz : Nat) (ctorsV : List H) (recF reflF : Bool) (nSz : Nat)
            (allV : List H) (resL idxL : H),
            rowAt sibOcc = some sib ∧
            sib.row.kind = .former pSz iSz ctorsV recF reflF nSz allV resL idxL ∧
            pSz = ι_c.nparams ∧
            List.Forall₂ (NameDenotes index sib.cells.key) sib.row.params ci.levelParams ∧
            ∃ (hcn : ctorsV.length = ι_c.nctors j) (hct : ctorTrees.length = ctorsV.length),
            ∀ (k : Nat) (hk : k < ctorsV.length),
              ∃ (o : Placement) (r : PlacedRow H),
                rowKey sib (ctorsV[k]'hk) o ∧ rowAt o = some r ∧
                B₀.coord o = some (.ctor η_c j ⟨k, by omega⟩) ∧
                DExprDenotes index (rowHead r) r.cells r.row.ty (ctorTrees[k]'(by omega))
    | none =>
      ∀ o (ι_c : IndSig) (η_c : Head ζ₀ (.inductive ι_c)) (s_c : Fin ι_c.nsorts),
        hdAt hd o → B₀.coord o ≠ some (.ind η_c s_c)

/-- Nested discovery of a block at typed heads, on the run `w`: the decoded universe names; the primary
family heads read by `famHead`; the container catalogue; each submitted constructor body below the
parameters, decoded at its own site's head reading `seedHead s c`; the run of replacement from those
seeds to the final registry and expanded bodies, at the block's levels, the private families `privAt`
and the guard's literal observation `litSupport`; and per auxiliary sort its container coordinate, sort, levels and parameter trees, read at
the discovery stage table `B_F` with a primary family head at its role placement `occ s`. -/
def AuxDiscoveryAt {ζ₀ : Sigs} (E₀ : Env ζ₀) {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
    (occ : Nat → Placement) (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (ps : List H) (hnl : ι.nlevels = ps.length) {Hd : Type} (w : DiscoveryAt Hd)
    (hdAt : Hd → Placement → Prop) (famHead : H → Hd → Prop) (seedHead : Nat → Nat → H → Hd → Prop)
    (privAt : Nat → Hd) (litSupport : Bool → Hd → Prop) (rowAt : Placement → Option (PlacedRow H))
    (rowKey : PlacedRow H → H → Placement → Prop) (rowHead : PlacedRow H → H → Hd → Prop) : Prop :=
  ∃ (psNames : List Lean.Name) (hpsNames : List.Forall₂ (NameDenotes index before.key) ps psNames)
    (hlen : w.registry.length = ι.nnested),
    List.Forall₂ famHead (types.map fun ty => ty.sig.name) w.primary ∧
    ContainerCatalogueAt index B₀ hdAt rowAt rowKey rowHead w.containers ∧
    w.seeds.length = types.length ∧
    (∀ (s : Nat) (hs : s < types.length) (hs' : s < w.seeds.length),
      (w.seeds[s]'hs').length = (types[s]'hs).constructors.length ∧
      ∀ (c : Nat) (hc : c < (types[s]'hs).constructors.length) (hc' : c < (w.seeds[s]'hs').length),
        ∃ d, DExprDenotes index (seedHead s c) before ((types[s]'hs).constructors[c]'hc).sig.ty d ∧
          d.peelPis params = some ((w.seeds[s]'hs')[c]'hc')) ∧
    ReplaceQueueAt w.containers w.primary privAt litSupport params (psNames.map .param) List.nil w.seeds w.outss
      w.registry ∧
    ∀ (a : Fin ι.nnested),
      let k := (w.registry[a.val]'(by omega)).key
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
            DExprReadsIn (E₀.snoc (.inductive I)) stageFRules B_F
              (fun hd o => (∃ s : Nat, w.primary[s]? = some hd ∧ o = occ s) ∨
                ((∀ s : Nat, w.primary[s]? ≠ some hd) ∧ hdAt hd o)) psNames
              (LocalTele.ofCtx (hpsEq ▸ (I.params.map (.step .refl))))
              (k.abstractedParams[q.val]'(by omega)) eParam ∧
            HEq eParam (aux.params q))

/-! ### The session's typed head -/

/-- The session's declaration heads: a structural name, or the private family of an allocation
ordinal of the block. -/
inductive SessionHead where
  | name (n : Lean.Name)
  | priv (a : Nat)
  deriving DecidableEq

/-- The session reads a name slot of `C` as its structural name. -/
def sessionHead (C : Cells H) (slot : H) (hd : SessionHead) : Prop :=
  ∃ n, NameDenotes index C.key slot n ∧ hd = .name n

/-- The rows of a cut by placement. -/
noncomputable def rowsAt (h : Cut H) (o : Placement) : Option (PlacedRow H) :=
  (h.rows index).find? (·.occ = o)

theorem rowsAt_some {h : Cut H} {o : Placement} {r : PlacedRow H} (hr : rowsAt index h o = some r) :
    r ∈ h.rows index ∧ r.occ = o :=
  ⟨List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr⟩

/-- The session resolves a name head by its structural name in the cut; a private family resolves to
no predecessor placement. -/
noncomputable def sessionHdAt (h : Cut H) : SessionHead → Placement → Prop
  | .name n, o => atName (h.named index) n = some o
  | .priv _, _ => False

/-- The session resolves a key of a predecessor row by its structural name in the cut. -/
noncomputable def sessionRowKey (h : Cut H) (r : PlacedRow H) (key : H) (o : Placement) : Prop :=
  resolveAt (h.named index) (decodeName index r.cells) key = some o

/-- Names whose rows support a natural-number literal. -/
def natLiteralNames : List Lean.Name := [`Nat, `Nat.zero, `Nat.succ]

/-- Names whose rows support a string literal. -/
def stringLiteralNames : List Lean.Name :=
  [`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons, `Nat, `Nat.zero, `Nat.succ]

/-- The session's guard observation of a literal: the structural names of its supporting spellings. -/
def sessionLitSupport : Bool → SessionHead → Prop
  | true, hd => ∃ k ∈ natLiteralNames, hd = .name k
  | false, hd => ∃ k ∈ stringLiteralNames, hd = .name k

end Leap.SessionTheory
