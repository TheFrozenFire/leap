module

public import SessionTheory.Inductive.Generate
public import SessionTheory.Inductive.Decoded

@[expose] public section

/-!
# Source-anchored induction-hypothesis trees

The IH domain and index trees of each generated rule are compared with an independently computed
source presentation: the trees decoded from the rule's cells must agree with the presentation
structurally, with universe trees compared by their evaluation over the rule's ordered universe
parameters.
-/

namespace Leap.SessionTheory

open Leap.EndStatement Metalean

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- The tests a source walk makes on declaration heads, supplied by the instance: the active expanded
members, the safe total definitions with their level parameters and bodies, the canonical gadget slots,
and whether a literal's supporting names include an active member. A miss is `none` or `false`. -/
structure HeadTests (Hd : Type) where
  memberOf : Hd → Option Nat
  defs : Hd → Option (List Lean.Name × DExpr Hd)
  unary : Hd → Bool
  binary : Hd → Bool
  natSupportActive : Bool
  strSupportActive : Bool

/-- The expected IH domain and index trees of every selected field, by expanded member, constructor
and induction hypothesis. -/
structure SourcePresentation (Hd : Type) where
  domains : Nat → Nat → Nat → List (DExpr Hd)
  indices : Nat → Nat → Nat → List (DExpr Hd)

namespace HeadTests

variable {Hd : Type} (T : HeadTests Hd)

/-- An occurrence of an active member: a constant, a projection owner, or a literal whose support is
active. -/
def mentions : DExpr Hd → Bool
  | .const hd _ => (T.memberOf hd).isSome
  | .proj o _ s => (T.memberOf o).isSome || mentions s
  | .natLit _ => T.natSupportActive
  | .strLit _ => T.strSupportActive
  | .app f a => mentions f || mentions a
  | .lam t b | .pi t b => mentions t || mentions b
  | .letE t v b => mentions t || mentions v || mentions b
  | _ => false

/-- One head exposure: β with the first argument, ζ, or δ at a safe total definition with matching
level arity. -/
def Expose (x y : DExpr Hd) : Prop :=
  (∃ A b v rest, x.spine = (.lam A b, v :: rest) ∧ y = rest.foldl .app (DExpr.instAt v 0 b)) ∨
  (∃ A v b rest, x.spine = (.letE A v b, rest) ∧ y = rest.foldl .app (DExpr.instAt v 0 b)) ∨
  (∃ hd us rest ps body, x.spine = (.const hd us, rest) ∧ T.defs hd = some (ps, body) ∧
    us.length = ps.length ∧ y = rest.foldl .app (DExpr.instLevels ps us body))

/-- The argument of a canonical gadget. -/
def gadgetArg : DExpr Hd → Option (DExpr Hd)
  | .app (.const hd _) a => if T.unary hd then some a else none
  | .app (.app (.const hd _) a) _ => if T.binary hd then some a else none
  | _ => none

/-- Strip outer canonical gadgets to a fixed point. -/
inductive Unannotates : DExpr Hd → DExpr Hd → Prop where
  | done {x} : T.gadgetArg x = none → Unannotates x x
  | strip {x y z} : T.gadgetArg x = some y → Unannotates y z → Unannotates x z

end HeadTests

/-- The exit of a source field. -/
inductive SrcExit (Hd : Type) where
  | ordinary
  | recursive (target : Nat) (indices : List (DExpr Hd))

section Source

variable {Hd : Type} (T : HeadTests Hd) (np g : Nat) (isRec : Nat → Bool) (blockLevels : List RawUniv)
  (arity : Nat → Nat)

/-- A tree at `k` peeled arguments free of the active members and of the earlier recursive fields;
`isRec` reads field-context positions. -/
def srcClean (k : Nat) (e : DExpr Hd) : Prop :=
  T.mentions e = false ∧ DExpr.refs (fun i => decide (k ≤ i) && isRec (i - k)) 0 e = false

/-- The source field loop of field `g` below `np` parameters, at `k` peeled arguments, in the
priority: a clean term is ordinary; otherwise expose the head, peel a Π, or end at a recursive exit. -/
inductive SrcFieldLoop : Nat → DExpr Hd → List (DExpr Hd) → SrcExit Hd → Prop where
  | ordinary {k e} : srcClean T isRec k e → SrcFieldLoop k e List.nil .ordinary
  | expose {k e e' as x} : ¬ srcClean T isRec k e → T.Expose e e' → SrcFieldLoop k e' as x →
      SrcFieldLoop k e as x
  | peel {k A B A' as x} : ¬ srcClean T isRec k (.pi A B) → srcClean T isRec k A → T.Unannotates A A' →
      SrcFieldLoop (k + 1) B as x → SrcFieldLoop k (.pi A B) (A' :: as) x
  | recursive {k e hd us args t} : ¬ srcClean T isRec k e →
      e.spine = (.const hd us, args) → T.memberOf hd = some t → us = blockLevels →
      args.take np = List.ofFn (fun i : Fin np => DExpr.bound (k + g + (np - 1 - i.val))) →
      (args.drop np).length = arity t → (∀ i ∈ args.drop np, srcClean T isRec k i) →
      SrcFieldLoop k e List.nil (.recursive t (args.drop np))

end Source

/-- Move a tree from the context `P f[0:g] x[0:i]` to `P M m f x[0:i]` with `nf` fields, `nM` motives
and `nm` minors. -/
def closeToRule {Hd : Type} (nf g nM nm i : Nat) (e : DExpr Hd) : DExpr Hd :=
  DExpr.lift (nM + nm) (i + nf) (DExpr.lift (nf - g) i e)

/-- The source presentation of the IH trees over the expanded constructor bodies of every member read
at their occurrences: each field's source loop, and for each recursive field in written order its
argument domains and target indices closed into the rule context `P M m f x`. -/
def SourceFieldPresentations {Hd : Type} (T : HeadTests Hd) (np : Nat) (blockLevels : List RawUniv)
    (arity : Nat → Nat) (nf : Nat → Nat → Nat) (bodies : List (List (DExpr Hd)))
    (pres : SourcePresentation Hd) : Prop :=
  let nM := bodies.length
  let nm := (bodies.map List.length).sum
  ∀ (j : Fin bodies.length) (c : Fin (bodies[j]).length),
    ∃ (doms : List (DExpr Hd)) (exits : List (SrcExit Hd)) (argss : List (List (DExpr Hd))),
      DExpr.piDomains (nf j c) (bodies[j])[c] = some doms ∧ exits.length = doms.length ∧
      argss.length = doms.length ∧
      (∀ (g : Fin doms.length) (hx : g.val < exits.length) (ha : g.val < argss.length),
        SrcFieldLoop T np g
          (fun i => decide (i < g.val) && match exits[g.val - 1 - i]? with
            | some (.recursive _ _) => true
            | _ => false)
          blockLevels arity 0 doms[g] argss[g.val] exits[g.val]) ∧
      let sel := (List.finRange doms.length).filter fun g => match exits[g.val]? with
        | some (.recursive _ _) => true
        | _ => false
      ∀ (q : Fin sel.length), ∃ t is,
        exits[(sel[q]).val]? = some (.recursive t is) ∧
        pres.domains j c q = (List.finRange (argss[(sel[q]).val]?.getD List.nil).length).map
          (fun i => closeToRule (nf j c) (sel[q]).val nM nm i.val
            ((argss[(sel[q]).val]?.getD List.nil)[i])) ∧
        pres.indices j c q = is.map
          (closeToRule (nf j c) (sel[q]).val nM nm (argss[(sel[q]).val]?.getD List.nil).length)

/-- A run of replacement over the constructor bodies of one work item. -/
inductive ReplaceCtorsRun (containers : Lean.Name → Option PriorContainerSpec) (primaryNames : List Lean.Name)
    (np : Nat) (priv : Nat → Lean.Name) (lsB : List RawUniv) :
    List RawExpr → DiscoverState → List RawExpr → DiscoverState → Prop where
  | nil {σ} : ReplaceCtorsRun containers primaryNames np priv lsB List.nil σ List.nil σ
  | cons {c cs c' cs' σ τ υ} : ReplaceBody containers primaryNames np priv lsB 0 c σ c' τ →
      ReplaceCtorsRun containers primaryNames np priv lsB cs τ cs' υ →
      ReplaceCtorsRun containers primaryNames np priv lsB (c :: cs) σ (c' :: cs') υ

/-- The FIFO run of replacement, with the expanded constructor bodies of every popped item. -/
inductive ReplaceQueueRun (containers : Lean.Name → Option PriorContainerSpec) (primaryNames : List Lean.Name)
    (np : Nat) (priv : Nat → Lean.Name) (lsB : List RawUniv) :
    List DiscoverAuxEntry → List DiscoverWorkItem → List (List RawExpr) → List DiscoverAuxEntry → Prop where
  | done {reg} : ReplaceQueueRun containers primaryNames np priv lsB reg List.nil List.nil reg
  | step {item rest outs outss reg₀ reg₁ q₁ regF} :
      ReplaceCtorsRun containers primaryNames np priv lsB item (reg₀, rest) outs (reg₁, q₁) →
      ReplaceQueueRun containers primaryNames np priv lsB reg₁ q₁ outss regF →
      ReplaceQueueRun containers primaryNames np priv lsB reg₀ (item :: rest) (outs :: outss) regF

section Runs

variable {containers : Lean.Name → Option PriorContainerSpec} {primaryNames : List Lean.Name} {np : Nat}
  {priv : Nat → Lean.Name} {lsB : List RawUniv}

/-- Replacement only appends to the queue. -/
theorem ReplaceBody.queue_prefix {cb e σ out τ}
    (h : ReplaceBody containers primaryNames np priv lsB cb e σ out τ) : σ.2 <+: τ.2 := by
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
theorem ReplaceCtorsRun.length_prefix {cs σ outs τ}
    (h : ReplaceCtorsRun containers primaryNames np priv lsB cs σ outs τ) : outs.length = cs.length ∧ σ.2 <+: τ.2 := by
  induction h with
  | nil => exact ⟨rfl, List.prefix_refl _⟩
  | cons hb _ ih => exact ⟨by simp [ih.1], hb.queue_prefix.trans ih.2⟩

/-- The output list of a queue run has, at every position of its initial queue, the length of that
work item. -/
theorem ReplaceQueueRun.lengths {reg q outss regF}
    (h : ReplaceQueueRun containers primaryNames np priv lsB reg q outss regF) :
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

end Runs

end Leap.SessionTheory
