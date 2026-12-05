module

public import SessionTheory.Inductive.Generate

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

/-- The structural trees of a list of handles in the given cells, when every handle decodes. -/
noncomputable def decodePostTrees (c : Cells H) (hs : List H) : Option (List RawExpr) :=
  open Classical in
  if h : ∃ rs, List.Forall₂ (RawExprTreeDenotes index c) hs rs then some h.choose else none

/-- Two universe trees decode over the parameters `ps` to levels with equal evaluations. -/
def UnivAtLevels (ps : List Lean.Name) (u u' : RawUniv) : Prop :=
  ∃ l, rawUnivToLevel ps u = some l ∧ rawUnivToLevel ps u' = some l

/-- Two raw trees agree structurally, with universe trees compared by `UnivAtLevels`. -/
inductive RawExprAtLevels (ps : List Lean.Name) : RawExpr → RawExpr → Prop where
  | bound {i} : RawExprAtLevels ps (.bound i) (.bound i)
  | sort {u u'} : UnivAtLevels ps u u' → RawExprAtLevels ps (.sort u) (.sort u')
  | const {n us us'} : List.Forall₂ (UnivAtLevels ps) us us' → RawExprAtLevels ps (.const n us) (.const n us')
  | app {f a f' a'} : RawExprAtLevels ps f f' → RawExprAtLevels ps a a' →
      RawExprAtLevels ps (.app f a) (.app f' a')
  | lam {t b t' b'} : RawExprAtLevels ps t t' → RawExprAtLevels ps b b' →
      RawExprAtLevels ps (.lam t b) (.lam t' b')
  | pi {t b t' b'} : RawExprAtLevels ps t t' → RawExprAtLevels ps b b' →
      RawExprAtLevels ps (.pi t b) (.pi t' b')
  | letE {t v b t' v' b'} : RawExprAtLevels ps t t' → RawExprAtLevels ps v v' → RawExprAtLevels ps b b' →
      RawExprAtLevels ps (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} : RawExprAtLevels ps s s' → RawExprAtLevels ps (.proj o i s) (.proj o i s')
  | natLit {n} : RawExprAtLevels ps (.natLit n) (.natLit n)
  | strLit {s} : RawExprAtLevels ps (.strLit s) (.strLit s)

/-- The decoding succeeds and agrees with `ys` in length and pointwise up to universe evaluation
over `ps`. -/
def TreesAtLevelsEq (ps : List Lean.Name) (xs : Option (List RawExpr)) (ys : List RawExpr) : Prop :=
  ∃ zs, xs = some zs ∧ List.Forall₂ (RawExprAtLevels ps) zs ys

/-- The expected IH domain and index trees of every selected field, by expanded member, constructor
and induction hypothesis. -/
structure SourcePresentation where
  domains : Nat → Nat → Nat → List RawExpr
  indices : Nat → Nat → Nat → List RawExpr

/-! ### The source field loop -/

/-- Substitute `v` for the loose bound variable `d`. -/
def rawInstAt (v : RawExpr) : Nat → RawExpr → RawExpr
  | d, .bound i => if i < d then .bound i else if i = d then rawExprLift d 0 v else .bound (i - 1)
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | d, .app f a => .app (rawInstAt v d f) (rawInstAt v d a)
  | d, .lam t b => .lam (rawInstAt v d t) (rawInstAt v (d + 1) b)
  | d, .pi t b => .pi (rawInstAt v d t) (rawInstAt v (d + 1) b)
  | d, .letE t w b => .letE (rawInstAt v d t) (rawInstAt v d w) (rawInstAt v (d + 1) b)
  | d, .proj o i s => .proj o i (rawInstAt v d s)
  | _, .natLit n => .natLit n
  | _, .strLit s => .strLit s

/-- Some loose bound variable refers to a context position satisfying `S` (position 0 is the
innermost enclosing binder). -/
def rawRefs (S : Nat → Bool) : Nat → RawExpr → Bool
  | d, .bound i => decide (d ≤ i) && S (i - d)
  | d, .app f a => rawRefs S d f || rawRefs S d a
  | d, .lam t b | d, .pi t b => rawRefs S d t || rawRefs S (d + 1) b
  | d, .letE t v b => rawRefs S d t || rawRefs S d v || rawRefs S (d + 1) b
  | d, .proj _ _ s => rawRefs S d s
  | _, _ => false

/-- The literal Π domains of the first `n` binders, each in the context of the earlier ones. -/
def rawPiDomains : Nat → RawExpr → Option (List RawExpr)
  | 0, _ => some List.nil
  | n + 1, .pi A B => (rawPiDomains n B).map (A :: ·)
  | _ + 1, _ => none

section Source

variable (defs : Lean.Name → Option (List Lean.Name × RawExpr)) (unary binary : Lean.Name → Bool)
  (active natSupport strSupport : List Lean.Name)

/-- An occurrence of an active family: a constant, a projection owner, or a name supporting a literal. -/
def srcMentions : RawExpr → Bool
  | .const n _ => active.contains n
  | .proj o _ s => active.contains o || srcMentions s
  | .natLit _ => natSupport.any active.contains
  | .strLit _ => strSupport.any active.contains
  | .app f a => srcMentions f || srcMentions a
  | .lam t b | .pi t b => srcMentions t || srcMentions b
  | .letE t v b => srcMentions t || srcMentions v || srcMentions b
  | _ => false

/-- One head exposure of a source tree: β with the first argument, ζ, or δ at a safe total
definition with matching level arity. -/
def SrcExpose (x y : RawExpr) : Prop :=
  (∃ A b v rest, rawExprSpine x = (.lam A b, v :: rest) ∧ y = rest.foldl .app (rawInstAt v 0 b)) ∨
  (∃ A v b rest, rawExprSpine x = (.letE A v b, rest) ∧ y = rest.foldl .app (rawInstAt v 0 b)) ∨
  (∃ n us rest ps body, rawExprSpine x = (.const n us, rest) ∧ defs n = some (ps, body) ∧
    us.length = ps.length ∧ y = rest.foldl .app (rawExprInstParams ps us List.nil 0 body))

/-- The argument of a canonical gadget. -/
def rawGadgetArg : RawExpr → Option RawExpr
  | .app (.const n _) a => if unary n then some a else none
  | .app (.app (.const n _) a) _ => if binary n then some a else none
  | _ => none

/-- Strip outer canonical gadgets to a fixed point. -/
inductive SrcUnannotates : RawExpr → RawExpr → Prop where
  | done {x} : rawGadgetArg unary binary x = none → SrcUnannotates x x
  | strip {x y z} : rawGadgetArg unary binary x = some y → SrcUnannotates y z → SrcUnannotates x z

/-- The exit of a source field. -/
inductive SrcExit where
  | ordinary
  | recursive (target : Nat) (indices : List RawExpr)

variable (np g : Nat) (isRec : Nat → Bool) (memberOf : Lean.Name → Option Nat) (blockLevels : List RawUniv)
  (arity : Nat → Nat)

/-- A tree at `k` peeled arguments free of the active families and of the earlier recursive fields;
`isRec` reads field-context positions. -/
def srcClean (k : Nat) (e : RawExpr) : Prop :=
  srcMentions active natSupport strSupport e = false ∧
    rawRefs (fun i => decide (k ≤ i) && isRec (i - k)) 0 e = false

/-- The source field loop of field `g` below `np` parameters, at `k` peeled arguments, in the
priority: a clean term is ordinary; otherwise expose the head, peel a Π, or end at a recursive exit. -/
inductive SrcFieldLoop : Nat → RawExpr → List RawExpr → SrcExit → Prop where
  | ordinary {k e} : srcClean active natSupport strSupport isRec k e →
      SrcFieldLoop k e List.nil .ordinary
  | expose {k e e' as x} : ¬ srcClean active natSupport strSupport isRec k e → SrcExpose defs e e' →
      SrcFieldLoop k e' as x → SrcFieldLoop k e as x
  | peel {k A B A' as x} : ¬ srcClean active natSupport strSupport isRec k (.pi A B) →
      srcClean active natSupport strSupport isRec k A → SrcUnannotates unary binary A A' →
      SrcFieldLoop (k + 1) B as x → SrcFieldLoop k (.pi A B) (A' :: as) x
  | recursive {k e n us args t} : ¬ srcClean active natSupport strSupport isRec k e →
      rawExprSpine e = (.const n us, args) → memberOf n = some t → us = blockLevels →
      args.take np = List.ofFn (fun i : Fin np => RawExpr.bound (k + g + (np - 1 - i.val))) →
      (args.drop np).length = arity t →
      (∀ i ∈ args.drop np, srcClean active natSupport strSupport isRec k i) →
      SrcFieldLoop k e List.nil (.recursive t (args.drop np))

end Source

/-- Move a tree from the context `P f[0:g] x[0:i]` to `P M m f x[0:i]` with `nf` fields, `nM` motives
and `nm` minors. -/
def closeToRule (nf g nM nm i : Nat) (e : RawExpr) : RawExpr :=
  rawExprLift (nM + nm) (i + nf) (rawExprLift (nf - g) i e)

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

/-- The source presentation of the IH trees: the expanded constructor bodies of the FIFO run from
the submitted seeds, each field's source loop, and for each recursive field in written order its
argument domains and target indices closed into the rule context `P M m f x`. -/
def SourceFieldPresentations (containers : Lean.Name → Option PriorContainerSpec)
    (primaryNames : List Lean.Name) (np : Nat) (priv : Nat → Lean.Name) (lsB : List RawUniv)
    (defs : Lean.Name → Option (List Lean.Name × RawExpr)) (unary binary : Lean.Name → Bool)
    (natSupport strSupport : List Lean.Name) (arity : Nat → Nat) (nf : Nat → Nat → Nat)
    (seeds : List DiscoverWorkItem) (registry : List DiscoverAuxEntry) (pres : SourcePresentation) : Prop :=
  ∃ outss, ReplaceQueueRun containers primaryNames np priv lsB List.nil seeds outss registry ∧
    let active := primaryNames ++ List.ofFn (fun a : Fin registry.length => priv a.val)
    let nM := active.length
    let nm := (outss.map List.length).sum
    ∀ (j : Fin outss.length) (c : Fin (outss[j]).length),
      ∃ (doms : List RawExpr) (exits : List SrcExit) (argss : List (List RawExpr)),
        rawPiDomains (nf j c) (outss[j])[c] = some doms ∧ exits.length = doms.length ∧
        argss.length = doms.length ∧
        (∀ (g : Fin doms.length) (hx : g.val < exits.length) (ha : g.val < argss.length),
          SrcFieldLoop defs unary binary active natSupport strSupport np g
            (fun i => decide (i < g.val) && match exits[g.val - 1 - i]? with
              | some (.recursive _ _) => true
              | _ => false)
            active.idxOf? lsB arity 0 doms[g] argss[g.val] exits[g.val]) ∧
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
