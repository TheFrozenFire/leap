import Layered.Stateful.Inductive

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Transfer
open Layered.Check Layered.Sim

namespace Layered.Stateful

/-- S0 uses the resolved logical spellings at entry, before any block row is staged. -/
private def blockEntrySpellings (k : Model.K) : List Model.Name :=
  Model.spelledNames.filter fun n => (Model.logical k.entries).any (·.name == n)

/-- A path in the pre-block rows, checked or pending. Each row, including both endpoints,
has both flags clear. Unfolding a definition uses `Kind.refs (.definition v _) = v.mentions`. -/
private inductive BlockConePath (before : List Model.Entry) (seeds : List Model.Name) :
    Model.Row → Prop where
  | seed {r : Model.Row} :
      r ∈ Model.allRows before → r.unsafeFlag = false → r.partialFlag = false →
      r.name ∈ seeds → BlockConePath before seeds r
  | step {r next : Model.Row} :
      BlockConePath before seeds r →
      next.name ∈ r.refs ∨ next.name ∈ Model.indBlockSiblings before r.name →
      next ∈ Model.allRows before → next.unsafeFlag = false → next.partialFlag = false →
      BlockConePath before seeds next

/-- Each row of the pre-block cone has a path from the submitted mentions or S0 spellings.
`coneStep` expands rows in `logical before`, whose flag filter supplies both facts for each step. -/
private def ConeMemberHasBlockPath : Prop :=
  ∀ (sp : List Model.Name) (before : List Model.Entry) (d : Model.Decl)
    (r : Model.Row), r ∈ Model.cone sp before d List.nil →
      BlockConePath before (d.mentions ++ sp) r

/-- Correspondence for the fresh public rows of this result. The public raw list consists of
the final formers, constructors and generated or restored recursors, in stage order.
The metadata installation and final validation transport its row denotation to `s'`. -/
private def InstalledBlockRows (s' : parse.Input) (k : Model.K)
    (rs : List Model.Row) (g g' : RepGhost) : Prop :=
  ∃ publicRows : List env.Decl,
    List.Forall₂ (DenotesRow s') publicRows rs ∧
    (publicRows.map (·.«name»)).Nodup ∧
    (∀ raw ∈ publicRows, g.rows raw.«name» = none) ∧
    (∀ r ∈ rs, Model.FreshName k.entries r.name) ∧
    EnvRows s'.env g'.rows ∧
    g'.rows = rowsAfter g.rows publicRows

/-- The safe check-mode walk covers every explicit constant and projection owner in the
installed types (including the recursor motives and minors) and stored rule RHSs. Former domains
are checked in `type_former_telescope`; reopened domains are checked by `checked_local`.
`check_ctor` and `minor_premise` check fields and assembled minor premises.
`recursor_rules_preserve_types` checks the final type, and `RecursorApp.check_rule` checks
an application of each stored RHS. Checking the application must cover the stored function
subterm. The nested route also checks the restored syntax in `restored_types`.
`Engine::infer(true, ...)` and `checked_type` reach `check_constant` and
`projection_type(..., true)`, which test both flags. A constant-inference hit is checked only when its stamp matches
`self.scope`; a mismatch reruns the test (nbe.rs:5338–5358). Engine construction interns
`(params, unsafe_, partial)` as the scope stamp (1894–1910). `StoreInv.constInfer` carries
`ConstInferOK`, including `info.unsafe_ = false → d.Safe`; `ScopeStoreOK.lastScopeValid`
ties the last stamp to its parameters and flags. Compound and value inference use
`InferEvidence` and `ScopedEvidence`, with `ANY_SCOPE` selected only for closed monomorphic
safe source inference. -/
private def BlockInstalledSyntaxSafeRefs : Prop :=
  ∀ {reply : env.Environment → DeclMapReply} {s s' : parse.Input}
    {k : Model.K} {g g' : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl} {rs : List Model.Row},
    Rep s k g ctr →
    Model.Inv k →
    BlockInputsWF s inds.val ctors.val →
    BlockHeaderWF s header →
    (∀ c ∈ ctors.val, c.d.identity = none) →
    CtorsFamilyMajor inds.val ctors.val →
    DenotesBlockInputs s inds.val ctors.val header b →
    (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
    (∀ ev, ArcReplyOK ev.decls (reply ev)) →
    checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s') →
    InstalledBlockRows s' k rs g g' →
    ∀ r ∈ rs, ∀ e ∈ r.type :: (match r.kind with
      | .recursor _ _ _ _ rules _ _ => rules.map (·.rhs)
      | _ => List.nil),
      ∀ n ∈ e.mentions, ∃ h raw, g'.rows h = some raw ∧ DenotesName s' h n ∧
        raw.unsafe_ = false ∧ raw.«partial» = false

/-- The public footprint at the accepted call. Unfolding `RefsInCone` quantifies over each
`r ∈ rs` and name in `r.refs`, with alternatives `rs.map (·.name)`, submitted mentions,
S0 spellings, and a row in `cone sp k.entries d []`. Carry provenance through generation
and restoration, using contributing row reads in addition to the physical reachability
from the recursor dependency walk. Use `BlockConePath` to express the logical path.

The edge cases for generation are:
* β, ζ, universe instantiation, binder abstraction and read-back preserve names in the term
  and substituted inputs. The checker does not directly quote an inferred type into an
  installed row. The former, motive and minor constructions take the opened source domains
  and their WHNF expressions; sorting and conversion return levels or verdicts.
* δ takes the safe definition's value edge. An unfolded-value cache hit precedes the
  fresh flag test in `Engine::definition`; `CacheOK.unfolded` carries the safe defining
  row and evaluation of that body's value.
* ι takes `Row.kind.refs` from the recursor to its rule RHS's mentions, including other
  recursor heads and the rule constructor. `RulesOK` retains evaluation of the keyed RHS.
  The selection in the current recursor supplies rule membership independently of that
  evaluation. K and structure η reach their constructor and projection owner via the
  recursor-to-former and former-to-constructor edges. Their constructed major may copy
  parameters from the reduced type of the original major. If those parameters survive
  through a rule, trace them through the type computation: a local has its staged type,
  and a predecessor constant contributing a signature must lie on the logical path, with
  `Row.type` supplying the signature edge. The evaluator's ι dispatch and rule lookup do
  not test both flags, so establish provenance for the contributing predecessor rows
  independently of the flag check on surviving syntax.
* A projection selects an existing constructor argument or retains its owner and subject.
  Projection typing can read the owner's constructor types through the former-to-constructor
  and constructor type edges.
* Literal expansion and native arithmetic use the resolved spelling slots. A quotient step
  applies the existing eliminator function to the representative from the major premise and
  to the trailing arguments. Its quotient rows reference the package family and equality;
  matching the constructor introduces no name in the returned term.

A checked name in the final syntax does not certify the rows traversed to reach it. Transport
the path across staging and restoration, excluding private heads from the public result. -/
private def BlockInstalledRefsInCone : Prop :=
  ∀ {reply : env.Environment → DeclMapReply} {s s' : parse.Input}
    {k : Model.K} {g g' : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl} {rs : List Model.Row},
    Rep s k g ctr →
    Model.Inv k →
    BlockInputsWF s inds.val ctors.val →
    BlockHeaderWF s header →
    (∀ c ∈ ctors.val, c.d.identity = none) →
    CtorsFamilyMajor inds.val ctors.val →
    DenotesBlockInputs s inds.val ctors.val header b →
    (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
    (∀ ev, ArcReplyOK ev.decls (reply ev)) →
    checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s') →
    InstalledBlockRows s' k rs g g' →
    let d := Model.Decl.inductive b.params b.types
    let sp := blockEntrySpellings k
    Model.RefsInCone sp k.entries d rs

end Layered.Stateful

namespace Layered.Stateful

private theorem logicalRowFacts {before : List Model.Entry} {r : Model.Row}
    (member : r ∈ Model.logical before) :
    r ∈ Model.allRows before ∧ r.unsafeFlag = false ∧ r.partialFlag = false := by
  simpa [Model.logical, Model.allRows, List.mem_filter, Bool.and_eq_true] using member

theorem cone_member_has_block_path : ConeMemberHasBlockPath := by
  intro sp before d r member
  let seeds := d.mentions ++ sp
  have iterPaths (remaining : Nat) (cur : List Model.Name)
      (paths : ∀ row ∈ Model.logical before, row.name ∈ cur →
        BlockConePath before seeds row) :
      ∀ row ∈ Model.logical before,
        row.name ∈ Model.coneIter before (Model.logical before) remaining cur →
        BlockConePath before seeds row := by
    induction remaining generalizing cur with
    | zero => exact paths
    | succ remaining ih =>
      apply ih (Model.coneStep before (Model.logical before) cur)
      intro row inLogical reachable
      rw [Model.coneStep, List.mem_append] at reachable
      rcases reachable with present | expanded
      · exact paths row inLogical present
      · obtain ⟨parent, parentLogical, edge⟩ := List.mem_flatMap.mp expanded
        split at edge
        · rename_i present
          obtain ⟨installed, safe, total⟩ := logicalRowFacts inLogical
          exact .step (paths parent parentLogical (by simpa using present))
            (List.mem_append.mp edge) installed safe total
        · simp at edge
  have filtered : r ∈ (Model.logical before).filter (fun row =>
      (Model.coneIter before (Model.logical before) (Model.logical before).length seeds).contains row.name) := by
    simpa [Model.cone, seeds] using member
  obtain ⟨inLogical, reached⟩ := List.mem_filter.mp filtered
  exact iterPaths _ seeds (fun row rowLogical present => by
    obtain ⟨installed, safe, total⟩ := logicalRowFacts rowLogical
    exact .seed installed safe total present) r inLogical (by simpa using reached)

theorem block_installed_syntax_safe_refs : BlockInstalledSyntaxSafeRefs := by
  sorry

theorem block_installed_refs_in_cone : BlockInstalledRefsInCone := by
  sorry

end Layered.Stateful
