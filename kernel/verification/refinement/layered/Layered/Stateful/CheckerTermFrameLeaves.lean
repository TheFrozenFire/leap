import Layered.Stateful.Query
import Layered.Stateful.DeclareNodeP
import Layered.Stateful.WorkerSubstituteP
import Layered.Nbe.EnvPrimitiveBE
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Host.Twin.Bodies.L014_0

/-!
# Leaves for the quotient-replay `CheckerTermFrame` (plan §4 step 4(c))

`CheckerTermFrame keeps` bundles the four terms-store writes used during readback and diagnostics
(`node`, `level`, `instantiate_levels`, `subst_many`) together with reflexivity on unchanged stores
and transitivity. Each lemma below turns a *generated* worker run of one store write into its source
equation (through the corresponding `_src` transfer) and hands that equation to the frame.

The two substitution leaves inherit the `HintBasesUnpacked` premise of their transfers and are named
`..._unpackedHints` to keep that restriction visible: they do not cover an arbitrary
`EvalTransferWF` input.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Host.Accessors

variable {keeps : term.Terms → term.Terms → Prop}

/-! ### 1. Terms-store writes with only a transfer -/

/-- A returning generated run of `term.Terms.node` keeps the frame, through `node_src`. -/
theorem terms_node_frame_unpackedHints
    {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (laws : CheckerTermFrame keeps)
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (bases : HintBasesUnpacked t.scope.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node t node).eval
      (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest)) :
    keeps t out.2 :=
  laws.node (Leap.Host.Transfer.term.Terms.node_src terms levels bases legal run)

/-- A returning generated run of `term.Terms.level` keeps the frame, through `level_src`. -/
theorem terms_level_frame_flatMap
    {t : term.Terms} {level : level_ast.Univ} {out : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (laws : CheckerTermFrame keeps)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.level t level).eval
      (Twin.Body.Kernel.term.Terms.level t level).entry q = Result.ok (out, rest)) :
    keeps t out.2 :=
  laws.level (Leap.Host.Transfer.term.Terms.level_src levels levelMap legal run)

/-- A returning generated run of `term.Terms.instantiate_levels` keeps the frame, through
`instantiate_levels_src`. Restricted to unpacked hints by that transfer. -/
theorem terms_instantiate_levels_frame_unpackedHints
    {t : term.Terms} {e : U32} {ps us : Slice U32} {out : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (laws : CheckerTermFrame keeps)
    (terms : TermStoreWF t.scope) (hints : HintBasesUnpacked t.scope.hints)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).entry q = Result.ok (out, rest)) :
    keeps t out.2 :=
  laws.instantiate
    (Leap.Host.Transfer.term.Terms.instantiate_levels_src terms hints levels levelMap legal run)

/-- A returning generated run of `term.Terms.subst_many` keeps the frame, through `subst_many_src`.
Restricted to unpacked hints by that transfer. -/
theorem terms_subst_many_frame_unpackedHints
    {t : term.Terms} {e : U32} {values : Slice U32} {out : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (laws : CheckerTermFrame keeps)
    (terms : TermStoreWF t.scope) (hints : HintBasesUnpacked t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_many t e values).eval
      (Twin.Body.Kernel.term.Terms.subst_many t e values).entry q = Result.ok (out, rest)) :
    keeps t out.2 :=
  laws.substMany (Leap.Host.Transfer.term.Terms.subst_many_src terms hints legal run)

end Layered.Stateful
