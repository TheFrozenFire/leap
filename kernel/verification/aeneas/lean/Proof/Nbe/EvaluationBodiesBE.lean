import Proof.Nbe.LeafBE
import Proof.Nbe.MemoFootprintBE
import Proof.Nbe.MemoClosure1FootprintBE
import Proof.Nbe.MemoClosureFootprintBE
import Proof.Nbe.CompoundFootprintBE
import Proof.Nbe.AppFootprintBE
import Proof.Nbe.ManyFootprintBE
import Proof.Nbe.ManyLoopFootprintBE
import Proof.Nbe.ElimsFootprintBE
import Proof.Nbe.ElimsLoopFootprintBE
import Proof.Nbe.ProjectFootprintBE
import Proof.Nbe.StringConstructorFootprintBE
import Proof.Nbe.StringListFootprintBE
import Proof.Nbe.StringLoopFootprintBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Store, term, reduction and typing obligations used by the Evaluation body package. -/
structure EvaluationObligations (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop where
  indexBound : NeedsBE.TermIndexBelowMax W
  importLevel : NeedsBE.ImportLevelSpec W names
  substLevel : NeedsBE.SubstLevelSpec W names
  sort : NeedsBE.SortSpec W names
  constLevels : NeedsBE.ConstLevelsSpec W names
  substList : NeedsBE.SubstListSpec W names
  constant : NeedsBE.ConstantSpec W names
  literal : NeedsBE.LiteralSpec W names
  freeMetadata : NeedsBE.FreeMetadataSpec W names
  keyEnv : NeedsBE.KeyEnvSpec W names
  keyEnvPrefix : NeedsBE.KeyEnvPrefixSpec W names
  nat : NeedsBE.NatSpec W names
  neutralApp : NeedsBE.NeutralAppSpec W names
  spineView : NeedsBE.SpineViewSpec W names
  named : NeedsBE.NamedSpec W names
  zeroLevel : NeedsBE.ZeroLevelSpec W names
  stringIterator : NeedsBE.StringIteratorSpec
  natFootprint : NeedsBE.NatFootprintSpec
  namedFootprint : NeedsBE.NamedFootprintSpec
  neutralAppFootprint : NeedsBE.NeutralAppFootprintSpec
  whnfFootprint : NeedsBE.WhnfFootprintSpec W names fs
  checkedTypeFootprint : NeedsBE.CheckedTypeFootprintSpec W names fs

/-- The Evaluation group's contracts, including every helper's local footprint. -/
def EvaluationSpec (W : World) (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  Contract.eval W names fs ∧
  Contract.eval_leaf W names fs ∧
  Contract.«local» W names fs ∧
  Contract.eval_memo W names fs ∧
  Contract.eval_memo_closure_1_call_once W names fs ∧
  Contract.eval_memo_closure_call_once W names fs ∧
  Contract.eval_compound W names fs ∧
  Contract.eval_let W names fs ∧
  Contract.eval_let_loop W names fs ∧
  Contract.eval_app W names fs ∧
  Contract.eval_app_loop W names fs ∧
  Contract.eval_lam_args W names fs ∧
  Contract.eval_lam_args_loop W names fs ∧
  Contract.apply W names fs ∧
  Contract.apply_many W names fs ∧
  Contract.apply_many_loop W names fs ∧
  Contract.apply_elims W names fs ∧
  Contract.apply_elims_loop W names fs ∧
  Contract.project W names fs ∧
  Contract.string_constructor W names fs ∧
  Contract.string_list W names fs ∧
  Contract.string_list_loop W names fs ∧
  Contract.eval_let_footprint W names fs ∧
  Contract.eval_let_loop_footprint W names fs ∧
  Contract.eval_app_loop_footprint W names fs ∧
  Contract.eval_lam_args_footprint W names fs ∧
  Contract.eval_lam_args_loop_footprint W names fs ∧
  Contract.apply_footprint W names fs ∧
  Contract.apply_many_footprint W names fs ∧
  Contract.apply_many_loop_footprint W names fs ∧
  Contract.apply_elims_footprint W names fs ∧
  Contract.apply_elims_loop_footprint W names fs ∧
  Contract.project_footprint W names fs ∧
  Contract.string_constructor_footprint W names fs ∧
  Contract.string_list_footprint W names fs ∧
  Contract.string_list_loop_footprint W names fs

/-- The generated bodies establish the Evaluation group from the simultaneous recursive contracts. -/
theorem evaluation_body_cases (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) (h : EvaluationObligations W names fs) :
    EvaluationSpec W names (Proof.Core.body fs) :=
  ⟨eval_body W names fs ih,
    eval_leaf_body W names fs ih h.indexBound h.importLevel h.substLevel h.sort h.constLevels h.substList h.constant h.literal,
    local_body W names fs ih,
    eval_memo_body W names fs ih h.freeMetadata h.keyEnv h.keyEnvPrefix,
    eval_memo_closure_1_body W names fs ih,
    eval_memo_closure_body W names fs ih,
    eval_compound_body W names fs ih,
    eval_let_body W names fs ih,
    eval_let_loop_body W names fs ih,
    eval_app_body W names fs ih,
    eval_app_loop_body W names fs ih,
    eval_lam_args_body W names fs ih,
    eval_lam_args_loop_body W names fs ih,
    apply_body W names fs ih h.nat h.neutralApp,
    apply_many_body W names fs ih,
    apply_many_loop_body W names fs ih,
    apply_elims_body W names fs ih,
    apply_elims_loop_body W names fs ih,
    project_body W names fs ih h.neutralApp h.spineView,
    string_constructor_body W names fs ih h.named,
    string_list_body W names fs ih h.named h.zeroLevel h.stringIterator,
    string_list_loop_body W names fs ih h.nat,
    eval_let_footprint_body W names fs ih,
    eval_let_loop_footprint_body W names fs ih,
    eval_app_loop_footprint_body W names fs ih,
    eval_lam_args_footprint_body W names fs ih,
    eval_lam_args_loop_footprint_body W names fs ih,
    apply_footprint_body W names fs ih h.nat h.neutralApp h.natFootprint h.neutralAppFootprint,
    apply_many_footprint_body W names fs ih,
    apply_many_loop_footprint_body W names fs ih,
    apply_elims_footprint_body W names fs ih,
    apply_elims_loop_footprint_body W names fs ih h.whnfFootprint,
    project_footprint_body W names fs ih h.neutralApp h.spineView h.neutralAppFootprint h.whnfFootprint,
    string_constructor_footprint_body W names fs ih h.named h.namedFootprint,
    string_list_footprint_body W names fs ih h.named h.zeroLevel h.stringIterator h.namedFootprint h.checkedTypeFootprint,
    string_list_loop_footprint_body W names fs ih h.nat h.natFootprint h.checkedTypeFootprint⟩

end Kernel.Proof.Nbe
