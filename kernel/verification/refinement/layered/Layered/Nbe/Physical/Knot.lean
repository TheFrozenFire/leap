import Layered.Nbe.Physical.KnotSteps1
import Layered.Nbe.Physical.KnotSteps2
import Layered.Nbe.Physical.KnotSteps3

/-!
# Evaluator Mutual Fixed-Point Soundness on Pure Twin Bodies (`Knot`)

Assembles all 147 member step obligations (`step0`..`step146`) into `Body.mutual_spec`
(`evaluator_knot`), proving `evaluator_twin_spec` for every member of the 147-function
evaluator mutual block on any legal pure-host cursor `q`, together with direct specializations
to the generated `Twin.Body.Kernel.nbe.Engine` entry points.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Layered.Nbe.Physical

/-- Combined one-step obligation over all 147 members of the evaluator mutual block. -/
theorem evaluator_knot_step (W : World) (o : Option InputId) :
    ∀ i x, MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o i x) (members i x)
  | ⟨0, _⟩, x => step0 x
  | ⟨1, _⟩, x => step1 x
  | ⟨2, _⟩, x => step2 x
  | ⟨3, _⟩, x => step3 x
  | ⟨4, _⟩, x => step4 x
  | ⟨5, _⟩, x => step5 x
  | ⟨6, _⟩, x => step6 x
  | ⟨7, _⟩, x => step7 x
  | ⟨8, _⟩, x => step8 x
  | ⟨9, _⟩, x => step9 x
  | ⟨10, _⟩, x => step10 x
  | ⟨11, _⟩, x => step11 x
  | ⟨12, _⟩, x => step12 x
  | ⟨13, _⟩, x => step13 x
  | ⟨14, _⟩, x => step14 x
  | ⟨15, _⟩, x => step15 x
  | ⟨16, _⟩, x => step16 x
  | ⟨17, _⟩, x => step17 x
  | ⟨18, _⟩, x => step18 x
  | ⟨19, _⟩, x => step19 x
  | ⟨20, _⟩, x => step20 x
  | ⟨21, _⟩, x => step21 x
  | ⟨22, _⟩, x => step22 x
  | ⟨23, _⟩, x => step23 x
  | ⟨24, _⟩, x => step24 x
  | ⟨25, _⟩, x => step25 x
  | ⟨26, _⟩, x => step26 x
  | ⟨27, _⟩, x => step27 x
  | ⟨28, _⟩, x => step28 x
  | ⟨29, _⟩, x => step29 x
  | ⟨30, _⟩, x => step30 x
  | ⟨31, _⟩, x => step31 x
  | ⟨32, _⟩, x => step32 x
  | ⟨33, _⟩, x => step33 x
  | ⟨34, _⟩, x => step34 x
  | ⟨35, _⟩, x => step35 x
  | ⟨36, _⟩, x => step36 x
  | ⟨37, _⟩, x => step37 x
  | ⟨38, _⟩, x => step38 x
  | ⟨39, _⟩, x => step39 x
  | ⟨40, _⟩, x => step40 x
  | ⟨41, _⟩, x => step41 x
  | ⟨42, _⟩, x => step42 x
  | ⟨43, _⟩, x => step43 x
  | ⟨44, _⟩, x => step44 x
  | ⟨45, _⟩, x => step45 x
  | ⟨46, _⟩, x => step46 x
  | ⟨47, _⟩, x => step47 x
  | ⟨48, _⟩, x => step48 x
  | ⟨49, _⟩, x => step49 x
  | ⟨50, _⟩, x => step50 x
  | ⟨51, _⟩, x => step51 x
  | ⟨52, _⟩, x => step52 x
  | ⟨53, _⟩, x => step53 x
  | ⟨54, _⟩, x => step54 x
  | ⟨55, _⟩, x => step55 x
  | ⟨56, _⟩, x => step56 x
  | ⟨57, _⟩, x => step57 x
  | ⟨58, _⟩, x => step58 x
  | ⟨59, _⟩, x => step59 x
  | ⟨60, _⟩, x => step60 x
  | ⟨61, _⟩, x => step61 x
  | ⟨62, _⟩, x => step62 x
  | ⟨63, _⟩, x => step63 x
  | ⟨64, _⟩, x => step64 x
  | ⟨65, _⟩, x => step65 x
  | ⟨66, _⟩, x => step66 x
  | ⟨67, _⟩, x => step67 x
  | ⟨68, _⟩, x => step68 x
  | ⟨69, _⟩, x => step69 x
  | ⟨70, _⟩, x => step70 x
  | ⟨71, _⟩, x => step71 x
  | ⟨72, _⟩, x => step72 x
  | ⟨73, _⟩, x => step73 x
  | ⟨74, _⟩, x => step74 x
  | ⟨75, _⟩, x => step75 x
  | ⟨76, _⟩, x => step76 x
  | ⟨77, _⟩, x => step77 x
  | ⟨78, _⟩, x => step78 x
  | ⟨79, _⟩, x => step79 x
  | ⟨80, _⟩, x => step80 x
  | ⟨81, _⟩, x => step81 x
  | ⟨82, _⟩, x => step82 x
  | ⟨83, _⟩, x => step83 x
  | ⟨84, _⟩, x => step84 x
  | ⟨85, _⟩, x => step85 x
  | ⟨86, _⟩, x => step86 x
  | ⟨87, _⟩, x => step87 x
  | ⟨88, _⟩, x => step88 x
  | ⟨89, _⟩, x => step89 x
  | ⟨90, _⟩, x => step90 x
  | ⟨91, _⟩, x => step91 x
  | ⟨92, _⟩, x => step92 x
  | ⟨93, _⟩, x => step93 x
  | ⟨94, _⟩, x => step94 x
  | ⟨95, _⟩, x => step95 x
  | ⟨96, _⟩, x => step96 x
  | ⟨97, _⟩, x => step97 x
  | ⟨98, _⟩, x => step98 x
  | ⟨99, _⟩, x => step99 x
  | ⟨100, _⟩, x => step100 x
  | ⟨101, _⟩, x => step101 x
  | ⟨102, _⟩, x => step102 x
  | ⟨103, _⟩, x => step103 x
  | ⟨104, _⟩, x => step104 x
  | ⟨105, _⟩, x => step105 x
  | ⟨106, _⟩, x => step106 x
  | ⟨107, _⟩, x => step107 x
  | ⟨108, _⟩, x => step108 x
  | ⟨109, _⟩, x => step109 x
  | ⟨110, _⟩, x => step110 x
  | ⟨111, _⟩, x => step111 x
  | ⟨112, _⟩, x => step112 x
  | ⟨113, _⟩, x => step113 x
  | ⟨114, _⟩, x => step114 x
  | ⟨115, _⟩, x => step115 x
  | ⟨116, _⟩, x => step116 x
  | ⟨117, _⟩, x => step117 x
  | ⟨118, _⟩, x => step118 x
  | ⟨119, _⟩, x => step119 x
  | ⟨120, _⟩, x => step120 x
  | ⟨121, _⟩, x => step121 x
  | ⟨122, _⟩, x => step122 x
  | ⟨123, _⟩, x => step123 x
  | ⟨124, _⟩, x => step124 x
  | ⟨125, _⟩, x => step125 x
  | ⟨126, _⟩, x => step126 x
  | ⟨127, _⟩, x => step127 x
  | ⟨128, _⟩, x => step128 x
  | ⟨129, _⟩, x => step129 x
  | ⟨130, _⟩, x => step130 x
  | ⟨131, _⟩, x => step131 x
  | ⟨132, _⟩, x => step132 x
  | ⟨133, _⟩, x => step133 x
  | ⟨134, _⟩, x => step134 x
  | ⟨135, _⟩, x => step135 x
  | ⟨136, _⟩, x => step136 x
  | ⟨137, _⟩, x => step137 x
  | ⟨138, _⟩, x => step138 x
  | ⟨139, _⟩, x => step139 x
  | ⟨140, _⟩, x => step140 x
  | ⟨141, _⟩, x => step141 x
  | ⟨142, _⟩, x => step142 x
  | ⟨143, _⟩, x => step143 x
  | ⟨144, _⟩, x => step144 x
  | ⟨145, _⟩, x => step145 x
  | ⟨146, _⟩, x => step146 x
  | ⟨n + 147, h⟩, _ => absurd h (by omega)

/-- **Headline M5 (A) evaluator pure-run knot:** every member of the 147-function evaluator
mutual block satisfies its `memberSpec` (prefix consumption + `CoreContract` postcondition
on any legal pure-host cursor). -/
theorem evaluator_twin_spec (W : World) (o : Option InputId) (i : Fin 147) (x : In i) :
    CoreSpec (memberSpec W pureClosures o i x)
      ((Body.mutual members i x).eval (Body.mutual members i x).entry) :=
  evaluator_knot (evaluator_knot_step W o) i x

/-! ### Direct Specializations to the Twin `Kernel.nbe.Engine` Entry Points -/

theorem engine_eval_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    EvalFnSpec W (fun en env1 e => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e) q) :=
  of_post31 (fun x w mid h => (evaluator_twin_spec W o 31 x q w mid h).2 hq)

theorem engine_whnf_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    WhnfSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v) q) :=
  of_post26 (fun x w mid h => (evaluator_twin_spec W o 26 x q w mid h).2 hq)

theorem engine_scoped_whnf_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    NeutralWhnfSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf en v) q) :=
  of_post0 (fun x w mid h => (evaluator_twin_spec W o 0 x q w mid h).2 hq)

theorem engine_infer_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    InferSpec W (fun en env1 e c => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en env1 e c) q) :=
  of_post20 (fun x w mid h => (evaluator_twin_spec W o 20 x q w mid h).2 hq)

theorem engine_conv_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ConvTypesSpec W (fun en x y => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv en x y) q) :=
  of_post38 (fun x w mid h => (evaluator_twin_spec W o 38 x q w mid h).2 hq)

theorem engine_conv_types_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ConvTypesSpec W (fun en x y => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types en x y) q) :=
  of_post37 (fun x w mid h => (evaluator_twin_spec W o 37 x q w mid h).2 hq)

theorem engine_is_prop_type_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    IsPropTypeSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type en v) q) :=
  of_post74 (fun x w mid h => (evaluator_twin_spec W o 74 x q w mid h).2 hq)

theorem engine_sort_level_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    SortLevelSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.sort_level en v) q) :=
  of_post25 (fun x w mid h => (evaluator_twin_spec W o 25 x q w mid h).2 hq)

theorem engine_type_level_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    TypeLevelSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level en v) q) :=
  of_post45 (fun x w mid h => (evaluator_twin_spec W o 45 x q w mid h).2 hq)

theorem engine_value_type_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ValueTypeSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type en v) q) :=
  of_post44 (fun x w mid h => (evaluator_twin_spec W o 44 x q w mid h).2 hq)

theorem engine_checked_type_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    CheckedTypeSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type en v) q) :=
  of_post52 (fun x w mid h => (evaluator_twin_spec W o 52 x q w mid h).2 hq)

theorem engine_apply_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ApplySpec W (fun en f a => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply en f a) q) :=
  of_post8 (fun x w mid h => (evaluator_twin_spec W o 8 x q w mid h).2 hq)

theorem engine_project_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ProjectSpec W (fun en s n i => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.project en s n i) q) :=
  of_post15 (fun x w mid h => (evaluator_twin_spec W o 15 x q w mid h).2 hq)

theorem engine_local_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    LocalSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.local en v) q) :=
  of_post33 (fun x w mid h => (evaluator_twin_spec W o 33 x q w mid h).2 hq)

theorem engine_instantiate_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    InstantiateSpec W (fun en p x => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate en p x) q) :=
  of_post19 (fun x w mid h => (evaluator_twin_spec W o 19 x q w mid h).2 hq)

#print axioms evaluator_twin_spec
#print axioms engine_eval_soundP
#print axioms engine_whnf_soundP
#print axioms engine_infer_soundP
#print axioms engine_conv_soundP
#print axioms engine_conv_types_soundP

end Layered.Nbe.Physical.Knot
