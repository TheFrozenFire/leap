import Layered.Stateful.EvalPollSimRecSlice0
import Layered.Stateful.EvalPollSimRecSlice1
import Layered.Stateful.EvalPollSimRecSlice2
import Layered.Stateful.EvalPollSimRecSlice3

set_option autoImplicit false
set_option synthInstance.maxSize 2048

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.WF Layered.Stateful.EvalPollSim.L014
open Layered.Stateful.EvalPollSim.Rec

namespace Layered.Stateful.EvalPollSim.RecL014

theorem l014_rec_knot_step (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (hst : StaticTransferWF t₀ env₀)
    (i : Fin 147) (x : In i)
    (cc : ∀ j : Fin 147, In j → Core pureSignature (Out j))
    (hcc : ∀ j y q w rest, cc j y q = Result.ok (w, rest) → L014RecSpec own t₀ env₀ ctx₀ j y q w rest)
    (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature)
    (run : (members i x).evalWith cc (members i x).entry q = Result.ok (w, rest)) :
    L014RecSpec own t₀ env₀ ctx₀ i x q w rest :=
  match i, x, w, run with
  | ⟨0, _⟩, x, w, run => rec_0 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨1, _⟩, x, w, run => rec_1 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨2, _⟩, x, w, run => rec_2 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨3, _⟩, x, w, run => rec_3 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨4, _⟩, x, w, run => rec_4 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨5, _⟩, x, w, run => rec_5 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨6, _⟩, x, w, run => rec_6 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨7, _⟩, x, w, run => rec_7 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨8, _⟩, x, w, run => rec_8 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨9, _⟩, x, w, run => rec_9 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨10, _⟩, x, w, run => rec_10 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨11, _⟩, x, w, run => rec_11 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨12, _⟩, x, w, run => rec_12 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨13, _⟩, x, w, run => rec_13 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨14, _⟩, x, w, run => rec_14 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨15, _⟩, x, w, run => rec_15 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨16, _⟩, x, w, run => rec_16 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨17, _⟩, x, w, run => rec_17 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨18, _⟩, x, w, run => rec_18 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨19, _⟩, x, w, run => rec_19 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨20, _⟩, x, w, run => rec_20 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨21, _⟩, x, w, run => rec_21 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨22, _⟩, x, w, run => rec_22 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨23, _⟩, x, w, run => rec_23 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨24, _⟩, x, w, run => rec_24 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨25, _⟩, x, w, run => rec_25 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨26, _⟩, x, w, run => rec_26 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨27, _⟩, x, w, run => rec_27 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨28, _⟩, x, w, run => rec_28 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨29, _⟩, x, w, run => rec_29 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨30, _⟩, x, w, run => rec_30 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨31, _⟩, x, w, run => rec_31 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨32, _⟩, x, w, run => rec_32 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨33, _⟩, x, w, run => rec_33 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨34, _⟩, x, w, run => rec_34 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨35, _⟩, x, w, run => rec_35 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨36, _⟩, x, w, run => rec_36 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨37, _⟩, x, w, run => rec_37 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨38, _⟩, x, w, run => rec_38 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨39, _⟩, x, w, run => rec_39 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨40, _⟩, x, w, run => rec_40 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨41, _⟩, x, w, run => rec_41 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨42, _⟩, x, w, run => rec_42 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨43, _⟩, x, w, run => rec_43 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨44, _⟩, x, w, run => rec_44 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨45, _⟩, x, w, run => rec_45 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨46, _⟩, x, w, run => rec_46 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨47, _⟩, x, w, run => rec_47 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨48, _⟩, x, w, run => rec_48 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨49, _⟩, x, w, run => rec_49 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨50, _⟩, x, w, run => rec_50 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨51, _⟩, x, w, run => rec_51 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨52, _⟩, x, w, run => rec_52 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨53, _⟩, x, w, run => rec_53 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨54, _⟩, x, w, run => rec_54 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨55, _⟩, x, w, run => rec_55 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨56, _⟩, x, w, run => rec_56 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨57, _⟩, x, w, run => rec_57 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨58, _⟩, x, w, run => rec_58 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨59, _⟩, x, w, run => rec_59 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨60, _⟩, x, w, run => rec_60 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨61, _⟩, x, w, run => rec_61 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨62, _⟩, x, w, run => rec_62 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨63, _⟩, x, w, run => rec_63 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨64, _⟩, x, w, run => rec_64 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨65, _⟩, x, w, run => rec_65 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨66, _⟩, x, w, run => rec_66 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨67, _⟩, x, w, run => rec_67 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨68, _⟩, x, w, run => rec_68 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨69, _⟩, x, w, run => rec_69 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨70, _⟩, x, w, run => rec_70 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨71, _⟩, x, w, run => rec_71 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨72, _⟩, x, w, run => rec_72 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨73, _⟩, x, w, run => rec_73 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨74, _⟩, x, w, run => rec_74 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨75, _⟩, x, w, run => rec_75 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨76, _⟩, x, w, run => rec_76 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨77, _⟩, x, w, run => rec_77 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨78, _⟩, x, w, run => rec_78 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨79, _⟩, x, w, run => rec_79 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨80, _⟩, x, w, run => rec_80 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨81, _⟩, x, w, run => rec_81 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨82, _⟩, x, w, run => rec_82 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨83, _⟩, x, w, run => rec_83 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨84, _⟩, x, w, run => rec_84 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨85, _⟩, x, w, run => rec_85 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨86, _⟩, x, w, run => rec_86 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨87, _⟩, x, w, run => rec_87 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨88, _⟩, x, w, run => rec_88 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨89, _⟩, x, w, run => rec_89 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨90, _⟩, x, w, run => rec_90 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨91, _⟩, x, w, run => rec_91 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨92, _⟩, x, w, run => rec_92 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨93, _⟩, x, w, run => rec_93 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨94, _⟩, x, w, run => rec_94 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨95, _⟩, x, w, run => rec_95 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨96, _⟩, x, w, run => rec_96 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨97, _⟩, x, w, run => rec_97 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨98, _⟩, x, w, run => rec_98 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨99, _⟩, x, w, run => rec_99 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨100, _⟩, x, w, run => rec_100 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨101, _⟩, x, w, run => rec_101 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨102, _⟩, x, w, run => rec_102 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨103, _⟩, x, w, run => rec_103 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨104, _⟩, x, w, run => rec_104 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨105, _⟩, x, w, run => rec_105 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨106, _⟩, x, w, run => rec_106 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨107, _⟩, x, w, run => rec_107 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨108, _⟩, x, w, run => rec_108 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨109, _⟩, x, w, run => rec_109 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨110, _⟩, x, w, run => rec_110 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨111, _⟩, x, w, run => rec_111 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨112, _⟩, x, w, run => rec_112 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨113, _⟩, x, w, run => rec_113 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨114, _⟩, x, w, run => rec_114 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨115, _⟩, x, w, run => rec_115 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨116, _⟩, x, w, run => rec_116 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨117, _⟩, x, w, run => rec_117 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨118, _⟩, x, w, run => rec_118 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨119, _⟩, x, w, run => rec_119 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨120, _⟩, x, w, run => rec_120 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨121, _⟩, x, w, run => rec_121 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨122, _⟩, x, w, run => rec_122 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨123, _⟩, x, w, run => rec_123 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨124, _⟩, x, w, run => rec_124 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨125, _⟩, x, w, run => rec_125 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨126, _⟩, x, w, run => rec_126 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨127, _⟩, x, w, run => rec_127 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨128, _⟩, x, w, run => rec_128 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨129, _⟩, x, w, run => rec_129 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨130, _⟩, x, w, run => rec_130 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨131, _⟩, x, w, run => rec_131 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨132, _⟩, x, w, run => rec_132 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨133, _⟩, x, w, run => rec_133 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨134, _⟩, x, w, run => rec_134 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨135, _⟩, x, w, run => rec_135 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨136, _⟩, x, w, run => rec_136 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨137, _⟩, x, w, run => rec_137 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨138, _⟩, x, w, run => rec_138 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨139, _⟩, x, w, run => rec_139 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨140, _⟩, x, w, run => rec_140 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨141, _⟩, x, w, run => rec_141 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨142, _⟩, x, w, run => rec_142 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨143, _⟩, x, w, run => rec_143 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨144, _⟩, x, w, run => rec_144 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨145, _⟩, x, w, run => rec_145 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨146, _⟩, x, w, run => rec_146 own t₀ env₀ ctx₀ hst cc hcc x q w rest run
  | ⟨n + 147, h⟩, _, _, _ => absurd h (by omega)

/-- Unconditional TEUCFrame and HasRecMode for all 147 members of L014_0 on any legal cursor. -/
theorem l014_rec_uncond (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (hst : StaticTransferWF t₀ env₀)
    (i : Fin 147) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = Result.ok (w, rest)) :
    L014RecSpec own t₀ env₀ ctx₀ i x q w rest :=
  Body.mutual_spec (spec := L014RecSpec own t₀ env₀ ctx₀) members
    (l014_rec_knot_step own t₀ env₀ ctx₀ hst) i x q w rest run

end Layered.Stateful.EvalPollSim.RecL014
