import Layered.Stateful.EvalPollSimSlice0
import Layered.Stateful.EvalPollSimSlice1
import Layered.Stateful.EvalPollSimSlice2
import Layered.Stateful.EvalPollSimSlice3

/-!
# `L014_0` Mutual False-Poll Simulation Assembly (`EvalPollSimMutual`)

Assembles all 147 member proofs (`step_0`..`step_146`) into `Body.mutual_spec`, proving the
false-poll simulation and `TEUCFrame` preservation for every member of the 147-function evaluator
mutual group, and specializes to the entry points consumed by `Checker` and `Engine` wrappers.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.Mutual Layered.Stateful.EvalPollSim.L014

namespace Layered.Stateful.EvalPollSim.L014

theorem l014_knot_step (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken) (hst : StaticTransferWF t₀ env₀) :
    ∀ i x, MBodySpec (L014Spec own t₀ env₀ ctx₀ tok₀) (L014Spec own t₀ env₀ ctx₀ tok₀ i x) (members i x)
  | ⟨0, _⟩, x => fun cc hcc q w rest run => step_0 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨1, _⟩, x => fun cc hcc q w rest run => step_1 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨2, _⟩, x => fun cc hcc q w rest run => step_2 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨3, _⟩, x => fun cc hcc q w rest run => step_3 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨4, _⟩, x => fun cc hcc q w rest run => step_4 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨5, _⟩, x => fun cc hcc q w rest run => step_5 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨6, _⟩, x => fun cc hcc q w rest run => step_6 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨7, _⟩, x => fun cc hcc q w rest run => step_7 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨8, _⟩, x => fun cc hcc q w rest run => step_8 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨9, _⟩, x => fun cc hcc q w rest run => step_9 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨10, _⟩, x => fun cc hcc q w rest run => step_10 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨11, _⟩, x => fun cc hcc q w rest run => step_11 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨12, _⟩, x => fun cc hcc q w rest run => step_12 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨13, _⟩, x => fun cc hcc q w rest run => step_13 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨14, _⟩, x => fun cc hcc q w rest run => step_14 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨15, _⟩, x => fun cc hcc q w rest run => step_15 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨16, _⟩, x => fun cc hcc q w rest run => step_16 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨17, _⟩, x => fun cc hcc q w rest run => step_17 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨18, _⟩, x => fun cc hcc q w rest run => step_18 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨19, _⟩, x => fun cc hcc q w rest run => step_19 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨20, _⟩, x => fun cc hcc q w rest run => step_20 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨21, _⟩, x => fun cc hcc q w rest run => step_21 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨22, _⟩, x => fun cc hcc q w rest run => step_22 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨23, _⟩, x => fun cc hcc q w rest run => step_23 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨24, _⟩, x => fun cc hcc q w rest run => step_24 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨25, _⟩, x => fun cc hcc q w rest run => step_25 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨26, _⟩, x => fun cc hcc q w rest run => step_26 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨27, _⟩, x => fun cc hcc q w rest run => step_27 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨28, _⟩, x => fun cc hcc q w rest run => step_28 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨29, _⟩, x => fun cc hcc q w rest run => step_29 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨30, _⟩, x => fun cc hcc q w rest run => step_30 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨31, _⟩, x => fun cc hcc q w rest run => step_31 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨32, _⟩, x => fun cc hcc q w rest run => step_32 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨33, _⟩, x => fun cc hcc q w rest run => step_33 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨34, _⟩, x => fun cc hcc q w rest run => step_34 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨35, _⟩, x => fun cc hcc q w rest run => step_35 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨36, _⟩, x => fun cc hcc q w rest run => step_36 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨37, _⟩, x => fun cc hcc q w rest run => step_37 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨38, _⟩, x => fun cc hcc q w rest run => step_38 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨39, _⟩, x => fun cc hcc q w rest run => step_39 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨40, _⟩, x => fun cc hcc q w rest run => step_40 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨41, _⟩, x => fun cc hcc q w rest run => step_41 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨42, _⟩, x => fun cc hcc q w rest run => step_42 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨43, _⟩, x => fun cc hcc q w rest run => step_43 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨44, _⟩, x => fun cc hcc q w rest run => step_44 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨45, _⟩, x => fun cc hcc q w rest run => step_45 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨46, _⟩, x => fun cc hcc q w rest run => step_46 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨47, _⟩, x => fun cc hcc q w rest run => step_47 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨48, _⟩, x => fun cc hcc q w rest run => step_48 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨49, _⟩, x => fun cc hcc q w rest run => step_49 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨50, _⟩, x => fun cc hcc q w rest run => step_50 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨51, _⟩, x => fun cc hcc q w rest run => step_51 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨52, _⟩, x => fun cc hcc q w rest run => step_52 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨53, _⟩, x => fun cc hcc q w rest run => step_53 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨54, _⟩, x => fun cc hcc q w rest run => step_54 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨55, _⟩, x => fun cc hcc q w rest run => step_55 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨56, _⟩, x => fun cc hcc q w rest run => step_56 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨57, _⟩, x => fun cc hcc q w rest run => step_57 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨58, _⟩, x => fun cc hcc q w rest run => step_58 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨59, _⟩, x => fun cc hcc q w rest run => step_59 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨60, _⟩, x => fun cc hcc q w rest run => step_60 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨61, _⟩, x => fun cc hcc q w rest run => step_61 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨62, _⟩, x => fun cc hcc q w rest run => step_62 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨63, _⟩, x => fun cc hcc q w rest run => step_63 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨64, _⟩, x => fun cc hcc q w rest run => step_64 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨65, _⟩, x => fun cc hcc q w rest run => step_65 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨66, _⟩, x => fun cc hcc q w rest run => step_66 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨67, _⟩, x => fun cc hcc q w rest run => step_67 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨68, _⟩, x => fun cc hcc q w rest run => step_68 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨69, _⟩, x => fun cc hcc q w rest run => step_69 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨70, _⟩, x => fun cc hcc q w rest run => step_70 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨71, _⟩, x => fun cc hcc q w rest run => step_71 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨72, _⟩, x => fun cc hcc q w rest run => step_72 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨73, _⟩, x => fun cc hcc q w rest run => step_73 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨74, _⟩, x => fun cc hcc q w rest run => step_74 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨75, _⟩, x => fun cc hcc q w rest run => step_75 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨76, _⟩, x => fun cc hcc q w rest run => step_76 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨77, _⟩, x => fun cc hcc q w rest run => step_77 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨78, _⟩, x => fun cc hcc q w rest run => step_78 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨79, _⟩, x => fun cc hcc q w rest run => step_79 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨80, _⟩, x => fun cc hcc q w rest run => step_80 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨81, _⟩, x => fun cc hcc q w rest run => step_81 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨82, _⟩, x => fun cc hcc q w rest run => step_82 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨83, _⟩, x => fun cc hcc q w rest run => step_83 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨84, _⟩, x => fun cc hcc q w rest run => step_84 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨85, _⟩, x => fun cc hcc q w rest run => step_85 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨86, _⟩, x => fun cc hcc q w rest run => step_86 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨87, _⟩, x => fun cc hcc q w rest run => step_87 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨88, _⟩, x => fun cc hcc q w rest run => step_88 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨89, _⟩, x => fun cc hcc q w rest run => step_89 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨90, _⟩, x => fun cc hcc q w rest run => step_90 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨91, _⟩, x => fun cc hcc q w rest run => step_91 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨92, _⟩, x => fun cc hcc q w rest run => step_92 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨93, _⟩, x => fun cc hcc q w rest run => step_93 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨94, _⟩, x => fun cc hcc q w rest run => step_94 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨95, _⟩, x => fun cc hcc q w rest run => step_95 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨96, _⟩, x => fun cc hcc q w rest run => step_96 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨97, _⟩, x => fun cc hcc q w rest run => step_97 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨98, _⟩, x => fun cc hcc q w rest run => step_98 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨99, _⟩, x => fun cc hcc q w rest run => step_99 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨100, _⟩, x => fun cc hcc q w rest run => step_100 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨101, _⟩, x => fun cc hcc q w rest run => step_101 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨102, _⟩, x => fun cc hcc q w rest run => step_102 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨103, _⟩, x => fun cc hcc q w rest run => step_103 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨104, _⟩, x => fun cc hcc q w rest run => step_104 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨105, _⟩, x => fun cc hcc q w rest run => step_105 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨106, _⟩, x => fun cc hcc q w rest run => step_106 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨107, _⟩, x => fun cc hcc q w rest run => step_107 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨108, _⟩, x => fun cc hcc q w rest run => step_108 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨109, _⟩, x => fun cc hcc q w rest run => step_109 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨110, _⟩, x => fun cc hcc q w rest run => step_110 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨111, _⟩, x => fun cc hcc q w rest run => step_111 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨112, _⟩, x => fun cc hcc q w rest run => step_112 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨113, _⟩, x => fun cc hcc q w rest run => step_113 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨114, _⟩, x => fun cc hcc q w rest run => step_114 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨115, _⟩, x => fun cc hcc q w rest run => step_115 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨116, _⟩, x => fun cc hcc q w rest run => step_116 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨117, _⟩, x => fun cc hcc q w rest run => step_117 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨118, _⟩, x => fun cc hcc q w rest run => step_118 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨119, _⟩, x => fun cc hcc q w rest run => step_119 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨120, _⟩, x => fun cc hcc q w rest run => step_120 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨121, _⟩, x => fun cc hcc q w rest run => step_121 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨122, _⟩, x => fun cc hcc q w rest run => step_122 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨123, _⟩, x => fun cc hcc q w rest run => step_123 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨124, _⟩, x => fun cc hcc q w rest run => step_124 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨125, _⟩, x => fun cc hcc q w rest run => step_125 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨126, _⟩, x => fun cc hcc q w rest run => step_126 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨127, _⟩, x => fun cc hcc q w rest run => step_127 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨128, _⟩, x => fun cc hcc q w rest run => step_128 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨129, _⟩, x => fun cc hcc q w rest run => step_129 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨130, _⟩, x => fun cc hcc q w rest run => step_130 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨131, _⟩, x => fun cc hcc q w rest run => step_131 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨132, _⟩, x => fun cc hcc q w rest run => step_132 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨133, _⟩, x => fun cc hcc q w rest run => step_133 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨134, _⟩, x => fun cc hcc q w rest run => step_134 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨135, _⟩, x => fun cc hcc q w rest run => step_135 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨136, _⟩, x => fun cc hcc q w rest run => step_136 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨137, _⟩, x => fun cc hcc q w rest run => step_137 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨138, _⟩, x => fun cc hcc q w rest run => step_138 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨139, _⟩, x => fun cc hcc q w rest run => step_139 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨140, _⟩, x => fun cc hcc q w rest run => step_140 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨141, _⟩, x => fun cc hcc q w rest run => step_141 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨142, _⟩, x => fun cc hcc q w rest run => step_142 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨143, _⟩, x => fun cc hcc q w rest run => step_143 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨144, _⟩, x => fun cc hcc q w rest run => step_144 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨145, _⟩, x => fun cc hcc q w rest run => step_145 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨146, _⟩, x => fun cc hcc q w rest run => step_146 own t₀ env₀ ctx₀ tok₀ hst cc hcc x q w rest run
  | ⟨n + 147, h⟩, _ => nomatch Nat.not_lt.mpr (Nat.le_add_left 147 n) h

/-- **Full 147-member `L014_0` false-poll simulation & `TEUCFrame` theorem**:
any returning run of any member `i : Fin 147` on a legal cursor whose consumed prefix has
all-false `cancelPoll` replies simulates the sealed source call modulo the cancellation token
and preserves `TEUCFrame`. -/
theorem l014_false_poll_sim (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken) (hst : StaticTransferWF t₀ env₀)
    (i : Fin 147) (x : In i) (q rest : Cursor pureSignature) (w : Out i)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (hteuc : L014InTEUC t₀ env₀ ctx₀ i x)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = Result.ok (w, rest)) :
    L014OutPost t₀ env₀ ctx₀ tok₀ i x w :=
  (Body.mutual_spec (spec := L014Spec own t₀ env₀ ctx₀ tok₀) members
    (l014_knot_step own t₀ env₀ ctx₀ tok₀ hst) i x q w rest run).2 hleg hfalse hteuc

end Layered.Stateful.EvalPollSim.L014
