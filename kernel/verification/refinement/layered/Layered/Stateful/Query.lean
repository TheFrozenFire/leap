import Layered.Stateful.Marks

/-!
# Milestone 3 simulation blueprint: queries and inspections (`parse/query.rs`, `parse.rs`)

Decomposes the three query entry points (`whnf_under`, `infer_under`, `is_def_eq_under`) and the
read-only inspections (`get_decl`, `get_level`, `get_node`) into routine lemmas over `Rep`,
`RepFailed`, `Model.Step`, and `Model.Answers`:
- `check_string_literals` preservation of `Rep` (including `LiteralAdmission` when `string_package`
  flips from `false` to `true`);
- `live_known` + `pooled_verdicts` establishing `HolderOK` and `KnownNamesIn` for the query store;
- `parse.query.open` opening `n` λ/let binders and preserving `EnginePhysOK` + `TermsPrefix`;
- `parse.query.check_levels` guaranteeing universe-parameter membership;
- `parse.query.answer` physical frame (on `Ok` and `Err`) and soundness (`Model.Answers` on `Ok`);
- `parse.query.Input.query_loop` on-demand native-verdict loop (combining `answer` with
  `native_authorized_phys_frame` and `rep_phys_after_refused_query`);
- top-level simulation theorems for `whnf_under`, `infer_under`, `is_def_eq_under`, `get_decl`,
  `get_level`, and `get_node`.

Re-pin note (`kernel/src` at `c34cd01426`): `parse/query.rs:56-73` adds explicit duplicate-param
(`has_duplicates(&params)`) and free-local (`has_free_at`) checks before `check_string_literals`,
discharging `ps.Nodup` and closedness directly on the `Ok` path without needing external
preconditions.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### Query pre-checks and store setup -/

/-- `check_string_literals` mutates at most `s.string_package` (flipping `false → true` only when
the string literal package is admitted in `s.env`), preserving full `Rep` and leaving `t`/`env`
unchanged on both `Ok` and `Err`. -/
theorem check_string_literals_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (he : e.val < arenaLen s.t.scope.nodes)
    (hcall : parse.Input.check_string_literals s e = .ok (r, s')) :
    Rep s' k g ctr ∧ s'.t = s.t ∧ s'.env = s.env := by
  sorry

/-- `live_known` and `pooled_verdicts` produce a `Store` satisfying `StorePhysOK`, `HolderOK`,
and `KnownNamesIn` against `s.env` at `Context::LIVE`. -/
theorem query_store_setup {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {known : nbe.Known}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {st : nbe.Store}
    (hrep : Rep s k g ctr)
    (hknown : parse.Input.live_known s = .ok known)
    (hpool : parse.Input.pooled_verdicts s known = .ok vs)
    (hst : nbe.Store.with_verdicts known vs = .ok st) :
    StorePhysOK st s.t.scope.nodes s.env.names ∧
    HolderOK s.t s.env st.verdict_known st.native ∧
    KnownNamesIn known s.env.names := by
  sorry

/-! ### `open`, `check_levels`, `answer`, and `query_loop` -/

/-- `parse.query.open` opens `n` λ/let binders from `es` into `ck`, preserving `EnginePhysOK` and
`TermsPrefix` on both `Ok` and `Err`, with all returned locals and bodies in range of `ck'.en.t`. -/
theorem query_open_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {es : Slice U32} {n : Usize}
    {r : core.result.Result ((alloc.vec.Vec U32) × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hes : ∀ e ∈ es.val, e.val < arenaLen ck.en.t.scope.nodes)
    (hcall : parse.query.open ck es n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ locals bodies, r = .Ok (locals, bodies) →
      locals.val.length = n.val ∧ bodies.val.length = es.val.length ∧
      (∀ v ∈ locals.val, v.val < arenaLen ck'.en.t.scope.nodes) ∧
      (∀ b ∈ bodies.val, b.val < arenaLen ck'.en.t.scope.nodes)) := by
  sorry

/-- Every universe level occurring in a `Model.Term` denotes under `ps`. -/
def TermLevelsIn (ps : List Model.Name) : Model.Term → Prop
  | .bound _ | .free _ | .natLit _ | .strLit _ => True
  | .sort u => ∃ lv, Model.ULevel.Denotes ps u lv
  | .const _ us => ∀ u ∈ us, ∃ lv, Model.ULevel.Denotes ps u lv
  | .app f a | .lam f a | .pi f a => TermLevelsIn ps f ∧ TermLevelsIn ps a
  | .letE t v b => TermLevelsIn ps t ∧ TermLevelsIn ps v ∧ TermLevelsIn ps b
  | .proj _ _ a => TermLevelsIn ps a

/-- `parse.query.check_levels` succeeds only when every universe parameter occurring in the denoted
term `tm` of `root` belongs to the query's parameter list `ps`. -/
theorem query_check_levels_sound {s : parse.Input} {ck : check.Checker} {root : U32}
    {ps : List Model.Name} {tm : Model.Term}
    (hckT : ck.en.t = s.t) (hckE : ck.en.env = s.env)
    (hps : List.Forall₂ (DenotesName s) ck.en.params.val ps)
    (hroot : DenotesTerm s root tm)
    (hcall : parse.query.check_levels ck root = .ok (.Ok ())) :
    TermLevelsIn ps tm := by
  sorry

/-- `parse.query.answer` preserves `EnginePhysOK` and `TermsPrefix` on both `Ok` and `Err`, and
returns an in-range expression handle on `.Ok (.Term res)`. -/
theorem query_answer_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < arenaLen ck.en.t.scope.nodes
      | .DefEq a b => a.val < arenaLen ck.en.t.scope.nodes ∧ b.val < arenaLen ck.en.t.scope.nodes)
    (hcall : parse.query.answer ck q n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok (.Term res) → res.val < arenaLen ck'.en.t.scope.nodes) := by
  sorry

/-- Per-arm soundness of `parse.query.answer` on `.Whnf e`: `open` + `Checker.reduce` + `bind`
establishes `Model.Answers k.entries (.whnf ps eTm n) (.term ansTm)`. -/
theorem query_answer_whnf_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ck ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hckEnv : ck.en.env = s.env ∧ ck.en.context = synthetic.Context.LIVE ∧ ck.en.t = s.t)
    (hhold : HolderOK ck.en.t ck.en.env ck.en.s.verdict_known ck.en.s.native)
    (hp : EnginePhysOK g.rows ck.en) (hnd : ps.Nodup) (hdenE : DenotesTerm s e eTm)
    (hcall : parse.query.answer ck (.Whnf e) n = .ok (.Ok (.Term ansE), ck'))
    (hwanted : nbe.Engine.impl.wanted ck'.en = .ok none)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.whnf ps eTm n.val) (.term ansTm) := by
  sorry

/-- Per-arm soundness of `parse.query.answer` on `.Infer e`: `open` + `Checker.infer` + `bind`
establishes `Model.Answers k.entries (.infer ps eTm n) (.term ansTm)`. -/
theorem query_answer_infer_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ck ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hckEnv : ck.en.env = s.env ∧ ck.en.context = synthetic.Context.LIVE ∧ ck.en.t = s.t)
    (hhold : HolderOK ck.en.t ck.en.env ck.en.s.verdict_known ck.en.s.native)
    (hp : EnginePhysOK g.rows ck.en) (hnd : ps.Nodup) (hdenE : DenotesTerm s e eTm)
    (hcall : parse.query.answer ck (.Infer e) n = .ok (.Ok (.Term ansE), ck'))
    (hwanted : nbe.Engine.impl.wanted ck'.en = .ok none)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.infer ps eTm n.val) (.term ansTm) := by
  sorry

/-- Per-arm soundness of `parse.query.answer` on `.DefEq a b`: `open` + `Checker.defeq`
establishes `Model.Answers k.entries (.defEq ps aTm bTm n) (.flag b)`. -/
theorem query_answer_defeq_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ck ck' : check.Checker} {a b : U32} {n : Usize} {res : Bool}
    {ps : List Model.Name} {aTm bTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hckEnv : ck.en.env = s.env ∧ ck.en.context = synthetic.Context.LIVE ∧ ck.en.t = s.t)
    (hhold : HolderOK ck.en.t ck.en.env ck.en.s.verdict_known ck.en.s.native)
    (hp : EnginePhysOK g.rows ck.en) (hnd : ps.Nodup)
    (hdenA : DenotesTerm s a aTm) (hdenB : DenotesTerm s b bTm)
    (hcall : parse.query.answer ck (.DefEq a b) n = .ok (.Ok (.DefEq res), ck'))
    (hwanted : nbe.Engine.impl.wanted ck'.en = .ok none) :
    Model.Answers k.entries (.defEq ps aTm bTm n.val) (.flag res) := by
  sorry

/-- Soundness of `parse.query.answer` on `.Ok ans` when `wanted = none`: 3-arm dispatch to
`query_answer_{whnf,infer,defeq}_sound`. -/
theorem query_answer_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize}
    {mq : Model.Query} {ans : parse.query.Answer} {mans : Model.QueryAnswer}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hquiesc : s.jobs.val = [])
    (hckEnv : ck.en.env = s.env ∧ ck.en.context = synthetic.Context.LIVE ∧ ck.en.t = s.t)
    (hhold : HolderOK ck.en.t ck.en.env ck.en.s.verdict_known ck.en.s.native)
    (hp : EnginePhysOK g.rows ck.en)
    (hnd : mq.params.Nodup)
    (hcall : parse.query.answer ck q n = .ok (.Ok ans, ck'))
    (hwanted : nbe.Engine.impl.wanted ck'.en = .ok none)
    (hdenAns : match ans, mans with
      | .Term e, .term tm => DenotesTerm { s with t := ck'.en.t } e tm
      | .DefEq b, .flag b' => b = b'
      | _, _ => False) :
    Model.Answers k.entries mq mans := by
  sorry

/-- `parse.query.Input.query_loop` preserves full `Rep` (never poisoning, even on `Err`, via
`EngineFrame` + `native_authorized_phys_frame` + `rep_phys_after_refused_query`), grows `s.t`
monotonically (`TermsPrefix`), leaves `s.env` unchanged, and on `.Ok ans` establishes
`Model.Answers k.entries`. -/
theorem query_loop_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize} {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {ps : List Model.Name}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hst : StorePhysOK st s.t.scope.nodes s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < arenaLen s.t.scope.nodes
      | .DefEq a b => a.val < arenaLen s.t.scope.nodes ∧ b.val < arenaLen s.t.scope.nodes)
    (hcall : parse.query.Input.query_loop s params q n st = .ok (r, s')) :
    Rep s' k g ctr ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    (∀ res, r = .Ok (.Term res) → res.val < arenaLen s'.t.scope.nodes) := by
  sorry

/-! ### Top-level query entry points (`whnf_under`, `infer_under`, `is_def_eq_under`) -/

/-- Uniform 3.4 simulation theorem for `whnf_under`: internal `flush` failure poisons (`RepFailed`);
post-flush refusal leaves `Rep` intact (`k.flushed`); `.Ok res` denotes a term satisfying
`Model.Answers k.flushed.entries (.whnf ps tm n.val) (.term resTm)`. -/
theorem whnf_under_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hcall : parse.query.Input.whnf_under s params e n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.Step k (.query (.whnf ps tm n.val)) (.answer (.term resTm)) k' ∧
          Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.Step k (.query q) .err k') ∧
        (k'.failed = false → Rep s' k' g' ctr) ∧
        (k'.failed = true → RepFailed s' k' g' ctr)) := by
  sorry

/-- Uniform 3.4 simulation theorem for `infer_under`. -/
theorem infer_under_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hcall : parse.query.Input.infer_under s params e n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.Step k (.query (.infer ps tm n.val)) (.answer (.term resTm)) k' ∧
          Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.Step k (.query q) .err k') ∧
        (k'.failed = false → Rep s' k' g' ctr) ∧
        (k'.failed = true → RepFailed s' k' g' ctr)) := by
  sorry

/-- Uniform 3.4 simulation theorem for `is_def_eq_under`. -/
theorem is_def_eq_under_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hcall : parse.query.Input.is_def_eq_under s params a b n = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ eq, r = .Ok eq →
        ∃ ps ta tb,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
          Model.Step k (.query (.defEq ps ta tb n.val)) (.answer (.flag eq)) k' ∧
          Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.Step k (.query q) .err k') ∧
        (k'.failed = false → Rep s' k' g' ctr) ∧
        (k'.failed = true → RepFailed s' k' g' ctr)) := by
  sorry

/-! ### Read-only inspections (`get_decl`, `name_key`, `get_level`, `get_node`) -/

/-- `get_decl` on an unpoisoned input (`Rep`) returns an installed row whose handle `n` denotes
`nm` and which denotes an entry in `allRows k.entries` matching `nm`. -/
theorem get_decl_rep_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm, DenotesName s n nm ∧
      ∃ row ∈ Model.allRows k.entries, DenotesRow s raw row ∧ row.name = nm := by
  sorry

/-- `get_decl` on a failed input (`RepFailed`, co-signed Flag 2a-4): returns an installed row whose
handle `n` denotes `nm`, denoting some `row : Model.Row` with `row.name = nm` that agrees with
every accepted row `r ∈ allRows k.entries` sharing `nm`. -/
theorem get_decl_failed_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hfail : RepFailed s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm row, DenotesName s n nm ∧ DenotesRow s raw row ∧ row.name = nm ∧
      ∀ r ∈ Model.allRows k.entries, r.name = nm → DenotesRow s raw r := by
  sorry

/-- `name_key` returns the exact cell in `s.env.name_keys` at `n` (forcing `n` in-range). -/
theorem name_key_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {n : U32} {nk : env.NameKey}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.name_key s n = .ok nk) :
    arenaCell s.env.name_keys n.val = some nk ∧ n.val < arenaLen s.env.name_keys := by
  sorry

/-- `get_level` returns the exact cell in `s.t.u.levels` at `l`. -/
theorem get_level_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {l : U32} {u : level_ast.Univ}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_level s l = .ok u) :
    arenaCell s.t.u.levels l.val = some u ∧ UnivNamesIn (arenaLen s.env.names) u := by
  sorry

/-- `get_node` returns the exact cell in `s.t.scope.nodes` at `e`. -/
theorem get_node_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {e : U32} {nd : expr_ast.Node}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_node s e = .ok nd) :
    arenaCell s.t.scope.nodes e.val = some nd ∧ NodeNamesIn (arenaLen s.env.names) nd := by
  sorry

end Layered.Stateful
