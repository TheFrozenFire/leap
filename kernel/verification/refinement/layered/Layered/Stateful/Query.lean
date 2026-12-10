import Layered.Stateful.Marks
import Layered.Stateful.HostBridge
import Layered.Check.QueryRead
import Layered.Check.QueryRetry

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
- `parse.query.Input.query_loop0_loop0` on-demand native-verdict loop (combining `answer` with
  `native_authorized_phys_frame` and `rep_phys_after_refused_query`);
- `get_decl`, `get_level`, and `get_node`.

The entry points `whnf_under`, `infer_under` and `is_def_eq_under` run `flush` first; their
simulation theorems are in `Layered.Stateful.Flush`. `query` refuses invalid or duplicate parameters
and free locals (`parse/query.rs`) before `check_string_literals`, which gives `ps.Nodup`, the
parameter denotations and closedness on the `Ok` path.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Sim

namespace Layered.Stateful

/-! ### Query pre-checks and store setup -/

/-- `check_string_literals` mutates at most `s.string_package` (flipping `false → true` only when
the string literal package is admitted in `s.env`), preserving full `Rep`, leaving `t`/`env`
unchanged on both `Ok` and `Err`, and on `.Ok ()` ensuring any string literal in `e` implies
`s'.string_package = true`. -/
theorem check_string_literals_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (he : e.val < termLen s.t.scope)
    (hcall : parse.Input.check_string_literals s e = .ok (r, s')) :
    Rep s' k g ctr ∧ s'.t = s.t ∧ s'.env = s.env ∧
    (r = .Ok () → HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e →
      s'.string_package = true) := by
  sorry

/-- `scope_backend.Storage.has_free_at` is preserved across any `TermArenasExtend` onto a
well-formed packed arena (transports the original-operand no-free guard across query retries). -/
theorem has_free_at_of_extends {s₁ s₂ : scope_backend.Storage} {e : U32} {b : Bool}
    (hw₂ : ArenaWF s₂.packed) (hx : TermArenasExtend s₁ s₂)
    (h : scope_backend.Storage.has_free_at s₁ e = .ok b) :
    scope_backend.Storage.has_free_at s₂ e = .ok b := by
  unfold scope_backend.Storage.has_free_at at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨pn, hpn, hf⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hcell : arenaCell s₂.packed (UScalar.cast .Usize e).val = some pn :=
    hx.packed _ _ (arenaCell_of_index hpn)
  rw [show verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s₂.packed (UScalar.cast UScalarTy.Usize e) = .ok pn
      from Check.arena_index_of_cell hw₂ hcell, bind_ok]
  exact hf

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
    StorePhysOK st s.t.scope s.env.names ∧
    HolderOK s.t s.env st.verdict_known st.native ∧
    KnownNamesIn known s.env.names := by
  sorry

/-! ### `open`, `check_levels`, `answer`, and the query retry loop (`query_loop0_loop0`) -/

/-- `parse.query.open` opens `n` λ/let binders from `es` into `ck`, preserving `EnginePhysOK` and
`TermsPrefix` on both `Ok` and `Err`, with all returned locals and bodies in range of `ck'.en.t`. On an empty `es`
nothing is opened, whatever `n`. -/
theorem query_open_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {es : Slice U32} {n : Usize}
    {r : core.result.Result ((alloc.vec.Vec U32) × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hes : ∀ e ∈ es.val, e.val < termLen ck.en.t.scope)
    (hcall : parse.query.open ck es n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ locals bodies, r = .Ok (locals, bodies) →
      locals.val.length = (if es.val.isEmpty then 0 else n.val) ∧ bodies.val.length = es.val.length ∧
      (∀ v ∈ locals.val, v.val < termLen ck'.en.t.scope) ∧
      (∀ b ∈ bodies.val, b.val < termLen ck'.en.t.scope)) := by
  sorry

/-- `parse.query.check_levels` succeeds only when every universe parameter occurring in the denoted
term `tm` of `root` belongs to the query's parameter list `ps`. Route: `Check.check_levels_sound`, whose
`StoreOK`/`LevelArenaWF` premises come from `htp`. -/
theorem query_check_levels_sound {s : parse.Input} {ck : check.Checker} {root : U32}
    {ps : List Model.Name} {tm : Model.Term}
    (hckT : ck.en.t = s.t) (hckE : ck.en.env = s.env) (htp : TermsPhysOK s.t)
    (hps : List.Forall₂ (DenotesName s) ck.en.params.val ps)
    (hroot : DenotesTerm s root tm)
    (hcall : parse.query.check_levels ck root = .ok (.Ok ())) :
    tm.LevelsIn ps := by
  sorry

/-- `parse.query.answer` preserves `EnginePhysOK` and `TermsPrefix` on both `Ok` and `Err`, and
returns an in-range expression handle on `.Ok (.Term res)`. -/
theorem query_answer_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen ck.en.t.scope
      | .DefEq a b => a.val < termLen ck.en.t.scope ∧ b.val < termLen ck.en.t.scope)
    (hcall : parse.query.answer ck q n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen ck'.en.t.scope) := by
  sorry

/-- Per-arm soundness of `parse.query.answer` on `.Whnf e`: `open` + `Checker.reduce` + `bind`
establishes `Model.Answers k.entries (.whnf ps eTm n) (.term ansTm)`. Proof route: `Check.whnf_under_sound`
(`Check/QueryRead`) in the world `HostBridge.query_worldAgreesC_of_pred` gives. -/
theorem query_answer_whnf_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hnoFree : scope_backend.Storage.has_free_at s.t.scope e = .ok false)
    (hlit : HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true)
    (hpass : QueryPass s.env params (.Whnf e) n t st ck (.Ok (.Term ansE)) ck' none)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.whnf ps eTm n.val) (.term ansTm) := by
  sorry

/-- Per-arm soundness of `parse.query.answer` on `.Infer e`: given the public query's original-operand
no-free check and string-literal admission guard, `open` + `Checker.infer` + `bind` establishes
`Model.Answers k.entries (.infer ps eTm n) (.term ansTm)`. Proof route: `Check.infer_under_sound`
(`Check/QueryRead`) in the world `HostBridge.query_worldAgreesC_of_pred` gives. -/
theorem query_answer_infer_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hnoFree : scope_backend.Storage.has_free_at s.t.scope e = .ok false)
    (hlit : HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true)
    (hpass : QueryPass s.env params (.Infer e) n t st ck (.Ok (.Term ansE)) ck' none)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.infer ps eTm n.val) (.term ansTm) := by
  sorry

/-- Per-arm soundness of `parse.query.answer` on `.DefEq a b`: `open` + `Checker.defeq`
establishes `Model.Answers k.entries (.defEq ps aTm bTm n) (.flag b)`. Proof route: `Check.is_def_eq_under_sound`
(`Check/Query`) in the world `HostBridge.query_worldAgreesC_of_pred` gives. -/
theorem query_answer_defeq_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {a b : U32} {n : Usize} {res : Bool}
    {ps : List Model.Name} {aTm bTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (hdenA : DenotesTerm s a aTm) (hdenB : DenotesTerm s b bTm)
    (hnoFreeA : scope_backend.Storage.has_free_at s.t.scope a = .ok false)
    (hnoFreeB : scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
      HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hpass : QueryPass s.env params (.DefEq a b) n t st ck (.Ok (.DefEq res)) ck' none) :
    Model.Answers k.entries (.defEq ps aTm bTm n.val) (.flag res) := by
  sorry

/-- Soundness of `parse.query.answer` on `.Ok ans` when `wanted = none`: 3-arm dispatch to
`query_answer_{whnf,infer,defeq}_sound`. -/
theorem query_answer_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize}
    {mq : Model.Query} {ans : parse.query.Answer} {mans : Model.QueryAnswer}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val mq.params) (hnd : mq.params.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (hq : match q, mq with
      | .Whnf e, .whnf _ tm m => DenotesTerm s e tm ∧ m = n.val
      | .Infer e, .infer _ tm m => DenotesTerm s e tm ∧ m = n.val
      | .DefEq a b, .defEq _ ta tb m => DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
      | _, _ => False)
    (hnoFree : match q with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : match q with
      | .Whnf e | .Infer e =>
          HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true
      | .DefEq a b =>
          (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
           HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hpass : QueryPass s.env params q n t st ck (.Ok ans) ck' none)
    (hdenAns : match ans, mans with
      | .Term e, .term tm => DenotesTerm { s with t := ck'.en.t } e tm
      | .DefEq b, .flag b' => b = b'
      | _, _ => False) :
    Model.Answers k.entries mq mans := by
  sorry

/-- `parse.query.Input.query_loop0_loop0` preserves full `Rep` (never poisoning, even on `Err`, via
`EngineFrame` + `native_authorized_phys_frame` + `rep_phys_after_refused_query`), grows `s.t`
monotonically (`TermsPrefix`), leaves `s.env` unchanged, and on `.Ok ans` establishes
`Model.Answers k.entries`. Proof route: the authorization rounds by `Check.query_last_pass_state`
(`Check/QueryRetry`), the answer by the three `query_answer_*_sound`. -/
theorem query_loop_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize} {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {ps : List Model.Name}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hst : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    {kn : nbe.Known} (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hkr : KnownResolutions s.env synthetic.Context.LIVE kn)
    (hstate : QueryState g.rows s.env kn s.t st)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen s.t.scope
      | .DefEq a b => a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope)
    (hnoFree : match q with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : match q with
      | .Whnf e | .Infer e =>
          HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true
      | .DefEq a b =>
          (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
           HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hcall : parse.query.Input.query_loop0_loop0 s params q n st = .ok (r, s')) :
    Rep s' k g ctr ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen s'.t.scope) ∧
    (∀ ans, r = .Ok ans → ∀ (mq : Model.Query) (mans : Model.QueryAnswer),
      (match q, mq with
        | .Whnf e, .whnf ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .Infer e, .infer ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .DefEq a b, .defEq ps' ta tb m =>
            ps' = ps ∧ DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
        | _, _ => False) →
      (match ans, mans with
        | .Term e, .term tm => DenotesTerm s' e tm
        | .DefEq b, .flag b' => b = b'
        | _, _ => False) →
      Model.Answers k.entries mq mans) := by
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

/-- `get_node` returns the node `s.t.scope` decodes at `e`. -/
theorem get_node_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {e : U32} {nd : expr_ast.Node}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_node s e = .ok nd) :
    termCell s.t.scope e.val = some nd ∧ NodeNamesIn (arenaLen s.env.names) nd := by
  sorry

end Layered.Stateful
