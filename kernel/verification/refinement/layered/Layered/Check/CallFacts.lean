import Layered.Check.InputBuilders
import Layered.Check.HolderTransport
import Layered.Check.NativeFrame
import Layered.Check.FlushFrames
import Layered.Check.PackageContext

/-!
# Facts of Single Kernel Calls

What one call of the kernel keeps, stated from the input before the call to the input after it, with only the
facts the call's proof reads. The M1 entry steps and the session theorem compose these per call.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `parse.Input.level` is the terms' `level` and changes only the terms. -/
theorem level_call {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    term.Terms.level inp.t lv = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
  unfold parse.Input.level at h
  cases lv with
  | Zero =>
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩
  | Param nm =>
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩
  | Succ _ | Max _ _ | IMax _ _ =>
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩

/-- `parse.Input.node` is the terms' `node` and changes only the terms. -/
theorem node_call {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    term.Terms.node inp.t nd = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
  unfold parse.Input.node at h
  cases nd with
  | Const _ _ | Proj _ _ _ =>
    simp only [bind_ok] at h
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩
  | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨⟨i', t'⟩, ht', hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩

theorem level_frame {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) : inp' = { inp with t := inp'.t } :=
  (level_call h).2

theorem node_frame {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) : inp' = { inp with t := inp'.t } :=
  (node_call h).2

theorem level_env {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) : inp'.env = inp.env := by
  rw [level_frame h]

theorem node_env {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) : inp'.env = inp.env := by
  rw [node_frame h]

theorem level_baseFrame {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    inp'.base_verdicts = inp.base_verdicts ∧ ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels ∧ IndexExtends inp.env.name_keys inp'.env.name_keys ∧
      IndexExtends inp.env.names inp'.env.names ∧ RowsKept inp.env inp'.env := by
  obtain ⟨hl, hinp⟩ := level_call h
  obtain ⟨ht', -, -, -, hxL, -⟩ := terms_level_ok hok hlw hinst hl
  have hsc : inp'.t.scope = inp.t.scope := by rw [ht']
  have he : inp'.env = inp.env := by rw [hinp]
  refine ⟨by rw [hinp], by rw [hsc]; exact ArenaExtends.refl _, hxL, ?_, ?_, ?_⟩ <;> rw [he]
  · exact IndexExtends.refl _
  · exact IndexExtends.refl _
  · exact fun _ d hd => ⟨d, hd, RowKept.refl d⟩

theorem node_baseFrame {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    inp'.base_verdicts = inp.base_verdicts ∧ ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels ∧ IndexExtends inp.env.name_keys inp'.env.name_keys ∧
      IndexExtends inp.env.names inp'.env.names ∧ RowsKept inp.env inp'.env := by
  obtain ⟨hn, hinp⟩ := node_call h
  obtain ⟨-, hxN, hu, -⟩ := terms_node_spec hok.terms.wf hn
  have he : inp'.env = inp.env := by rw [hinp]
  refine ⟨by rw [hinp], hxN, by rw [hu]; exact ArenaExtends.refl _, ?_, ?_, ?_⟩ <;> rw [he]
  · exact IndexExtends.refl _
  · exact IndexExtends.refl _
  · exact fun _ d hd => ⟨d, hd, RowKept.refl d⟩

/-- The base verdicts' holder is kept by a call that keeps the base verdicts, extends the term and name
arenas and keeps the rows. -/
theorem HolderOK.of_baseFrame {inp inp' : parse.Input}
    (h : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hb : inp'.base_verdicts = inp.base_verdicts)
    (hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes) (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxK : IndexExtends inp.env.name_keys inp'.env.name_keys) (hxNm : IndexExtends inp.env.names inp'.env.names)
    (hRows : RowsKept inp.env inp'.env) : HolderOK inp'.t inp'.env inp'.base_verdicts.1 inp'.base_verdicts.2 := by
  rw [hb]
  exact HolderOK.grow h hxN hxL hxK hxNm hRows

/-! ### Interning a name -/

/-- Interning a name keeps the rows and the name map's backing and extends the name arenas. -/
theorem intern_name_callFrame {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.intern_name ev key = Result.ok (n, ev')) :
    ev'.name_map.flat = ev.name_map.flat ∧ ArenaExtends ev.name_keys ev'.name_keys ∧
      ArenaExtends ev.names ev'.names ∧ RowsKept ev ev' := by
  obtain ⟨-, -, -, hxk⟩ := intern_name_tables hnt h
  obtain ⟨-, hxn, hkept⟩ := intern_name_facts hnt h
  refine ⟨(intern_name_shape hnt h).2.2, hxk, hxn, fun m d hd => ⟨d, ?_, RowKept.refl d⟩⟩
  unfold lookupDeclInMap at hd ⊢
  rw [hkept.1]
  exact hd

/-- An input whose environment changes only by interning a name keeps the base verdicts' frame. -/
theorem intern_input_baseFrame {inp : parse.Input} {ev' : env.Environment} {key : env.NameKey} {n : U32}
    (hnt : NameTablesOK inp.env) (h : env.Environment.intern_name inp.env key = Result.ok (n, ev')) :
    ({ inp with env := ev' } : parse.Input).base_verdicts = inp.base_verdicts ∧
      ArenaExtends inp.t.scope.nodes inp.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp.t.u.levels ∧
      IndexExtends inp.env.name_keys ev'.name_keys ∧ IndexExtends inp.env.names ev'.names ∧
      RowsKept inp.env ev' := by
  obtain ⟨-, hxk, hxn, hrows⟩ := intern_name_callFrame hnt h
  exact ⟨rfl, ArenaExtends.refl _, ArenaExtends.refl _, IndexExtends.of_extends hxk, IndexExtends.of_extends hxn,
    hrows⟩

private theorem str_name_intern {inp inp' : parse.Input} {pre n : U32} {part : Str}
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    ∃ key ev', env.Environment.intern_name inp.env key = Result.ok (n, ev') ∧ inp' = { inp with env := ev' } := by
  unfold parse.Input.str_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.str_name at he
  obtain ⟨_, _, he⟩ := bind_eq_ok he
  exact ⟨_, _, he, rfl⟩

private theorem num_name_intern {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    ∃ key ev', env.Environment.intern_name inp.env key = Result.ok (n, ev') ∧ inp' = { inp with env := ev' } := by
  unfold parse.Input.num_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.num_name at he
  exact ⟨_, _, he, rfl⟩

theorem str_name_nameMapFlat {inp inp' : parse.Input} {pre n : U32} {part : Str} (hnt : NameTablesOK inp.env)
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    inp'.env.name_map.flat = inp.env.name_map.flat := by
  obtain ⟨_, _, hi, rfl⟩ := str_name_intern h
  exact (intern_name_callFrame hnt hi).1

theorem num_name_nameMapFlat {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    (hnt : NameTablesOK inp.env) (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    inp'.env.name_map.flat = inp.env.name_map.flat := by
  obtain ⟨_, _, hi, rfl⟩ := num_name_intern h
  exact (intern_name_callFrame hnt hi).1

theorem str_name_baseFrame {inp inp' : parse.Input} {pre n : U32} {part : Str} (hnt : NameTablesOK inp.env)
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    inp'.base_verdicts = inp.base_verdicts ∧ ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels ∧ IndexExtends inp.env.name_keys inp'.env.name_keys ∧
      IndexExtends inp.env.names inp'.env.names ∧ RowsKept inp.env inp'.env := by
  obtain ⟨_, _, hi, rfl⟩ := str_name_intern h
  exact intern_input_baseFrame hnt hi

theorem num_name_baseFrame {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    (hnt : NameTablesOK inp.env) (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    inp'.base_verdicts = inp.base_verdicts ∧ ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels ∧ IndexExtends inp.env.name_keys inp'.env.name_keys ∧
      IndexExtends inp.env.names inp'.env.names ∧ RowsKept inp.env inp'.env := by
  obtain ⟨_, _, hi, rfl⟩ := num_name_intern h
  exact intern_input_baseFrame hnt hi

/-! ### Flushing the queue -/

theorem flush_nameMapFlat
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp'.env.name_map.flat = inp.env.name_map.flat := by
  rw [(flush_ok hMapErrOk h).2.2.2.2.2.2.1]

/-! ### The fresh input -/

/-- What the declaration entries read of an input beside `M1InputCoupled`: the cached context, closed
declarations, the unpacked name map and the base verdicts' holder. -/
def M1InputFacts (inp : parse.Input) : Prop :=
  CachedContextOK inp ∧ DeclsClosed inp.t inp.env ∧ inp.env.name_map.flat = none ∧
    HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2

/-- `Environment::new` builds its name map unpacked. -/
theorem env_new_nameMapFlat {ev : env.Environment} (he : env.Environment.new = Result.ok ev) :
    ev.name_map.flat = none := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  iterate 4 obtain ⟨_, _, he⟩ := bind_eq_ok he
  obtain ⟨⟨mNm0, back⟩, hmut, he⟩ := bind_eq_ok he
  obtain ⟨mNm1, hmNm1, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  iterate 2 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨mNmDef, hmNmDef, he0⟩ := bind_eq_ok he0
  iterate 5 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  cases Result.ok_injective he0
  unfold alloc.sync.Arc.default at hmNmDef
  have hflDef : mNmDef.flat = none := by
    unfold storage.Map.Insts.CoreDefaultDefault.default at hmNmDef
    obtain ⟨_, _, hmNmDef⟩ := bind_eq_ok hmNmDef
    obtain ⟨_, _, hmNmDef⟩ := bind_eq_ok hmNmDef
    cases Result.ok_injective hmNmDef
    rfl
  unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut at hmut
  obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
  simp only [bind_ok] at hmut
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmut)
  exact (map_insert_flat hmNm1).trans hflDef

private theorem input_new_parts {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (hnew : parse.Input.new threads = Result.ok inp) :
    ∃ (ev : env.Environment) (c : synthetic.Context) (gen : U64) (names : Array (Option U32) 25#usize),
      env.Environment.new = Result.ok ev ∧ synthetic.Context.new gen names = Result.ok c ∧
      inp.env = ev ∧ inp.context = c ∧ inp.context_reset = true ∧
      inp.base_verdicts.2.contents.entries = [] := by
  unfold parse.Input.new at hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨ev, he, hnew⟩ := bind_eq_ok hnew
  iterate 4 obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨hm, hhm, hnew⟩ := bind_eq_ok hnew
  obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
  iterate 4 obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨ev, c, _, _, he, hc, rfl, rfl, rfl, rfl⟩

/-- `parse.Input.new` starts with the facts the declaration entries read. -/
theorem input_new_facts {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (hnew : parse.Input.new threads = Result.ok inp) : M1InputFacts inp := by
  obtain ⟨ev, c, gen, names, he, hc, hev, hctx, hreset, hbase⟩ := input_new_parts hnew
  have hkn : nbe.Known.new inp.env inp.context = Result.ok inp.context.known := by
    have hcl := (knownOK_of_context_new (ev := ev) hc).1
    rw [hctx]
    unfold nbe.Known.new synthetic.known
    simp only [hcl, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨-, -, -, -, -, -, -, -, hlive, hgen0, hcgen0, -, -, -, hECtx, -⟩ :=
    input_new_entry_sound (K := fun _ => False) hnew hkn
  have hnone : ∀ m d, lookupDeclInMap inp.env.decls m = Result.ok (some d) → False := fun m d hd => by
    rw [hECtx.table.map m] at hd
    cases hd
  refine ⟨⟨by rw [hctx]; exact knownResolutions_of_context_new hc, hlive, by rw [hgen0, hcgen0],
    fun h => by rw [hreset] at h; cases h⟩, ?_, by rw [hev]; exact env_new_nameMapFlat he, ?_⟩
  · exact ⟨fun m d hd _ => (hnone m d hd).elim, fun m d hd => (hnone m d hd).elim,
      fun m d hd => (hnone m d hd).elim, fun m d hd => (hnone m d hd).elim, fun m d hd => (hnone m d hd).elim⟩
  · intro _ _ m hm
    rw [hbase] at hm
    cases hm

end Layered.Check
