import Layered.Nbe.Physical.Failure
import Layered.Check.Unwind

/-!
# Closing refusal receipts

`receipt` closes a goal `FailureIn W G Δ en f`: a plain error carries no payload; otherwise it finds a receipt for
`f` in the context, at an earlier engine, and carries it along the engine posts in the context (`FailureIn.post`).
A receipt may also be the refusal clause of a callee, `∀ f', r = .Err f' → FailureIn …`, at the failure the callee
returned. A refusal the engine builds from a message or a diagnostic is a plain error (`.Error`), which carries no
payload.
-/

namespace Layered.Nbe.Physical

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

/-! ### Plain errors -/

theorem FailureOK.of_error {G : Ghost} {Δ : Ctx} {R : Rd} {Nd : U32 → Prop} {f : nbe.Failure}
    (h : ∃ e, f = .Error e) : FailureOK G Δ R Nd f := by
  obtain ⟨e, rfl⟩ := h
  trivial

theorem failure_of_str {m : Str} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromShared0Str m = Result.ok f) :
    ∃ e, f = .Error e := by
  unfold core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromShared0Str
    nbe.Failure.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

theorem failure_of_string {m : String} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromString m = Result.ok f) :
    ∃ e, f = .Error e := by
  unfold core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromString
    nbe.Failure.Insts.CoreConvertFromString.from at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

theorem failure_of_diag {d : error_ast.Error error.Diagnostic} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic d = Result.ok f) :
    ∃ e, f = .Error e := by
  unfold core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic
    nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at h
  exact ⟨d, (Result.ok_injective h).symm⟩

/-- `View::lookup_loop` refuses only with a plain error. -/
theorem lookup_loop_err (self : nbe.View) :
    ∀ (t : term.Terms) (s : nbe.Store) (ev : env.Environment) (c : synthetic.Context) (k : nbe.Known)
      (i i1 : U32) (node : nbe.EnvNode) out,
      nbe.View.lookup_loop self t s ev c k i i1 node = Result.ok out →
      ∀ f, out = Sum.inl (.Err f) → ∃ e, f = .Error e := by
  partial_induct nbe.View.lookup_loop
  intro loop ih t s ev c k i i1 node out h f hf
  unwind h
  all_goals first
    | exact ih _ _ _ _ _ _ _ _ _ h f hf
    | (cases Result.ok_injective h; simp at hf; done)
    | (cases Result.ok_injective h
       simp only [Sum.inl.injEq, core.result.Result.Err.injEq] at hf
       subst hf
       exact failure_of_str ‹_›)

/-- `View::lookup` refuses only with a plain error. -/
theorem view_lookup_err {vw : nbe.View} {env1 : nbe.EnvId} {i : U32} {f : nbe.Failure}
    (h : nbe.View.lookup vw env1 i = Result.ok (.Err f)) : ∃ e, f = .Error e := by
  unfold nbe.View.lookup at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact failure_of_str ‹_›)
    | (cases Result.ok_injective h; done)
    | exact lookup_loop_err vw _ _ _ _ _ _ _ _ _ ‹_› f (by rw [Result.ok_injective h])

/-- A refusal of the step budget is a plain error. -/
theorem heartbeat_err {en en' : nbe.Engine} {f : nbe.Failure}
    (h : nbe.Engine.heartbeat en = Result.ok (.Err f, en')) : ∃ e, f = .Error e := by
  unfold nbe.Engine.heartbeat at h
  obtain ⟨⟨r, b⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨r1, hm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold core.result.Result.map_err at hm
  cases r with
  | Ok v => cases Result.ok_injective hm
  | Err e =>
    obtain ⟨f', hf', hm⟩ := bind_eq_ok hm
    cases Result.ok_injective hm
    exact failure_of_diag hf'

/-- `charge_probe` refuses only with a plain error: an exhausted step budget or argument probe. -/
theorem charge_probe_err {en en' : nbe.Engine} {f : nbe.Failure}
    (h : nbe.Engine.charge_probe en = Result.ok (.Err f, en')) : ∃ e, f = .Error e := by
  unfold nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, en1⟩, hhb, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e1 =>
    obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    cases h1
    exact heartbeat_err hhb
  | Ok _ =>
    change (match en1.probe with
      | none => ok (core.result.Result.Ok (), en1)
      | some left => _) = ok (.Err f, en') at h
    cases hp : en1.probe with
    | none => rw [hp] at h; cases Result.ok_injective h
    | some left =>
      rw [hp] at h
      by_cases h0 : left = 0#u32
      · simp only [h0, ↓reduceIte] at h
        obtain ⟨d, -, h⟩ := bind_eq_ok h
        obtain ⟨f1, hf1, h⟩ := bind_eq_ok h
        obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
        cases h1
        exact failure_of_diag hf1
      · simp only [h0, ↓reduceIte] at h
        obtain ⟨i, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h

/-- `View::decl` refuses only with the environment's plain error. -/
theorem view_decl_err {vw : nbe.View} {n : U32} {f : nbe.Failure}
    (h : nbe.View.decl vw n = Result.ok (.Err f)) : ∃ e, f = .Error e := by
  unfold nbe.View.decl at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Ok _ => cases Result.ok_injective h
  | Err e =>
    obtain ⟨e1, he1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at he1
    exact ⟨e, (Result.ok_injective he1).symm⟩

/-- The dense-frame loop of `collect_values_slice` refuses only with a plain error. -/
theorem collect_dense_err (self : nbe.Engine) (en : nbe.EnvNode) (start : Usize) :
    ∀ (out : Array nbe.V 64#usize) (m : U64) (count : Usize) s,
      nbe.Engine.collect_values_slice_loop0_loop0 self out m en count start = Result.ok s →
      ∀ f o, s = Sum.inl (f, o) → ∃ e, f = .Error e := by
  partial_induct nbe.Engine.collect_values_slice_loop0_loop0
  intro loop ih out m count s h f o hs
  unwind h
  all_goals first
    | exact ih _ _ _ _ h f o hs
    | (cases Result.ok_injective h; cases hs; done)
    | (cases Result.ok_injective h
       simp only [Sum.inl.injEq, Prod.mk.injEq] at hs
       obtain ⟨rfl, -⟩ := hs
       exact failure_of_str ‹_›)

/-- The environment walk of `collect_values_slice` refuses only with a plain error. -/
theorem collect_walk_err (self : nbe.Engine) :
    ∀ (out : Array nbe.V 64#usize) (m : U64) (node : nbe.EnvNode) (count : Usize) r o,
      nbe.Engine.collect_values_slice_loop0 self out m node count = Result.ok (r, o) →
      ∀ f, r = .Err f → ∃ e, f = .Error e := by
  partial_induct nbe.Engine.collect_values_slice_loop0
  intro loop ih out m node count r o h f hf
  unwind h
  all_goals first
    | exact ih _ _ _ _ _ _ h f hf
    | (obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); cases hf; done)
    | (obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); cases hf; exact failure_of_str ‹_›)
    | (obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); cases hf; subst_vars
       exact collect_dense_err _ _ _ _ _ _ _ ‹_› _ _ rfl)

/-- `collect_values_slice` refuses only with a plain error. -/
theorem collect_values_slice_err {self : nbe.Engine} {env1 : nbe.EnvId} {m : U64}
    {out o : Array nbe.V 64#usize} {f : nbe.Failure}
    (h : nbe.Engine.collect_values_slice self env1 m out = Result.ok (.Err f, o)) : ∃ e, f = .Error e := by
  unfold nbe.Engine.collect_values_slice at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact collect_walk_err self _ _ _ _ _ _ h f rfl

/-- `View::known` refuses only with a plain error: a missing reserved name or the environment's error. -/
theorem view_known_err {vw : nbe.View} {k : Option U32} {what : Str} {f : nbe.Failure}
    (h : nbe.View.impl.known vw k what = Result.ok (.Err f)) : ∃ e, f = .Error e := by
  unfold nbe.View.impl.known at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inl n1 =>
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | Ok _ => cases Result.ok_injective h
    | Err e => cases Result.ok_injective h; exact view_decl_err hr
  | inr r =>
    cases Result.ok_injective h
    cases k with
    | some _ => cases Result.ok_injective hs
    | none =>
      obtain ⟨r0, -, hs⟩ := bind_eq_ok hs
      cases r0 with
      | Ok _ => cases Result.ok_injective hs
      | Err e =>
        obtain ⟨e1, he1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        unfold nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at he1
        exact ⟨e, (Result.ok_injective he1).symm⟩

/-- `native_count` refuses only with a plain error: a native count that does not fit in 32 bits. -/
theorem native_count_err {n : num_bigint.biguint.BigUint} {op : Str} {f : nbe.Failure}
    (h : nbe.native_count n op = Result.ok (.Err f)) : ∃ e, f = .Error e := by
  unfold nbe.native_count at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  unfold core.option.Option.ok_or_else at h
  cases o with
  | some _ => cases Result.ok_injective h
  | none =>
    obtain ⟨f1, hf1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold nbe.native_count.closure.Insts.CoreOpsFunctionFnOnceTupleFailure
      nbe.native_count.closure.Insts.CoreOpsFunctionFnOnceTupleFailure.call_once at hf1
    iterate 6 obtain ⟨_, -, hf1⟩ := bind_eq_ok hf1
    exact failure_of_diag hf1

/-! ### Diagnostics over a value -/

/-- `projection_error` records the structure value it was given; it returns the engine it was given. -/
theorem projection_error_failureIn (W : World) {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {s : nbe.V}
    {n i : U32} {msg : Str} {f : nbe.Failure} (hv : ValAt G Δ (EngineRd en) en.d s)
    (h : nbe.Engine.projection_error en s n i msg = Result.ok (f, en')) : FailureIn W G Δ en f := by
  unfold nbe.Engine.projection_error at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨f1, hd, h⟩ := bind_eq_ok h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  exact diagnostic_failureOK (by simp only [KindAt, ExprAt]; exact hv) hd

/-- `value_type_expected` records the value it was given; it returns the engine it was given. -/
theorem value_type_expected_failureIn (W : World) {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V}
    {f : nbe.Failure} (hv : ValAt G Δ (EngineRd en) en.d v)
    (h : nbe.Engine.value_type_expected en v = Result.ok (f, en')) : FailureIn W G Δ en f := by
  unfold nbe.Engine.value_type_expected at h
  obtain ⟨f1, hd, h⟩ := bind_eq_ok h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  exact diagnostic_failureOK (by simp only [KindAt, ExprAt]; exact hv) hd

/-- `never_zero` refuses only with `View::decl`'s plain error. -/
theorem never_zero_err {en en' : nbe.Engine} {n : U32} {f : nbe.Failure}
    (h : nbe.Engine.never_zero en n = Result.ok (.Err f, en')) : ∃ e, f = .Error e := by
  unfold nbe.Engine.never_zero at h
  obtain ⟨vw, -, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Ok d =>
    exfalso
    simp only at h
    split at h
    · obtain ⟨b, -, h⟩ := bind_eq_ok h
      simp at h
    · simp at h
  | Err e =>
    obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    cases h1
    exact view_decl_err hr

/-- The walk of `complete_env` refuses only with a plain error. -/
theorem complete_env_walk_err :
    ∀ (t : term.Terms) (e : env.Environment) (c : synthetic.Context) (s : nbe.Store) (v : alloc.vec.Vec U32)
      (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
      (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (o : Option Bool) (b1 : Bool)
      (n : nbe.Native) (o1 : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission)
      (b3 : Bool) (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (o2 : Option U32) (b4 : Bool)
      (env1 : nbe.EnvId) (todo : alloc.vec.Vec nbe.EnvId) out,
      nbe.Engine.complete_env_loop0 t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 o2 b4 env1
        todo = Result.ok out →
      ∀ f s', out = Sum.inr (f, s') → ∃ x, f = .Error x := by
  partial_induct nbe.Engine.complete_env_loop0
  intro loop ih t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 o2 b4 env1 todo out h f s' hout
  unwind h
  all_goals first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h f s' hout
    | (cases Result.ok_injective h; cases hout; done)
    | (cases Result.ok_injective h; simp at hout; done)
    | (cases Result.ok_injective h
       simp only [Sum.inr.injEq, Prod.mk.injEq] at hout
       obtain ⟨rfl, -⟩ := hout
       exact failure_of_str ‹_›)

/-- `complete_env` refuses only with a plain error. -/
theorem complete_env_err {en en' : nbe.Engine} {env1 : nbe.EnvId} {f : nbe.Failure}
    (h : nbe.Engine.complete_env en env1 = Result.ok (.Err f, en')) : ∃ e, f = .Error e := by
  unfold nbe.Engine.complete_env at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  rcases s with ⟨s1, x, todo⟩ | ⟨f1, s1⟩
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp at h
  · obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    cases h1
    exact complete_env_walk_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ rfl

/-! ### The node of an inferred term -/

/-- A term whose type is derived is a node of the world: every inference rule reads the term's node. -/
theorem Derives.infer_node {W : World} {Δ : Ctx} {g : Grade} {σ : CEnv} {e : U32} {τ : CVal}
    (h : Derives W Δ (.infer g σ e τ)) : (W.node e).isSome := by
  generalize hj : Form.infer g σ e τ = j at h
  induction h generalizing g σ e τ
  all_goals first
    | (cases hj; done)
    | (cases hj; exact Option.isSome_iff_exists.mpr ⟨_, by assumption⟩)
    | (cases hj; rename_i ih; exact ih rfl)

theorem LocalOrigin.allows_of_context {o : LocalOrigin} {Δ Δ' : Ctx} (hc : Δ'.context = Δ.context)
    (h : o.Allows Δ) : o.Allows Δ' := by
  cases o with
  | independent => trivial
  | dependent c => exact hc.trans h

/-- The term of an inference the engine proved is a node of the world. -/
theorem infer_out_node {W : World} {G : Ghost} {Δ : Ctx} {o : LocalOrigin} {check : Bool} {σ : CEnv} {e : U32}
    {τ : CVal} (ho : o.Allows Δ)
    (h : if check then ScopedEvidence W G o Δ.scope (.infer .full σ e τ)
      else Evidence W G.locals o (.infer .io σ e τ)) : (W.node e).isSome := by
  cases check with
  | false =>
    let Δ' : Ctx := { Δ with locals := G.locals Δ.context }
    exact Derives.infer_node (h Δ' (fun _ => rfl) (LocalOrigin.allows_of_context (Δ := Δ) rfl ho))
  | true =>
    obtain ⟨info, -, hder⟩ := h
    let Δ' : Ctx := { Δ with locals := G.locals Δ.context, params := info.params, unsafe_ := info.unsafe_ }
    let Δ'' : Ctx := { Δ' with partial_ := info.partial_ }
    exact Derives.infer_node (hder Δ'' (fun _ => rfl) rfl rfl rfl rfl (LocalOrigin.allows_of_context (Δ := Δ) rfl ho))

/-- A refusal passed through `map_err` comes out as the closure's result on it. -/
theorem map_err_err {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {e : E} {op : O}
    {r' : core.result.Result T F} (h : core.result.Result.map_err inst (.Err e) op = Result.ok r') :
    ∃ f, r' = .Err f ∧ inst.call_once op e = Result.ok f := by
  unfold core.result.Result.map_err at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  exact ⟨f, (Result.ok_injective h).symm, hf⟩

/-- A receipt depends on the engine only through its store reading. -/
theorem FailureOK.of_rd {G : Ghost} {Δ : Ctx} {R R' : Rd} {Nd : U32 → Prop} {f : nbe.Failure} (h : R' = R)
    (pf : FailureOK G Δ R Nd f) : FailureOK G Δ R' Nd f := h ▸ pf

/-- `check_constant` refuses only with a plain error: an environment error or a rejected constant. -/
theorem check_constant_err {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {f : nbe.Failure}
    (h : nbe.Engine.check_constant en n lvls = Result.ok (.Err f, en')) : ∃ e, f = .Error e := by
  unfold nbe.Engine.check_constant at h
  unwind h
  all_goals first
    | (simp at h; done)
    | (obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
       cases h1
       first
         | exact failure_of_diag ‹_›
         | exact failure_of_string ‹_›
         | exact view_decl_err ‹_›)

/-- The second loop of `View::env_agree` refuses only with a plain error. -/
theorem env_agree_loop1_err (self : nbe.View) :
    ∀ (t : term.Terms) (s : nbe.Store) (ev : env.Environment) (c : synthetic.Context) (k : nbe.Known)
      (i i1 : U32) (bits : U64) (en n2 : nbe.EnvNode) (needed : U32) out,
      nbe.View.env_agree_loop1 self t s ev c k i i1 bits en n2 needed = Result.ok out →
      ∀ f, out = Sum.inl (.Err f) → ∃ e, f = .Error e := by
  partial_induct nbe.View.env_agree_loop1
  intro loop ih t s ev c k i i1 bits en n2 needed out h f hf
  unwind h
  all_goals first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ h f hf
    | (cases Result.ok_injective h; simp at hf; done)
    | (cases Result.ok_injective h
       simp only [Sum.inl.injEq, core.result.Result.Err.injEq] at hf
       subst hf
       exact view_lookup_err ‹_›)

/-- `View::env_agree` refuses only with a plain error. -/
theorem view_env_agree_err {vw : nbe.View} {e1 e2 : nbe.EnvId} {bits : U64} {f : nbe.Failure}
    (h : nbe.View.env_agree vw e1 e2 bits = Result.ok (.Err f)) : ∃ e, f = .Error e := by
  unfold nbe.View.env_agree at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; done)
    | exact env_agree_loop1_err vw _ _ _ _ _ _ _ _ _ _ _ _ ‹_› f (by rw [Result.ok_injective h])

/-- `same_closure` refuses only with a plain error. -/
theorem same_closure_err {en en' : nbe.Engine} {x y : nbe.V} {f : nbe.Failure}
    (h : nbe.Engine.same_closure en x y = Result.ok (.Err f, en')) : ∃ e, f = .Error e := by
  unfold nbe.Engine.same_closure at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; done)
    | (obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h); subst h1; exact view_env_agree_err ‹_›)

open Lean Meta Elab Tactic

/-- Lemmas that show a failure is a plain error from a hypothesis about how it was built. -/
def plainErrorLemmas : Array Name :=
  #[``failure_of_str, ``failure_of_string, ``failure_of_diag, ``view_lookup_err, ``heartbeat_err, ``charge_probe_err, ``view_decl_err,
    ``collect_values_slice_err, ``view_known_err, ``native_count_err,
    ``never_zero_err, ``complete_env_err, ``check_constant_err, ``view_env_agree_err, ``same_closure_err]

/-- The receipts for `f` a proof states: a receipt itself, a refusal clause instantiated at `f`, or either inside a
conjunction. -/
private partial def receiptsIn (f e : Expr) (fuel : Nat := 6) : MetaM (Array Expr) := do
  if fuel == 0 then return #[]
  let ty ← whnfCore (← instantiateMVars (← inferType e))
  if ty.isAppOf ``FailureIn || ty.isAppOf ``FailureOK then
    return #[e]
  if ty.isAppOfArity ``And 2 then
    let l ← receiptsIn f (← mkAppM ``And.left #[e]) (fuel - 1)
    let r ← receiptsIn f (← mkAppM ``And.right #[e]) (fuel - 1)
    return l ++ r
  if ty.isForall then
    try
      let e' ← mkAppOptM' e #[some f]
      let ety ← whnfCore (← inferType e')
      if let .forallE _ eqTy _ _ := ety then
        if let some (_, lhs, rhs) := eqTy.eq? then
          if ← isDefEq lhs rhs then
            return #[mkApp e' (← mkEqRefl lhs)]
    catch _ => pure ()
  return #[]

/-- The receipts for `f` the local context states. -/
private def receiptsFor (f : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    out := out ++ (← receiptsIn f d.toExpr)
  return out

/-- The engine posts a proof states, directly or inside a conjunction. -/
private partial def postsIn (e : Expr) (fuel : Nat := 6) : MetaM (Array Expr) := do
  if fuel == 0 then return #[]
  let ty ← whnfCore (← instantiateMVars (← inferType e))
  if ty.isAppOf ``EnginePost then return #[e]
  if ty.isAppOfArity ``And 2 then
    return (← postsIn (← mkAppM ``And.left #[e]) (fuel - 1)) ++ (← postsIn (← mkAppM ``And.right #[e]) (fuel - 1))
  return #[]

/-- The equations between engines' store readings the local context states, both ways. -/
private def rdEqsInContext : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let some (_, lhs, rhs) := ty.eq? | continue
    if lhs.isAppOf ``EngineRd && rhs.isAppOf ``EngineRd then
      out := out.push d.toExpr
      out := out.push (← mkEqSymm d.toExpr)
  return out

/-- The engine posts the local context states. -/
private def postsInContext : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    out := out ++ (← postsIn d.toExpr)
  return out

/-- A proof that `f` is a plain error, from a hypothesis about how it was built. -/
private def plainProof (goalTy : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isDefEq d.type goalTy then return some d.toExpr
    for l in plainErrorLemmas do
      let pf? ← observing? (mkAppM l #[d.toExpr])
      if let some pf := pf? then
        if ← isDefEq (← inferType pf) goalTy then return some pf
  return none

/-- Producers whose refusal records one value: the lemma, the function, and the position of the value among the
function's arguments. -/
def valueProducers : Array (Name × Name × Nat) :=
  #[(``projection_error_failureIn, ``nbe.Engine.projection_error, 1),
    (``value_type_expected_failureIn, ``nbe.Engine.value_type_expected, 1)]

/-- A proof that `v` reads at engine `en`, carried from a `ValAt` in the context along the engine posts. -/
private def valAtAt (posts : Array Expr) (en v : Expr) (ghost : Option Expr := none) (depth : Nat := 8) :
    MetaM (Option Expr) := do
  let mut frontier : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfCore (← instantiateMVars d.type)
    if ty.isAppOfArity ``ValAt 5 then
      if ← isDefEq ty.getAppArgs[4]! v then frontier := frontier.push d.toExpr
  for _ in [0:depth + 1] do
    let mut next := #[]
    for pf in frontier do
      let ty ← whnfCore (← inferType pf)
      if ← isDefEq ty.getAppArgs[2]! (← mkAppM ``EngineRd #[en]) then
        if ← isDefEq ty.getAppArgs[3]! (← mkAppM ``nbe.Engine.d #[en]) then
          match ghost with
          | none => return some pf
          | some g => if ← isDefEq ty.getAppArgs[0]! g then return some pf
      for p in posts do
        if let some pf' ← observing? (mkAppM ``ValAt.post #[p, pf]) then next := next.push pf'
    if next.isEmpty then return none
    frontier := next
  return none

/-- Receipts for `f` from a producer in the context whose recorded value reads. -/
private def producerReceipts (W : Expr) (posts : Array Expr) (f : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let some (_, lhs, rhs) := ty.eq? | continue
    for (lem, fn, pos) in valueProducers do
      if lhs.isAppOf fn then
        let args := lhs.getAppArgs
        let some en := args[0]? | continue
        let some v := args[pos]? | continue
        let rhs ← whnfR rhs
        -- `ok (f', en')`
        unless rhs.isAppOf ``Result.ok do continue
        let pr := rhs.appArg!
        unless pr.isAppOfArity ``Prod.mk 4 do continue
        unless ← isDefEq pr.getAppArgs[2]! f do continue
        if let some vpf ← valAtAt posts en v none then
          if let some r ← observing? (mkAppM lem #[W, vpf, d.toExpr]) then out := out.push r
  return out

/-- Close a receipt goal whose failure is a plain error. -/
private def plainClose (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  let gs? ← observing? (g.apply (← mkConstWithFreshMVarLevels ``FailureOK.of_error))
  if let some [g'] := gs? then
    if let some pf ← g'.withContext (do plainProof (← instantiateMVars (← g'.getType))) then
      g'.assign pf
      return true
  saved.restore
  return false

/-- The failure-transforming steps the context states: a binder named on a refusal (`source_binder`), and a
binder recorded on a refusal (`binder_failure`), each with its input failure. -/
private def transformers : MetaM (Array (Expr × Expr × Option (Expr × Expr))) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let some (_, lhs, _) := ty.eq? | continue
    let lhs ← if lhs.isAppOfArity ``nbe.diagnostic.source_binder 2 ||
        lhs.isAppOfArity ``nbe.diagnostic.Engine.binder_failure 3 then pure lhs else do
      let l ← whnfR lhs
      if l.isAppOfArity ``nbe.diagnostic.source_binder 2 then pure l else
        match ← unfoldDefinition? l with
        | some l' => pure l'
        | none => pure lhs
    if lhs.isAppOfArity ``nbe.diagnostic.source_binder 2 then
      out := out.push (d.toExpr, lhs.getAppArgs[0]!, none)
    else if lhs.isAppOfArity ``nbe.diagnostic.Engine.binder_failure 3 then
      let a := lhs.getAppArgs
      out := out.push (d.toExpr, a[1]!, some (a[0]!, a[2]!))
  return out

/-- One transforming step from a receipt `pf`. -/
private def transformStep (posts : Array Expr) (pf : Expr)
    (ts : Array (Expr × Expr × Option (Expr × Expr))) : MetaM (Array Expr) := do
  let ty ← whnfCore (← inferType pf)
  let some x := ty.getAppArgs.back? | return #[]
  let ghost := if ty.isAppOf ``FailureIn then ty.getAppArgs[1]? else ty.getAppArgs[0]?
  let mut out := #[]
  for (h, input, extra) in ts do
    unless ← isDefEq input x do continue
    match extra with
    | none =>
      if let some r ← observing? (mkAppM ``source_binder_failureOK #[pf, h]) then out := out.push r
    | some (en, dom) =>
      if let some vpf ← valAtAt posts en dom ghost then
        if let some r ← observing? (mkAppM ``binder_failure_failureOK #[pf, vpf, h]) then out := out.push r
  return out

/-- Close a receipt goal by a plain error, or by a receipt carried along at most `depth` engine posts. -/
def receiptClose (g : MVarId) (depth : Nat := 8) : MetaM Bool := g.withContext do
  let target ← instantiateMVars (← g.getType)
  if ← withNewMCtxDepth (isDefEq target (mkConst ``True)) then
    g.assign (mkConst ``True.intro)
    return true
  let tgt ← whnfCore target
  let some f := tgt.getAppArgs.back? | return false
  if ← plainClose g then return true
  let posts ← postsInContext
  let some W := tgt.getAppArgs[0]? | return false
  let ts ← transformers
  let rds ← rdEqsInContext
  let mut frontier := (← receiptsFor f) ++ (← producerReceipts W posts f)
  let mut seen : Array Expr := #[]
  for _ in [0:depth + 1] do
    let mut next := #[]
    for pf in frontier do
      let ty ← instantiateMVars (← inferType pf)
      if seen.contains ty then continue
      seen := seen.push ty
      if ← withNewMCtxDepth (isDefEq ty target) then
        g.assign pf
        return true
      for p in posts do
        try
          next := next.push (← mkAppM ``FailureIn.post #[p, pf])
        catch _ => pure ()
      next := next ++ (← transformStep posts pf ts)
      for q in rds do
        if let some r ← observing? (mkAppM ``FailureOK.of_rd #[q, pf]) then next := next.push r
    if next.isEmpty then return false
    frontier := next
  return false

elab "plain" : tactic => do
  let g ← getMainGoal
  let some pf ← g.withContext (do plainProof (← instantiateMVars (← g.getType)))
    | throwError "plain: no hypothesis shows the failure is a plain error"
  g.assign pf
  replaceMainGoal []

elab "receipt" : tactic => do
  let g ← getMainGoal
  unless ← receiptClose g do
    throwError "receipt: no receipt for the refusal reaches the goal"
  replaceMainGoal []

end Layered.Nbe.Physical
