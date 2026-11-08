import JS.Shallow.Construct

/-!
# Arrays of arrays by `map`

`new Array(n).fill(v).map(() => new Array(m).fill(w))` allocates an array of `n` new arrays, each
of `m` copies of `w`: `map` calls the arrow function once per element, and each call evaluates
the arrow's body in a new function environment record that binds nothing, in front of the
environment the arrow was created in.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)
open Builtins.Array Builtins.Object

/-! ## Expressions in an environment record that binds nothing -/

/-- `evalP` reads the environment only by `lookupVar`. -/
theorem evalP_congr_env {s : State} {env env' : EnvLoc} (h : ∀ x, lookupVar s env x = lookupVar s env' x)
    (e : Expr) : evalP s env e = evalP s env' e := by
  induction e using evalP.induct <;> simp_all [evalP, mathBuiltin]

/-- In a state whose record at `f` binds nothing and has the outer environment `env`, names
resolve from `f` as from `env`. -/
theorem lookupVar_empty {s : State} {f env : EnvLoc} {r : EnvRec} (hr : s.env? f = some r) (hv : r.vars = [])
    (hu : r.unmodelled = []) (ho : r.outer = some env) (hlt : env < f) (x : String) :
    lookupVar s f x = lookupVar s env x := by
  unfold lookupVar
  rw [lookupBinding_outer hr (by simp [hv]) (by simp [hu]) ho hlt]

/-! ## Arrow functions -/

/-- The closure of an arrow function created in `env`. -/
def arrowClosure (f : Function) (env : EnvLoc) : Closure :=
  { code := .function f, env, kind := .arrow, homeObject := none }

/-- The function object of an arrow function without parameters or name, created in `env`. -/
def arrowObj (p : Loc) (f : Function) (env : EnvLoc) : Obj :=
  { kind := .closure (arrowClosure f env), proto := some p,
    props := [(.string lengthKey, .data (.number (.ofNat 0)) false false true),
      (.string (ofString "name"), .data (.string (ofString "")) false false true)] }

/-- The function environment record of a call of an arrow function created in `env`. -/
def arrowEnv (env : EnvLoc) : EnvRec := { outer := some env, thisBinding := none }

section arrows

variable {s : State} {env : EnvLoc}

theorem converges_arrow {body : List Stmt} :
    Converges (evalExpr · env (.function (.mk none [] none body .arrow))) s
      (.ok (.object s.objs.size), { s with
        objs := s.objs.push (arrowObj s.intrinsics.functionPrototype (.mk none [] none body .arrow) env) }) := by
  refine Converges.of_succ (Converges.of_forall fun _ => ?_)
  simp [evalExpr, makeFunctionExpression, makeClosure, ordinaryFunctionCreate, functionPrototypeOf, intrinsics,
    run_bind, run_allocObj, expectedArgumentCount, Function.nameOr, arrowObj, arrowClosure]
  rw [run_map, run_allocObj]

/-- A call of an arrow function without parameters whose body is `return e`: `e` evaluates in a
new function environment record that binds nothing, in front of the closure's environment. -/
theorem callFunction_arrow {l : Loc} {thisV : Value} {args : List Value} {Q : Post Value}
    {p : Loc} {e : Expr} (ho : s.obj? l = some (arrowObj p (.mk none [] none [.return (some e)] .arrow) env))
    (h : Total (evalExpr · s.envs.size e) Q { s with envs := s.envs.push (arrowEnv env) }) :
    Total (callFunction · (.object l) thisV args) Q s := by
  apply Total.of_succ
  conv => enter [1, k]; simp only [callFunction]
  refine Total.bind_run (fun _ => run_getObj ho) ?_
  simp only [arrowObj, arrowClosure, newFunctionEnv, Bool.false_eq_true, ↓reduceIte]
  refine Total.bind_step (fun _ => run_allocEnv _) ?_
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalBody]
  apply Total.of_succ
  conv => enter [1, k]; simp only [instantiateFunction]
  apply Total.of_succ
  have hb : Total (evalStmts · s.envs.size [.return (some e)]) (StmtPost.ofCall Q).post
      { s with envs := s.envs.push (arrowEnv env) } :=
    evalStmts_cons (evalStmt_labeled (evalLabeled_return (Total.mono h (fun _ _ hq => hq) (fun _ _ hq => hq))))
  simp only [arrowEnv] at hb
  simp [varNames, varNames.stmt, lexicalNames, functionDecls, instantiateLexical, bindParams]
  apply Total.bind
  refine Total.mono hb.succ.succ (fun cpl s1 hc => ?_) (fun _ _ h => h)
  cases cpl <;> exact Total.pure hc

end arrows

/-! ## `map` -/

/-- A `for` loop over consecutive numbers whose iterations converge, each keeping an invariant
indexed by the number of iterations done and yielding the loop state `b`. -/
theorem converges_forIn_inv {β : Type} (body : Nat → Nat → β → M (ForInStep β)) (b : β)
    (Inv : Nat → State → Prop) (m a : Nat)
    (hstep : ∀ i, i < m → ∀ st, Inv i st → ∃ st', Converges (fun k => body k (a + i) b) st (.ok (.yield b), st') ∧
      Inv (i + 1) st') :
    ∀ st, Inv 0 st → ∃ st', Converges (fun k => forIn (List.range' a m) b (body k)) st (.ok b, st') ∧ Inv m st' := by
  induction m generalizing a Inv with
  | zero => intro st h; exact ⟨st, Converges.of_forall fun _ => rfl, h⟩
  | succ m ih =>
    intro st h0
    obtain ⟨st1, hc1, h1⟩ := hstep 0 (by omega) st h0
    obtain ⟨st2, hc2, h2⟩ := ih (Inv := fun i st => Inv (i + 1) st) (a := a + 1) (fun i hi st h => by
      obtain ⟨st', hc, h'⟩ := hstep (i + 1) (by omega) st h
      exact ⟨st', by rw [show a + 1 + i = a + (i + 1) by omega]; exact hc, h'⟩) st1 h1
    refine ⟨st2, ?_, h2⟩
    simp only [List.range'_succ, List.forIn_cons]
    exact hc1.bind_ok (d := fun k r => match r with
      | .done b => pure b
      | .yield b => forIn (List.range' (a + 1) m) b (body k)) hc2

set_option maxRecDepth 100000 in
theorem findBuiltin_map :
    findBuiltin "Array.prototype.map" = some { name := "Array.prototype.map", call := fun _ => iterate "map" } := rfl

/-- `a.map(f)` on a dense array `a` at `o` of `vals` whose callback calls converge, with an
invariant over the calls: a new array of the mapped values, at the next location, after the
last call. -/
theorem converges_map {s : State} (hw : World s) {o : Loc} {vals : List Value} (hd : DenseArray s o vals)
    {cb : Value} (hcb : Callable s cb) (Inv : Nat → State → Prop) (mapped : Nat → Value)
    (h0 : Inv 0 { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype vals.length []) })
    (hinv : ∀ i st, Inv i st → DenseArray st o vals ∧ Callable st cb ∧
      st.obj? s.objs.size = some (arrayPrefix st.intrinsics.arrayPrototype vals.length ((List.range i).map mapped)))
    (hstep : ∀ i (hi : i < vals.length), ∀ st, Inv i st →
      ∃ st', Converges (fun k => callFunction k cb .undefined [vals[i], Builtins.Array.num i, .object o]) st
        (.ok (mapped i), st') ∧
        st'.obj? s.objs.size = st.obj? s.objs.size ∧ st'.intrinsics = st.intrinsics ∧
        Inv (i + 1) { st' with
          objs := (st'.objs.set! s.objs.size (arrayPrefix st.intrinsics.arrayPrototype vals.length
            ((List.range (i + 1)).map mapped))) }) :
    ∃ st', Converges (fun k => iterate "map" (callFunction k) (.object o) [cb]) s (.ok (.object s.objs.size), st') ∧
      Inv vals.length st' := by
  have hn := hd.length_le hw
  have hf1 : ("map" == "find") = false := by decide
  have hf2 : ("map" == "findIndex") = false := by decide
  have hf3 : ("map" == "findLast") = false := by decide
  have hf4 : ("map" == "findLastIndex") = false := by decide
  have hsp : ∀ k, run (speciesCreate (callFunction (k + 1)) o vals.length) s = (.ok s.objs.size,
      { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype vals.length []) }) :=
    fun k => run_speciesCreate hw hd hn
  simp only [iterate]
  simp (config := {decide := true}) only [↓reduceIte, List.contains, List.elem, hf1, hf2, hf3, hf4]
  let body : Nat → Nat → Option Value × Nat → M (ForInStep (Option Value × Nat)) := fun k i sb => do
      let h ← hasIndex o i
      if (false || h) = true then do
          let value ← getIndex (callFunction (k + 1)) o i
          let m ← callValue (callFunction (k + 1)) cb .undefined [value, Builtins.Array.num i, Value.object o]
          createIndex (callFunction (k + 1)) s.objs.size i m
          pure (ForInStep.yield (none, sb.snd))
        else pure (ForInStep.yield (none, sb.snd))
  have hbody : ∀ i, i < vals.length → ∀ st, Inv i st → ∃ st', Converges (fun k => body k (0 + i) (none, 0)) st
      (.ok (.yield (none, 0)), st') ∧ Inv (i + 1) st' := by
    intro i hi st hIi
    obtain ⟨hdi, hci, hRi⟩ := hinv i st hIi
    obtain ⟨st1, ⟨k₁, hk₁⟩, hR1, hint1, hI1⟩ := hstep i hi st hIi
    refine ⟨_, ⟨k₁, fun k hk => ?_⟩, hI1⟩
    have hhas : run (hasIndex o i) st = (.ok true, st) := by
      have hf := findPropertyP_own hdi (arrayPrefix_ownProperty_index (p := st.intrinsics.arrayPrototype)
        (n := vals.length) hn hi)
      simpa [hasIndex] using run_hasProperty hdi (by simp [denseArray, arrayPrefix]) hf
    have hget : run (getIndex (callFunction (k + 1)) o i) st = (.ok vals[i], st) :=
      run_getProp (hdi.getPropP_index hn hi)
    have hcv : run (callValue (callFunction (k + 1)) cb .undefined [vals[i], Builtins.Array.num i, .object o]) st =
        (.ok (mapped i), st1) := by
      simp only [callValue, run_bind, run_isCallable hci]
      simpa using hk₁ (k + 1) (by omega)
    have hR1' : st1.obj? s.objs.size = some (arrayPrefix st1.intrinsics.arrayPrototype vals.length
        ((List.range i).map mapped)) := by rw [hR1, hRi, hint1]
    have hci := run_createDataProperty_next (call := callFunction (k + 1)) (v := mapped i) hR1'
      (by simp; omega)
    simp only [List.length_map, List.length_range, show max vals.length (i + 1) = vals.length by omega,
      ← List.map_append, ← List.range_succ] at hci
    simp only [body, Nat.zero_add, run_bind, hhas, Bool.false_or, ↓reduceIte, hget, hcv, createIndex,
      createDataPropertyOrThrow]
    simp [hci, hint1, List.range_succ]
  obtain ⟨st', hc, hI⟩ := converges_forIn_inv body (none, 0) Inv vals.length 0 hbody _ h0
  refine ⟨st', ?_, hI⟩
  obtain ⟨k₀, hk⟩ := hc
  refine Converges.of_succ ⟨k₀, fun k hk' => ?_⟩
  obtain ⟨l, ol, rfl, hol, hkind⟩ := hcb
  have hcall : run (isCallable (.object l)) s = (.ok true, s) := run_isCallable ⟨l, ol, rfl, hol, hkind⟩
  simp only [toObject, pure_bind, arg, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  rw [run_bind_ok (run_lengthOfArrayLike hd hn), run_bind_ok hcall]
  simp only [↓reduceIte]
  rw [run_bind_ok (hsp k), Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have hk2 := hk k hk'
  simp only [body] at hk2
  rw [run_bind_ok hk2]
  rfl

end JS.Shallow
