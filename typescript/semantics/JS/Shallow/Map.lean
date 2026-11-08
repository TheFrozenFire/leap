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

end JS.Shallow
