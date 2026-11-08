import JS.Shallow.Construct

/-!
# Exceptions and absent results

`throw new Error(message)` constructs an error through the realm's `Error` constructor, which
the global `Error` names (`ErrorEnv`), and throws it: the shallow model returns `Thrown.throw`,
which stands for the thrown exception. `return undefined` and `return x` for an object variable
`x` in a function returning `T | undefined`.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## The realm's `Error` -/

/-- The object `eo` is the realm's `Error` constructor, whose `prototype` is an object that is not
a module namespace. -/
def ErrorRealm (s : State) (eo : Loc) : Prop :=
  ∃ o w e c p po, s.obj? eo = some o ∧ o.kind = .builtin "Error" ∧
    o.ownProperty? (ofString "prototype") = some (.data (.object p) w e c) ∧ s.obj? p = some po ∧ NotNamespace po

/-- From the closure's environment `menv` of `s₀`, `Error` names `eo`, the realm's constructor. -/
def ErrorEnv (s₀ : State) (menv : EnvLoc) (realm : State) (eo : Loc) : Prop :=
  lookupVar s₀ menv "Error" = some (.object eo) ∧ ErrorRealm realm eo

theorem ErrorRealm.kept {s s' : State} {eo : Loc} (h : ErrorRealm s eo) (hx : Kept s s') : ErrorRealm s' eo := by
  obtain ⟨o, w, e, c, p, po, ho, hk, hp, hpo, hns⟩ := h
  exact ⟨o, w, e, c, p, po, (hx.obj eo (lt_of_obj? ho)).trans ho, hk, hp, (hx.obj p (lt_of_obj? hpo)).trans hpo, hns⟩

theorem ErrorEnv.keepsBut {s s' realm : State} {menv : EnvLoc} {eo : Loc} {owned : List Loc}
    (h : ErrorEnv s menv realm eo) (hk : KeepsBut s s' owned) (hm : menv < s.envs.size) :
    ErrorEnv s' menv realm eo :=
  ⟨lookupVar_keepsBut h.1 hk hm, h.2⟩

/-- The error object `new Error(message)` creates with the prototype `p`. -/
def errorObj (p : Loc) (msg : JSString) : Obj :=
  { kind := .error, proto := some p, unmodelled := [ofString "stack"],
    props := [(.string (ofString "message"), .data (.string msg) (enumerable := false))] }

set_option maxRecDepth 100000 in
theorem findBuiltin_Error : findBuiltin "Error" = some (Builtins.Error.constructor "Error") := rfl

section eval

variable {s : State} {env : EnvLoc}

theorem converges_newError {msg : JSString} {eo : Loc} (hE : lookupVar s env "Error" = some (.object eo))
    (hR : ErrorRealm s eo) : ∃ p, p < s.objs.size ∧
      Converges (evalExpr · env (.new (.ident "Error") [.expr (.str msg)])) s
        (.ok (.object s.objs.size), { s with objs := s.objs.push (errorObj p msg) }) := by
  obtain ⟨o, w, e, c, p, po, ho, hk, hp, hpo, hns⟩ := hR
  have hp' : getPropP s eo (ofString "prototype") = some (.object p) := by
    rw [getPropP, findPropertyP_own ho hp]; rfl
  refine ⟨p, lt_of_obj? hpo, Converges.of_total_ok ?_⟩
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr]
  apply Total.bind
  refine Total.of_converges (evalP_converges (.ident "Error") (by simpa [evalP] using hE)) ?_
  apply Total.bind
  refine Total.of_converges (converges_args₁ (evalP_converges (.str msg) rfl)) ?_
  apply Total.of_succ
  refine Total.of_forall (o := (.ok _, _)) (fun k => ?_) ⟨rfl, rfl⟩
  simp only [NotNamespace] at hns
  simp [isConstructor, run_bind, run_getObj ho, hk, findBuiltin_Error, Builtins.Error.constructor, construct,
    getPrototypeFromConstructor, run_getProp hp', checkPrototype, run_getObj hpo, hns,
    Builtins.Error.create, run_allocObj, arg, toJSString, primitiveToString, Builtins.defineBuiltinProperty,
    modifyObj, run_getObj, errorObj]
  sorry

end eval

end JS.Shallow
