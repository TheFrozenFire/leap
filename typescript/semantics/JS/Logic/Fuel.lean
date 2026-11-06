import JS.Logic.Basic
import Lean.Elab.Tactic

/-!
# Fuel stability

A run of any function of the interpreter that does not run out of fuel has the same outcome and
final state with more fuel (`fuel_stable`). The proof is a simultaneous induction on fuel over the
interpreter's mutual block, by the approximation order `c ⊑ c'`: `c` runs out of fuel or ends
exactly as `c'` does. Built-ins receive the call operation, so the theorem assumes that every
built-in is `Admissible`: monotone in the call operation (`BuiltinsAdmissible`).
-/

namespace JS.Logic

/-- `c` approximates `c'`: from every state, `c` runs out of fuel or has the outcome and final
state of `c'`. -/
structure Approx (c c' : M α) : Prop where
  le : ∀ s, (run c s).1 = .error .outOfFuel ∨ run c' s = run c s

@[inherit_doc] infix:50 " ⊑ " => Approx

namespace Approx

variable {α β : Type}

theorem refl (c : M α) : c ⊑ c := ⟨fun _ => Or.inr rfl⟩

theorem trans {c c' c'' : M α} (h : c ⊑ c') (h' : c' ⊑ c'') : c ⊑ c'' := by
  refine ⟨fun s => ?_⟩
  rcases h.le s with h1 | h1
  · exact Or.inl h1
  · rcases h'.le s with h2 | h2
    · rw [h1] at h2; exact Or.inl h2
    · exact Or.inr (h2.trans h1)

theorem outOfFuel (c : M α) : (throw .outOfFuel : M α) ⊑ c := ⟨fun _ => Or.inl rfl⟩

theorem bind {c c' : M β} {d d' : β → M α} (h : c ⊑ c') (h' : ∀ b, d b ⊑ d' b) :
    c >>= d ⊑ c' >>= d' := by
  refine ⟨fun s => ?_⟩
  rw [run_bind, run_bind]
  rcases h.le s with h1 | h1
  · rcases hr : run c s with ⟨r, s1⟩
    rw [hr] at h1; simp at h1; subst h1
    exact Or.inl rfl
  · rw [h1]
    rcases run c s with ⟨r, s1⟩
    rcases r with e | b
    · exact Or.inr rfl
    · exact (h' b).le s1

theorem map {c c' : M β} (f : β → α) (h : c ⊑ c') : f <$> c ⊑ f <$> c' := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact bind h fun _ => refl _

theorem seqRight {c c' : M β} {d d' : M α} (h : c ⊑ c') (h' : d ⊑ d') : (c *> d) ⊑ (c' *> d') := by
  rw [seqRight_eq_bind, seqRight_eq_bind]; exact bind h fun _ => h'

theorem tryCatch {c c' : M α} {k k' : Abort → M α} (h : c ⊑ c') (hk : ∀ e, k e ⊑ k' e)
    (hout : ∀ s, (run (k .outOfFuel) s).1 = .error .outOfFuel) :
    tryCatch c k ⊑ tryCatch c' k' := by
  refine ⟨fun s => ?_⟩
  rw [run_tryCatch, run_tryCatch]
  rcases h.le s with h1 | h1
  · rcases hr : run c s with ⟨r, s1⟩
    rw [hr] at h1; simp at h1; subst h1
    exact Or.inl (hout s1)
  · rw [h1]
    rcases run c s with ⟨r, s1⟩
    rcases r with e | b
    · exact (hk e).le s1
    · exact Or.inr rfl

theorem forIn_list {γ : Type} {xs : List γ} {b : β} {f f' : γ → β → M (ForInStep β)}
    (h : ∀ a b, f a b ⊑ f' a b) : forIn xs b f ⊑ forIn xs b f' := by
  induction xs generalizing b with
  | nil => exact refl _
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    exact bind (h x b) fun r => by cases r <;> first | exact refl _ | exact ih

theorem forIn_range {r : Std.Legacy.Range} {b : β} {f f' : Nat → β → M (ForInStep β)}
    (h : ∀ a b, f a b ⊑ f' a b) : forIn r b f ⊑ forIn r b f' := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list h

end Approx

/-- Two call operations are ordered: each call by the first approximates the call by the second. -/
def CallLe (call call' : CallFn) : Prop := ∀ f t args, call f t args ⊑ call' f t args

open Lean Elab Tactic Meta in
/-- Closes `c ⊑ c` when both sides are syntactically equal, without unfolding. -/
elab "approx_refl" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let args := t.getAppArgs
  unless t.isAppOfArity ``JS.Logic.Approx 3 do failure
  unless args[1]! == args[2]! do failure
  evalTactic (← `(tactic| exact Approx.refl _))

open Lean Elab Tactic Meta in
/-- Closes `throw .outOfFuel ⊑ c`. -/
elab "approx_outOfFuel" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless t.isAppOfArity ``JS.Logic.Approx 3 do failure
  let lhs := t.getAppArgs[1]!
  unless lhs.getAppFn.isConstOf ``MonadExcept.throw && lhs.getAppArgs.back!.isConstOf ``JS.Abort.outOfFuel do
    failure
  evalTactic (← `(tactic| exact Approx.outOfFuel _))

/-- Decomposes an approximation goal between two computations of the same shape. -/
macro "mono" : tactic => `(tactic| with_reducible repeat' (first
  | approx_refl
  | approx_outOfFuel
  | apply Approx.bind
  | apply Approx.map
  | apply Approx.seqRight
  | apply Approx.tryCatch
  | apply Approx.forIn_range
  | apply Approx.forIn_list
  | (intro _; with_unfolding_all exact rfl)
  | (intro _)
  | (split)
  | assumption
  | apply_assumption -exfalso -symm))

section ops

variable {call call' : CallFn}

theorem propertyValue_mono (h : CallLe call call') (p : Option Property) (r : Value) :
    propertyValue call p r ⊑ propertyValue call' p r := by
  unfold propertyValue; mono

theorem objGet_mono (h : CallLe call call') (l : Loc) (k : JSString) (r : Value) :
    objGet call l k r ⊑ objGet call' l k r := by
  have := propertyValue_mono h
  unfold objGet; mono

theorem getProp_mono (h : CallLe call call') (l : Loc) (k : JSString) :
    getProp call l k ⊑ getProp call' l k := objGet_mono h l k _

theorem setWithOwnDescriptor_mono (h : CallLe call call') (k : JSString) (v r : Value)
    (p : Option Property) : setWithOwnDescriptor call k v r p ⊑ setWithOwnDescriptor call' k v r p := by
  unfold setWithOwnDescriptor; mono

theorem objSet_mono (h : CallLe call call') (l : Loc) (k : JSString) (v r : Value) :
    objSet call l k v r ⊑ objSet call' l k v r := by
  have := setWithOwnDescriptor_mono h
  unfold objSet; mono

theorem getPrototypeFromConstructor_mono (h : CallLe call call') (c d : Loc) :
    getPrototypeFromConstructor call c d ⊑ getPrototypeFromConstructor call' c d := by
  have := getProp_mono h
  unfold getPrototypeFromConstructor; mono

theorem ordinaryToPrimitive_mono (h : CallLe call call') (l : Loc) (hint : Hint) :
    ordinaryToPrimitive call l hint ⊑ ordinaryToPrimitive call' l hint := by
  have := getProp_mono h
  unfold ordinaryToPrimitive; mono

theorem toPrimitive_mono (h : CallLe call call') (v : Value) (hint : Hint) :
    toPrimitive call v hint ⊑ toPrimitive call' v hint := by
  have := ordinaryToPrimitive_mono h
  unfold toPrimitive; mono

theorem toNumber_mono (h : CallLe call call') (v : Value) : toNumber call v ⊑ toNumber call' v := by
  have := toPrimitive_mono h
  unfold toNumber; mono

theorem toJSString_mono (h : CallLe call call') (v : Value) : toJSString call v ⊑ toJSString call' v := by
  have := toPrimitive_mono h
  unfold toJSString; mono

theorem toPropertyKey_mono (h : CallLe call call') (v : Value) :
    toPropertyKey call v ⊑ toPropertyKey call' v := by
  have := toPrimitive_mono h
  unfold toPropertyKey; mono

theorem isLooselyEqual_mono (h : CallLe call call') (x y : Value) :
    isLooselyEqual call x y ⊑ isLooselyEqual call' x y := by
  have := toPrimitive_mono h
  unfold isLooselyEqual; mono

theorem isLessThan_mono (h : CallLe call call') (x y : Value) :
    isLessThan call x y ⊑ isLessThan call' x y := by
  have := toNumber_mono h
  unfold isLessThan; mono

theorem binaryOp_mono (h : CallLe call call') (op : BinaryOp) (x y : Value) :
    binaryOp call op x y ⊑ binaryOp call' op x y := by
  have := toPrimitive_mono h
  have := toNumber_mono h
  have := isLessThan_mono h
  have := isLooselyEqual_mono h
  unfold binaryOp; mono

theorem instanceOf_mono (h : CallLe call call') (v t : Value) :
    instanceOf call v t ⊑ instanceOf call' v t := by
  have := getProp_mono h
  unfold instanceOf; mono

theorem unaryOp_mono (h : CallLe call call') (op : UnaryOp) (v : Value) :
    unaryOp call op v ⊑ unaryOp call' op v := by
  have := toNumber_mono h
  unfold unaryOp; mono

theorem getPropOf_mono (h : CallLe call call') (b : Value) (k : JSString) (r : Value) :
    getPropOf call b k r ⊑ getPropOf call' b k r := by
  have := objGet_mono h
  have := propertyValue_mono h
  unfold getPropOf; mono

theorem getV_mono (h : CallLe call call') (v : Value) (k : JSString) : getV call v k ⊑ getV call' v k :=
  getPropOf_mono h _ _ _

theorem putV_mono (h : CallLe call call') (b : Value) (k : JSString) (x r : Value) :
    putV call b k x r ⊑ putV call' b k x r := by
  have := objSet_mono h
  have := setWithOwnDescriptor_mono h
  unfold putV; mono

theorem callValue_mono (h : CallLe call call') (f t : Value) (args : List Value) :
    callValue call f t args ⊑ callValue call' f t args := by
  unfold callValue; mono

theorem ordinaryCreateFromConstructor_mono (h : CallLe call call') (nt : Value) :
    ordinaryCreateFromConstructor call nt ⊑ ordinaryCreateFromConstructor call' nt := by
  have := getPrototypeFromConstructor_mono h
  unfold ordinaryCreateFromConstructor; mono

theorem iterNext_mono (h : CallLe call call') (it : IterState) :
    iterNext call it ⊑ iterNext call' it := by
  have := getProp_mono h
  unfold iterNext; mono

theorem iterRest_mono (h : CallLe call call') (it : IterState) :
    iterRest call it ⊑ iterRest call' it := by
  have := iterNext_mono h
  unfold iterRest; mono

theorem copyDataProperties_mono (h : CallLe call call') (t : Loc) (src : Value) (ex : List JSString) :
    copyDataProperties call t src ex ⊑ copyDataProperties call' t src ex := by
  have := getProp_mono h
  unfold copyDataProperties; mono

theorem getMember_mono (h : CallLe call call') (b k : Value) :
    getMember call b k ⊑ getMember call' b k := by
  have := getV_mono h
  have := toPropertyKey_mono h
  unfold getMember; mono

end ops

/-- Unfolds one step of a function of the interpreter on both sides of an approximation and
decomposes it. -/
macro "fuel_step " f:ident : tactic => `(tactic| (
  conv => enter [1]; unfold $f
  conv => enter [2]; unfold $f
  try simp only []
  mono))

/-! ## Built-ins -/

/-- A built-in is admissible: its implementations are monotone in the call operation, so that
they use calls only through their outcomes and propagate running out of fuel. -/
structure AdmissibleBuiltin (b : Builtin) : Prop where
  call : ∀ call call', CallLe call call' → ∀ t args, b.call call t args ⊑ b.call call' t args
  construct : ∀ c, b.construct = some c → ∀ call call', CallLe call call' →
    ∀ args l, c call args l ⊑ c call' args l

/-- Every built-in of the realm is admissible. -/
def BuiltinsAdmissible : Prop := ∀ b ∈ builtins, AdmissibleBuiltin b

theorem BuiltinsAdmissible.find (hB : BuiltinsAdmissible) {name : String} {b : Builtin}
    (h : findBuiltin name = some b) : AdmissibleBuiltin b :=
  hB b (List.mem_of_find?_eq_some h)

/-! ## The interpreter -/

/-- Each function of the interpreter's mutual block with fuel `n` approximates itself with fuel
`n + 1`. -/
structure Step (n : Nat) : Prop where
  expr : ∀ env e, evalExpr n env e ⊑ evalExpr (n + 1) env e
  named : ∀ env e name, evalNamed n env e name ⊑ evalNamed (n + 1) env e name
  elems : ∀ env es, evalElems n env es ⊑ evalElems (n + 1) env es
  args : ∀ env es, evalArgs n env es ⊑ evalArgs (n + 1) env es
  propName : ∀ env p, evalPropName n env p ⊑ evalPropName (n + 1) env p
  ref : ∀ env e, evalRef n env e ⊑ evalRef (n + 1) env e
  chain : ∀ env v r ls, evalChain n env v r ls ⊑ evalChain (n + 1) env v r ls
  getRef : ∀ env r, getRef n env r ⊑ getRef (n + 1) env r
  putRef : ∀ env r v, putRef n env r v ⊑ putRef (n + 1) env r v
  call : CallLe (callFunction n) (callFunction (n + 1))
  body : ∀ c fenv args, evalBody n c fenv args ⊑ evalBody (n + 1) c fenv args
  bindParams : ∀ env ps r args, bindParams n env ps r args ⊑ bindParams (n + 1) env ps r args
  construct : ∀ f args nt, construct n f args nt ⊑ construct (n + 1) f args nt
  initInstance : ∀ o c, initializeInstanceElements n o c ⊑ initializeInstanceElements (n + 1) o c
  defineField : ∀ o f, defineField n o f ⊑ defineField (n + 1) o f
  method : ∀ env o k key f e, evalMethodDefinition n env o k key f e ⊑ evalMethodDefinition (n + 1) env o k key f e
  class_ : ∀ env x name c, evalClass n env x name c ⊑ evalClass (n + 1) env x name c
  classElems : ∀ env p c es, evalClassElems n env p c es ⊑ evalClassElems (n + 1) env p c es
  destructure : ∀ env t v, destructure n env t v ⊑ destructure (n + 1) env t v
  assignElems : ∀ env es it, assignElems n env es it ⊑ assignElems (n + 1) env es it
  assignProps : ∀ env ps v used, assignProps n env ps v used ⊑ assignProps (n + 1) env ps v used
  assignTarget : ∀ env t d r v, assignTarget n env t d r v ⊑ assignTarget (n + 1) env t d r v
  bindPattern : ∀ env m p v, bindPattern n env m p v ⊑ bindPattern (n + 1) env m p v
  stmt : ∀ env st, evalStmt n env st ⊑ evalStmt (n + 1) env st
  labeled : ∀ env ls st, evalLabeled n env ls st ⊑ evalLabeled (n + 1) env ls st
  block : ∀ env b, evalBlock n env b ⊑ evalBlock (n + 1) env b
  catch_ : ∀ env p b v, evalCatch n env p b v ⊑ evalCatch (n + 1) env p b v
  decls : ∀ env k ds, evalDecls n env k ds ⊑ evalDecls (n + 1) env k ds
  stmts : ∀ env b, evalStmts n env b ⊑ evalStmts (n + 1) env b
  while_ : ∀ env ls t b, evalWhile n env ls t b ⊑ evalWhile (n + 1) env ls t b
  doWhile : ∀ env ls b t, evalDoWhile n env ls b t ⊑ evalDoWhile (n + 1) env ls b t
  for_ : ∀ env ls per t u b, evalFor n env ls per t u b ⊑ evalFor (n + 1) env ls per t u b
  forBody : ∀ env ls per t u b, forBody n env ls per t u b ⊑ forBody (n + 1) env ls per t u b
  forOf : ∀ env ls k p it b, evalForOf n env ls k p it b ⊑ evalForOf (n + 1) env ls k p it b
  switch : ∀ env v cs, evalSwitch n env v cs ⊑ evalSwitch (n + 1) env v cs
  selectCase : ∀ env v cs, selectCase n env v cs ⊑ selectCase (n + 1) env v cs

theorem step_zero : Step 0 := by
  constructor <;> (try unfold CallLe) <;> intros <;> exact Approx.outOfFuel _

/-- The hypotheses of an induction step: the step at `n` for every function, the operations that
take the call operation, and admissibility of the built-ins, all as local facts for `mono`. -/
macro "step_context " ih:ident hB:ident : tactic => `(tactic| (
  obtain ⟨hexpr, hnamed, helems, hargs, hpropName, href, hchain, hgetRef, hputRef, hcall, hbody,
    hbindParams, hconstruct, hinitInstance, hdefineField, hmethod, hclass, hclassElems, hdestructure,
    hassignElems, hassignProps, hassignTarget, hbindPattern, hstmt, hlabeled, hblock, hcatch, hdecls,
    hstmts, hwhile, hdoWhile, hfor, hforBody, hforOf, hswitch, hselectCase⟩ := $ih
  have := toJSString_mono hcall
  have := toPropertyKey_mono hcall
  have := unaryOp_mono hcall
  have := binaryOp_mono hcall
  have := instanceOf_mono hcall
  have := getMember_mono hcall
  have := getPropOf_mono hcall
  have := putV_mono hcall
  have := toNumber_mono hcall
  have := iterNext_mono hcall
  have := iterRest_mono hcall
  have := copyDataProperties_mono hcall
  have := getProp_mono hcall
  have := ordinaryCreateFromConstructor_mono hcall
  have := getV_mono hcall
  have := fun (name : String) (b : Builtin) (h : findBuiltin name = some b) =>
    (BuiltinsAdmissible.find $hB h).call _ _ hcall
  have := fun (name : String) c (h : (findBuiltin name).bind (·.construct) = some c) =>
    (BuiltinsAdmissible.find $hB (Option.bind_eq_some_iff.1 h).choose_spec.1).construct c
      (Option.bind_eq_some_iff.1 h).choose_spec.2 _ _ hcall))

set_option maxHeartbeats 4000000 in
theorem step_expr (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env e, evalExpr (n + 1) env e ⊑ evalExpr (n + 1 + 1) env e := by
  step_context ih hB
  intro env e
  fuel_step evalExpr

set_option maxHeartbeats 1000000 in
theorem step_named (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env e name, evalNamed (n + 1) env e name ⊑ evalNamed (n + 1 + 1) env e name := by
  step_context ih hB
  intro env e name
  fuel_step evalNamed

set_option maxHeartbeats 1000000 in
theorem step_elems (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env es, evalElems (n + 1) env es ⊑ evalElems (n + 1 + 1) env es := by
  step_context ih hB
  intro env es
  cases es <;> fuel_step evalElems

set_option maxHeartbeats 1000000 in
theorem step_args (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env es, evalArgs (n + 1) env es ⊑ evalArgs (n + 1 + 1) env es := by
  step_context ih hB
  intro env es
  fuel_step evalArgs

set_option maxHeartbeats 1000000 in
theorem step_propName (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env p, evalPropName (n + 1) env p ⊑ evalPropName (n + 1 + 1) env p := by
  step_context ih hB
  intro env p
  fuel_step evalPropName

set_option maxHeartbeats 1000000 in
theorem step_ref (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env e, evalRef (n + 1) env e ⊑ evalRef (n + 1 + 1) env e := by
  step_context ih hB
  intro env e
  fuel_step evalRef

set_option maxHeartbeats 1000000 in
theorem step_chain (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env v r ls, evalChain (n + 1) env v r ls ⊑ evalChain (n + 1 + 1) env v r ls := by
  step_context ih hB
  intro env v r ls
  cases ls <;> fuel_step evalChain

set_option maxHeartbeats 1000000 in
theorem step_getRef (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env r, getRef (n + 1) env r ⊑ getRef (n + 1 + 1) env r := by
  step_context ih hB
  intro env r
  fuel_step getRef

set_option maxHeartbeats 1000000 in
theorem step_putRef (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env r v, putRef (n + 1) env r v ⊑ putRef (n + 1 + 1) env r v := by
  step_context ih hB
  intro env r v
  fuel_step putRef

set_option maxHeartbeats 1000000 in
theorem step_call (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    CallLe (callFunction (n + 1)) (callFunction (n + 1 + 1)) := by
  step_context ih hB
  unfold CallLe
  intro f t args
  fuel_step callFunction

set_option maxHeartbeats 1000000 in
theorem step_body (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ c fenv args, evalBody (n + 1) c fenv args ⊑ evalBody (n + 1 + 1) c fenv args := by
  step_context ih hB
  intro c fenv args
  fuel_step evalBody

set_option maxHeartbeats 1000000 in
theorem step_bindParams (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env ps r args, bindParams (n + 1) env ps r args ⊑ bindParams (n + 1 + 1) env ps r args := by
  step_context ih hB
  intro env ps r args
  fuel_step bindParams

set_option maxHeartbeats 1000000 in
theorem step_construct (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ f args nt, construct (n + 1) f args nt ⊑ construct (n + 1 + 1) f args nt := by
  step_context ih hB
  intro f args nt
  fuel_step construct

set_option maxHeartbeats 1000000 in
theorem step_initInstance (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ o c, initializeInstanceElements (n + 1) o c ⊑ initializeInstanceElements (n + 1 + 1) o c := by
  step_context ih hB
  intro o c
  fuel_step initializeInstanceElements

set_option maxHeartbeats 1000000 in
theorem step_defineField (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ o f, defineField (n + 1) o f ⊑ defineField (n + 1 + 1) o f := by
  step_context ih hB
  intro o f
  fuel_step defineField

set_option maxHeartbeats 1000000 in
theorem step_method (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env o k key f e, evalMethodDefinition (n + 1) env o k key f e ⊑ evalMethodDefinition (n + 1 + 1) env o k key f e := by
  step_context ih hB
  intro env o k key f e
  fuel_step evalMethodDefinition

set_option maxHeartbeats 4000000 in
theorem step_class_ (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env x name c, evalClass (n + 1) env x name c ⊑ evalClass (n + 1 + 1) env x name c := by
  step_context ih hB
  intro env x name c
  rcases c with ⟨h, _ | ⟨_, _, _, _, _⟩, elems⟩ <;> fuel_step evalClass

set_option maxHeartbeats 1000000 in
theorem step_classElems (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env p c es, evalClassElems (n + 1) env p c es ⊑ evalClassElems (n + 1 + 1) env p c es := by
  step_context ih hB
  intro env p c es
  cases es <;> fuel_step evalClassElems

set_option maxHeartbeats 1000000 in
theorem step_destructure (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env t v, destructure (n + 1) env t v ⊑ destructure (n + 1 + 1) env t v := by
  step_context ih hB
  intro env t v
  fuel_step destructure

set_option maxHeartbeats 1000000 in
theorem step_assignElems (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env es it, assignElems (n + 1) env es it ⊑ assignElems (n + 1 + 1) env es it := by
  step_context ih hB
  intro env es it
  cases es <;> fuel_step assignElems

set_option maxHeartbeats 1000000 in
theorem step_assignProps (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env ps v used, assignProps (n + 1) env ps v used ⊑ assignProps (n + 1 + 1) env ps v used := by
  step_context ih hB
  intro env ps v used
  cases ps <;> fuel_step assignProps

set_option maxHeartbeats 1000000 in
theorem step_assignTarget (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env t d r v, assignTarget (n + 1) env t d r v ⊑ assignTarget (n + 1 + 1) env t d r v := by
  step_context ih hB
  intro env t d r v
  fuel_step assignTarget

set_option maxHeartbeats 1000000 in
theorem step_bindPattern (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env m p v, bindPattern (n + 1) env m p v ⊑ bindPattern (n + 1 + 1) env m p v := by
  step_context ih hB
  intro env m p v
  fuel_step bindPattern

set_option maxHeartbeats 1000000 in
theorem step_stmt (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env st, evalStmt (n + 1) env st ⊑ evalStmt (n + 1 + 1) env st := by
  step_context ih hB
  intro env st
  fuel_step evalStmt

set_option maxHeartbeats 4000000 in
theorem step_labeled (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env ls st, evalLabeled (n + 1) env ls st ⊑ evalLabeled (n + 1 + 1) env ls st := by
  step_context ih hB
  intro env ls st
  fuel_step evalLabeled

set_option maxHeartbeats 1000000 in
theorem step_block (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env b, evalBlock (n + 1) env b ⊑ evalBlock (n + 1 + 1) env b := by
  step_context ih hB
  intro env b
  fuel_step evalBlock

set_option maxHeartbeats 1000000 in
theorem step_catch_ (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env p b v, evalCatch (n + 1) env p b v ⊑ evalCatch (n + 1 + 1) env p b v := by
  step_context ih hB
  intro env p b v
  fuel_step evalCatch

set_option maxHeartbeats 1000000 in
theorem step_decls (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env k ds, evalDecls (n + 1) env k ds ⊑ evalDecls (n + 1 + 1) env k ds := by
  step_context ih hB
  intro env k ds
  cases ds <;> fuel_step evalDecls

set_option maxHeartbeats 1000000 in
theorem step_stmts (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env b, evalStmts (n + 1) env b ⊑ evalStmts (n + 1 + 1) env b := by
  step_context ih hB
  intro env b
  cases b <;> fuel_step evalStmts

set_option maxHeartbeats 1000000 in
theorem step_while_ (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env ls t b, evalWhile (n + 1) env ls t b ⊑ evalWhile (n + 1 + 1) env ls t b := by
  step_context ih hB
  intro env ls t b
  fuel_step evalWhile

set_option maxHeartbeats 1000000 in
theorem step_doWhile (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env ls b t, evalDoWhile (n + 1) env ls b t ⊑ evalDoWhile (n + 1 + 1) env ls b t := by
  step_context ih hB
  intro env ls b t
  fuel_step evalDoWhile

set_option maxHeartbeats 1000000 in
theorem step_for_ (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env ls per t u b, evalFor (n + 1) env ls per t u b ⊑ evalFor (n + 1 + 1) env ls per t u b := by
  step_context ih hB
  intro env ls per t u b
  fuel_step evalFor

set_option maxHeartbeats 1000000 in
theorem step_forBody (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env ls per t u b, forBody (n + 1) env ls per t u b ⊑ forBody (n + 1 + 1) env ls per t u b := by
  step_context ih hB
  intro env ls per t u b
  fuel_step forBody

set_option maxHeartbeats 1000000 in
theorem step_forOf (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env ls k p it b, evalForOf (n + 1) env ls k p it b ⊑ evalForOf (n + 1 + 1) env ls k p it b := by
  step_context ih hB
  intro env ls k p it b
  fuel_step evalForOf

set_option maxHeartbeats 1000000 in
theorem step_switch (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env v cs, evalSwitch (n + 1) env v cs ⊑ evalSwitch (n + 1 + 1) env v cs := by
  step_context ih hB
  intro env v cs
  fuel_step evalSwitch

set_option maxHeartbeats 1000000 in
theorem step_selectCase (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) :
    ∀ env v cs, selectCase (n + 1) env v cs ⊑ selectCase (n + 1 + 1) env v cs := by
  step_context ih hB
  intro env v cs
  cases cs <;> fuel_step selectCase

theorem step_succ (hB : BuiltinsAdmissible) {n : Nat} (ih : Step n) : Step (n + 1) :=
  ⟨step_expr hB ih, step_named hB ih, step_elems hB ih, step_args hB ih, step_propName hB ih, step_ref hB ih, step_chain hB ih, step_getRef hB ih, step_putRef hB ih, step_call hB ih, step_body hB ih, step_bindParams hB ih, step_construct hB ih, step_initInstance hB ih, step_defineField hB ih, step_method hB ih, step_class_ hB ih, step_classElems hB ih, step_destructure hB ih, step_assignElems hB ih, step_assignProps hB ih, step_assignTarget hB ih, step_bindPattern hB ih, step_stmt hB ih, step_labeled hB ih, step_block hB ih, step_catch_ hB ih, step_decls hB ih, step_stmts hB ih, step_while_ hB ih, step_doWhile hB ih, step_for_ hB ih, step_forBody hB ih, step_forOf hB ih, step_switch hB ih, step_selectCase hB ih⟩

theorem step (hB : BuiltinsAdmissible) : ∀ n, Step n
  | 0 => step_zero
  | n + 1 => step_succ hB (step hB n)

/-! ## Fuel stability -/

/-- A fuel-indexed computation is monotone in fuel: with each fuel it approximates itself with one
more. -/
def FuelMonotone (c : Nat → M α) : Prop := ∀ n, c n ⊑ c (n + 1)

/-- A run of a fuel-monotone computation that does not run out of fuel has the same outcome and
final state with any larger fuel. -/
theorem FuelMonotone.stable {c : Nat → M α} (h : FuelMonotone c) {k n : Nat} (hkn : k ≤ n)
    {s : State} (hr : (run (c k) s).1 ≠ .error .outOfFuel) : run (c n) s = run (c k) s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases (h (k + d)).le s with h1 | h1
    · rw [ih (Nat.le_add_right _ _)] at h1; exact absurd h1 hr
    · rw [← Nat.add_assoc, h1, ih (Nat.le_add_right _ _)]

/-- Fuel stability: every function of the interpreter's mutual block is monotone in fuel, when
every built-in is admissible. -/
theorem interp_fuelMonotone (hB : BuiltinsAdmissible) :
    (∀ env e, FuelMonotone (evalExpr · env e)) ∧
    (∀ f t args, FuelMonotone (callFunction · f t args)) ∧
    (∀ env b, FuelMonotone (evalStmts · env b)) ∧
    ∀ n, Step n :=
  ⟨fun env e n => (step hB n).expr env e, fun f t args n => (step hB n).call f t args,
   fun env b n => (step hB n).stmts env b, step hB⟩

theorem evalModule_fuelMonotone (hB : BuiltinsAdmissible) (m : Module) :
    FuelMonotone (evalModule · m) := by
  intro n
  have hstmts := (step hB n).stmts
  unfold evalModule
  mono

/-- A call that does not run out of fuel has the same outcome and final state with more fuel. -/
theorem callFunction_fuel_stable (hB : BuiltinsAdmissible) {f t : Value} {args : List Value}
    {k n : Nat} (hkn : k ≤ n) {s : State}
    (hr : (run (callFunction k f t args) s).1 ≠ .error .outOfFuel) :
    run (callFunction n f t args) s = run (callFunction k f t args) s :=
  (interp_fuelMonotone hB).2.1 f t args |>.stable hkn hr

/-! ## Admissibility of the certified built-ins -/

section certified

open Builtins.Array Builtins.Object

variable {call call' : CallFn}

theorem toLength_mono (h : CallLe call call') (v : Value) : toLength call v ⊑ toLength call' v := by
  have := toNumber_mono h
  unfold toLength; mono

theorem lengthOfArrayLike_mono (h : CallLe call call') (l : Loc) :
    lengthOfArrayLike call l ⊑ lengthOfArrayLike call' l := by
  have := toLength_mono h
  have := getProp_mono h
  unfold lengthOfArrayLike; mono

theorem objectSet_mono (h : CallLe call call') (l : Loc) (k : JSString) (v : Value) :
    Builtins.Object.set call l k v ⊑ Builtins.Object.set call' l k v := by
  have := objSet_mono h
  unfold Builtins.Object.set; mono

theorem integer_mono (h : CallLe call call') (v : Value) (b : Nat) :
    integer call v b ⊑ integer call' v b := by
  have := toNumber_mono h
  unfold integer; mono

theorem relativeIndex_mono (h : CallLe call call') (v : Value) (b : Nat) :
    relativeIndex call v b ⊑ relativeIndex call' v b := by
  have := integer_mono h
  unfold relativeIndex; mono

theorem speciesCreate_mono (h : CallLe call call') (o len : Nat) :
    speciesCreate call o len ⊑ speciesCreate call' o len := by
  have := getProp_mono h
  unfold speciesCreate; mono

theorem push_admissible : AdmissibleBuiltin { name := "Array.prototype.push", call := push } := by
  refine ⟨fun call call' h t args => ?_, fun c hc => by cases hc⟩
  have hlen := lengthOfArrayLike_mono h
  have hset := objectSet_mono h
  have hloop : ∀ (o len : Nat), forIn [:args.length] PUnit.unit (fun i (_ : PUnit) => do
      Builtins.Object.set call o (JSString.ofNat (len + i)) (arg args i)
      pure (ForInStep.yield PUnit.unit)) ⊑ forIn [:args.length] PUnit.unit (fun i (_ : PUnit) => do
      Builtins.Object.set call' o (JSString.ofNat (len + i)) (arg args i)
      pure (ForInStep.yield PUnit.unit)) :=
    fun o len => Approx.forIn_range fun i _ => Approx.bind (hset _ _ _) fun _ => Approx.refl _
  unfold push putIndex setLength
  simp only []
  refine Approx.bind (Approx.refl _) fun o => Approx.bind (hlen o) fun len => ?_
  split
  · exact Approx.bind (Approx.refl _) fun _ => Approx.bind (hloop o len) fun _ =>
      Approx.bind (hset _ _ _) fun _ => Approx.refl _
  · exact Approx.bind (hloop o len) fun _ => Approx.bind (hset _ _ _) fun _ => Approx.refl _

theorem slice_admissible : AdmissibleBuiltin { name := "Array.prototype.slice", call := slice } := by
  refine ⟨fun call call' h t args => ?_, fun c hc => by cases hc⟩
  have := lengthOfArrayLike_mono h
  have := objectSet_mono h
  have := relativeIndex_mono h
  have := speciesCreate_mono h
  have := getProp_mono h
  unfold slice getIndex setLength
  simp only []
  mono

theorem floor_admissible :
    AdmissibleBuiltin { name := "Math.floor", call := Builtins.Math.exactUnary "floor" } := by
  refine ⟨fun call call' h t args => ?_, fun c hc => by cases hc⟩
  have := toNumber_mono h
  unfold Builtins.Math.exactUnary; mono

/-- The built-ins the sorts call are the admissible ones above. -/
theorem certified_builtins :
    findBuiltin "Array.prototype.push" = some { name := "Array.prototype.push", call := push } ∧
    findBuiltin "Array.prototype.slice" = some { name := "Array.prototype.slice", call := slice } ∧
    findBuiltin "Math.floor" = some { name := "Math.floor", call := Builtins.Math.exactUnary "floor" } :=
  ⟨rfl, rfl, rfl⟩

end certified

end JS.Logic
