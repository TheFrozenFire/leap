import JS.Logic.Basic
import Lean.Elab.Tactic

/-!
# Fuel stability

A run of any function of the interpreter that does not run out of fuel has the same outcome with
more fuel, and a final state that differs at most in the recorded fuel of the last built-in call
(`State.builtinFuel`) (`FuelMonotone.stable`). The proof is a simultaneous induction on fuel over
the interpreter's mutual block, by the approximation order `c ⊑ c'`: from states that differ only
in more built-in fuel for `c'`, `c` runs out of fuel or ends as `c'` does. Built-ins receive the
call operation and read the built-in fuel, so the theorem assumes that every built-in is
`Admissible`: monotone in the call operation and the built-in fuel (`BuiltinsAdmissible`).
-/

namespace JS.Logic

/-- `s'` is `s` with at least as much built-in fuel. -/
def FuelLe (s s' : State) : Prop := ∃ f, s.builtinFuel ≤ f ∧ s' = { s with builtinFuel := f }

theorem FuelLe.refl (s : State) : FuelLe s s := ⟨s.builtinFuel, Nat.le_refl _, rfl⟩

theorem FuelLe.trans {s s' s'' : State} (h : FuelLe s s') (h' : FuelLe s' s'') : FuelLe s s'' := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', rfl⟩ := h'
  exact ⟨f', Nat.le_trans hf hf', rfl⟩

/-- `c` approximates `c'`: from states where the second has at least the built-in fuel of the
first, `c` runs out of fuel, or `c'` has its outcome and a final state with at least its
built-in fuel. -/
structure Approx (c c' : M α) : Prop where
  le : ∀ s s', FuelLe s s' → (run c s).1 = .error .outOfFuel ∨
    (run c' s').1 = (run c s).1 ∧ FuelLe (run c s).2 (run c' s').2

@[inherit_doc] infix:50 " ⊑ " => Approx

namespace Approx

variable {α β : Type}

theorem trans {c c' c'' : M α} (h : c ⊑ c') (h' : c' ⊑ c'') : c ⊑ c'' := by
  refine ⟨fun s s'' hs => ?_⟩
  rcases h.le s s (FuelLe.refl s) with h1 | ⟨h1, f1⟩
  · exact Or.inl h1
  · rcases h'.le s s'' hs with h2 | ⟨h2, f2⟩
    · rw [h1] at h2; exact Or.inl h2
    · exact Or.inr ⟨h2.trans h1, f1.trans f2⟩

theorem outOfFuel (c : M α) : (throw .outOfFuel : M α) ⊑ c := ⟨fun _ _ _ => Or.inl rfl⟩

theorem pure (a : α) : (Pure.pure a : M α) ⊑ Pure.pure a := ⟨fun _ _ h => Or.inr ⟨rfl, h⟩⟩

theorem throw (e : Abort) : (MonadExcept.throw e : M α) ⊑ MonadExcept.throw e :=
  ⟨fun _ _ h => Or.inr ⟨rfl, h⟩⟩

/-- A computation that neither reads nor writes the built-in fuel approximates itself. -/
theorem of_run {c : M α} (h : ∀ s f, run c { s with builtinFuel := f } =
    ((run c s).1, { (run c s).2 with builtinFuel := f }) ∧ (run c s).2.builtinFuel = s.builtinFuel) :
    c ⊑ c := by
  refine ⟨fun s s' ⟨f, hf, hs⟩ => Or.inr ?_⟩
  subst hs
  obtain ⟨h1, h2⟩ := h s f
  rw [h1]
  exact ⟨rfl, f, h2 ▸ hf, rfl⟩

theorem bind {c c' : M β} {d d' : β → M α} (h : c ⊑ c') (h' : ∀ b, d b ⊑ d' b) :
    c >>= d ⊑ c' >>= d' := by
  refine ⟨fun s s' hs => ?_⟩
  rw [run_bind, run_bind]
  rcases h.le s s' hs with h1 | ⟨h1, f1⟩
  · rcases hr : run c s with ⟨r, s1⟩
    rw [hr] at h1; simp at h1; subst h1
    exact Or.inl rfl
  · rcases hr : run c s with ⟨r, s1⟩
    rcases hr' : run c' s' with ⟨r', s1'⟩
    rw [hr, hr'] at h1 f1
    simp only at h1 f1; rw [h1]
    rcases r with e | b
    · exact Or.inr ⟨rfl, f1⟩
    · exact (h' b).le s1 s1' f1

/-- Reading the state: the continuations agree on states that differ in more built-in fuel. -/
theorem get_bind {d d' : State → M α}
    (h : ∀ s f, s.builtinFuel ≤ f → d s ⊑ d' { s with builtinFuel := f }) :
    (get : M State) >>= d ⊑ (get : M State) >>= d' := by
  refine ⟨fun s s' ⟨f, hf, hs⟩ => ?_⟩
  subst hs
  rw [run_bind, run_bind, run_get, run_get]
  exact (h s f hf).le _ _ ⟨f, hf, rfl⟩

theorem setBuiltinFuel {n n' : Nat} (h : n ≤ n') :
    modify (fun s => { s with builtinFuel := n }) ⊑ (modify fun s => { s with builtinFuel := n' } : M PUnit) :=
  ⟨fun s s' ⟨f, _, hs⟩ => Or.inr ⟨by subst hs; rfl, n', h, by subst hs; rfl⟩⟩

theorem map {c c' : M β} (f : β → α) (h : c ⊑ c') : f <$> c ⊑ f <$> c' := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact bind h fun _ => pure _

theorem seqRight {c c' : M β} {d d' : M α} (h : c ⊑ c') (h' : d ⊑ d') : (c *> d) ⊑ (c' *> d') := by
  rw [seqRight_eq_bind, seqRight_eq_bind]; exact bind h fun _ => h'

theorem tryCatch {c c' : M α} {k k' : Abort → M α} (h : c ⊑ c') (hk : ∀ e, k e ⊑ k' e)
    (hout : ∀ s, (run (k .outOfFuel) s).1 = .error .outOfFuel) :
    tryCatch c k ⊑ tryCatch c' k' := by
  refine ⟨fun s s' hs => ?_⟩
  rw [run_tryCatch, run_tryCatch]
  rcases h.le s s' hs with h1 | ⟨h1, f1⟩
  · rcases hr : run c s with ⟨r, s1⟩
    rw [hr] at h1; simp at h1; subst h1
    exact Or.inl (hout s1)
  · rcases hr : run c s with ⟨r, s1⟩
    rcases hr' : run c' s' with ⟨r', s1'⟩
    rw [hr, hr'] at h1 f1
    simp only at h1 f1; rw [h1]
    rcases r with e | b
    · exact (hk e).le s1 s1' f1
    · exact Or.inr ⟨rfl, f1⟩

theorem forIn_list {γ : Type} {xs : List γ} {b : β} {f f' : γ → β → M (ForInStep β)}
    (h : ∀ a b, f a b ⊑ f' a b) : forIn xs b f ⊑ forIn xs b f' := by
  induction xs generalizing b with
  | nil => exact pure _
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    exact bind (h x b) fun r => by cases r <;> first | exact pure _ | exact ih

theorem forIn_range {r : Std.Legacy.Range} {b : β} {f f' : Nat → β → M (ForInStep β)}
    (h : ∀ a b, f a b ⊑ f' a b) : forIn r b f ⊑ forIn r b f' := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list h

end Approx

/-- Two call operations are ordered: each call by the first approximates the call by the second. -/
def CallLe (call call' : CallFn) : Prop := ∀ f t args, call f t args ⊑ call' f t args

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

open Lean Elab Tactic Meta in
/-- The head constant of the left side of an approximation goal, when both sides have the same
head. -/
def approxHead : TacticM Name := do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
  unless t.isAppOfArity ``JS.Logic.Approx 3 do failure
  let some f := t.getAppArgs[1]!.getAppFn.constName? | failure
  unless t.getAppArgs[2]!.getAppFn.isConstOf f do failure
  pure f

open Lean Elab Tactic Meta in
/-- Applies the approximation lemma `JS.Logic.Mono.f` of the head `JS.f` of both sides. -/
elab "approx_lemma" : tactic => do
  let f ← approxHead
  let n := f.replacePrefix `JS `JS.Logic.Mono
  unless (← Lean.getEnv).contains n do failure
  evalTactic (← `(tactic| apply $(mkIdent n)))

open Lean Elab Tactic Meta in
/-- Unfolds the head of both sides when it is a non-recursive definition of the semantics. -/
elab "approx_unfold" : tactic => do
  let f ← approxHead
  unless (`JS).isPrefixOf f do failure
  if ← isMatcher f then failure
  let some (.defnInfo d) := (← Lean.getEnv).find? f | failure
  if d.value.find? (fun e => e.constName?.any fun c =>
      c.isStr && (c.getString! == "brecOn" || c.getString! == "fix")) |>.isSome then failure
  evalTactic (← `(tactic| unfold $(mkIdent f)))

/-- Decomposes an approximation goal between two computations of the same shape. -/
macro "mono" : tactic => `(tactic| with_reducible repeat' (first
  | approx_outOfFuel
  | exact Approx.pure _
  | exact Approx.throw _
  | approx_lemma
  | (apply Approx.get_bind; intro _ _ _; simp only [])
  | apply Approx.bind
  | apply Approx.map
  | apply Approx.seqRight
  | apply Approx.tryCatch
  | apply Approx.forIn_range
  | apply Approx.forIn_list
  | apply Approx.setBuiltinFuel
  | (intro _; with_unfolding_all exact rfl)
  | (intro _)
  | (split)
  | assumption
  | apply_assumption -exfalso -symm
  | omega
  | simp only []
  | approx_unfold))

namespace Mono

/-! ## The state primitives -/

theorem getObj (l : Loc) : JS.getObj l ⊑ JS.getObj l := by
  refine Approx.of_run fun s f => ?_
  unfold JS.getObj; simp only [run_bind, run_get]
  cases h : s.obj? l <;> simp_all [State.obj?, unsupported]

theorem setObj (l : Loc) (o : Obj) : JS.setObj l o ⊑ JS.setObj l o :=
  Approx.of_run fun _ _ => ⟨rfl, rfl⟩

theorem allocObj (o : Obj) : JS.allocObj o ⊑ JS.allocObj o :=
  Approx.of_run fun _ _ => ⟨rfl, rfl⟩

theorem getEnv (e : EnvLoc) : JS.getEnv e ⊑ JS.getEnv e := by
  refine Approx.of_run fun s f => ?_
  unfold JS.getEnv; simp only [run_bind, run_get]
  cases h : s.env? e <;> simp_all [State.env?, unsupported]

theorem setEnv (e : EnvLoc) (r : EnvRec) : JS.setEnv e r ⊑ JS.setEnv e r :=
  Approx.of_run fun _ _ => ⟨rfl, rfl⟩

theorem allocEnv (r : EnvRec) : JS.allocEnv r ⊑ JS.allocEnv r :=
  Approx.of_run fun _ _ => ⟨rfl, rfl⟩

theorem intrinsics : JS.intrinsics ⊑ JS.intrinsics :=
  Approx.of_run fun _ _ => ⟨rfl, rfl⟩

theorem allocSymbol (d : Option JSString) : JS.allocSymbol d ⊑ JS.allocSymbol d :=
  Approx.of_run fun _ _ => ⟨rfl, rfl⟩

theorem symbolDescription (sym : SymbolId) : JS.symbolDescription sym ⊑ JS.symbolDescription sym := by
  refine Approx.of_run fun s f => ?_
  unfold JS.symbolDescription; simp only [run_bind, run_get]
  cases h : s.symbols[sym]? <;> simp_all [unsupported]

end Mono

/-! ## Operations that take the call operation -/

namespace Mono

variable {call call' : CallFn}

theorem propertyValue (h : CallLe call call') (p : Option Property) (r : Value) :
    JS.propertyValue call p r ⊑ JS.propertyValue call' p r := by
  unfold JS.propertyValue; mono

theorem objGet (h : CallLe call call') (l : Loc) (k : PropertyKey) (r : Value) :
    JS.objGet call l k r ⊑ JS.objGet call' l k r := by
  unfold JS.objGet; mono

theorem getProp (h : CallLe call call') (l : Loc) (k : PropertyKey) :
    JS.getProp call l k ⊑ JS.getProp call' l k := by
  unfold JS.getProp; mono

theorem ordinaryToPrimitive (h : CallLe call call') (l : Loc) (hint : Hint) :
    JS.ordinaryToPrimitive call l hint ⊑ JS.ordinaryToPrimitive call' l hint := by
  unfold JS.ordinaryToPrimitive; mono

theorem toPrimitive (h : CallLe call call') (v : Value) (hint : Hint) :
    JS.toPrimitive call v hint ⊑ JS.toPrimitive call' v hint := by
  unfold JS.toPrimitive; mono

theorem toNumber (h : CallLe call call') (v : Value) :
    JS.toNumber call v ⊑ JS.toNumber call' v := by
  unfold JS.toNumber; mono

theorem arraySetLength (h : CallLe call call') (l : Loc) (d : Descriptor) :
    JS.arraySetLength call l d ⊑ JS.arraySetLength call' l d := by
  unfold JS.arraySetLength; mono

theorem defineOwnProperty (h : CallLe call call') (l : Loc) (k : PropertyKey) (d : Descriptor) :
    JS.defineOwnProperty call l k d ⊑ JS.defineOwnProperty call' l k d := by
  unfold JS.defineOwnProperty; mono

theorem definePropertyOrThrow (h : CallLe call call') (l : Loc) (k : PropertyKey) (d : Descriptor) :
    JS.definePropertyOrThrow call l k d ⊑ JS.definePropertyOrThrow call' l k d := by
  unfold JS.definePropertyOrThrow; mono

theorem createDataProperty (h : CallLe call call') (l : Loc) (k : PropertyKey) (v : Value) :
    JS.createDataProperty call l k v ⊑ JS.createDataProperty call' l k v := by
  unfold JS.createDataProperty; mono

theorem createDataPropertyOrThrow (h : CallLe call call') (l : Loc) (k : PropertyKey) (v : Value) :
    JS.createDataPropertyOrThrow call l k v ⊑ JS.createDataPropertyOrThrow call' l k v := by
  unfold JS.createDataPropertyOrThrow; mono

theorem setWithOwnDescriptor (h : CallLe call call') (k : PropertyKey) (v r : Value) (p : Option Property) :
    JS.setWithOwnDescriptor call k v r p ⊑ JS.setWithOwnDescriptor call' k v r p := by
  unfold JS.setWithOwnDescriptor; mono

theorem objSet (h : CallLe call call') (l : Loc) (k : PropertyKey) (v r : Value) :
    JS.objSet call l k v r ⊑ JS.objSet call' l k v r := by
  unfold JS.objSet; mono

theorem getPrototypeFromConstructor (h : CallLe call call') (c d : Loc) :
    JS.getPrototypeFromConstructor call c d ⊑ JS.getPrototypeFromConstructor call' c d := by
  unfold JS.getPrototypeFromConstructor; mono

theorem getPropOf (h : CallLe call call') (b : Value) (k : PropertyKey) (r : Value) :
    JS.getPropOf call b k r ⊑ JS.getPropOf call' b k r := by
  unfold JS.getPropOf; mono

theorem getV (h : CallLe call call') (v : Value) (k : PropertyKey) :
    JS.getV call v k ⊑ JS.getV call' v k := by
  unfold JS.getV; mono

theorem getMethod (h : CallLe call call') (v : Value) (k : PropertyKey) :
    JS.getMethod call v k ⊑ JS.getMethod call' v k := by
  unfold JS.getMethod; mono

theorem putV (h : CallLe call call') (b : Value) (k : PropertyKey) (x r : Value) :
    JS.putV call b k x r ⊑ JS.putV call' b k x r := by
  unfold JS.putV; mono

theorem callValue (h : CallLe call call') (f t : Value) (args : List Value) :
    JS.callValue call f t args ⊑ JS.callValue call' f t args := by
  unfold JS.callValue; mono

theorem toJSString (h : CallLe call call') (v : Value) :
    JS.toJSString call v ⊑ JS.toJSString call' v := by
  unfold JS.toJSString; mono

theorem toPropertyKey (h : CallLe call call') (v : Value) :
    JS.toPropertyKey call v ⊑ JS.toPropertyKey call' v := by
  unfold JS.toPropertyKey; mono

theorem isLooselyEqual (h : CallLe call call') (x y : Value) :
    JS.isLooselyEqual call x y ⊑ JS.isLooselyEqual call' x y := by
  unfold JS.isLooselyEqual; mono

theorem isLessThan (h : CallLe call call') (x y : Value) :
    JS.isLessThan call x y ⊑ JS.isLessThan call' x y := by
  unfold JS.isLessThan; mono

theorem binaryOp (h : CallLe call call') (op : BinaryOp) (x y : Value) :
    JS.binaryOp call op x y ⊑ JS.binaryOp call' op x y := by
  unfold JS.binaryOp; mono

theorem ordinaryHasInstance (h : CallLe call call') (c v : Value) :
    JS.ordinaryHasInstance call c v ⊑ JS.ordinaryHasInstance call' c v := by
  unfold JS.ordinaryHasInstance; mono

theorem instanceOf (h : CallLe call call') (v t : Value) :
    JS.instanceOf call v t ⊑ JS.instanceOf call' v t := by
  unfold JS.instanceOf; mono

theorem unaryOp (h : CallLe call call') (op : UnaryOp) (v : Value) :
    JS.unaryOp call op v ⊑ JS.unaryOp call' op v := by
  unfold JS.unaryOp; mono

theorem getIteratorDirect (h : CallLe call call') (o : Loc) :
    JS.getIteratorDirect call o ⊑ JS.getIteratorDirect call' o := by
  unfold JS.getIteratorDirect; mono

theorem getIteratorFromMethod (h : CallLe call call') (o m : Value) :
    JS.getIteratorFromMethod call o m ⊑ JS.getIteratorFromMethod call' o m := by
  unfold JS.getIteratorFromMethod; mono

theorem getIterator (h : CallLe call call') (o : Value) :
    JS.getIterator call o ⊑ JS.getIterator call' o := by
  unfold JS.getIterator; mono

theorem iteratorStepValue (h : CallLe call call') (r : IteratorRecord) :
    JS.iteratorStepValue call r ⊑ JS.iteratorStepValue call' r := by
  unfold JS.iteratorStepValue; mono

theorem iteratorClose (h : CallLe call call') (r : IteratorRecord) :
    JS.iteratorClose call r ⊑ JS.iteratorClose call' r := by
  unfold JS.iteratorClose; mono

theorem iteratorCloseThrow {α : Type} (h : CallLe call call') (r : IteratorRecord) (v : Value) :
    JS.iteratorCloseThrow (α := α) call r v ⊑ JS.iteratorCloseThrow (α := α) call' r v := by
  unfold JS.iteratorCloseThrow; mono

theorem closeIfAbrupt {α : Type} (h : CallLe call call') (r : IteratorRecord) {x x' : M α}
    (hx : x ⊑ x') : JS.closeIfAbrupt call r x ⊑ JS.closeIfAbrupt call' r x' := by
  unfold JS.closeIfAbrupt; mono

theorem closeUnlessDone {α : Type} (h : CallLe call call') (r : IteratorRecord) (done : Bool)
    {x x' : M α} (hx : x ⊑ x') : JS.closeUnlessDone call r done x ⊑ JS.closeUnlessDone call' r done x' := by
  unfold JS.closeUnlessDone; mono

theorem stepUnlessDone (h : CallLe call call') (r : IteratorRecord) (done : Bool) :
    JS.stepUnlessDone call r done ⊑ JS.stepUnlessDone call' r done := by
  unfold JS.stepUnlessDone; mono

theorem ordinaryCreateFromConstructor (h : CallLe call call') (nt : Value) :
    JS.ordinaryCreateFromConstructor call nt ⊑ JS.ordinaryCreateFromConstructor call' nt := by
  unfold JS.ordinaryCreateFromConstructor; mono

theorem copyDataProperties (h : CallLe call call') (t : Loc) (src : Value) (ex : List PropertyKey) :
    JS.copyDataProperties call t src ex ⊑ JS.copyDataProperties call' t src ex := by
  unfold JS.copyDataProperties; mono

theorem getMember (h : CallLe call call') (b k : Value) :
    JS.getMember call b k ⊑ JS.getMember call' b k := by
  unfold JS.getMember; mono

theorem iteratorToList (h : CallLe call call') {n n' : Nat} (hn : n ≤ n') (r : IteratorRecord) :
    JS.iteratorToList n call r ⊑ JS.iteratorToList n' call' r := by
  induction n generalizing n' with
  | zero => exact Approx.outOfFuel _
  | succ n ih =>
    obtain ⟨n', rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    have := ih (n' := n') (by omega)
    unfold JS.iteratorToList; mono

end Mono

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
  assignElems : ∀ env es r d, assignElems n env es r d ⊑ assignElems (n + 1) env es r d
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

/-- The hypotheses of an induction step: the step at `n` for every function and admissibility of
the built-ins, as local facts for `mono`. -/
macro "step_context " ih:ident hB:ident : tactic => `(tactic| (
  obtain ⟨hexpr, hnamed, helems, hargs, hpropName, href, hchain, hgetRef, hputRef, hcall, hbody,
    hbindParams, hconstruct, hinitInstance, hdefineField, hmethod, hclass, hclassElems, hdestructure,
    hassignElems, hassignProps, hassignTarget, hbindPattern, hstmt, hlabeled, hblock, hcatch, hdecls,
    hstmts, hwhile, hdoWhile, hfor, hforBody, hforOf, hswitch, hselectCase⟩ := $ih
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
    ∀ env es r d, assignElems (n + 1) env es r d ⊑ assignElems (n + 1 + 1) env es r d := by
  step_context ih hB
  intro env es r d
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

theorem FuelMonotone.approx {c : Nat → M α} (h : FuelMonotone c) (k d : Nat) :
    c k ⊑ c (k + d + 1) := by
  induction d with
  | zero => exact h k
  | succ d ih => exact ih.trans (h _)

/-- A run of a fuel-monotone computation that does not run out of fuel has the same outcome with
any larger fuel, and a final state that differs at most in more built-in fuel. -/
theorem FuelMonotone.stable {c : Nat → M α} (h : FuelMonotone c) {k n : Nat} (hkn : k ≤ n)
    {s : State} (hr : (run (c k) s).1 ≠ .error .outOfFuel) :
    (run (c n) s).1 = (run (c k) s).1 ∧ FuelLe (run (c k) s).2 (run (c n) s).2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  cases d with
  | zero => exact ⟨rfl, FuelLe.refl _⟩
  | succ d => exact ((h.approx k d).le s s (FuelLe.refl s)).resolve_left hr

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
    (run (callFunction n f t args) s).1 = (run (callFunction k f t args) s).1 ∧
      FuelLe (run (callFunction k f t args) s).2 (run (callFunction n f t args) s).2 :=
  (interp_fuelMonotone hB).2.1 f t args |>.stable hkn hr

end JS.Logic
