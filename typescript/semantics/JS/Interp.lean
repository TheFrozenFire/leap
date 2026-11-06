import JS.Builtins

/-!
# Evaluation

The evaluation of expressions and statements (§13, §14), function objects and calls (§10.2),
classes (§15.7), and binding initialization (§8.6.2, §14.3.3), as a definitional interpreter. Every evaluation
step consumes one unit of fuel; an evaluation that runs out of fuel has no result, and one that
terminates has the same result with any larger amount of fuel.

The interpreter assumes the early errors of §13 to §16 have been checked, as a TypeScript
compiler checks them: for example, `break` targets an enclosing statement, and bindings are not
declared twice in one scope.
-/

namespace JS

open JSString (ofString)

/-- Completion records of statements (§6.2.4) other than throw completions, which are aborts.
The values of normal completions are not observable in modules and are not kept. -/
inductive Completion where
  | normal
  | ret (v : Value)
  | brk (label : Option String)
  | cont (label : Option String)
  deriving Inhabited

/-! ## Environments -/

/-- The environment record that binds a name, from `env` outwards (ResolveBinding, §9.4.2). A
name that no record binds is a property of the global object or of the host in ECMAScript,
which the semantics does not model, so resolving it aborts. -/
def resolve (env : EnvLoc) (x : String) : M EnvLoc := do
  let mut cur := env
  for _ in [0:(← get).envs.size + 1] do
    let e ← getEnv cur
    if (e.vars.lookup x).isSome then return cur
    if e.unmodelled.contains x then unsupported s!"the binding {x}"
    match e.outer with
    | some o => cur := o
    | none => unsupported s!"the global {x}"
  unsupported "a cyclic environment chain"

/-- GetBindingValue (§9.1.1.1.6) of a resolved name. -/
def getBinding (env : EnvLoc) (x : String) : M Value := do
  let l ← resolve env x
  match ((← getEnv l).vars.lookup x).bind (·.value) with
  | some v => pure v
  | none => throwError .reference s!"Cannot access '{x}' before initialization"

def updateBinding (l : EnvLoc) (x : String) (b : Binding) : M Unit := do
  let e ← getEnv l
  setEnv l { e with vars := e.vars.map fun (y, b') => if y = x then (y, b) else (y, b') }

/-- SetMutableBinding (§9.1.1.1.5), in strict mode. -/
def setBinding (env : EnvLoc) (x : String) (v : Value) : M Unit := do
  let l ← resolve env x
  let some b := (← getEnv l).vars.lookup x | throwError .reference s!"{x} is not defined"
  if b.value.isNone then throwError .reference s!"Cannot access '{x}' before initialization"
  unless b.mutable do throwError .type "Assignment to constant variable."
  updateBinding l x { b with value := some v }

/-- Creates a binding in an environment record, uninitialized unless a value is given
(CreateMutableBinding, CreateImmutableBinding, §9.1.1.1). An existing binding is kept. -/
def declare (env : EnvLoc) (x : String) (mutable : Bool) (value : Option Value) : M Unit := do
  let e ← getEnv env
  if (e.vars.lookup x).isSome then return
  setEnv env { e with vars := e.vars ++ [(x, { value, mutable })] }

/-- InitializeBinding (§9.1.1.1.4). -/
def initializeBinding (env : EnvLoc) (x : String) (v : Value) : M Unit := do
  let e ← getEnv env
  let some b := e.vars.lookup x | unsupported s!"initializing an undeclared binding {x}"
  updateBinding env x { b with value := some v }

/-- GetThisEnvironment (§9.4.3): the nearest environment record with a `this` binding, and the
binding. -/
def getThisEnvironment (env : EnvLoc) : M (EnvLoc × ThisBinding) := do
  let mut cur := env
  for _ in [0:(← get).envs.size + 1] do
    let e ← getEnv cur
    if let some b := e.thisBinding then return (cur, b)
    match e.outer with
    | some o => cur := o
    | none => unsupported "code outside a module"
  unsupported "a cyclic environment chain"

/-- GetThisBinding (§9.1.1.3.4). -/
def ThisBinding.get (b : ThisBinding) : M Value := do
  match b.value with
  | some v => pure v
  | none =>
    throwError .reference "Must call super constructor in derived class before accessing 'this' or returning from derived constructor"

/-- ResolveThisBinding (§9.4.4). -/
def resolveThis (env : EnvLoc) : M Value := do
  (← getThisEnvironment env).2.get

/-- BindThisValue (§9.1.1.3.1). -/
def bindThisValue (env : EnvLoc) (v : Value) : M Unit := do
  let e ← getEnv env
  let some b := e.thisBinding | unsupported "binding this in an environment without a this binding"
  if b.value.isSome then throwError .reference "Super constructor may only be called once"
  setEnv env { e with thisBinding := some { b with value := some v } }

/-- GetSuperBase (§9.1.1.3.5): the [[Prototype]] of the [[HomeObject]] of the function whose
`this` binding it is. A `super` property outside a method is an early error. -/
def getSuperBase (b : ThisBinding) : M Value := do
  let some f := b.functionObject | unsupported "super outside a method"
  let .closure c := (← getObj f).kind | unsupported "super outside a method"
  let some home := c.homeObject | unsupported "super outside a method"
  match (← getObj home).proto with
  | some p => pure (.object p)
  | none => pure .null

/-! ## Declarations -/

mutual

/-- The names a pattern binds (BoundNames, §8.2.1). -/
def Pattern.boundNames : Pattern → List String
  | .ident x => [x]
  | .array elems rest => Pattern.elemsBoundNames elems ++ Pattern.restBoundNames rest
  | .object props rest => Pattern.propsBoundNames props ++ rest.toList
  | .default p _ => p.boundNames

def Pattern.elemsBoundNames : List (Option Pattern) → List String
  | [] => []
  | none :: es => Pattern.elemsBoundNames es
  | some p :: es => p.boundNames ++ Pattern.elemsBoundNames es

def Pattern.restBoundNames : Option Pattern → List String
  | none => []
  | some p => p.boundNames

def Pattern.propsBoundNames : List (PropName × Pattern) → List String
  | [] => []
  | (_, p) :: ps => p.boundNames ++ Pattern.propsBoundNames ps

end

mutual

/-- VarDeclaredNames (§8.2.6) of a statement list, not looking into nested functions. -/
def varNames : List Stmt → List String
  | [] => []
  | s :: rest => varNames.stmt s ++ varNames rest

def varNames.stmt : Stmt → List String
  | .decl .var decls => decls.flatMap (·.1.boundNames)
  | .block body => varNames body
  | .if _ c a => varNames.stmt c ++ varNames.option a
  | .while _ b | .doWhile b _ | .labeled _ b => varNames.stmt b
  | .for init _ _ b => (match init with
      | some (.decl .var decls) => decls.flatMap (·.1.boundNames)
      | _ => []) ++ varNames.stmt b
  | .forOf (some .var) p _ b => p.boundNames ++ varNames.stmt b
  | .forOf _ _ _ b => varNames.stmt b
  | .try b h f => varNames b ++ varNames.handler h ++ varNames.finalizer f
  | .switch _ cases => varNames.cases cases
  | _ => []

def varNames.option : Option Stmt → List String
  | none => []
  | some s => varNames.stmt s

def varNames.handler : Option (Option Pattern × List Stmt) → List String
  | none => []
  | some (_, body) => varNames body

def varNames.finalizer : Option (List Stmt) → List String
  | none => []
  | some body => varNames body

def varNames.cases : List (Option Expr × List Stmt) → List String
  | [] => []
  | (_, body) :: rest => varNames body ++ varNames.cases rest

end

/-- The `let`, `const` and class declarations directly in a statement list, with whether each
name is mutable (LexicallyScopedDeclarations, §8.2.5, and IsConstantDeclaration, §8.2.3,
without functions). -/
def lexicalNames (body : List Stmt) : List (String × Bool) :=
  body.flatMap fun
    | .decl .let decls => (decls.flatMap (·.1.boundNames)).map (·, true)
    | .decl .const decls => (decls.flatMap (·.1.boundNames)).map (·, false)
    | .classDecl x _ => [(x, true)]
    | _ => []

/-- The function declarations directly in a statement list. -/
def functionDecls (body : List Stmt) : List (String × Function) :=
  body.filterMap fun
    | .funDecl x f => some (x, f)
    | _ => none

/-- ExpectedArgumentCount (§15.1.5): the parameters before the first default or rest. -/
def expectedArgumentCount (params : List Pattern) : Nat :=
  (params.takeWhile fun | .default _ _ => false | _ => true).length

/-- OrdinaryFunctionCreate (§10.2.3) and SetFunctionName (§10.2.9): a new function object
with the given [[Prototype]], `length` and `name`. -/
def ordinaryFunctionCreate (proto : Loc) (c : Closure) (length : Nat) (name : JSString) : M Loc := do
  let lengthProp : Property := .data (.number (.ofNat length)) (writable := false) (enumerable := false)
  let nameProp : Property := .data (.string name) (writable := false) (enumerable := false)
  allocObj { kind := .closure c, proto := some proto, props := [(lengthKey, lengthProp), (ofString "name", nameProp)] }

/-- MakeConstructor (§10.2.5) without a given prototype: a new `prototype` object whose
`constructor` is the function. -/
def makeOrdinaryConstructor (f : Loc) : M Unit := do
  let proto ← allocOrdinary
  definePropertyOrThrow proto (ofString "constructor")
    { value := some (.object f), writable := some true, enumerable := some false, configurable := some true }
  definePropertyOrThrow f (ofString "prototype")
    { value := some (.object proto), writable := some true, enumerable := some false, configurable := some false }

/-- OrdinaryFunctionCreate with SetFunctionName and, for a function of kind `normal`,
MakeConstructor (§10.2.3, §10.2.9, §10.2.5): a new function object closing over `env`. An arrow
function or a method is not a constructor; a method created here has no [[HomeObject]]. Class
constructors are created by ClassDefinitionEvaluation only. -/
def makeClosure (f : Function) (env : EnvLoc) (name : JSString) : M Value := do
  let .mk _ params _ _ kind := f
  let closureKind : ClosureKind ← match kind with
    | .normal => pure .normal
    | .arrow => pure .arrow
    | .method => pure .method
    | .classConstructor => unsupported "a class constructor outside its class"
  let c : Closure := { code := .function f, env, kind := closureKind, homeObject := none }
  let l ← ordinaryFunctionCreate (← intrinsics).functionPrototype c (expectedArgumentCount params) name
  if kind = .normal then makeOrdinaryConstructor l
  pure (.object l)

/-- The name a function created by `f` gets: its own, or the one NamedEvaluation gives it. -/
def Function.nameOr (f : Function) (dflt : JSString) : JSString :=
  let .mk name _ _ _ _ := f
  (name.map ofString).getD dflt

/-- IsConstructor (§7.2.4). -/
def isConstructor : Value → M Bool
  | .object l => do
    match (← getObj l).kind with
    | .closure c => pure (c.kind matches .normal | .classConstructor ..)
    | .builtin name => pure ((findBuiltin name).bind (·.construct)).isSome
    | _ => pure false
  | _ => pure false

/-- PrepareForOrdinaryCall and OrdinaryCallBindThis (§10.2.1.1, §10.2.1.2): the function
environment record of a call of the function object `l`, with the `this` value (`none` for a
derived constructor, whose `this` is bound by `super(…)`) and [[NewTarget]]. An arrow function's
environment has no `this` binding. -/
def newFunctionEnv (l : Loc) (c : Closure) (thisValue : Option Value) (newTarget : Value) : M EnvLoc :=
  let thisBinding : Option ThisBinding := if c.kind matches .arrow then none else
    some { value := thisValue, functionObject := some l, newTarget }
  allocEnv { outer := some c.env, thisBinding }

/-- OrdinaryCreateFromConstructor (§10.1.13) with the intrinsic default %Object.prototype%. -/
def ordinaryCreateFromConstructor (call : CallFn) (newTarget : Value) : M Loc := do
  let .object nt := newTarget | unsupported "a new.target that is not an object"
  ordinaryObjectCreate (some (← getPrototypeFromConstructor call nt (← intrinsics).objectPrototype))

/-- InstantiateOrdinaryFunctionExpression and InstantiateArrowFunctionExpression (§15.2.5,
§15.3.4): a named function expression binds its own name, immutably, in an environment of its
own between the closure and `env`. -/
def makeFunctionExpression (f : Function) (env : EnvLoc) (dflt : JSString) : M Value := do
  match f with
  | .mk (some name) _ _ _ .normal =>
    let funcEnv ← allocEnv { outer := some env }
    declare funcEnv name false none
    let closure ← makeClosure f funcEnv (ofString name)
    initializeBinding funcEnv name closure
    pure closure
  | _ => makeClosure f env (f.nameOr dflt)

/-- Instantiates the declarations of a statement list in `env`: `let` and `const` bindings
uninitialized, and function declarations initialized (BlockDeclarationInstantiation, §14.2.3,
and the function steps of FunctionDeclarationInstantiation, §10.2.11, and
InitializeEnvironment for modules, §16.2.1.6.4). -/
def instantiateLexical (env : EnvLoc) (body : List Stmt) : M Unit := do
  for (x, mutable) in lexicalNames body do declare env x mutable none
  for (x, f) in functionDecls body do
    declare env x true none
    initializeBinding env x (← makeClosure f env (ofString x))

/-! ## Iteration -/

/-- The state of a built-in iterator over an array (§23.1.5) or a string (§22.1.5): what is
iterated and the next index. -/
inductive IterState where
  | array (l : Loc) (next : Nat)
  | string (s : JSString) (next : Nat)

/-- GetIterator (§7.4.3) for the iterables of the subset: arrays and strings. -/
def getIterator (v : Value) : M IterState := do
  match v with
  | .string s => pure (.string s 0)
  | .object l =>
    match (← getObj l).kind with
    | .array _ => pure (.array l 0)
    | _ => unsupported "iterating over an object other than an array or a string"
  | _ => throwError .type "Value is not iterable"

/-- IteratorStep (§7.4.10) and IteratorValue: the next value, or `none` when done. An array
iterator reads `length` and the element on each step (%ArrayIteratorPrototype%.next,
§23.1.5.2.1); a string iterator yields code points. -/
def iterNext (call : CallFn) : IterState → M (Option (Value × IterState))
  | .array l i => do
    let o ← getObj l
    let .array elems := o.kind | unsupported "an array iterator over a non-array"
    if i < elems.size then pure (some (← getProp call l (JSString.ofNat i), .array l (i + 1)))
    else pure none
  | .string s i => do
    if i < s.length then
      let c := (s.codeUnitAt? i).getD 0
      let pair := 0xD800 ≤ c && c ≤ 0xDBFF && (match s.codeUnitAt? (i + 1) with
        | some d => 0xDC00 ≤ d && d ≤ 0xDFFF
        | none => false)
      let n := if pair then 2 else 1
      pure (some (.string (s.substring i (i + n)), .string s (i + n)))
    else pure none

/-- All remaining values of an iterator (IteratorToList, §7.4.14). The steps are bounded by the
length of the iterated value when iteration starts; only a getter for a hole, found on the
prototype chain, can lengthen an array meanwhile, and iterating beyond the bound is reported as
unsupported. -/
def iterRest (call : CallFn) (it : IterState) : M (List Value) := do
  let bound ← match it with
    | .string s _ => pure (s.length + 1)
    | .array l _ => do
      match (← getObj l).kind with
      | .array elems => pure (elems.size + 1)
      | _ => pure 1
  let mut it := it
  let mut acc := #[]
  for _ in [0:bound] do
    match ← iterNext call it with
    | some (v, it') => acc := acc.push v; it := it'
    | none => return acc.toList
  unsupported "an iterator that does not finish"

/-- CopyDataProperties (§7.3.25): copies the own enumerable properties of `source`, except the
excluded keys, to the object `target`. -/
def copyDataProperties (call : CallFn) (target : Loc) (source : Value) (excluded : List JSString) :
    M Unit := do
  match source with
  | .undefined | .null | .bool _ | .number _ => pure ()
  | .string s =>
    for i in List.range s.length do
      let k := JSString.ofNat i
      unless excluded.contains k do
        createDataPropertyOrThrow target k (.string (.ofCodeUnit ((s.codeUnitAt? i).getD 0)))
  | .object l =>
    for k in ← ownPropertyKeys l do
      unless excluded.contains k do
        if let some p ← getOwnProperty? l k then
          if p.enumerable then createDataPropertyOrThrow target k (← getProp call l k)

/-- How a pattern's names are bound: by initializing declared bindings (`let`, `const`,
parameters, `catch`), or by assignment (`var`, assignment targets). -/
inductive BindMode where
  | init | assign

/-- A Reference Record (§6.2.5), or the value of an expression that is not a reference: a name,
or a property of a base value with a key, converted to a property key when the reference is
used, and [[ThisValue]] (the base itself, except for `super` references). -/
inductive Ref where
  | binding (x : String)
  | prop (base : Value) (key : Value) (thisValue : Value)
  | value (v : Value)

/-- The `this` value of a call through the reference (EvaluateCall, §13.3.6.2, step 1). -/
def Ref.thisValue : Ref → Value
  | .prop _ _ t => t
  | _ => .undefined

/-- The value of a property reference whose base is its [[ThisValue]] (GetValue, §6.2.5.5): the
base is checked before the key is converted. -/
def getMember (call : CallFn) (base key : Value) : M Value := do
  if base matches .undefined | .null then
    throwError .type s!"Cannot read properties of {describe base}"
  getV call base (← toPropertyKey call key)

/-- Whether a loop continues after its body completed so (LoopContinues, §14.7.1.2). -/
def loopContinues (c : Completion) (labels : List String) : Bool :=
  match c with
  | .normal | .cont none => true
  | .cont (some l) => labels.contains l
  | _ => false

/-- The completion of a loop or switch that its body ended: an unlabeled `break` ends it
normally (LabelledEvaluation of a BreakableStatement, §14.13.4). -/
def exitBreakable : Completion → Completion
  | .brk none => .normal
  | c => c

/-- The name NamedEvaluation gives an anonymous function bound to a pattern. -/
def Pattern.name : Pattern → JSString
  | .ident x => ofString x
  | _ => ofString ""

mutual

/-- Whether a parameter list contains expressions, defaults or computed keys
(ContainsExpression, §8.5.2). -/
def Pattern.containsExpression : Pattern → Bool
  | .ident _ => false
  | .default _ _ => true
  | .array elems rest => Pattern.elemsContainExpression elems || Pattern.restContainsExpression rest
  | .object props _ => Pattern.propsContainExpression props

def Pattern.elemsContainExpression : List (Option Pattern) → Bool
  | [] => false
  | none :: es => Pattern.elemsContainExpression es
  | some p :: es => p.containsExpression || Pattern.elemsContainExpression es

def Pattern.restContainsExpression : Option Pattern → Bool
  | none => false
  | some p => p.containsExpression

def Pattern.propsContainExpression : List (PropName × Pattern) → Bool
  | [] => false
  | (.computed _, _) :: _ => true
  | (.lit _, p) :: ps => p.containsExpression || Pattern.propsContainExpression ps

end

/-- Whether an assignment target is an assignment pattern (§13.15.5): an array or object
literal. -/
def Expr.isPattern : Expr → Bool
  | .array _ | .object _ => true
  | _ => false

/-- An element of an assignment pattern: its target and its default value. -/
def Expr.splitDefault : Expr → Expr × Option Expr
  | .assign none t d => (t, some d)
  | e => (e, none)

/-- CreatePerIterationEnvironment (§14.7.4.4): a copy of the loop's `let` bindings for the next
iteration, so that closures of one iteration keep its values. -/
def perIterationEnv (env : EnvLoc) (names : List String) : M EnvLoc := do
  if names.isEmpty then return env
  let last ← getEnv env
  let next ← allocEnv { outer := last.outer }
  for x in names do
    let v ← getBinding env x
    declare next x true (some v)
  pure next

mutual

/-- The evaluation of an expression (§13). -/
def evalExpr : Nat → EnvLoc → Expr → M Value
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, e =>
    match e with
    | .num n => pure (.number n)
    | .str s => pure (.string s)
    | .bool b => pure (.bool b)
    | .null => pure .null
    | .undefined => pure .undefined
    | .template strs subs => do
      let mut acc := strs.headD default
      for (sub, str) in subs.zip strs.tail do
        let v ← evalExpr fuel env sub
        acc := acc ++ (← toJSString (callFunction fuel) v) ++ str
      pure (.string acc)
    | .ident x => getBinding env x
    | .this => resolveThis env
    | .array elems => do
      let vals ← evalElems fuel env elems
      let l ← allocObj { kind := .array vals.toArray, proto := some (← intrinsics).arrayPrototype }
      pure (.object l)
    | .object props => do
      -- §13.2.5.4, PropertyDefinitionEvaluation (§13.2.5.5).
      let l ← allocOrdinary
      for p in props do
        match p with
        | .init (.lit k) _ =>
          if k = ofString "__proto__" then unsupported "__proto__ in an object literal"
        | _ => pure ()
        match p with
        | .init key value => do
          let k ← evalPropName fuel env key
          let v ← evalNamed fuel env value k
          createDataPropertyOrThrow l k v
        | .spread src => copyDataProperties (callFunction fuel) l (← evalExpr fuel env src) []
        | .method kind key f => evalMethodDefinition fuel env l kind key f true
      pure (.object l)
    | .function f => makeFunctionExpression f env (ofString "")
    | .class name c => evalClass fuel env name (ofString (name.getD "")) c
    | .unary op arg => do unaryOp (callFunction fuel) op (← evalExpr fuel env arg)
    | .binary .instanceof lhs rhs => do
      let x ← evalExpr fuel env lhs
      let y ← evalExpr fuel env rhs
      pure (.bool (← instanceOf (callFunction fuel) x y))
    | .binary .in lhs rhs => do
      let x ← evalExpr fuel env lhs
      let y ← evalExpr fuel env rhs
      let .object l := y | throwError .type "Cannot use 'in' operator to search for a key in a primitive"
      pure (.bool (← hasProperty l (← toPropertyKey (callFunction fuel) x)))
    | .binary op lhs rhs => do
      let x ← evalExpr fuel env lhs
      let y ← evalExpr fuel env rhs
      binaryOp (callFunction fuel) op x y
    | .logical op lhs rhs => do
      let x ← evalExpr fuel env lhs
      match op with
      | .and => if toBoolean x then evalExpr fuel env rhs else pure x
      | .or => if toBoolean x then pure x else evalExpr fuel env rhs
      | .nullish => if x matches .undefined | .null then evalExpr fuel env rhs else pure x
    | .cond test cons alt => do
      if toBoolean (← evalExpr fuel env test) then evalExpr fuel env cons
      else evalExpr fuel env alt
    | .assign none target value => do
      if target.isPattern then
        -- Destructuring assignment (§13.15.2, steps 2 to 6).
        let v ← evalExpr fuel env value
        destructure fuel env target v
        pure v
      else
        -- Simple assignment (§13.15.2, step 1): the target's reference, then the value, then
        -- PutValue.
        let r ← evalRef fuel env target
        let v ← match target with
          | .ident x => evalNamed fuel env value (ofString x)
          | _ => evalExpr fuel env value
        putRef fuel env r v
        pure v
    | .assign (some op) target value => do
      let r ← evalRef fuel env target
      let (r, old) ← getRef fuel env r
      let v ← evalExpr fuel env value
      let result ← binaryOp (callFunction fuel) op old v
      putRef fuel env r result
      pure result
    | .update increment pre target => do
      let r ← evalRef fuel env target
      let (r, old) ← getRef fuel env r
      let oldN ← toNumber (callFunction fuel) old
      let newN := if increment then Number.add oldN (.ofNat 1) else Number.sub oldN (.ofNat 1)
      putRef fuel env r (.number newN)
      pure (.number (if pre then newN else oldN))
    | .member obj name => do
      let b ← evalExpr fuel env obj
      getMember (callFunction fuel) b (.string (ofString name))
    | .index obj key => do
      let b ← evalExpr fuel env obj
      let k ← evalExpr fuel env key
      getMember (callFunction fuel) b k
    | .superMember _ | .superIndex _ | .optionalChain _ _ => do
      let r ← evalRef fuel env e
      pure (← getRef fuel env r).2
    | .call callee args => do
      -- §13.3.6.1 and EvaluateCall (§13.3.6.2).
      let r ← evalRef fuel env callee
      let (r, f) ← getRef fuel env r
      let argv ← evalArgs fuel env args
      unless ← isCallable f do throwError .type "Value is not a function"
      callFunction fuel f r.thisValue argv
    | .new callee args => do
      -- EvaluateNew (§13.3.5.1.1).
      let f ← evalExpr fuel env callee
      let argv ← evalArgs fuel env args
      unless ← isConstructor f do throwError .type "Value is not a constructor"
      construct fuel f argv f
    | .superCall args => do
      -- §13.3.7.1, with GetNewTarget (§9.4.5) and GetSuperConstructor (§13.3.7.2).
      let (thisEnv, b) ← getThisEnvironment env
      let some active := b.functionObject | unsupported "super() outside a constructor"
      let func : Value := match (← getObj active).proto with
        | some p => .object p
        | none => .null
      let argv ← evalArgs fuel env args
      unless ← isConstructor func do throwError .type "Super constructor is not a constructor"
      let result ← construct fuel func argv b.newTarget
      bindThisValue thisEnv result
      let .object r := result | unsupported "a constructor that returned a non-object"
      initializeInstanceElements fuel r active
      pure result
    | .seq first second => do
      let _ ← evalExpr fuel env first
      evalExpr fuel env second
termination_by structural fuel => fuel

/-- NamedEvaluation (§8.4.5): an anonymous function or class definition gets the given name
(IsAnonymousFunctionDefinition, §8.4.3). -/
def evalNamed : Nat → EnvLoc → Expr → JSString → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, e, name =>
    match e with
    | .function f@(.mk none _ _ _ _) => makeClosure f env name
    | .class none c => evalClass fuel env none name c
    | _ => evalExpr fuel env e
termination_by structural fuel => fuel

/-- The elements of an array literal, holes as `none` (ArrayAccumulation, §13.2.4.1). -/
def evalElems : Nat → EnvLoc → List ArrayElem → M (List (Option Value))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, _, [] => pure []
  | fuel + 1, env, el :: rest => do
    let first ← match el with
      | .expr e => do pure [some (← evalExpr fuel env e)]
      | .spread e => do
        pure ((← iterRest (callFunction fuel) (← getIterator (← evalExpr fuel env e))).map some)
      | .hole => pure [none]
    pure (first ++ (← evalElems fuel env rest))
termination_by structural fuel => fuel

/-- The values of an argument list (ArgumentListEvaluation, §13.3.8.1). -/
def evalArgs : Nat → EnvLoc → List ArrayElem → M (List Value)
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, args => do
    let vals ← evalElems fuel env args
    pure (vals.map (·.getD .undefined))
termination_by structural fuel => fuel

/-- A property name of an object literal, class or pattern (§13.2.5.4). -/
def evalPropName : Nat → EnvLoc → PropName → M JSString
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, n =>
    match n with
    | .lit k => pure k
    | .computed e => do toPropertyKey (callFunction fuel) (← evalExpr fuel env e)
termination_by structural fuel => fuel

/-- The evaluation of an expression to a reference (§13.1.3, §13.3.2.1, §13.3.7.1, §13.3.9.1),
or to its value when it is not one. -/
def evalRef : Nat → EnvLoc → Expr → M Ref
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, e =>
    match e with
    | .ident x => pure (.binding x)
    | .member obj name => do
      let b ← evalExpr fuel env obj
      pure (.prop b (.string (ofString name)) b)
    | .index obj key => do
      let b ← evalExpr fuel env obj
      pure (.prop b (← evalExpr fuel env key) b)
    | .superMember name => do
      -- MakeSuperPropertyReference (§13.3.7.3).
      let (_, b) ← getThisEnvironment env
      let actualThis ← b.get
      pure (.prop (← getSuperBase b) (.string (ofString name)) actualThis)
    | .superIndex key => do
      let (_, b) ← getThisEnvironment env
      let actualThis ← b.get
      let k ← evalExpr fuel env key
      pure (.prop (← getSuperBase b) k actualThis)
    | .optionalChain base chain => do
      -- §13.3.9.1.
      let r ← evalRef fuel env base
      let (r, v) ← getRef fuel env r
      if v matches .undefined | .null then return .value .undefined
      evalChain fuel env v r chain
    | _ => do pure (.value (← evalExpr fuel env e))
termination_by structural fuel => fuel

/-- ChainEvaluation (§13.3.9.2) of the links of an optional chain, from the value and reference
of what precedes them. -/
def evalChain : Nat → EnvLoc → Value → Ref → List ChainLink → M Ref
  | 0, _, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, r, [] => pure r
  | fuel + 1, env, v, r, link :: rest => do
    let r' ← match link with
      | .member name => pure (.prop v (.string (ofString name)) v)
      | .index key => do pure (.prop v (← evalExpr fuel env key) v)
      | .call args => do
        let argv ← evalArgs fuel env args
        unless ← isCallable v do throwError .type "Value is not a function"
        pure (.value (← callFunction fuel v r.thisValue argv))
    if rest.isEmpty then return r'
    let (r', v') ← getRef fuel env r'
    evalChain fuel env v' r' rest
termination_by structural fuel => fuel

/-- GetValue (§6.2.5.5), with the reference whose key is now converted, so that PutValue does
not convert it again. -/
def getRef : Nat → EnvLoc → Ref → M (Ref × Value)
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, r =>
    match r with
    | .binding x => do pure (r, ← getBinding env x)
    | .prop base key thisValue => do
      if base matches .undefined | .null then
        throwError .type s!"Cannot read properties of {describe base}"
      let k ← toPropertyKey (callFunction fuel) key
      pure (.prop base (.string k) thisValue, ← getPropOf (callFunction fuel) base k thisValue)
    | .value v => pure (r, v)
termination_by structural fuel => fuel

/-- PutValue (§6.2.5.6), in strict mode. -/
def putRef : Nat → EnvLoc → Ref → Value → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, r, v =>
    match r with
    | .binding x => setBinding env x v
    | .prop base key thisValue => do
      if base matches .undefined | .null then
        throwError .type s!"Cannot set properties of {describe base}"
      putV (callFunction fuel) base (← toPropertyKey (callFunction fuel) key) v thisValue
    | .value _ => throwError .reference "Invalid assignment target"
termination_by structural fuel => fuel

/-- [[Call]] of a function object (§10.2.1, §10.3.1). -/
def callFunction : Nat → Value → Value → List Value → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, f, thisV, args => do
    let .object l := f | throwError .type "Value is not a function"
    match (← getObj l).kind with
    | .closure c =>
      if c.kind matches .classConstructor .. then
        throwError .type "Class constructor cannot be invoked without 'new'"
      let fenv ← newFunctionEnv l c (some thisV) .undefined
      evalBody fuel c fenv args
    | .builtin name =>
      match findBuiltin name with
      | some b => b.call (callFunction fuel) thisV args
      | none => unsupported s!"the built-in {name}"
    | _ => throwError .type "Value is not a function"
termination_by structural fuel => fuel

/-- OrdinaryCallEvaluateBody (§10.2.1.4) in the function's new environment: the value of the
return completion, `undefined` when the body completes normally. -/
def evalBody : Nat → Closure → EnvLoc → List Value → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, c, fenv, args => do
    match c.code with
    | .function (.mk _ params rest body _) =>
      -- FunctionDeclarationInstantiation (§10.2.11), strict mode. The `arguments` object of a
      -- non-arrow function is not modelled: the name aborts unless a parameter or a
      -- declaration of the body takes it (steps 15 to 18).
      let paramNames := (params ++ rest.toList).flatMap (·.boundNames)
      let bodyNames := varNames body ++ (lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)
      unless c.kind matches .arrow || (paramNames ++ bodyNames).contains "arguments" do
        let e ← getEnv fenv
        setEnv fenv { e with unmodelled := ["arguments"] }
      for x in paramNames do declare fenv x true none
      bindParams fuel fenv params rest args
      -- With parameter expressions, the body's declarations get their own environment, a `var`
      -- named like a parameter starting with the parameter's value (steps 27 and 28).
      let hasParameterExpressions := (params ++ rest.toList).any (·.containsExpression)
      let venv ← if hasParameterExpressions then allocEnv { outer := some fenv } else pure fenv
      for x in varNames body do
        let initial ← if hasParameterExpressions && paramNames.contains x then getBinding fenv x
          else pure .undefined
        declare venv x true (some initial)
      instantiateLexical venv body
      match ← evalStmts fuel venv body with
      | .ret v => pure v
      | _ => pure .undefined
    | .fieldInitializer init name =>
      -- EvaluateBody of an Initializer (§10.2.1.3).
      evalNamed fuel fenv init name
    | .defaultConstructor => unsupported "the body of a default constructor"
termination_by structural fuel => fuel

/-- Binds the parameters to the arguments (IteratorBindingInitialization of the formal
parameters, §15.1.4, with the argument list as the iterated list). -/
def bindParams : Nat → EnvLoc → List Pattern → Option Pattern → List Value → M Unit
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, params, rest, args => do
    match params, args with
    | [], _ =>
      if let some r := rest then
        bindPattern fuel env .init r (.object (← allocArray args))
    | p :: ps, a :: as => do
      bindPattern fuel env .init p a
      bindParams fuel env ps rest as
    | p :: ps, [] => do
      bindPattern fuel env .init p .undefined
      bindParams fuel env ps rest []
termination_by structural fuel => fuel

/-- [[Construct]] (§10.2.2, §10.3.2) with the arguments and the new.target, for function
objects that are constructors; the default constructors of classes follow §15.7.14, step 14.a. -/
def construct : Nat → Value → List Value → Value → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, f, args, newTarget => do
    let .object l := f | throwError .type "Value is not a constructor"
    match (← getObj l).kind with
    | .closure c =>
      match c.kind, c.code with
      | .arrow, _ | .method, _ => throwError .type "Value is not a constructor"
      | .classConstructor .derived _, .defaultConstructor =>
        -- Step 14.a.iv: construct the parent with the same new.target.
        let func : Value := match (← getObj l).proto with
          | some p => .object p
          | none => .null
        unless ← isConstructor func do throwError .type "Super constructor is not a constructor"
        let result ← construct fuel func args newTarget
        let .object r := result | unsupported "a constructor that returned a non-object"
        initializeInstanceElements fuel r l
        pure result
      | .classConstructor .derived _, _ =>
        let fenv ← newFunctionEnv l c none newTarget
        let result ← evalBody fuel c fenv args
        -- Steps 12 to 17.
        if result matches .object _ then return result
        unless result matches .undefined do
          throwError .type "Derived constructors may only return object or undefined"
        let some b := (← getEnv fenv).thisBinding | unsupported "a constructor without a this binding"
        b.get
      | _, code =>
        -- A base constructor (step 3); for a default constructor, step 14.a.v.
        let thisArgument ← ordinaryCreateFromConstructor (callFunction fuel) newTarget
        if code matches .defaultConstructor then
          initializeInstanceElements fuel thisArgument l
          return .object thisArgument
        let fenv ← newFunctionEnv l c (some (.object thisArgument)) newTarget
        initializeInstanceElements fuel thisArgument l
        let result ← evalBody fuel c fenv args
        pure (if result matches .object _ then result else .object thisArgument)
    | .builtin name =>
      match (findBuiltin name).bind (·.construct), newTarget with
      | some c, .object nt => c (callFunction fuel) args nt
      | _, _ => throwError .type "Value is not a constructor"
    | _ => throwError .type "Value is not a constructor"
termination_by structural fuel => fuel

/-- InitializeInstanceElements (§7.3.33): defines the fields of the constructor `ctor` on `o`,
in order. -/
def initializeInstanceElements : Nat → Loc → Loc → M Unit
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, o, ctor => do
    let .closure c := (← getObj ctor).kind | pure ()
    let .classConstructor _ fields := c.kind | pure ()
    for field in fields do defineField fuel o field
termination_by structural fuel => fuel

/-- DefineField (§7.3.32). -/
def defineField : Nat → Loc → ClassField → M Unit
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, receiver, field => do
    let initValue ← match field.initializer with
      | some i => callFunction fuel (.object i) (.object receiver) []
      | none => pure .undefined
    createDataPropertyOrThrow receiver field.name initValue
termination_by structural fuel => fuel

/-- MethodDefinitionEvaluation (§15.4.5) with DefineMethod (§15.4.4) and DefineMethodProperty
(§10.2.8): defines a method, getter or setter on `object`, its home object. -/
def evalMethodDefinition : Nat → EnvLoc → Loc → MethodKind → PropName → Function → Bool → M Unit
  | 0, _, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, object, kind, key, f, enumerable => do
    let propKey ← evalPropName fuel env key
    let .mk _ params _ _ fkind := f
    unless fkind = .method do unsupported "a method definition whose function is not a method"
    let c : Closure := { code := .function f, env, kind := .method, homeObject := some object }
    let proto := (← intrinsics).functionPrototype
    match kind with
    | .method =>
      let closure ← ordinaryFunctionCreate proto c (expectedArgumentCount params) propKey
      definePropertyOrThrow object propKey
        { value := some (.object closure), writable := some true,
          enumerable := some enumerable, configurable := some true }
    | .get =>
      let closure ← ordinaryFunctionCreate proto c 0 (ofString "get " ++ propKey)
      definePropertyOrThrow object propKey
        { get := some (.object closure), enumerable := some enumerable, configurable := some true }
    | .set =>
      let closure ← ordinaryFunctionCreate proto c (expectedArgumentCount params) (ofString "set " ++ propKey)
      definePropertyOrThrow object propKey
        { set := some (.object closure), enumerable := some enumerable, configurable := some true }
termination_by structural fuel => fuel

/-- ClassDefinitionEvaluation (§15.7.14) with the class binding and the class name. -/
def evalClass : Nat → EnvLoc → Option String → JSString → Class → M Value
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, binding, className, .mk heritage ctor elems => do
    let i ← intrinsics
    -- Steps 1 to 3.
    let classEnv ← allocEnv { outer := some env }
    if let some x := binding then declare classEnv x false none
    -- Steps 7 and 8.
    let (protoParent, constructorParent) ← match heritage with
      | none => pure (some i.objectPrototype, i.functionPrototype)
      | some h => do
        let superclass ← evalExpr fuel classEnv h
        match superclass with
        | .null => pure (none, i.functionPrototype)
        | .object sc =>
          unless ← isConstructor superclass do
            throwError .type "Class extends value is not a constructor or null"
          match ← getProp (callFunction fuel) sc (ofString "prototype") with
          | .object p => pure (some p, sc)
          | .null => pure (none, sc)
          | _ => throwError .type "Class extends value does not have valid prototype property"
        | _ => throwError .type "Class extends value is not a constructor or null"
    -- Step 9.
    let proto ← ordinaryObjectCreate protoParent
    -- Steps 14, 15 and 17.
    let ctorKind : ConstructorKind := if heritage.isSome then .derived else .base
    let (code, length, homeObject) := match ctor with
      | some f@(.mk _ params _ _ _) => (Code.function f, expectedArgumentCount params, some proto)
      | none => (Code.defaultConstructor, 0, none)
    if let some (.mk _ _ _ _ fkind) := ctor then
      unless fkind = .classConstructor do unsupported "a class whose constructor is not a class constructor"
    let F ← ordinaryFunctionCreate constructorParent
      { code, env := classEnv, kind := .classConstructor ctorKind [], homeObject } length className
    -- Steps 16 and 18.
    definePropertyOrThrow F (ofString "prototype")
      { value := some (.object proto), writable := some false,
        enumerable := some false, configurable := some false }
    definePropertyOrThrow proto (ofString "constructor")
      { value := some (.object F), writable := some true,
        enumerable := some false, configurable := some true }
    -- Step 25.
    let (instanceFields, staticFields) ← evalClassElems fuel classEnv proto F elems
    -- Steps 27 and 29.
    if let some x := binding then initializeBinding classEnv x (.object F)
    modifyObj F fun o => match o.kind with
      | .closure c => { o with kind := .closure { c with kind := .classConstructor ctorKind instanceFields } }
      | _ => o
    -- Step 31.
    for field in staticFields do defineField fuel F field
    pure (.object F)
termination_by structural fuel => fuel

/-- ClassElementEvaluation (§15.7.13) of the elements of a class body in order, with
ClassFieldDefinitionEvaluation (§15.7.10): the instance fields and the static fields. -/
def evalClassElems : Nat → EnvLoc → Loc → Loc → List ClassElem →
    M (List ClassField × List ClassField)
  | 0, _, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, _, [] => pure ([], [])
  | fuel + 1, env, proto, F, el :: rest => do
    let first : List ClassField × List ClassField ← match el with
      | .method static kind key f => do
        evalMethodDefinition fuel env (if static then F else proto) kind key f false
        pure ([], [])
      | .field static key init => do
        let name ← evalPropName fuel env key
        let initializer ← match init with
          | some e => do
            let c : Closure :=
              { code := .fieldInitializer e name, env, kind := .method,
                homeObject := some (if static then F else proto) }
            pure (some (← ordinaryFunctionCreate (← intrinsics).functionPrototype c 0 (ofString "")))
          | none => pure none
        let field : ClassField := { name, initializer }
        pure (if static then ([], [field]) else ([field], []))
    let (inst, stat) ← evalClassElems fuel env proto F rest
    pure (first.1 ++ inst, first.2 ++ stat)
termination_by structural fuel => fuel

/-- DestructuringAssignmentEvaluation (§13.15.5.2) of the assignment pattern that an array or
object literal covers. -/
def destructure : Nat → EnvLoc → Expr → Value → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, pattern, v => do
    match pattern with
    | .object props =>
      if v matches .undefined | .null then
        throwError .type s!"Cannot destructure {describe v}"
      assignProps fuel env props v []
    | .array elems =>
      -- The iterators of the subset have no `return` method, so IteratorClose does nothing.
      assignElems fuel env elems (some (← getIterator v))
    | _ => unsupported "an assignment pattern other than an array or object literal"
termination_by structural fuel => fuel

/-- IteratorDestructuringAssignmentEvaluation (§13.15.5.5) of the elements of an array
assignment pattern, with the iterator, `none` once it is done. -/
def assignElems : Nat → EnvLoc → List ArrayElem → Option IterState → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, [], _ => pure ()
  | fuel + 1, env, el :: rest, it => do
    let step (it : Option IterState) : M (Value × Option IterState) := do
      let some s := it | pure (.undefined, none)
      match ← iterNext (callFunction fuel) s with
      | some (x, s') => pure (x, some s')
      | none => pure (.undefined, none)
    match el with
    | .hole =>
      let (_, it) ← step it
      assignElems fuel env rest it
    | .expr e =>
      let (target, dflt) := e.splitDefault
      let lRef ← if target.isPattern then pure none else some <$> evalRef fuel env target
      let (x, it) ← step it
      assignTarget fuel env target dflt lRef x
      assignElems fuel env rest it
    | .spread target =>
      let lRef ← if target.isPattern then pure none else some <$> evalRef fuel env target
      let vals ← match it with
        | some s => iterRest (callFunction fuel) s
        | none => pure []
      assignTarget fuel env target none lRef (.object (← allocArray vals))
termination_by structural fuel => fuel

/-- PropertyDestructuringAssignmentEvaluation (§13.15.5.3), KeyedDestructuringAssignmentEvaluation
(§13.15.5.6) and RestDestructuringAssignmentEvaluation (§13.15.5.4) of the properties of an
object assignment pattern, with the keys destructured so far. -/
def assignProps : Nat → EnvLoc → List PropDef → Value → List JSString → M Unit
  | 0, _, _, _, _ => throw .outOfFuel
  | _ + 1, _, [], _, _ => pure ()
  | fuel + 1, env, p :: rest, v, excluded => do
    match p with
    | .init key e =>
      let name ← evalPropName fuel env key
      let (target, dflt) := e.splitDefault
      let lRef ← if target.isPattern then pure none else some <$> evalRef fuel env target
      let x ← getV (callFunction fuel) v name
      assignTarget fuel env target dflt lRef x
      assignProps fuel env rest v (excluded ++ [name])
    | .spread target =>
      let lRef ← evalRef fuel env target
      let restObj ← allocOrdinary
      copyDataProperties (callFunction fuel) restObj v excluded
      putRef fuel env lRef (.object restObj)
    | .method .. => unsupported "a method in an assignment pattern"
termination_by structural fuel => fuel

/-- The end of AssignmentElement and KeyedDestructuringAssignmentEvaluation (§13.15.5.5,
§13.15.5.6, steps 3 to 6): the default value when the value is undefined, then PutValue on the
target's reference evaluated before, or the nested pattern's destructuring. -/
def assignTarget : Nat → EnvLoc → Expr → Option Expr → Option Ref → Value → M Unit
  | 0, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, target, dflt, lRef, x => do
    let v ← match dflt, x with
      | some d, .undefined =>
        match target with
        | .ident name => evalNamed fuel env d (ofString name)
        | _ => evalExpr fuel env d
      | _, _ => pure x
    match lRef with
    | some r => putRef fuel env r v
    | none => destructure fuel env target v
termination_by structural fuel => fuel

/-- BindingInitialization and IteratorBindingInitialization (§8.6.2, §8.6.3), and destructuring
assignment for patterns of names (§13.15.5). -/
def bindPattern : Nat → EnvLoc → BindMode → Pattern → Value → M Unit
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, mode, p, v =>
    match p with
    | .ident x =>
      match mode with
      | .init => initializeBinding env x v
      | .assign => setBinding env x v
    | .default p dflt => do
      let v ← if v matches .undefined then evalNamed fuel env dflt p.name else pure v
      bindPattern fuel env mode p v
    | .array elems rest => do
      let mut it ← getIterator v
      let mut done := false
      for el in elems do
        let x ← if done then pure .undefined else do
          match ← iterNext (callFunction fuel) it with
          | some (x, it') => it := it'; pure x
          | none => done := true; pure .undefined
        if let some q := el then bindPattern fuel env mode q x
      if let some r := rest then
        let vals ← if done then pure [] else iterRest (callFunction fuel) it
        bindPattern fuel env mode r (.object (← allocArray vals))
    | .object props rest => do
      if v matches .undefined | .null then
        throwError .type s!"Cannot destructure {describe v}"
      let mut used := []
      for (key, q) in props do
        let k ← evalPropName fuel env key
        used := used ++ [k]
        bindPattern fuel env mode q (← getV (callFunction fuel) v k)
      if let some r := rest then
        let target ← allocOrdinary
        copyDataProperties (callFunction fuel) target v used
        bindPattern fuel env mode (.ident r) (.object target)
termination_by structural fuel => fuel

/-- The evaluation of a statement (§14). -/
def evalStmt : Nat → EnvLoc → Stmt → M Completion
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, s => evalLabeled fuel env [] s
termination_by structural fuel => fuel

/-- LabelledEvaluation (§14.13.4): a statement with the labels that directly precede it, which
`continue` may target if it is a loop. -/
def evalLabeled : Nat → EnvLoc → List String → Stmt → M Completion
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, s =>
    match s with
    | .labeled l body => do
      match ← evalLabeled fuel env (labels ++ [l]) body with
      | .brk (some l') => pure (if l' = l then .normal else .brk (some l'))
      | c => pure c
    | .expr e => do let _ ← evalExpr fuel env e; pure .normal
    | .decl kind decls => do evalDecls fuel env kind decls; pure .normal
    | .funDecl _ _ | .empty => pure .normal
    | .classDecl x c => do
      -- BindingClassDeclarationEvaluation (§15.7.15).
      initializeBinding env x (← evalClass fuel env (some x) (ofString x) c)
      pure .normal
    | .block body => do
      let benv ← allocEnv { outer := some env }
      instantiateLexical benv body
      evalStmts fuel benv body
    | .if test cons alt => do
      if toBoolean (← evalExpr fuel env test) then evalStmt fuel env cons
      else match alt with
        | some a => evalStmt fuel env a
        | none => pure .normal
    | .while test body => evalWhile fuel env labels test body
    | .doWhile body test => evalDoWhile fuel env labels body test
    | .for init test update body => do
      match init with
      | some (.decl .var decls) =>
        evalDecls fuel env .var decls
        evalFor fuel env labels [] test update body
      | some (.decl kind decls) =>
        -- ForLoopEvaluation (§14.7.4.2): the declarations get their own environment, copied
        -- for each iteration when they are `let`.
        let loopEnv ← allocEnv { outer := some env }
        let names := decls.flatMap (·.1.boundNames)
        for x in names do declare loopEnv x (kind = .let) none
        evalDecls fuel loopEnv kind decls
        evalFor fuel loopEnv labels (if kind = .let then names else []) test update body
      | some (.expr e) => do
        let _ ← evalExpr fuel env e
        evalFor fuel env labels [] test update body
      | none => evalFor fuel env labels [] test update body
    | .forOf kind target iterable body => do
      -- ForIn/OfHeadEvaluation (§14.7.5.6): the iterable is evaluated with the loop's names in
      -- their temporal dead zone.
      let names := target.boundNames
      let headEnv ← if kind matches some .let | some .const then do
          let tdz ← allocEnv { outer := some env }
          for x in names do declare tdz x true none
          pure tdz
        else pure env
      let it ← getIterator (← evalExpr fuel headEnv iterable)
      evalForOf fuel env labels kind target it body
    | .return arg => do
      match arg with
      | some e => pure (.ret (← evalExpr fuel env e))
      | none => pure (.ret .undefined)
    | .break label => pure (.brk label)
    | .continue label => pure (.cont label)
    | .throw arg => do throw (.throw (← evalExpr fuel env arg))
    | .try block handler finalizer => do
      let r ← tryCatch (do pure (Except.ok (← evalBlock fuel env block))) fun
        | .throw v => pure (Except.error v)
        | a => throw a
      let r ← match r, handler with
        | .error v, some (param, hbody) =>
          tryCatch (do pure (Except.ok (← evalCatch fuel env param hbody v))) fun
            | .throw v => pure (Except.error v)
            | a => throw a
        | r, _ => pure r
      match finalizer with
      | none => match r with
        | .ok c => pure c
        | .error v => throw (.throw v)
      | some fbody =>
        match ← evalBlock fuel env fbody with
        | .normal => match r with
          | .ok c => pure c
          | .error v => throw (.throw v)
        | c => pure c
    | .switch disc cases => do
      let v ← evalExpr fuel env disc
      let benv ← allocEnv { outer := some env }
      instantiateLexical benv (cases.flatMap fun (c : Option Expr × List Stmt) => c.2)
      exitBreakable <$> evalSwitch fuel benv v cases
termination_by structural fuel => fuel

/-- A block's statements in a new declarative environment (§14.2.2). -/
def evalBlock : Nat → EnvLoc → List Stmt → M Completion
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, env, body => do
    let benv ← allocEnv { outer := some env }
    instantiateLexical benv body
    evalStmts fuel benv body
termination_by structural fuel => fuel

/-- A `catch` clause with the thrown value (CatchClauseEvaluation, §14.15.2). -/
def evalCatch : Nat → EnvLoc → Option Pattern → List Stmt → Value → M Completion
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, param, body, v => do
    let cenv ← allocEnv { outer := some env }
    if let some p := param then
      for x in p.boundNames do declare cenv x true none
      bindPattern fuel cenv .init p v
    evalBlock fuel cenv body
termination_by structural fuel => fuel

/-- The declarations of a `var`, `let` or `const` statement (§14.3.1.2, §14.3.2.1). -/
def evalDecls : Nat → EnvLoc → DeclKind → List (Pattern × Option Expr) → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, [] => pure ()
  | fuel + 1, env, kind, (p, init) :: rest => do
    let mode := if kind = .var then BindMode.assign else .init
    match init with
    | some e => bindPattern fuel env mode p (← evalNamed fuel env e p.name)
    | none => if kind ≠ .var then bindPattern fuel env mode p .undefined
    evalDecls fuel env kind rest
termination_by structural fuel => fuel

/-- A statement list (§14.2.2): the first completion other than normal ends it. -/
def evalStmts : Nat → EnvLoc → List Stmt → M Completion
  | 0, _, _ => throw .outOfFuel
  | _ + 1, _, [] => pure .normal
  | fuel + 1, env, s :: rest => do
    match ← evalStmt fuel env s with
    | .normal => evalStmts fuel env rest
    | c => pure c
termination_by structural fuel => fuel

/-- `while` (§14.7.3.2). -/
def evalWhile : Nat → EnvLoc → List String → Expr → Stmt → M Completion
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, test, body => do
    if !toBoolean (← evalExpr fuel env test) then return .normal
    let c ← evalStmt fuel env body
    if !loopContinues c labels then return exitBreakable c
    evalWhile fuel env labels test body
termination_by structural fuel => fuel

/-- `do … while` (§14.7.2.2). -/
def evalDoWhile : Nat → EnvLoc → List String → Stmt → Expr → M Completion
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, body, test => do
    let c ← evalStmt fuel env body
    if !loopContinues c labels then return exitBreakable c
    if !toBoolean (← evalExpr fuel env test) then return .normal
    evalDoWhile fuel env labels body test
termination_by structural fuel => fuel

/-- CreatePerIterationEnvironment (§14.7.4.4) followed by ForBodyEvaluation (§14.7.4.3). -/
def evalFor : Nat → EnvLoc → List String → List String → Option Expr → Option Expr → Stmt →
    M Completion
  | 0, _, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, perIteration, test, update, body => do
    let env ← perIterationEnv env perIteration
    forBody fuel env labels perIteration test update body
termination_by structural fuel => fuel

/-- One iteration of ForBodyEvaluation (§14.7.4.3), in the iteration's environment. -/
def forBody : Nat → EnvLoc → List String → List String → Option Expr → Option Expr → Stmt →
    M Completion
  | 0, _, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, perIteration, test, update, body => do
    if let some t := test then
      if !toBoolean (← evalExpr fuel env t) then return .normal
    let c ← evalStmt fuel env body
    if !loopContinues c labels then return exitBreakable c
    let env ← perIterationEnv env perIteration
    if let some u := update then
      let _ ← evalExpr fuel env u
    forBody fuel env labels perIteration test update body
termination_by structural fuel => fuel

/-- ForIn/OfBodyEvaluation (§14.7.5.7) for an iterator of the subset, which has no `return`
method to close. -/
def evalForOf : Nat → EnvLoc → List String → Option DeclKind → Pattern → IterState → Stmt →
    M Completion
  | 0, _, _, _, _, _, _ => throw .outOfFuel
  | fuel + 1, env, labels, kind, target, it, body => do
    let some (v, it) ← iterNext (callFunction fuel) it | return .normal
    let ienv ← match kind with
      | some .let | some .const => do
        let ienv ← allocEnv { outer := some env }
        for x in target.boundNames do declare ienv x (kind = some .let) none
        bindPattern fuel ienv .init target v
        pure ienv
      | _ => do
        bindPattern fuel env .assign target v
        pure env
    let c ← evalStmt fuel ienv body
    if !loopContinues c labels then return exitBreakable c
    evalForOf fuel env labels kind target it body
termination_by structural fuel => fuel

/-- CaseBlockEvaluation (§14.12.2): the clauses before the default clause are tried first, then
those after it, then the default clause, falling through from the selected clause. -/
def evalSwitch : Nat → EnvLoc → Value → List (Option Expr × List Stmt) → M Completion
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, env, v, cases => do
    let i? ← selectCase fuel env v cases
    let start := match i? with
      | some i => some i
      | none => cases.findIdx? fun (c : Option Expr × List Stmt) => c.1.isNone
    match start with
    | none => pure .normal
    | some i => evalStmts fuel env ((cases.drop i).flatMap fun (c : Option Expr × List Stmt) => c.2)
termination_by structural fuel => fuel

/-- The index of the first case clause whose test strictly equals `v`, evaluating the tests in
order and skipping the default clause (CaseClauseIsSelected, §14.12.3). -/
def selectCase : Nat → EnvLoc → Value → List (Option Expr × List Stmt) → M (Option Nat)
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, [] => pure none
  | fuel + 1, env, v, (test, _) :: rest => do
    match test with
    | some t =>
      if isStrictlyEqual v (← evalExpr fuel env t) then return some 0
      pure ((· + 1) <$> (← selectCase fuel env v rest))
    | none => pure ((· + 1) <$> (← selectCase fuel env v rest))
termination_by structural fuel => fuel

end

/-- A module (§16.2.1.6.4, §16.2.1.6.5): instantiates its declarations in a new module
environment, evaluates its body, and returns the environment. -/
def evalModule (fuel : Nat) (m : Module) : M EnvLoc := do
  let thisBinding : ThisBinding := { value := some .undefined, functionObject := none, newTarget := .undefined }
  let menv ← allocEnv { outer := some (← get).globalEnv, thisBinding := some thisBinding }
  for x in varNames m.body do declare menv x true (some .undefined)
  instantiateLexical menv m.body
  match ← evalStmts fuel menv m.body with
  | .normal => pure menv
  | _ => unsupported "a module body that completes abruptly"

end JS
