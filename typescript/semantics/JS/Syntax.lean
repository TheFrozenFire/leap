import JS.Number
import JS.String

/-!
# Abstract syntax

The abstract syntax of the supported subset of JavaScript: an ECMAScript module body in strict
mode, which is what a TypeScript module is once its types are erased. A frontend produces this
syntax from source text; literals arrive already evaluated (a numeric literal as its Number, a
string literal as its code units), so the semantics never parses.

Names in the syntax are the spec's productions where one corresponds (ECMA-262, §13 to §16).
-/

namespace JS

/-- Unary operators (§13.5). `delete` is not in the subset. -/
inductive UnaryOp where
  | neg      -- `-`
  | plus     -- `+`
  | not      -- `!`
  | bitNot   -- `~`
  | typeof   -- `typeof`
  | void     -- `void`
  deriving DecidableEq, Repr, Inhabited

/-- Binary operators other than the short-circuiting ones (§13.6 to §13.12). -/
inductive BinaryOp where
  | add | sub | mul | div | rem | exp
  | lt | gt | le | ge
  | strictEq | strictNe | looseEq | looseNe
  | bitAnd | bitOr | bitXor | shl | sar | shr
  | instanceof | «in»
  deriving DecidableEq, Repr, Inhabited

/-- Short-circuiting operators (§13.13). -/
inductive LogicalOp where
  | and      -- `&&`
  | or       -- `||`
  | nullish  -- `??`
  deriving DecidableEq, Repr, Inhabited

/-- How a declaration binds (§14.3). -/
inductive DeclKind where
  | «var» | «let» | «const»
  deriving DecidableEq, Repr, Inhabited

mutual

/-- Expressions (§13). -/
inductive Expr where
  | num (n : Number)
  | str (s : JSString)
  | bool (b : Bool)
  | null
  | undefined
  /-- `` `a${x}b` ``: the cooked strings, one more than the substitutions (§13.2.8). -/
  | template (strings : List JSString) (subs : List Expr)
  | ident (name : String)
  | this
  | array (elems : List ArrayElem)
  | object (props : List PropDef)
  /-- A function or arrow function expression. -/
  | function (f : Function)
  | unary (op : UnaryOp) (arg : Expr)
  | binary (op : BinaryOp) (lhs rhs : Expr)
  | logical (op : LogicalOp) (lhs rhs : Expr)
  | cond (test cons alt : Expr)
  /-- `target = value`, or `target op= value` when `op` is given (§13.15). Logical assignment
  operators are not in the subset. -/
  | assign (op : Option BinaryOp) (target : Expr) (value : Expr)
  /-- `++x`, `x++`, `--x`, `x--` (§13.4). -/
  | update (increment : Bool) (pre : Bool) (target : Expr)
  /-- `obj.name` -/
  | member (obj : Expr) (name : String)
  /-- `obj[key]` -/
  | index (obj : Expr) (key : Expr)
  | call (callee : Expr) (args : List ArrayElem)
  | new (callee : Expr) (args : List ArrayElem)
  /-- The comma operator. -/
  | seq (first second : Expr)

/-- An element of an array literal or an argument list: an expression, a spread, or a hole
(holes only in array literals). -/
inductive ArrayElem where
  | expr (e : Expr)
  | spread (e : Expr)
  | hole

/-- A property definition in an object literal (§13.2.5). -/
inductive PropDef where
  | init (key : PropName) (value : Expr)
  | spread (e : Expr)

/-- A property name in an object literal or a class: a literal name or a computed one. -/
inductive PropName where
  | lit (name : JSString)
  | computed (e : Expr)

/-- Binding patterns (§14.3.3), with default values. -/
inductive Pattern where
  | ident (name : String)
  | array (elems : List (Option Pattern)) (rest : Option Pattern)
  | object (props : List (PropName × Pattern)) (rest : Option String)
  /-- `pattern = default` -/
  | default (p : Pattern) (dflt : Expr)

/-- A function: its parameters, an optional rest parameter, and its body. An arrow function with
an expression body has the body `[.return (some e)]`. -/
inductive Function where
  | mk (name : Option String) (params : List Pattern) (rest : Option Pattern)
      (body : List Stmt) (arrow : Bool)

/-- Statements and declarations (§14). -/
inductive Stmt where
  | expr (e : Expr)
  | decl (kind : DeclKind) (decls : List (Pattern × Option Expr))
  | funDecl (name : String) (f : Function)
  | block (body : List Stmt)
  | empty
  | «if» (test : Expr) (cons : Stmt) (alt : Option Stmt)
  | «while» (test : Expr) (body : Stmt)
  | doWhile (body : Stmt) (test : Expr)
  /-- `for (init; test; update) body`; a `let` or `const` initializer is a declaration. -/
  | «for» (init : Option ForInit) (test : Option Expr) (update : Option Expr) (body : Stmt)
  /-- `for (kind pattern of iterable) body`, or with an assignment target when `kind` is
  `none`. -/
  | forOf (kind : Option DeclKind) (target : Pattern) (iterable : Expr) (body : Stmt)
  | «return» (arg : Option Expr)
  | «break» (label : Option String)
  | «continue» (label : Option String)
  | throw (arg : Expr)
  /-- `try block catch (param) handler finally finalizer` -/
  | «try» (block : List Stmt) (handler : Option (Option Pattern × List Stmt))
      (finalizer : Option (List Stmt))
  | labeled (label : String) (body : Stmt)
  /-- `switch (disc) { case e: ... default: ... }`; the default clause has no test. -/
  | switch (disc : Expr) (cases : List (Option Expr × List Stmt))

/-- The initializer of a `for` statement. -/
inductive ForInit where
  | decl (kind : DeclKind) (decls : List (Pattern × Option Expr))
  | expr (e : Expr)

end

/-- A module: its body, and the names it exports with the local names they denote. Imports are
not in the subset. -/
structure Module where
  body : List Stmt
  exports : List (String × String)

instance : Inhabited Expr := ⟨.undefined⟩
instance : Inhabited Stmt := ⟨.empty⟩
instance : Inhabited Pattern := ⟨.ident ""⟩
instance : Inhabited Function := ⟨.mk none [] none [] false⟩

end JS
