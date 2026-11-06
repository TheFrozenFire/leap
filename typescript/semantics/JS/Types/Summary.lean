import JS.Syntax

/-!
# Syntactic summaries

What the typing rules need to know about a piece of syntax without typing it: the names it
mentions and assigns, whether it calls functions, what the functions created in it mention and
assign, and which `break` and `continue` statements escape it.
-/

namespace JS.Types

/-- A syntactic summary. Names in `reads` and `assigned` are those of the code itself; those in
`inner` and `innerAssigned` are those of the functions created in it, which may run at any later
call. -/
structure Summary where
  reads : List String := []
  assigned : List String := []
  calls : Bool := false
  inner : List String := []
  innerAssigned : List String := []
  deriving Inhabited

instance : Append Summary :=
  ⟨fun a b => ⟨a.reads ++ b.reads, a.assigned ++ b.assigned, a.calls || b.calls,
    a.inner ++ b.inner, a.innerAssigned ++ b.innerAssigned⟩⟩

/-- The summary of a function's code, as seen from where the function is created. -/
def Summary.closure (s : Summary) : Summary :=
  { inner := s.reads ++ s.assigned ++ s.inner, innerAssigned := s.assigned ++ s.innerAssigned }

end JS.Types

namespace JS

open Types

mutual

def Expr.summary : Expr → Summary
  | .template _ subs => Expr.summaries subs
  | .ident x => { reads := [x] }
  | .array elems => ArrayElem.summaries elems
  | .object props => PropDef.summaries props
  | .function f => f.summary.closure
  | .unary _ e => e.summary
  | .binary _ a b | .logical _ a b | .seq a b | .index a b => a.summary ++ b.summary
  | .cond a b c => a.summary ++ b.summary ++ c.summary
  | .assign _ t v => t.targetSummary ++ v.summary
  | .update _ _ t => t.targetSummary
  | .member o _ => o.summary
  | .call f args | .new f args => f.summary ++ ArrayElem.summaries args ++ { calls := true }
  | _ => {}

/-- The summary of an assignment target: an assigned name, or a property reference. -/
def Expr.targetSummary : Expr → Summary
  | .ident x => { reads := [x], assigned := [x] }
  | e => e.summary

def Expr.summaries : List Expr → Summary
  | [] => {}
  | e :: es => e.summary ++ Expr.summaries es

def ArrayElem.summaries : List ArrayElem → Summary
  | [] => {}
  | .expr e :: es | .spread e :: es => e.summary ++ ArrayElem.summaries es
  | .hole :: es => ArrayElem.summaries es

def PropDef.summaries : List PropDef → Summary
  | [] => {}
  | .init k v :: ps => k.summary ++ v.summary ++ PropDef.summaries ps
  | .method _ k f :: ps => k.summary ++ f.summary.closure ++ PropDef.summaries ps
  | .spread e :: ps => e.summary ++ PropDef.summaries ps

def PropName.summary : PropName → Summary
  | .lit _ => {}
  | .computed e => e.summary

def Pattern.summary : Pattern → Summary
  | .ident x => { reads := [x] }
  | .array elems rest => Pattern.optSummaries elems ++ Pattern.optSummary rest
  | .object props _ => Pattern.propSummaries props
  | .default p d => p.summary ++ d.summary

def Pattern.optSummary : Option Pattern → Summary
  | none => {}
  | some p => p.summary

def Pattern.optSummaries : List (Option Pattern) → Summary
  | [] => {}
  | p :: ps => Pattern.optSummary p ++ Pattern.optSummaries ps

def Pattern.summaries : List Pattern → Summary
  | [] => {}
  | p :: ps => p.summary ++ Pattern.summaries ps

def Pattern.propSummaries : List (PropName × Pattern) → Summary
  | [] => {}
  | (k, p) :: ps => k.summary ++ p.summary ++ Pattern.propSummaries ps

/-- The summary of a function's parameters and body, as code that runs when it is called. -/
def Function.summary : Function → Summary
  | .mk _ params rest body _ => Pattern.summaries params ++ Pattern.optSummary rest ++ Stmt.summaries body

def Stmt.summary : Stmt → Summary
  | .expr e | .throw e => e.summary
  | .decl _ decls => Stmt.declSummaries decls
  | .funDecl _ f => f.summary.closure
  | .block body => Stmt.summaries body
  | .if t c a => t.summary ++ c.summary ++ Stmt.optSummary a
  | .while t b => t.summary ++ b.summary
  | .doWhile b t => b.summary ++ t.summary
  | .for init t u b => ForInit.optSummary init ++ Expr.optSummary t ++ Expr.optSummary u ++ b.summary
  | .forOf _ p e b => p.summary ++ e.summary ++ b.summary
  | .return e => Expr.optSummary e
  | .try b h f => Stmt.summaries b ++ Stmt.handlerSummary h ++ Stmt.optSummaries f
  | .labeled _ b => b.summary
  | .switch d cases => d.summary ++ Stmt.caseSummaries cases
  | _ => {}

def Stmt.optSummary : Option Stmt → Summary
  | none => {}
  | some s => s.summary

def Stmt.summaries : List Stmt → Summary
  | [] => {}
  | s :: ss => s.summary ++ Stmt.summaries ss

def Stmt.optSummaries : Option (List Stmt) → Summary
  | none => {}
  | some ss => Stmt.summaries ss

def Stmt.handlerSummary : Option (Option Pattern × List Stmt) → Summary
  | none => {}
  | some (p, ss) => Pattern.optSummary p ++ Stmt.summaries ss

def Stmt.declSummaries : List (Pattern × Option Expr) → Summary
  | [] => {}
  | (p, e) :: ds => p.summary ++ Expr.optSummary e ++ Stmt.declSummaries ds

def Stmt.caseSummaries : List (Option Expr × List Stmt) → Summary
  | [] => {}
  | (t, ss) :: cs => Expr.optSummary t ++ Stmt.summaries ss ++ Stmt.caseSummaries cs

def Expr.optSummary : Option Expr → Summary
  | none => {}
  | some e => e.summary

def ForInit.optSummary : Option ForInit → Summary
  | none => {}
  | some (.decl _ decls) => Stmt.declSummaries decls
  | some (.expr e) => e.summary

end

/-! ## Bound names -/

mutual

/-- The names a pattern binds (BoundNames, §8.2.1). -/
def Pattern.names : Pattern → List String
  | .ident x => [x]
  | .array elems rest => Pattern.optNames elems ++ Pattern.restNames rest
  | .object props rest => Pattern.propNames props ++ rest.toList
  | .default p _ => p.names

def Pattern.restNames : Option Pattern → List String
  | none => []
  | some p => p.names

def Pattern.optNames : List (Option Pattern) → List String
  | [] => []
  | p :: ps => Pattern.restNames p ++ Pattern.optNames ps

def Pattern.propNames : List (PropName × Pattern) → List String
  | [] => []
  | (_, p) :: ps => p.names ++ Pattern.propNames ps

end

def Pattern.listNames : List Pattern → List String
  | [] => []
  | p :: ps => p.names ++ Pattern.listNames ps

/-- The names a declaration list binds. -/
def declNames (decls : List (Pattern × Option Expr)) : List String :=
  Pattern.listNames (decls.map (·.1))

/-- The `let` and `const` names directly in a statement list, with whether each is mutable,
and its function declarations. -/
def scopeNames (body : List Stmt) : List (String × Bool) :=
  body.flatMap fun
    | .decl .let decls => (declNames decls).map (·, true)
    | .decl .const decls => (declNames decls).map (·, false)
    | .funDecl x _ => [(x, false)]
    | _ => []

/-! ## Escaping jumps -/

/-- A `break` (`true`) or `continue` (`false`) with its label. -/
abbrev JumpRef := Bool × Option String

mutual

/-- The `break` and `continue` statements that escape a statement: those not caught by an
enclosing loop, switch or label within it, and not inside nested functions. -/
def Stmt.escapes : Stmt → List JumpRef
  | .break l => [(true, l)]
  | .continue l => [(false, l)]
  | .block body => Stmt.escapesList body
  | .if _ c a => c.escapes ++ Stmt.escapesOpt a
  | .while _ b | .doWhile b _ | .for _ _ _ b | .forOf _ _ _ b =>
    b.escapes.filter fun (_, l) => l.isSome
  | .try b h f => Stmt.escapesList b ++ Stmt.escapesHandler h ++ Stmt.escapesFinally f
  | .labeled l b => b.escapes.filter fun (_, l') => l' != some l
  | .switch _ cases => (Stmt.escapesCases cases).filter fun (brk, l) => !(brk && l.isNone)
  | _ => []

def Stmt.escapesOpt : Option Stmt → List JumpRef
  | none => []
  | some s => s.escapes

def Stmt.escapesList : List Stmt → List JumpRef
  | [] => []
  | s :: ss => s.escapes ++ Stmt.escapesList ss

def Stmt.escapesHandler : Option (Option Pattern × List Stmt) → List JumpRef
  | none => []
  | some (_, ss) => Stmt.escapesList ss

def Stmt.escapesFinally : Option (List Stmt) → List JumpRef
  | none => []
  | some ss => Stmt.escapesList ss

def Stmt.escapesCases : List (Option Expr × List Stmt) → List JumpRef
  | [] => []
  | (_, ss) :: cs => Stmt.escapesList ss ++ Stmt.escapesCases cs

end

/-- Whether a loop body has an unlabeled `break`, which ends the loop. -/
def breaksLoop (body : Stmt) : Bool :=
  body.escapes.any fun (brk, l) => brk && l.isNone

/-- Whether a loop body has a `continue` of the loop with the given labels. -/
def continuesLoop (labels : List String) (body : Stmt) : Bool :=
  body.escapes.any fun (brk, l) => !brk && (l.isNone || l.any labels.contains)

end JS
