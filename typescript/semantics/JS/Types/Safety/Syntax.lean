import JS.Syntax

/-!
# The fragment

The programs the safety proofs cover: expressions, statements and functions whose every part is
of a kind the proofs handle.
-/

namespace JS

/-- Whether a pattern is a name. -/
@[simp] def Pattern.isIdent : Pattern → Bool
  | .ident _ => true
  | _ => false

mutual

/-- An expression of the fragment. -/
def Expr.inFragment : Expr → Bool
  | .num _ | .str _ | .bool _ | .null | .undefined | .ident _ | .this => true
  | .unary _ e | .member e _ => e.inFragment
  | .binary _ a b | .logical _ a b | .seq a b => a.inFragment && b.inFragment
  | .cond a b c => a.inFragment && b.inFragment && c.inFragment
  | .assign _ (.ident _) v => v.inFragment
  | .update _ _ (.ident _) => true
  | _ => false

/-- A function of the fragment: an ordinary or arrow function with named parameters and no rest
parameter. -/
def Function.inFragment : Function → Bool
  | .mk _ params rest body kind =>
    (kind == .normal || kind == .arrow) && params.all Pattern.isIdent && rest.isNone &&
      Stmt.listInFragment body

/-- A statement of the fragment. -/
def Stmt.inFragment : Stmt → Bool
  | .expr e | .throw e => e.inFragment
  | .decl .let ds | .decl .const ds => ds.all fun d => d.1.isIdent && d.2.all Expr.inFragment
  | .empty | .break _ | .continue _ | .return none => true
  | .return (some e) => e.inFragment
  | .block body => Stmt.listInFragment body
  | .if c a b => c.inFragment && a.inFragment && Stmt.optInFragment b
  | .while c b => c.inFragment && b.inFragment
  | .labeled _ b => b.inFragment
  | _ => false

def Stmt.listInFragment : List Stmt → Bool
  | [] => true
  | s :: ss => s.inFragment && Stmt.listInFragment ss

def Stmt.optInFragment : Option Stmt → Bool
  | none => true
  | some s => s.inFragment

end

end JS
