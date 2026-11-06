import Lean
import JS.Syntax

namespace JS

deriving instance Lean.ToExpr for Number
deriving instance Lean.ToExpr for JSString
deriving instance Lean.ToExpr for UnaryOp
deriving instance Lean.ToExpr for BinaryOp
deriving instance Lean.ToExpr for LogicalOp
deriving instance Lean.ToExpr for DeclKind
deriving instance Lean.ToExpr for Expr, ArrayElem, PropDef, PropName, Pattern, Function, Stmt, ForInit
deriving instance Lean.ToExpr for Module

end JS
