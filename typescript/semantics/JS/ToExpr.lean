import Lean
import JS.Syntax

namespace JS

deriving instance Lean.ToExpr for Number
deriving instance Lean.ToExpr for JSString
deriving instance Lean.ToExpr for UnaryOp
deriving instance Lean.ToExpr for BinaryOp
deriving instance Lean.ToExpr for LogicalOp
deriving instance Lean.ToExpr for DeclKind
deriving instance Lean.ToExpr for FunctionKind
deriving instance Lean.ToExpr for MethodKind
deriving instance Lean.ToExpr for Expr, ChainLink, ArrayElem, PropDef, PropName, Class, ClassElem,
  Pattern, Function, Stmt, ForInit
deriving instance Lean.ToExpr for Module

end JS
