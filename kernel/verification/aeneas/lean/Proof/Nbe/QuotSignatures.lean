import Proof.Inductive.Syntax

namespace Kernel.Proof.Nbe

open ConLeche (Expr Level)
open Inductive (Local bindPi apps)

private def quotientTypeAt (kind : String) (u v : Level) : Option Expr :=
  let prop : Expr := .sort .zero
  let alpha : Local := ⟨0, .sort u⟩
  let a : Local := ⟨1, alpha.expr⟩
  let b : Local := ⟨2, alpha.expr⟩
  let relation : Local := ⟨3, bindPi [a, b] prop⟩
  let quot : Expr := .const (ConLeche.Name.ofLeanName ``Quot) [u]
  let quotient := apps quot [alpha.expr, relation.expr]
  match kind with
  | "type" => some (bindPi [alpha, relation] (.sort u))
  | "ctor" => some (bindPi [alpha, relation, a] quotient)
  | "lift" =>
    let beta : Local := ⟨4, .sort v⟩
    let function : Local := ⟨5, bindPi [a] beta.expr⟩
    let related : Local := ⟨6, apps relation.expr [a.expr, b.expr]⟩
    let equality := apps (.const ConLeche.eqName [v])
      [beta.expr, .app function.expr a.expr, .app function.expr b.expr]
    let respects : Local := ⟨7, bindPi [a, b, related] equality⟩
    let major : Local := ⟨8, quotient⟩
    some (bindPi [alpha, relation, beta, function, respects, major] beta.expr)
  | "ind" =>
    let major : Local := ⟨8, quotient⟩
    let beta : Local := ⟨4, bindPi [major] prop⟩
    let constructor := apps (.const (ConLeche.Name.ofLeanName ``Quot.mk) [u])
      [alpha.expr, relation.expr, a.expr]
    let proof : Local := ⟨5, bindPi [a] (.app beta.expr constructor)⟩
    some (bindPi [alpha, relation, beta, proof, major] (.app beta.expr major.expr))
  | _ => none

/-- The four primitive quotient signatures built by `quotient::check_quotient_type`, with the declaration's own formal universe names and exact universe arity. -/
def quotientExpectedType (kind : String) (parameters : List ConLeche.Name) : Option Expr :=
  match parameters with
  | [u] => if kind = "lift" then none else quotientTypeAt kind (.param u) .zero
  | [u, v] => if kind = "lift" then quotientTypeAt kind (.param u) (.param v) else none
  | _ => none

end Kernel.Proof.Nbe
