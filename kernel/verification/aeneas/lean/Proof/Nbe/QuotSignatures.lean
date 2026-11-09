import Proof.Nbe.ValueTypeAgreement
import Proof.Inductive.Syntax

open Aeneas Aeneas.Std Kernel.Proof.Spec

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

/-- The current-world result-typing consequence of the four primitive quotient signatures. The actual signature check is `quotient::check_quotient_type`: `builtins::validate` checks the reserved declaration kind. Its comparison against `quotientExpectedType` belongs to the checking source, since `Input.commit` rewinds generated syntax. This contract requires no surviving handle for that temporary expected term. -/
structure QuotSignatures (W : World) : Prop where
  /-- An actual lift/ind step on a string-expansion exposure path types its representative application and remaining eliminations at the eliminator's declared result. -/
  steps : ∀ frame handle levels tag eliminations result expected,
    StringExposurePrefix W frame (.neutral (.const handle levels tag) eliminations) →
    (tag = .QuotLift ∨ tag = .QuotInd) →
    Derives W frame (.step (.neutral (.const handle levels tag) eliminations) result) →
    VTypeD W frame .full (.neutral (.const handle levels tag) eliminations) expected →
    FullValueTypeAgreement W frame result expected

end Kernel.Proof.Nbe
