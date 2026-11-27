import LeapMeta

open Lean IR

private def exampleDecl (swap : Bool) (dependency := false) (check := true) : IR.Decl := Id.run do
  let params : Array Param := #[⟨⟨1⟩, false, .tobject⟩, ⟨⟨2⟩, false, .tobject⟩]
  let a : Arg := .var ⟨3⟩
  let b : Arg := .var ⟨4⟩
  let p : Param := ⟨⟨5⟩, false, .usize⟩
  let q : Param := ⟨⟨6⟩, false, .usize⟩
  let mut joinParams := if swap then #[q, p] else #[p, q]
  let mut jumpArgs := if swap then #[b, a] else #[a, b]
  let mut callArgs := #[.var p.x, .var q.x]
  if dependency then
    joinParams := joinParams.push ⟨⟨9⟩, false, .usize⟩
    jumpArgs := jumpArgs.push (.var ⟨8⟩)
    callArgs := callArgs.push (.var ⟨9⟩)
  let result := FnBody.vdecl ⟨10⟩ .usize (.fap `combine callArgs) (.ret (.var ⟨10⟩))
  let castA (k : FnBody) := FnBody.vdecl ⟨3⟩ .usize (.unbox ⟨1⟩) (.dec ⟨1⟩ 1 check false k)
  let castB (k : FnBody) := FnBody.vdecl ⟨4⟩ .usize (.unbox ⟨2⟩) (.dec ⟨2⟩ 1 true false k)
  let inspect (k : FnBody) :=
    if dependency then FnBody.vdecl ⟨8⟩ .usize (.fap `inspect #[a]) k else k
  let jump := FnBody.jmp ⟨7⟩ jumpArgs
  let body := if swap then castB (castA (inspect jump)) else castA (inspect (castB jump))
  return .fdecl `test params .usize (.jdecl ⟨7⟩ joinParams result body) {}

private def canonicalBody (d : IR.Decl) : FnBody :=
  match Leap.canonIRDecl d with
  | .fdecl _ _ _ b _ => b
  | .extern .. => panic! "expected a function body"

run_meta do
  unless canonicalBody (exampleDecl false) == canonicalBody (exampleDecl true) do
    throwError "permuting a jump and its independent casts changed canonical IR"
  if canonicalBody (exampleDecl false true) == canonicalBody (exampleDecl true true) then
    throwError "a cast moved across an operation depending on another cast"
  if canonicalBody (exampleDecl false) == canonicalBody (exampleDecl true false false) then
    throwError "a changed ownership check compared equal"

private def tiedDecl (swap : Bool) (onlyLast := false) : IR.Decl :=
  let params : Array Param := #[⟨⟨1⟩, false, .tobject⟩, ⟨⟨2⟩, false, .tobject⟩, ⟨⟨3⟩, false, .uint8⟩]
  let p : Param := ⟨⟨4⟩, false, .tobject⟩
  let q : Param := ⟨⟨5⟩, false, .tobject⟩
  let j : JoinPointId := ⟨6⟩
  let a : Arg := .var ⟨1⟩
  let b : Arg := .var ⟨2⟩
  let jump (swapped : Bool) : FnBody := .jmp j (if swapped then #[b, a] else #[a, b])
  let sameArgs := FnBody.inc ⟨1⟩ 1 true false (.dec ⟨2⟩ 1 true false (.jmp j #[a, a]))
  let body := FnBody.case `Bool ⟨3⟩ .uint8 #[
    .ctor ⟨`Bool.false, 0, 0, 0, 0⟩ sameArgs,
    .ctor ⟨`Bool.true, 1, 0, 0, 0⟩ (jump (swap && !onlyLast)),
    .default (jump swap)]
  let dest := FnBody.dec p.x 1 true false (.dec q.x 1 true false (.ret .erased))
  .fdecl `tied params .void (.jdecl j (if swap then #[q, p] else #[p, q]) dest body) {}

run_meta do
  unless canonicalBody (tiedDecl false) == canonicalBody (tiedDecl true) do
    throwError "the same permutation at every jump to tied parameters changed canonical IR"
  if canonicalBody (tiedDecl false) == canonicalBody (tiedDecl true true) then
    throwError "an inconsistent permutation at one jump compared equal"
