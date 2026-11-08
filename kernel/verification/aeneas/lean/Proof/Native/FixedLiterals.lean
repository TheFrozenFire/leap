import Proof.Native.FixedReduction

open Aeneas Aeneas.Std
open Lean Meta Sym Sym.Simp

namespace Kernel.Proof.Native.FixedEval

theorem string_bound (s : String) (n : Nat) (h : n ≤ 4294967295)
    (hs : s.toByteArray.size = n) : s.toByteArray.size ≤ U32.max := by
  rw [hs, U32.max_def, U32.numBits_def]
  exact h

/-- Reflect a fixed string's UTF-8 bytes as a literal slice. The returned
byte equality is checked against the original `toStr` call by the kernel;
the metaprogram's byte computation supplies only a candidate normal form. -/
cbv_simproc ↓ stringLiteral (toStr _) := fun e => do
  let some text := Sym.getStringValue? e.appArg! | return .rfl
  let bytes := text.toUTF8
  if bytes.size > 4294967295 then return .rfl
  let mut elements := #[]
  for byte in bytes do
    let n := mkNatLit byte.toNat
    let h ← Lean.Meta.mkDecideProof (← mkAppM ``LT.lt #[n, mkNatLit 256])
    let fin := mkApp3 (mkConst ``Fin.mk) (mkNatLit 256) n h
    let bits := mkApp2 (mkConst ``BitVec.ofFin) (mkNatLit 8) fin
    elements := elements.push (mkApp2 (mkConst ``UScalar.mk)
      (mkConst ``UScalarTy.U8) bits)
  let xs ← mkListLit (mkConst ``U8) elements.toList
  let bound ← Lean.Meta.mkDecideProof
    (← mkAppM ``LE.le #[mkNatLit bytes.size, mkNatLit 4294967295])
  let sourceBound := mkApp4 (mkConst ``string_bound) e.appArg!
    (mkNatLit bytes.size) bound (← Lean.Meta.mkEqRefl (mkNatLit bytes.size))
  let sourceProof := mkApp2 (mkConst ``toStr_eq) e.appArg! sourceBound
  let bound := mkApp2 (mkConst ``portable_bound) (mkNatLit bytes.size) bound
  let raw := mkApp3 (mkConst ``Slice.from [.zero]) (mkConst ``U8) xs bound
  return .step (← Sym.shareCommon (← Sym.unfoldReducible raw)) sourceProof

/-- The model's bounded runtime encoding agrees with fixed literal encoding. -/
theorem runtime_string_eq (s : String) (h : s.toByteArray.size ≤ U32.max) :
    StdModel.strOfString s = Result.ok (toStr s) := by
  rw [toStr_eq s h]
  unfold StdModel.strOfString toStrOfLe
  have hb : s.toByteArray.size ≤ Usize.max := by scalar_tac
  simp only [List.length_map, ByteArray.length_toList, hb, ↓reduceDIte]
  rfl

cbv_simproc ↓ runtimeString (StdModel.strOfString _) := fun e => do
  let some text := Sym.getStringValue? e.appArg! | return .rfl
  if text.utf8ByteSize > 4294967295 then return .rfl
  let h ← Lean.Meta.mkDecideProof
    (← mkAppM ``LE.le #[mkNatLit text.utf8ByteSize, mkNatLit 4294967295])
  let bound := mkApp4 (mkConst ``string_bound) e.appArg! (mkNatLit text.utf8ByteSize)
    h (← Lean.Meta.mkEqRefl (mkNatLit text.utf8ByteSize))
  let proof := mkApp2 (mkConst ``runtime_string_eq) e.appArg! bound
  let result ← mkAppM ``Result.ok #[← mkAppM ``toStr #[e.appArg!]]
  return .step (← Sym.shareCommon (← Sym.unfoldReducible result)) proof

/-- Compute a candidate decoded literal from concrete bytes. Reflexivity is
checked against the original UTF-8 decoder by the kernel. -/
cbv_simproc cbv_eval runtimeBytes (StdModel.stringOfStr _) := fun e => do
  let values ← withTransparency .all <| whnf (← mkAppM ``Slice.val #[e.appArg!])
  let some elements := Lean.Meta.Tactic.Cbv.getListLitElems values | return .rfl
  let mut bytes : ByteArray := ByteArray.empty
  for element in elements do
    let value ← withTransparency .all <| whnf (← mkAppM ``UScalar.val #[element])
    let some n := Sym.getNatValue? value | return .rfl
    if n ≥ 256 then return .rfl
    bytes := bytes.push (UInt8.ofNat n)
  let some text := String.fromUTF8? bytes | return .rfl
  let result ← mkAppM ``Result.ok #[mkStrLit text]
  let result ← Sym.shareCommon (← Sym.unfoldReducible result)
  return .step result (← Sym.mkEqRefl result)

/-- Count a concrete list spine without evaluating its elements. The numeric
candidate is checked by kernel reduction of the original length expression. -/
cbv_simproc ↓ listLength (@List.length _ _) := fun e => do
  let mut rest := e.appArg!
  let mut count := 0
  repeat
    rest ← withTransparency .all <| whnf rest
    if rest.isAppOfArity ``List.nil 1 then break
    unless rest.isAppOfArity ``List.cons 3 do return .rfl
    count := count + 1
    rest := rest.appArg!
  let result ← Sym.shareCommon (mkNatLit count)
  return .step result (← Sym.mkEqRefl result)

end Kernel.Proof.Native.FixedEval
