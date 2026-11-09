import Proof.Native.FixedParserReduction
import Proof.Native.FixedComputation
import Proof.Native.FixedInitial
import Proof.Reader.JsonStringScan
import Proof.Reader.JsonDecodeSupport

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Native
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- An ordinary byte advances a JSON string scan by exactly one position. -/
theorem json_string_plain_step {bytes : Slice U8} {cursor start next : Usize} {escaped : Bool} {byte : U8}
    (found : bytes.val[cursor.val]? = some byte)
    (quote : byte ≠ 34#u8) (slash : byte ≠ 92#u8) (control : ¬byte < 32#u8)
    (advance : cursor + 1#usize = ok next) :
    json.string_loop bytes cursor start escaped = json.string_loop bytes next start escaped := by
  rw [json.string_loop.eq_def]
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    found, bind_ok]
  split
  · contradiction
  · contradiction
  · simp only [control, ↓reduceIte, advance, bind_ok]
    rfl

/-- Closing a JSON string retains its exact source span and escape flag. -/
theorem json_string_quote_step {bytes : Slice U8} {cursor start next : Usize} {escaped : Bool}
    (found : bytes.val[cursor.val]? = some 34#u8)
    (advance : cursor + 1#usize = ok next) :
    json.string_loop bytes cursor start escaped =
      ok (.Ok (UScalar.cast .U32 start, UScalar.cast .U32 cursor, escaped), next) := by
  rw [json.string_loop.eq_def]
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    found, bind_ok, advance, lift]

  split
  · simp only [bind_ok]
  · rename_i same
    have impossible := congrArg UScalar.val same
    change (34 : Nat) = 92 at impossible
    omega
  · rename_i notQuote notSlash
    exact False.elim (notQuote rfl)

/-- A verified ordinary-byte run skips directly to its closing quote. -/
theorem json_string_plain_run (bytes : Slice U8) (start stop out : Usize) (escaped : Bool)
    (closing : bytes.val[stop.val]? = some 34#u8)
    (advance : stop + 1#usize = ok out) :
    ∀ cursor : Usize, cursor.val ≤ stop.val →
      (∀ i byte, cursor.val ≤ i → i < stop.val → bytes.val[i]? = some byte →
        byte ≠ 34#u8 ∧ byte ≠ 92#u8 ∧ ¬byte < 32#u8) →
      json.string_loop bytes cursor start escaped =
        ok (.Ok (UScalar.cast .U32 start, UScalar.cast .U32 stop, escaped), out) := by
  intro cursor before plain
  by_cases same : cursor = stop
  · subst cursor
    exact json_string_quote_step closing advance
  · have earlier : cursor.val < stop.val := by
      have different : cursor.val ≠ stop.val := fun eq => same (UScalar.eq_of_val_eq eq)
      omega
    have stopBound := (List.getElem?_eq_some_iff.mp closing).1
    have cursorBound : cursor.val < bytes.val.length := by omega
    let byte := bytes.val[cursor.val]
    have found : bytes.val[cursor.val]? = some byte :=
      List.getElem?_eq_some_iff.mpr ⟨cursorBound, rfl⟩
    obtain ⟨quote, slash, control⟩ := plain _ _ (Nat.le_refl _) earlier found
    let next : Usize := UScalar.ofNatCore (cursor.val + 1) (by have := stop.hBounds; omega)
    have step : cursor + 1#usize = ok next := by
      have spec := UScalar.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
      obtain ⟨result, run, value⟩ := Reader.json_spec_returns spec
      have equal : result = next := by apply UScalar.eq_of_val_eq; scalar_tac
      simpa only [equal] using run
    rw [json_string_plain_step found quote slash control step]
    exact json_string_plain_run bytes start stop out escaped closing advance next
      (by scalar_tac) (fun i byte hi hs hg => plain i byte (by scalar_tac) hs hg)
termination_by cursor => stop.val - cursor.val

/-- A computable ordinary-byte predicate for checked fixed JSON spans. -/
def plainJsonByte (byte : U8) : Bool := decide (byte.val ≠ 34 ∧ byte.val ≠ 92 ∧ 32 ≤ byte.val)

/-- A finite slice certificate supplies all ordinary-byte premises of the
string run theorem, without executing the generated scanner per character. -/
theorem json_string_plain_slice {bytes : Slice U8} {cursor start stop out : Usize} {escaped : Bool}
    (before : cursor.val ≤ stop.val)
    (plain : ((bytes.val.drop cursor.val).take (stop.val - cursor.val)).all plainJsonByte = true)
    (closing : bytes.val[stop.val]? = some 34#u8)
    (advance : stop + 1#usize = ok out) :
    json.string_loop bytes cursor start escaped =
      ok (.Ok (UScalar.cast .U32 start, UScalar.cast .U32 stop, escaped), out) := by
  apply json_string_plain_run bytes start stop out escaped closing advance cursor before
  intro i byte lower upper found
  have slot : ((bytes.val.drop cursor.val).take (stop.val - cursor.val))[i - cursor.val]? = some byte := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    have index : cursor.val + (i - cursor.val) = i := by omega
    simpa only [index] using found
  have member := List.mem_of_getElem? slot
  have valid := List.all_eq_true.mp plain byte member
  have conditions : byte.val ≠ 34 ∧ byte.val ≠ 92 ∧ 32 ≤ byte.val := by
    simpa only [plainJsonByte, decide_eq_true_eq] using valid
  refine ⟨?_, ?_, ?_⟩
  · intro same; exact conditions.1 (congrArg UScalar.val same)
  · intro same; exact conditions.2.1 (congrArg UScalar.val same)
  · scalar_tac

private theorem usize_advance {cursor next : Usize} (value : next.val = cursor.val + 1) :
    cursor + 1#usize = ok next := by
  have spec := UScalar.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
  obtain ⟨result, run, resultValue⟩ := Reader.json_spec_returns spec
  have same : result = next := by apply UScalar.eq_of_val_eq; scalar_tac
  simpa only [same] using run

open Lean Meta Sym Sym.Simp in
/-- Certify closed ordinary-byte spans as one application of the scanner's
proved run theorem. The bounds and byte tests are checked by kernel reduction. -/
cbv_simproc ↓ plainStringRun (Kernel.json.string_loop _ _ _ _) := fun e => do
  let args := e.getAppArgs
  let bytes := args[0]!
  let cursor := args[1]!
  let start := args[2]!
  let escaped := args[3]!
  let contents ← withTransparency .all <| whnf (← mkAppM ``Slice.val #[bytes])
  let cursorVal ← withTransparency .all <| whnf (← mkAppM ``UScalar.val #[cursor])
  let some initial ← Lean.Meta.getNatValue? cursorVal | return .rfl
  let some elements := Lean.Meta.Tactic.Cbv.getListLitElems contents | return .rfl
  let mut raw := #[]
  for byte in elements do
    let value ← withTransparency .all <| whnf (← mkAppM ``UScalar.val #[byte])
    let some n ← Lean.Meta.getNatValue? value | return .rfl
    raw := raw.push n
  let mut position := initial
  while position < raw.size && raw[position]! != 34 do
    let byte := raw[position]!
    if byte < 32 || byte == 92 then return .rfl
    position := position + 1
  unless position < raw.size && position + 1 ≤ 4294967295 do return .rfl
  let scalar := fun n => do
    let value := mkNatLit n
    let ty := mkConst ``UScalarTy.Usize
    let limit ← withTransparency .all <| whnf (mkApp (mkConst ``UScalar.cMax) ty)
    let test ← mkAppM ``LE.le #[value, limit]
    let bound ← mkAppM ``UScalar.bound_suffices #[ty, value, ← mkDecideProof test]
    return mkApp3 (mkConst ``UScalar.ofNatCore) ty value bound
  let stop ← scalar position
  let out ← scalar (position + 1)
  let stopVal ← mkAppM ``UScalar.val #[stop]
  let before ← mkDecideProof (← mkAppM ``LE.le #[cursorVal, stopVal])
  let dropped ← mkAppM ``List.drop #[cursorVal, contents]
  let count ← mkAppM ``Nat.sub #[stopVal, cursorVal]
  let taken ← mkAppM ``List.take #[count, dropped]
  let predicate := mkConst ``plainJsonByte
  let check ← mkAppM ``List.all #[taken, predicate]
  let plain ← mkDecideProof (← mkEq check (mkConst ``Bool.true))
  let selected ← mkAppM ``getElem? #[contents, stopVal]
  let quote := mkApp3 (mkConst ``UScalar.ofNatCore) (mkConst ``UScalarTy.U8) (mkNatLit 34) (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 34, mkNatLit 256]))
  let closing ← mkDecideProof (← mkEq selected (← mkAppM ``Option.some #[quote]))
  let outVal ← mkAppM ``UScalar.val #[out]
  let sum ← mkAppM ``Nat.add #[stopVal, mkNatLit 1]
  let advanced ← mkAppOptM ``usize_advance #[some stop, some out, some (← mkDecideProof (← mkEq outVal sum))]
  let proof ← mkAppOptM ``json_string_plain_slice
    #[some bytes, some cursor, some start, some stop, some out, some escaped,
      some before, some plain, some closing, some advanced]
  let (_, _, rhs) := (← Lean.Meta.inferType proof).eq?.get!
  return .step (← Sym.shareCommon rhs) proof

end Kernel.Proof.Native
