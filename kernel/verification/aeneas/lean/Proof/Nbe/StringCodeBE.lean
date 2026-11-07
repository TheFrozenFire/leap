import Proof.Nbe.TermScope

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

abbrev RevChars := core.iter.adapters.rev.Rev core.str.iter.Chars

/-- The finite sequence returned by the translated reverse-character iterator. -/
inductive RevCharsRead : RevChars → List Char → Prop where
  | nil {it it'} :
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar it = ok (none, it') →
      RevCharsRead it []
  | cons {it it' c cs} :
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar it = ok (some c, it') →
      RevCharsRead it' cs → RevCharsRead it (c :: cs)

/-- A closed value with a reading and an origin usable wherever `o` is. -/
structure ClosedHandle (G : Ghost) (R : Rd) (o : LocalOrigin) (v : nbe.V) where
  code : CVal
  reads : ReadsVal R v code
  closed : Closed code
  origin : (G.handles.val v).Refines o

/-- The constructor values and accumulated tail of a string's character list. -/
structure StringBuildState (W : World) (check : Bool) (G : Ghost) (Δ : Ctx)
    (R : Rd) (o : LocalOrigin) (char_ty cons of_nat list consFn : nbe.V)
    (suffix : List Char) where
  charName : U32
  consName : U32
  ofNatName : U32
  knownChar : W.Known W.known.char_ charName
  knownCons : W.Known W.known.list_cons consName
  knownOfNat : W.Known W.known.char_of_nat ofNatName
  charVal : ClosedHandle G R o char_ty
  consVal : ClosedHandle G R o cons
  ofNatVal : ClosedHandle G R o of_nat
  listVal : ClosedHandle G R o list
  partialVal : ClosedHandle G R o consFn
  namedChar : W.Named charName [] charVal.code
  namedCons : W.Named consName [Lvl.zero] consVal.code
  namedOfNat : W.Named ofNatName [] ofNatVal.code
  consApply : AtOrigin G o Δ fun Δ'' =>
    Derives W Δ'' (.apply consVal.code charVal.code partialVal.code)
  built : AtOrigin G o Δ fun Δ'' => Derives W Δ'' (.strList check suffix listVal.code)

/-- Successful string-list construction reads the literal's exact character sequence. -/
def StringListRel (W : World) (check : Bool) (Δ : Ctx) (a b : CVal) : Prop :=
  ∃ e text, a = .str e ∧ W.node e = some (.Str text) ∧
    Derives W Δ (.strList check (alloc.sync.Arc.deref text).toList b)

/-- The string loop's success and Rust-error return forms as an engine result. -/
def stringLoopResult
    (out : Sum (nbe.V × nbe.Engine) (core.result.Result nbe.V error_ast.Error × nbe.Engine)) :
    core.result.Result nbe.V error_ast.Error × nbe.Engine :=
  match out with
  | .inl (v, self) => (.Ok v, self)
  | .inr out => out

end Kernel.Proof.Nbe
