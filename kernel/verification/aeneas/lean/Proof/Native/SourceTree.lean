import Proof.Native.Versions
import Lean

open Aeneas Aeneas.Std

namespace Kernel.Proof.Native

/-- A balanced decomposition of an embedded NDJSON source into exact records.
Records contain characters without a terminating LF. -/
inductive SourceTree where
  | record (line : List Char)
  | append (left right : SourceTree)

/-- The complete character sequence, including every record's terminating LF.
The linked representation keeps source certificates independent of large
intermediate byte arrays. -/
def SourceTree.charactersAux : SourceTree → List Char → List Char
  | .record line, tail => line ++ '\n' :: tail
  | .append left right, tail => left.charactersAux (right.charactersAux tail)

/-- The exact source character sequence in record order. -/
def SourceTree.characters (tree : SourceTree) : List Char := tree.charactersAux []

/-- The exact source text of a fixed record tree. -/
def SourceTree.text (tree : SourceTree) : String := String.ofList tree.characters

/-- Record order in the fixed embedded source. -/
def SourceTree.records : SourceTree → List String
  | .record line => [String.ofList line]
  | .append left right => left.records ++ right.records

/-- The number of records in a fixed source decomposition. -/
def SourceTree.count : SourceTree → Nat
  | .record _ => 1
  | .append left right => left.count + right.count

/-- Counting the balanced tree counts precisely the loader's record order. -/
theorem SourceTree.records_length (tree : SourceTree) : tree.records.length = tree.count := by
  induction tree with
  | record _ => rfl
  | append left right hl hr => simp [records, count, hl, hr]

/-- A source decomposition is tied to the actual immutable binary slot. -/
structure FixedSource (version : ReferenceVersion) where
  tree : SourceTree
  exactBytes : version.source = toStr tree.text

open Lean Meta Elab Term in
/-- Elaborate a fixed line as its literal character list. This supplies data;
all equalities involving the result are checked by the kernel. -/
elab "source_record% " line:str : term => do
  let chars := line.getString.toList.map fun c =>
    mkApp (mkConst ``Char.ofNat) (mkNatLit c.toNat)
  return mkApp (mkConst ``SourceTree.record) (← mkListLit (mkConst ``Char) chars)

open Lean Meta Elab Command Term in
/-- Check that the complete embedded literal is the record tree's text.
The metaprogram supplies reflexivity only; Lean's kernel checks the complete
character sequence, without evaluating intermediate byte-array appends. -/
elab "source_text " proofName:ident " := " input:term ", " treeTerm:term : command => do
  liftTermElabM do
    let expression ← whnf (← elabTerm input (some (mkConst ``String)))
    let .lit (.strVal literal) := expression | throwError "expected literal"
    let tree ← elabTerm treeTerm (some (mkConst ``SourceTree))
    let chars := literal.toList.map fun c =>
      mkApp (mkConst ``Char.ofNat) (mkNatLit c.toNat)
    let flat ← mkListLit (mkConst ``Char) chars
    let declName := (← getCurrNamespace) ++ proofName.getId
    let flatName := declName.appendAfter "_characters"
    let flatType := mkApp (mkConst ``List [.zero]) (mkConst ``Char)
    addDecl (.defnDecl ⟨⟨flatName, [], flatType⟩, flat, .regular 0, .safe, [flatName]⟩)
    let flat : Expr := Lean.mkConst flatName
    let flatString := mkApp (mkConst ``String.ofList) flat
    let literalName := declName.appendAfter "_literal"
    liftM <| IO.eprintln "checking literal characters"
    addDecl (.thmDecl ⟨⟨literalName, [], ← mkEq expression flatString⟩,
      ← mkEqRefl expression, [literalName]⟩)
    liftM <| IO.eprintln "checking record characters"
    let treeChars := mkApp (mkConst ``SourceTree.characters) tree
    let treeName := declName.appendAfter "_tree"
    addDecl (.thmDecl ⟨⟨treeName, [], ← mkEq flat treeChars⟩,
      ← mkEqRefl flat, [treeName]⟩)
    let readingProof ← mkAppM ``congrArg #[mkConst ``String.ofList, mkConst treeName]
    let proof ← mkEqTrans (mkConst literalName) readingProof
    liftM <| IO.eprintln "checking exact source"
    addDecl (.thmDecl ⟨⟨declName, [], ← mkEq expression (mkApp (mkConst ``String.ofList) treeChars)⟩,
      proof, [declName]⟩)

end Kernel.Proof.Native
