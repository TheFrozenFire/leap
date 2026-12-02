/-! A term that ends in a dot (`ident.`, `(term).`), as an editor sends it while the user types a field or a name, is
the missing field's error, after the completion points of the name and of the term's fields. -/

structure DanglingInp where
  selector : Nat
  left : Nat

def danglingField (inp : DanglingInp) : Nat := inp.

def danglingTerm (inp : DanglingInp) : Nat := (inp).

#check Nat.
