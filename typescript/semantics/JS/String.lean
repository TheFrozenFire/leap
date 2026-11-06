namespace JS

/-- A JavaScript String value: a finite sequence of UTF-16 code units, which need not be valid
UTF-16 (lone surrogates are allowed). -/
structure JSString where
  units : List UInt16
  deriving DecidableEq, Repr, Inhabited, Hashable

end JS
