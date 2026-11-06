namespace JS

/-- A JavaScript Number value: an IEEE 754-2019 binary64 value, by its bit pattern. -/
structure Number where
  bits : UInt64
  deriving DecidableEq, Repr, Inhabited, Hashable

end JS
