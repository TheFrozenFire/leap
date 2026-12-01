/-! Built after its sibling `CompPoly.Bivariate.Bytes` in the same lane, this module, which does not import it, sees
neither its option nor the `superscript` parser alias its import registers. -/

/-- error: Unknown option `fixture.initializers.flag` -/
#guard_msgs in
set_option fixture.initializers.flag true in
theorem b : True := trivial

/-- error: parser `superscript` was not found -/
#guard_msgs in
syntax "fixture_sup" superscript(term) : term
