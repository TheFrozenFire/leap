import Mathlib.Util.Superscript

/-! A build module that registers an option and a parser alias's syntax: its siblings do not see them. -/
register_option fixture.initializers.flag : Bool := {
  defValue := false
  descr := "an option a fixture module registers"
}

syntax:arg (name := fixtureSuperscript) term:max superscript(term) : term
macro_rules (kind := fixtureSuperscript) | `($a:term $b:superscript) => `($a ^ $b)
