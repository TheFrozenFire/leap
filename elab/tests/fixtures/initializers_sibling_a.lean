/-! A build module that registers an option and a parser alias's syntax: its siblings do not see them. -/
import Mathlib.Util.Superscript

register_option fixture.initializers.flag : Bool := {
  defValue := false
  descr := "an option a fixture module registers"
}

syntax:arg term:max noWs superscript(term) : term
macro_rules | `($a:term $b:superscript) => `($a ^ $b)
