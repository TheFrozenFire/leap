import Proof.Inductive.Readings

open Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Complete closed computation-rule readings survive appended syntax and structural name storage. -/
theorem RuleReading.mono {terms terms' environment environment' raw rule}
    (reading : RuleReading terms environment raw rule)
    (growth : ReadingExtends terms terms' environment environment') :
    RuleReading terms' environment' raw rule :=
  ⟨reading.ctor.mono growth, reading.fields, reading.rhs.mono growth⟩

/-- Complete package declaration readings survive append-only term and name allocation, retaining the exact signature, safety flags, parent, counts and ordered rules. -/
theorem DeclarationReading.mono {terms terms' environment environment' raw declaration}
    (reading : DeclarationReading terms environment raw declaration)
    (growth : ReadingExtends terms terms' environment environment') :
    DeclarationReading terms' environment' raw declaration := by
  cases reading with
  | former signature kind np ni ctors all safe total =>
    exact .former (signature.mono growth) kind np ni
      (ctors.imp (fun _ _ r => r.mono growth))
      (all.imp (fun _ _ r => r.mono growth)) safe total
  | constructor signature kind parent np nf safe total =>
    exact .constructor (signature.mono growth) kind (parent.mono growth) np nf safe total
  | recursor signature kind parent np ni nm minors rules safe total =>
    exact .recursor (signature.mono growth) kind (parent.mono growth) np ni nm minors
      (rules.imp (fun _ _ r => r.mono growth)) safe total

end Kernel.Proof.Inductive
