module

public import Proof.Spec.Read

@[expose] public section

namespace Kernel.Proof.Native

/-- A declaration's semantic syntax with its reducibility hint erased.
Names, universe parameters, types, bodies and declaration kinds are retained. -/
def eraseHint : ConLeche.ConstantInfo → ConLeche.ConstantInfo
  | .defnInfo cv body _ => .defnInfo cv body .opaque
  | ci => ci

/-- Equality of declaration readings up to reducibility hints. -/
def ReadingEq (a b : ConLeche.ConstantInfo) : Prop := eraseHint a = eraseHint b

theorem ReadingEq.refl (a : ConLeche.ConstantInfo) : ReadingEq a a := rfl

theorem ReadingEq.symm {a b : ConLeche.ConstantInfo} (h : ReadingEq a b) : ReadingEq b a :=
  Eq.symm h

theorem ReadingEq.trans {a b c : ConLeche.ConstantInfo}
    (h : ReadingEq a b) (h' : ReadingEq b c) : ReadingEq a c := Eq.trans h h'

@[simp] theorem eraseHint_idempotent (a : ConLeche.ConstantInfo) :
    eraseHint (eraseHint a) = eraseHint a := by cases a <;> rfl

@[simp] theorem eraseHint_signature (a : ConLeche.ConstantInfo) :
    (eraseHint a).toConstantVal = a.toConstantVal := by cases a <;> rfl

/-- Equal readings up to hints have exactly the same constant signature. -/
theorem ReadingEq.signature {a b : ConLeche.ConstantInfo} (h : ReadingEq a b) :
    a.toConstantVal = b.toConstantVal := by
  have hs := congrArg ConLeche.ConstantInfo.toConstantVal h
  simpa only [eraseHint_signature] using hs

/-- Definition-reading equality preserves both the signature and the full body
while allowing either reducibility hint. -/
@[simp] theorem readingEq_definition (a b : ConLeche.ConstantVal)
    (body body' : ConLeche.Expr) (h h' : ConLeche.ReducibilityHint) :
    ReadingEq (.defnInfo a body h) (.defnInfo b body' h') ↔ a = b ∧ body = body' := by
  simp [ReadingEq, eraseHint]

/-- The definition-body law is insensitive to the stored reducibility hint. -/
def DefinitionLaw (denotes : ConLeche.Expr → V → Prop) (value : V) :
    ConLeche.ConstantInfo → Prop
  | .defnInfo _ body _ => ∀ x, denotes body x → value = x
  | _ => True

theorem definitionLaw_eraseHint (denotes : ConLeche.Expr → V → Prop) (value : V)
    (ci : ConLeche.ConstantInfo) :
    DefinitionLaw denotes value (eraseHint ci) ↔ DefinitionLaw denotes value ci := by
  cases ci <;> rfl

/-- Transporting a definition-body law uses equality up to hints, without an
assumption about reduction strategy. -/
theorem ReadingEq.definitionLaw {a b : ConLeche.ConstantInfo} (h : ReadingEq a b)
    (denotes : ConLeche.Expr → V → Prop) (value : V) :
    DefinitionLaw denotes value a ↔ DefinitionLaw denotes value b := by
  rw [← definitionLaw_eraseHint denotes value a,
    ← definitionLaw_eraseHint denotes value b, h]

/-- A stored declaration reads as the specified reference syntax up to its
reducibility hint. All other fields still pass through `Spec.DeclReads`. -/
def DeclReadsUpToHints (t : term.Terms) (e : env.Environment) (d : env.Decl)
    (reference : ConLeche.ConstantInfo) : Prop :=
  ∃ actual, Spec.DeclReads t e d actual ∧ ReadingEq actual reference

end Kernel.Proof.Native
