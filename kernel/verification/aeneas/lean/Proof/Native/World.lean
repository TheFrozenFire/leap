import Proof.Native.Authorization
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

open Nbe

/-- The evaluator world with the concrete embedded-reference match as its
native gate. Its term, declaration and operation data come from `W`. -/
def embeddedWorld (W : World) (t : term.Terms) (e : env.Environment) : World :=
  { W with authorized := EmbeddedMatch t e }

/-- The concrete gate meets the generated authorization obligation using the
embedded-reference theorem, independently of any semantic assumption. -/
theorem embeddedWorld_authorized {W : World} {t : term.Terms} {e : env.Environment}
    {n : U32} (h : native.authorized t e n = ok true) :
    (embeddedWorld W t e).authorized n := authorized_embedded h

/-- Replacing a world's native gate with embedded structural matching
preserves its agreement with an engine. The remaining semantic obligation is
that those embedded packages compute the native denotations. -/
theorem worldMatches_embedded {W : World} {names : verified_arena.Arena env.NameKey}
    {en : nbe.Engine} (h : StructuralWorldMatches W names en) :
    StructuralWorldMatches (embeddedWorld W en.t en.env) names en where
  nameKeys := h.nameKeys
  terms := h.terms
  levels := h.levels
  decls := h.decls
  installer := h.installer
  known := h.known
  natOp := h.natOp
  authorized _ hn := authorized_embedded hn
  levelsComplete := h.levelsComplete
  natConstructors := h.natConstructors
  storage := h.storage
  environment := h.environment
  constructorFields := h.constructorFields
  declarationUniverses := h.declarationUniverses.congr rfl rfl rfl

end Kernel.Proof.Native
