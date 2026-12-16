import Layered.Check.NdjsonBuilders
import Layered.Check.NdjsonObjectShape
import Layered.Check.QuotientDeclareSound

/-!
# NDJSON Declaration Records (`parse.rs:464-484`, `quotient.rs:9-15`)

`base_decl` builds a declaration record's declaration from its name, universe parameter and type
indices. A quotient record is `base_decl` with a quotient kind followed by `quotient::declare`, the
typed path's function, so `quotient_declare_sound` applies to it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check







end Layered.Check
