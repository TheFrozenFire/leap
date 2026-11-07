import JS.Shallow.Model
import JS.Shallow.Rep
import JS.Shallow.Pure
import JS.Shallow.Heap
import JS.Shallow.Sim
import JS.Shallow.Expr
import JS.Shallow.Stmt
import JS.Shallow.Loop
import JS.Shallow.Call
import JS.Shallow.Math
import JS.Shallow.Swap
import JS.Shallow.Effects
import JS.Shallow.Alloc
import JS.Shallow.Str
import JS.Shallow.Destructure
import JS.Shallow.ForOf
import JS.Shallow.Hoare

/-!
# Shallow models over explicit state

A shallow model of a function is a Lean function over an explicit state `σ`, a structure with a
field per variable, in the monad `SM σ ρ` (`JS.Shallow.Model`), whose outcomes are the
completions of statements and `stuck` where the model leaves the modelled fragment. Loops are
recursive functions over the whole state that are stuck when an iteration does not decrease a
measure.

The link to the deep semantics is a fixed representation relation, `RepL Δ L Es scs s st`
(`JS.Shallow.Rep`): the scopes `scs` of slots describe the environment records of the chain `Es`,
each live variable's binding encodes its shallow value, live arrays are dense arrays of Numbers at
distinct locations `L x`, and the deep state keeps every cell of the caller's state except the
arrays the call owns. The judgments `SimPure` (expressions without effects, through the pure
evaluator `evalP`), `SimE` (expressions that call functions), `SimEff` (expression statements),
`Sim` and `Sims` (statements and lists) state that from a represented state the deep evaluation
completes as the shallow outcome says, in a represented state. There is one lemma per construct:
`JS.Shallow.Expr`, `JS.Shallow.Math`, `JS.Shallow.Stmt`, `JS.Shallow.Loop`, `JS.Shallow.Swap` and
`JS.Shallow.Effects`. `link_call` and `link_run` (`JS.Shallow.Call`) turn a simulation of a
function body into a statement about calls of the function's closure: `CallPost` gives the
returned value and the final contents of the arrays the call writes.

`parse/shallow.ts` generates, per function, the state, the model, a proof term of the body's
`Sims` judgment from these lemmas, the model as a function of the arguments, and its link theorem.
-/
