import Proof.CoreBlock

open Aeneas Aeneas.Std Result Kernel

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Instantiating a delayed lambda type infers its stored body in infer-only
mode. Its stored domain is not used to select the returned codomain. -/
theorem instantiate_lamType_body (fs : Proof.Core.Functions)
    (self next : nbe.Engine) (view : nbe.View)
    (p a dom : nbe.V) (env inner : nbe.EnvId) (body : U32)
    (hv : nbe.Engine.view self = ok view)
    (hp : nbe.View.val view p = ok (.LamType dom env body))
    (he : nbe.Engine.extend self env a = ok (inner, next)) :
    Proof.Core.instantiate (Proof.Core.body fs) self p a =
      Proof.Core.infer fs next false inner body := by
  dsimp only [Proof.Core.instantiate, Proof.Core.body]
  simp [hv, hp, he]

/-- Infer-only inference of a bound variable uses the captured value's type.
An environment containing only denotations cannot select that type. -/
theorem infer_bound_io_body (fs : Proof.Core.Functions)
    (self : nbe.Engine) (view : nbe.View) (env : nbe.EnvId) (e i : U32) (a : nbe.V)
    (hv : nbe.Engine.view self = ok view)
    (hn : nbe.View.node view e = ok (.Bound i))
    (ha : nbe.View.lookup view env i = ok (.Ok a)) :
    Proof.Core.infer (Proof.Core.body fs) self false env e =
      Proof.Core.value_type fs self a := by
  dsimp only [Proof.Core.infer, Proof.Core.body]
  simp [hv, hn, ha]

end Kernel.Proof.Nbe
