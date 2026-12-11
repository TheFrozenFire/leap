module

public import Kernel
meta import LeapRefinement.Host.DefinitionPin
meta import LeapRefinement.Host.ReadCheck

/-!
# The limits models, pinned

`CancelToken`, `NEVER`, `CancelToken::never`, `CancelToken::poll`, `DECLARING` and `Limits::declaring`
(`kernel/src/limits.rs:11-16, 36-66`) are defined in `Kernel.FunsExternal` from their Rust text, which
`check-opaque-sources.py` pins. Each definition is checked against the reviewed Lean term here; the control below fails
on a body that differs.
-/

noncomputable section
open Aeneas Aeneas.Std Result Kernel

namespace Leap.Host.LimitsPins

-- `static NEVER: AtomicBool = AtomicBool::new(false);`
check_definition_pinned limits.NEVER := ok ⟨.never, false⟩

-- `pub(crate) const fn never() -> Self { CancelToken(&NEVER) }`
check_definition_pinned limits.CancelToken.never := do
  let f ← limits.NEVER
  ok ⟨f⟩

-- `pub(crate) fn poll(&mut self) -> bool { self.0.load(Ordering::Relaxed) }`
check_definition_pinned limits.CancelToken.poll := fun t => do
  let b ← core.sync.atomic.AtomicBoolAlign1U8.load t.flag core.sync.atomic.Ordering.Relaxed
  ok (b, t)

-- `thread_local! { static DECLARING: Cell<Limits> = const { Cell::new(Limits::none()) }; }`
check_definition_pinned limits.DECLARING := ok ⟨⟩

-- `pub(crate) fn declaring() -> Self { DECLARING.get() }`
check_definition_pinned limits.Limits.declaring := do
  let k ← limits.DECLARING
  std.thread.local.LocalKeyCell.get limits.DECLARING.limitsCopy k

/-- A poll whose body reads no flag. -/
def pollWithoutLoad (t : limits.CancelToken) : Result (Bool × limits.CancelToken) := ok (false, t)

-- The control: a body that differs from the pinned one fails.
fails_closed "is not the pinned definition"
check_definition_pinned Leap.Host.LimitsPins.pollWithoutLoad := fun t => do
  let b ← core.sync.atomic.AtomicBoolAlign1U8.load t.flag core.sync.atomic.Ordering.Relaxed
  ok (b, t)

end Leap.Host.LimitsPins
