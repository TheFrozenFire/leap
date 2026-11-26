module
public section

/-! `open _root_.A in` opens the root namespace `A` (`Mathlib.RingTheory.QuasiFinite.Weakly`'s
`open _root_.TensorProduct in`). -/

namespace Foo
def bar : Nat := 1
end Foo

namespace Baz
namespace Foo
def qux : Nat := 2
end Foo

open _root_.Foo in
theorem t : bar = _root_.Foo.bar := rfl
end Baz
