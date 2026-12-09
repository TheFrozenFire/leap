module

public import LeapRefinement.Image.Writer
public import LeapRefinement.Image.PageCache

/-!
# Host readings of the base encoder

The encoder's storage reads (`storage/producer.rs`) are extracted with their bodies, so what they
return is proved from them. One host call the encoder makes has no body in the generated image:

- `PtrEqLaw`: a `true` reply of `Arc::ptr_eq` on two images is one allocation, so one image. A
  `false` reply says nothing.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- `Arc::ptr_eq` on the images `shared_base_image` compares: a `true` reply is one allocation, so
one image. -/
def PtrEqLaw : Prop :=
  ∀ (a b : alloc.sync.Arc Kernel.flat.Image),
    alloc.sync.Arc.ptr_eq alloc.alloc.Global a b = Result.ok true → a = b

end Leap.Image
