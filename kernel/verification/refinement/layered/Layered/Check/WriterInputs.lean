import Layered.Check.EnvInvariant
import LeapRefinement.Image.WriterSource

/-!
# The writer's input invariants from the environment's

An environment whose declaration map has rows (`EnvRows`) and no flat part is a writer input of the
fresh branch (`writerInputOK_of_rows`): every looked-up declaration sits at its own key. Arenas in
memory have no image cache, so any family covers them (`arenaFamilies_of_mem`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Check

theorem writerInputOK_of_rows {input : parse.Input} {rows : U32 → Option env.Decl}
    (hr : EnvRows input.env rows) (hf : input.env.decls.flat = none) : Leap.Image.WriterInputOK input :=
  ⟨fun k d hk => hr.names k d (Option.some.inj ((Result.ok_injective ((hr.map k).symm.trans hk)))), .inl hf⟩

/-- A base without a flat part reads through no cache: it is in every family. -/
theorem provAt_of_none {D T : Type} (dec : storage.Decoder D T) (image : alloc.sync.Arc flat.Image) (len : Usize)
    {b : storage.Base T} (h : b.flat = none) : Leap.Image.ProvAt dec image len b :=
  fun _ _ hf _ => by rw [h] at hf; cases hf

/-- The decoder of a family no cache belongs to. -/
def failingDecoder (T : Type) : storage.Decoder Unit T :=
  ⟨fun _ _ => Result.fail .panic, fun _ => Result.fail .panic⟩

/-- An image with no records and no sections. -/
def emptyImage : alloc.sync.Arc flat.Image := ⟨0#usize, alloc.vec.Vec.new flat.Data⟩

theorem arenaFamilies_of_mem {input : parse.Input} (hn : InMemoryArenaWF input.t.scope.nodes)
    (hk : InMemoryArenaWF input.env.name_keys) (hs : InMemoryArenaWF input.env.names) :
    Leap.Image.ArenaFamilies input :=
  ⟨Unit, failingDecoder _, emptyImage, 0#usize, provAt_of_none _ _ _ hn.unpacked,
   Unit, failingDecoder _, emptyImage, 0#usize, provAt_of_none _ _ _ hk.unpacked,
   Unit, failingDecoder _, emptyImage, 0#usize, provAt_of_none _ _ _ hs.unpacked⟩

end Layered.Check
