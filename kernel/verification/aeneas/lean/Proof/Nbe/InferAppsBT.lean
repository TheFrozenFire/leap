import Proof.Nbe.InferSupportBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The successive application nodes from a peeled head to the complete term. -/
inductive AppPathBT (W : World) : Std.U32 → List Std.U32 → Std.U32 → Prop
  | done {e} : AppPathBT W e [] e
  | step {f a e args root} : W.node e = some (.App f a) →
      AppPathBT W e args root → AppPathBT W f (a :: args) root

/-- Application peeling returns the head and all arguments in traversal order. -/
def PeelAppsBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view e out G Δ, nbe.Engine.view self = ok view →
    nbe.View.peel_apps view e (Array.repeat 16#usize 0#u32) (alloc.vec.Vec.new Std.U32) = ok out →
    Inv W G Δ names self → AppPathBT W out.1.1 out.1.2.val.reverse e

/-- A peeled head and every argument inherit the containing term's local origin. -/
theorem AppPathBT.origins {W Δ f args e} (h : AppPathBT W f args e) :
    (termOrigin W Δ f).Refines (termOrigin W Δ e) ∧
      ∀ a ∈ args, (termOrigin W Δ a).Refines (termOrigin W Δ e) := by
  induction h with
  | done => exact ⟨.refl _, fun _ h => by cases h⟩
  | step hn hp ih =>
    exact ⟨(termOrigin_childBT hn (by simp [nodeChildren])).trans ih.1,
      fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (termOrigin_childBT hn (by simp [nodeChildren])).trans ih.1
        · exact ih.2 _ ha⟩

/-- Materializing an application traversal reconstructs inference of the complete term. -/
theorem AppPathBT.infer {W Δ g σ f args e tc T} (hp : AppPathBT W f args e)
    (ha : InferAppsBT W Δ g σ tc args T)
    (hh : ∀ U, MaterializesBT W Δ tc U → InferD W Δ g σ f U) : InferD W Δ g σ e T := by
  induction hp generalizing tc with
  | done => cases ha with | done hm => exact hh _ hm
  | step hn hp ih =>
    cases ha with
    | uses hm hw hpi hu hc he hi hr =>
      apply ih hr
      intro U hm'
      have hi := hi.materializes hm'
      cases g with
      | io => exact .appIOUses hn (hh _ hm) hw hpi hu he hi
      | full =>
        obtain ⟨hd, ht, hv⟩ := hc rfl
        exact .appFullUses hn (hh _ hm) hw hpi hd ht hv hu he hi
    | avoids hm hw hpi hu hc hi hr =>
      apply ih hr
      intro U hm'
      have hi := hi.materializes hm'
      cases g with
      | io => exact .appIOAvoids hn (hh _ hm) hw hpi hu hi
      | full =>
        obtain ⟨hd, ht, hv⟩ := hc rfl
        exact .appFullAvoids hn (hh _ hm) hw hpi hd ht hv hu hi

end Kernel.Proof.Nbe
