import Proof.Nbe.UnderPrefix

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A scalar or value result preserves its local footprint and a property of its final reading. -/
def ReadFootprintPost {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (n : Nat) (self : nbe.Engine) (out : core.result.Result α nbe.Failure × nbe.Engine)
    (Q : Rd → α → Prop) : Prop :=
  LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    ∀ a, out.1 = .Ok a → Q (Rd.ofEngine names out.2) a

/-- A binder preserves its callback's local footprint through fresh allocation and depth restoration. -/
theorem under_footprint_contract {α β : Type} {W names G Δ self dom D capture out n}
    (fn : core.ops.function.FnOnce β (nbe.Engine × nbe.V)
      (core.result.Result α nbe.Failure × nbe.Engine))
    (Q : Rd → α → Prop)
    (call : nbe.Engine.under fn self dom capture = ok out)
    (inv : Inv W G Δ names self) (read : ReadsVal (Rd.ofEngine names self) dom D)
    (bounded : D.LocalPrefix W n)
    (callback : ∀ en x G1 Δ1 result,
      BinderEntry W names G Δ self dom D G1 Δ1 en x →
      (CVal.rigidVar Δ.depth D).LocalPrefix W n →
      fn.call_once capture (en, x) = ok result → ReadFootprintPost W names n en result Q) :
    ReadFootprintPost W names n self out Q := by
  unfold nbe.Engine.under at call
  obtain ⟨⟨x, en1⟩, allocated, call⟩ := bind_eq_ok call
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, result1⟩ :=
    fresh_spec W names self self.d dom x en1 allocated G Δ D inv read
  obtain ⟨rx, ux⟩ := result1 x rfl
  have foot1 : LocalFootprint n self en1 := .of_eq (congrArg (·.contents) (fresh_local_ids allocated))
  obtain ⟨up, incremented, call⟩ := bind_eq_ok call
  have hu : up.val = Δ.depth + 1 := by
    have h := UScalar.add_equiv en1.d 1#u32
    rw [incremented] at h
    simpa only [← hi1.frame.depth, hf1.depth, UScalar.ofNatCore_val_eq] using h.2.1
  let Δup := {Δ1 with depth := up.val}
  have entry : BinderEntry W names G Δ self dom D G1 Δup {en1 with d := up} x :=
    ⟨hg1, ⟨rfl, hf1.scope, hf1.context, ⟨hf1.extends_.params, hf1.extends_.locals⟩, hf1.termLocals⟩,
      hs1, hi1.withDepth up, hu, by simpa only [← inv.frame.depth] using rx, ux⟩
  obtain ⟨⟨r, en2⟩, invoked, call⟩ := bind_eq_ok call
  obtain ⟨foot2, prefixes2, result2⟩ := callback _ _ _ _ _ entry ⟨bounded, trivial⟩ invoked
  obtain ⟨down, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨foot1.trans foot2, prefixes2, result2⟩

end Kernel.Proof.Nbe
