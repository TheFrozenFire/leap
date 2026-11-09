import Proof.Nbe.NeedsBT
import Proof.Nbe.TypingStateBT
import Proof.Nbe.ConstantPrimitiveBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe

/-- Head typing does not inspect a constant's evaluation class. -/
theorem Derives.headTy_materializesBT {W Δ g h h' T}
    (hm : HeadMaterializesBT h h') (ht : Derives W Δ (.headTy g h T)) :
    Derives W Δ (.headTy g h' T) := by
  cases hm with
  | same => exact ht
  | const => cases ht with
    | headConst hd hl hs ht => exact .headConst hd hl hs ht

/-- Constant-head materialization returns a fitting class with the same name and universes. -/
theorem head_value_const_materializesBT {W names self en n l us v c G Δ}
    (hi : Inv W G Δ names self) (hn : ∃ nm, Spec.CNameReads self.env n nm)
    (hl : (Rd.ofEngine names self).LvlsReads l us)
    (hc : nbe.Engine.head_value self (.Const n l c) = ok (v, en)) :
    EnginePost W names G Δ self (.Ok v, en) (fun _ G' R r =>
      ∃ c', W.ClassFits n c' ∧ ReadsVal R r (.neutral (.const n us c') []) ∧
        G'.handles.val r = .independent ∧ HeadMaterializesBT (.const n us c) (.const n us c')) := by
  obtain ⟨hp, _⟩ := NeedsBE.constant_spec W names self n l v en hc G Δ us hi hn hl
  obtain ⟨G', Δ', hg, hf, hi', hx, hq⟩ := hp
  refine ⟨G', Δ', hg, hf, hi', hx, fun _ hr => ?_⟩
  obtain ⟨c', hfit, hread, horigin⟩ := hq _ hr
  exact ⟨c', hfit, hread, horigin, .const ..⟩

private theorem spine_noProj_auxBT {W Δ f} (h : Derives W Δ f) :
    ∀ g c c' T es U, f = .spine g c T es U → NoProj es →
      Derives W Δ (.spine g c' T es U) := by
  induction h <;> intro g c c' T es U he hn <;> cases he
  · exact .spineNil
  · rename_i hw hp hi hs ihw ihi ih
    exact .spineAppIO hw hp hi (ih _ _ _ _ _ _ rfl (fun e he => hn e (by simp [he])))
  · rename_i hw hp hd ha hc hc' hi hs ihw ihd iha ihc ihc' ihi ih
    exact .spineAppFull hw hp hd ha hc hc' hi (ih _ _ _ _ _ _ rfl (fun e he => hn e (by simp [he])))
  · obtain ⟨a, bad⟩ := hn _ (List.mem_cons_self ..)
    cases bad

/-- An application-only spine's typing ignores its neutral prefix. -/
theorem Derives.spine_noProjBT {W Δ g c c' T es U}
    (h : Derives W Δ (.spine g c T es U)) (hn : NoProj es) :
    Derives W Δ (.spine g c' T es U) := spine_noProj_auxBT h _ _ _ _ _ _ rfl hn

/-- Typing a neutral without projections transports across head materialization at a class
consistent with the world. -/
theorem Derives.vtype_noProj_materializesBT {W Δ g h h' es T}
    (hm : HeadMaterializesBT h h') (hfit : h'.ClassFitsBT W) (hn : NoProj es)
    (ht : VTypeD W Δ g (.neutral h es) T) : VTypeD W Δ g (.neutral h' es) T := by
  unfold VTypeD at ht
  generalize hf : Form.vtype g (.neutral h es) T = f at ht
  induction ht generalizing h es with
  | vNeutral hh hs =>
    cases hf
    exact .vNeutral (Derives.headTy_materializesBT hm hh) (hs.spine_noProjBT hn)
  | vPiIO hp _ => cases hf; cases hp
  | vtypeVariant hv typed ih =>
    cases hf
    obtain ⟨h₁, es₁, rfl, hh, hs⟩ := hv.neutral_inv
    cases hm with
    | same => exact .vtypeVariant hv typed
    | const n us c c' =>
      obtain ⟨c₁, rfl, -, -⟩ := hh.const_inv
      exact .vtypeVariant (.neutral (.const hfit hfit) hs) (ih (.const n us c₁ c') (hs.noProj hn) rfl)
  | _ => cases hf

/-- A constructor projection can return a sort argument, while the opaque
representation of the same constant can only append the projection. -/
theorem project_class_obstructionBT {W Δ c n us u d}
    (hd : W.decl c = some d) (hk : d.kind = .Constructor n 0#usize 1#usize) :
    Derives W Δ (.project (.neutral (.const c us .Constructor) [.app (.sort u)]) n 0 (.sort u)) ∧
      ¬ Derives W Δ (.project (.neutral (.const c us .Opaque) [.app (.sort u)]) n 0 (.sort u)) := by
  constructor
  · exact .ctorProj hd hk (by simp [NoProj]) (by simp)
  · intro h
    cases h

end Kernel.Proof.Nbe
