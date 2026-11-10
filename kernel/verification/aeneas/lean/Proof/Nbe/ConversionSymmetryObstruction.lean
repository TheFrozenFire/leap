import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.ConversionSymmetryObstruction

private theorem no_step_rigid {W Δ k t es r} :
    ¬ Derives W Δ (.step (.neutral (.rigid k t) es) r) := by
  intro h; cases h

private theorem no_step_opaque {W Δ n us es r} :
    ¬ Derives W Δ (.step (.neutral (.const n us .Opaque) es) r) := by
  intro h; cases h <;> simp_all

private theorem whnf_opaque {W Δ n us es r}
    (h : Derives W Δ (.whnf (.neutral (.const n us .Opaque) es) r)) :
    r = .neutral (.const n us .Opaque) es := by
  cases h with
  | whnfRefl => rfl
  | whnfStep h _ => exact (no_step_opaque h).elim

private theorem whnf_sort {W Δ u r}
    (h : Derives W Δ (.whnf (.sort u) r)) : r = .sort u := by
  cases h with
  | whnfRefl => rfl
  | whnfStep h _ => cases h

private theorem type_rigid {W Δ g k t r}
    (h : Derives W Δ (.vtype g (.neutral (.rigid k t) []) r)) : r = t := by
  cases VTypeD.headNil_inv (fun _ hh => hh.rigid_inv) h
  rfl

private theorem type_opaque {W : World} {Δ g n us r d e j u}
    (hd : W.decl n = some d) (ht : d.ty = e)
    (hn : W.node e = some (.Sort j)) (hl : W.level j = some u)
    (h : Derives W Δ (.vtype g (.neutral (.const n us .Opaque) []) r)) :
    r = .sort (u.under (CEnv.root d.params us)) := by
  obtain ⟨_, hh⟩ := VTypeD.constNil_inv h
  cases hh with
  | headConst hd' _ _ hc =>
    cases hd.symm.trans hd'
    cases hc with
    | constType hd' _ he =>
      cases hd.symm.trans hd'
      rw [ht] at he
      cases he <;> simp_all

private theorem not_prop_opaque {W : World} {Δ n d e j}
    (hd : W.decl n = some d) (ht : d.ty = e) (hparams : d.params = [])
    (hn : W.node e = some (.Sort j)) (hl : W.level j = some Lvl.zero.succ) :
    ¬ Derives W Δ (.isProp (.neutral (.const n [] .Opaque) []) true) := by
  intro h
  cases h with
  | propPi hw hp _ _ _ _ _ =>
    cases whnf_opaque hw
    cases hp
  | propYes hw hv hs hz =>
    cases whnf_opaque hw
    have ht' := type_opaque hd ht hn hl hv
    rw [ht'] at hs
    have eq := CVal.sort.inj (whnf_sort hs)
    have bad := congrFun (eq.symm.trans hz) (fun _ => 0)
    simp [Lvl.under, Lvl.succ, Lvl.zero] at bad

private def NoReverse (n : U32) : Form → Prop
  | .conv x y | .cong x y =>
    x = .rigidVar 1 (.neutral (.const n [] .Opaque) []) →
    y = .rigidVar 0 (.neutral (.const n [] .Inductive) []) → False
  | _ => True

private theorem noReverse {W : World} {Δ f n d e j}
    (hd : W.decl n = some d) (ht : d.ty = e) (hparams : d.params = [])
    (hn : W.node e = some (.Sort j)) (hl : W.level j = some Lvl.zero.succ)
    (h : Derives W Δ f) : NoReverse n f := by
  induction h
  all_goals simp only [NoReverse, CVal.rigidVar] at *
  all_goals try trivial
  all_goals try (intro hx hy; cases hx <;> cases hy)
  all_goals try solve | simp_all [SameClosure, SameHead, natPred, NatZero, IsPi]
  all_goals try solve | exact (no_step_rigid (by assumption)).elim
  all_goals try solve | cases (show Derives W _ (.etaConv _ _) from by assumption)
  case convProof =>
    have eq := type_rigid (k := 1) (t := .neutral (.const n [] .Opaque) []) (by assumption)
    apply not_prop_opaque hd ht hparams hn hl
    rw [← eq]
    assumption
  case convUnit =>
    have eq := type_rigid (k := 1) (t := .neutral (.const n [] .Opaque) []) (by assumption)
    have hw := whnf_opaque (by rw [← eq]; assumption)
    cases hw

/-- Unit conversion accepts the current inductive class on the left and an
opaque representation of the same type on the right. The reversed judgment
has no derivation, even though both recorded classes fit the world. -/
theorem unit_orientation {W : World} {Δ : Ctx} {n ctor e j : U32}
    {d cd : DeclInfo} {ctors all : alloc.vec.Vec U32}
    (hd : W.decl n = some d) (ht : d.ty = e) (hparams : d.params = [])
    (hn : W.node e = some (.Sort j)) (hl : W.level j = some Lvl.zero.succ)
    (hk : d.kind = .Inductive 0#usize 0#usize ctors false reflexive nested all)
    (hc : ctors.val = [ctor]) (hcd : W.decl ctor = some cd)
    (hck : cd.kind = .Constructor n 0#usize 0#usize) :
    let a := CVal.rigidVar 0 (.neutral (.const n [] .Inductive) [])
    let b := CVal.rigidVar 1 (.neutral (.const n [] .Opaque) [])
    ConvD W Δ a b ∧ ¬ ConvD W Δ b a := by
  dsimp only
  constructor
  · apply Derives.convUnit (dir := true) (i := n) (d := d) (cd := cd) (ctor := ctor)
      (ctors := ctors) (all := all) (np := 0#usize) (ni := 0#usize)
      (recursive := false) (cparent := n) (cparams := 0#usize)
      (is := []) (tes := [])
    · simp [IsTypeV, CVal.rigidVar]
    · simp [IsTypeV, CVal.rigidVar]
    · exact .vNeutral .headRigid .spineNil
    · exact .whnfRefl
    · exact ⟨d, 0#usize, ctors, reflexive, nested, all, hd, hk, by simp [hc]⟩
    · exact hd
    · exact hk
    · simp [hc]
    · exact hcd
    · exact hck
    · exact .vNeutral .headRigid .spineNil
    · exact fun _ => .convSpines (by simp [SameHead]) .spinesNil
    · exact fun h => Bool.noConfusion h
  · intro h
    exact noReverse hd ht hparams hn hl h rfl rfl

end Kernel.Proof.Nbe.ConversionSymmetryObstruction
