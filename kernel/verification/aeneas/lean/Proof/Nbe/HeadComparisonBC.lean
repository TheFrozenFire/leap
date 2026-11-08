import Proof.Nbe.LevelListEquality
import Proof.Nbe.NeedsBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

private theorem head_eq_of_true {a b : nbe.Head}
    (h : nbe.Head.Insts.CoreCmpPartialEqHead.eq a b = ok true) : a = b := by
  cases a <;> cases b <;>
    simp [nbe.Head.Insts.CoreCmpPartialEqHead.eq, nbe.Head.read_discriminant,
      core.cmp.impls.PartialEqU32.eq, nbe.V.Insts.CoreCmpPartialEqV.eq,
      nbe.List.Insts.CoreCmpPartialEqList.eq, lift, bind_ok] at h ⊢
  case Var.Var => split at h <;> simp_all
  case Local.Local => exact h
  case Const.Const n l c n' l' c' =>
    split at h
    · split at h
      · cases c <;> cases c' <;>
          simp_all [nbe.Class.Insts.CoreCmpPartialEqClass.eq, nbe.Class.read_discriminant]
      · simp at h
    · simp at h

private theorem sameHead_refl (h : CHead) : SameHead h h := by
  cases h <;> simp [SameHead]

/-- The generated head comparison preserves the engine and identifies matching neutral heads. -/
theorem NeedsBC.sameHeadGeneral_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.SameHeadGeneralSpec W names := by
  intro self x y answer en hc G Δ a b hi ha hb _ _
  obtain ⟨sx, hsx⟩ := Option.isSome_iff_exists.mp ha.isSome
  obtain ⟨sy, hsy⟩ := Option.isSome_iff_exists.mp hb.isSome
  obtain ⟨view, hv, hx⟩ := engine_view_val hsx
  cases Result.ok_injective hv
  obtain ⟨view, hv, hy⟩ := engine_view_val hsy
  cases Result.ok_injective hv
  unfold nbe.Engine.same_head at hc
  simp only [nbe.Engine.view, bind_ok, hx, hy] at hc
  cases sx <;> simp only at hc
  all_goals try
    cases Result.ok_injective hc
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h ht => by cases h; cases ht⟩
  rename_i rhx spx
  cases sy <;> simp only at hc
  all_goals try
    cases Result.ok_injective hc
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h ht => by cases h; cases ht⟩
  rename_i rhy spy
  obtain ⟨chx, esx, rfl, hhx, _⟩ := reads_neutral hsx ha
  obtain ⟨chy, esy, rfl, hhy, _⟩ := reads_neutral hsy hb
  have ordinary : ∀ answer, nbe.Head.Insts.CoreCmpPartialEqHead.eq rhx rhy = ok answer →
      EnginePost W names G Δ self (.Ok answer, self) (fun _ _ _ r => r = true →
        ∃ hx ex hy ey, CVal.neutral chx esx = .neutral hx ex ∧
          CVal.neutral chy esy = .neutral hy ey ∧ SameHead hx hy) := by
    intro answer heq
    refine ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h ht => ?_⟩
    cases h
    subst answer
    have eq := head_eq_of_true heq
    cases eq
    have same := hhx.functional hhy
    subst chy
    exact ⟨chx, esx, chx, esy, rfl, rfl, sameHead_refl chx⟩
  cases rhx <;> cases rhy <;> simp only at hc
  all_goals try
    obtain ⟨answer', heq, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    exact ordinary answer heq
  rename_i nx lx cx ny ly cy
  split at hc
  · rename_i he
    subst ny
    cases hhx with
    | const hnm hlx =>
      cases hhy with
      | const hnm hly =>
        obtain ⟨G', Δ', hg, hf, hi', hx, result⟩ :=
          NeedsBR.levelsEq_spec W names self lx ly _ hc G Δ _ _ hi hlx hly
        refine ⟨G', Δ', hg, hf, hi', hx, fun _ hr ht => ?_⟩
        exact ⟨_, _, _, _, rfl, rfl, rfl, result _ hr ht⟩
  · cases Result.ok_injective hc
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h ht => by cases h; cases ht⟩

/-- On readable neutrals, head comparison certifies the same-head relation. -/
theorem NeedsBC.sameHead_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.SameHeadSpec W names := by
  intro self x y answer en hc G Δ hx ex hy ey hi ha hb hux huy
  obtain ⟨G', Δ', hg, hf, hi', hs, hq⟩ :=
    NeedsBC.sameHeadGeneral_spec W names self x y answer en hc G Δ _ _ hi ha hb hux huy
  refine ⟨G', Δ', hg, hf, hi', hs, fun _ hr ht => ?_⟩
  obtain ⟨_, _, _, _, he1, he2, same⟩ := hq _ hr ht
  cases he1
  cases he2
  exact same

end Kernel.Proof.Nbe
