import Proof.Nbe.Contracts

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.NeedsBE

/-- World coverage gives an exact reading for every occupied source universe handle. -/
theorem world_level_of_occupied {W names en j node}
    (hm : WorldMatches W names en)
    (hn : (Spec.arenaData en.t.u.levels)[j.val]? = some node) :
    ∃ u, Spec.LevelReads names en.t.u.levels j u ∧
      W.level j = some (fun φ => ConLeche.Level.eval φ u) := by
  obtain ⟨u, hu, hW⟩ := hm.levelsComplete j node hn
  exact ⟨u, hm.nameKeys.symm ▸ hu, hW⟩

open Classical in
/-- The source universe arena interpreted at every assignment. -/
noncomputable def sourceLevels (en : nbe.Engine) (j : U32) : Option Lvl :=
  if h : ∃ u, Spec.LevelReads en.env.name_keys en.t.u.levels j u then
    some (fun φ => ConLeche.Level.eval φ h.choose)
  else none

/-- The universe package's world-construction obligation: the world's source
level map is the interpretation of the engine's source universe arena. -/
def WorldLevelConstruction (W : World) (en : nbe.Engine) : Prop :=
  W.level = sourceLevels en

/-- World construction from source readings establishes level coverage. -/
theorem levelsComplete_of_construction {W en}
    (hw : Levels.UniversesWF en.env.name_keys en.t.u)
    (hc : WorldLevelConstruction W en) : LevelsComplete W en := by
  intro j node hn
  obtain ⟨u, hu⟩ := hw.reads j node hn
  refine ⟨u, hu, ?_⟩
  rw [hc]
  have hex : ∃ u, Spec.LevelReads en.env.name_keys en.t.u.levels j u := ⟨u, hu⟩
  simp only [sourceLevels, dite_eq_left hex]
  rw [hu.functional hex.choose_spec]

end Kernel.Proof.Nbe.NeedsBE
