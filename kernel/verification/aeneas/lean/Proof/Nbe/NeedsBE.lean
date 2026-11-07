import Proof.Nbe.Contracts

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.NeedsBE

/-- Universe-store well-formedness and world coverage give a world reading for
every occupied source level handle. -/
theorem world_level_of_occupied {W names en j node}
    (hm : WorldMatches W names en)
    (hw : Levels.UniversesWF names en.t.u)
    (hn : (Spec.arenaData en.t.u.levels)[j.val]? = some node) :
    ∃ u, Spec.LevelReads names en.t.u.levels j u ∧
      W.level j = some (fun φ => ConLeche.Level.eval φ u) := by
  obtain ⟨u, hu⟩ := hw.reads j node hn
  exact ⟨u, hu, hm.levelsComplete j u (hm.nameKeys ▸ hu)⟩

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
theorem levelsComplete_of_construction {W en} (hc : WorldLevelConstruction W en) :
    LevelsComplete W en := by
  intro j u hu
  rw [hc]
  have hex : ∃ u, Spec.LevelReads en.env.name_keys en.t.u.levels j u := ⟨u, hu⟩
  simp only [sourceLevels, dif_pos hex]
  rw [hu.functional hex.choose_spec]

end Kernel.Proof.Nbe.NeedsBE
