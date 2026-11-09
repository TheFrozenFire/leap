import Proof.Nbe.UniverseSyntaxBT

namespace Kernel.Proof.Nbe

/-- An actual inert string expansion retains its universe support through its supplied weak-head reduction. -/
theorem universeVal_of_inert_string_exposure {W Δ e c c'}
    (hc : Derives W Δ (.strCtor (.str e) c)) (hu : UniverseVal W c)
    (hi : UniverseInert c) (hw : WhnfD W Δ c c') : UniverseVal W c' := by
  cases hi.whnf hw
  exact hu

end Kernel.Proof.Nbe
