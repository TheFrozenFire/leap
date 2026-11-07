import Proof.Levels.Identity

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- The terms wrapper preserves expression storage and implements level substitution under every natural valuation. -/
theorem terms_subst_level_spec {names self index u ps args ks vs result self'}
    (hinj : NamesInjective names) (hw : UniversesWF names self.u)
    (hr : LevelReads names self.u.levels index u) (hp : ParamsRead names ps.val ks)
    (ha : List.Forall₂ (LevelReads names self.u.levels) args.val vs)
    (h : term.Terms.subst_level self index ps args = ok (result, self')) :
    self'.scope = self.scope ∧ UniversesWF names self'.u ∧
      ArenaExtends self.u.levels self'.u.levels ∧
      EvalReads names self'.u.levels result (ConLeche.Level.subst ks vs u) := by
  unfold term.Terms.subst_level at h
  obtain ⟨⟨i, univs⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, subst_level_spec hinj hw hr hp ha hu⟩

private theorem subst_nil (vs : List ConLeche.Level) : ConLeche.Level.subst [] vs = id := by
  funext u
  induction u <;> simp_all [ConLeche.Level.subst, ConLeche.Level.subst.go]

/-- An empty parameter list leaves the entire term unchanged. -/
theorem instantiate_nil (vs : List ConLeche.Level) (e : ConLeche.Expr) :
    e.instantiateLevelParams [] vs = e := by
  have hl := subst_nil vs
  induction e <;> simp_all [ConLeche.Expr.instantiateLevelParams]

/-- The public term instantiator's empty-parameter branch refines con-leche instantiation through the arena reading. -/
theorem instantiate_levels_empty_spec {self env locals index e ps args vs result self'}
    (hr : ExprReads self env locals index e) (hp : ps.val = [])
    (h : term.Terms.instantiate_levels self index ps args = ok (result, self')) :
    self' = self ∧ ExprReads self' env locals result (e.instantiateLevelParams [] vs) := by
  unfold term.Terms.instantiate_levels at h
  have he : core.slice.Slice.is_empty ps = ok true := by
    simp [core.slice.Slice.is_empty, Slice.length, hp]
  rw [he] at h
  simp only [bind_ok] at h
  cases Result.ok_injective h
  rw [instantiate_nil]
  exact ⟨rfl, hr⟩

end Kernel.Proof.Levels
