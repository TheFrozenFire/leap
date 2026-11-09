import Proof.Nbe.FrozenValues

open Aeneas Aeneas.Std Result Kernel.Proof.Spec
namespace Kernel.Proof.Nbe

namespace WorldExtends
variable {W W' : World} (growth : WorldExtends W W') (declarations : W'.decl = W.decl)

include growth declarations

omit growth in
/-- Recorded classes keep their meaning when declaration lookup is unchanged. -/
theorem classFits_source {n c} (h : W'.ClassFits n c) : W.ClassFits n c := by
  simpa only [World.ClassFits, World.cls, declarations] using h

omit growth in
/-- Reduction class gates restrict when declaration lookup is unchanged. -/
theorem classIs_source {n c} (h : W'.ClassIs n c) : W.ClassIs n c := by
  simpa only [World.ClassIs, World.cls, declarations] using h

omit growth in
/-- Known declarations restrict with the same declaration table. -/
theorem known_source {k n} (h : W'.Known k n) : W.Known k n := by
  simpa only [World.Known, declarations] using h

omit growth in
/-- Named constant values restrict with the same declaration table. -/
theorem named_source {n us v} (h : W'.Named n us v) : W.Named n us v := by
  simpa only [World.Named, World.ClassFits, World.cls, declarations] using h

/-- Natural constructor witnesses restrict with unchanged known constants and declarations. -/
theorem natCtor_source {k c} (h : NatCtor W' k c) : NatCtor W k c := by
  cases k <;> simpa only [NatCtor, World.Known, World.Named, World.ClassFits,
    World.cls, declarations, growth.known] using h

/-- Native results restrict with unchanged known constants and declarations. -/
theorem nativeResult_source {op a b r} (h : NativeResult W' op a b r) : NativeResult W op a b r := by
  cases op <;> simpa only [NativeResult, World.Known, World.Named, World.ClassFits,
    World.cls, declarations, growth.known] using h

omit growth in
/-- Nonrecursive structure metadata restricts with the same declaration table. -/
theorem nonrecStructure_source {n} (h : NonrecStructure W' n) : NonrecStructure W n := by
  simpa only [NonrecStructure, declarations] using h

omit growth in
/-- Stuck projection certificates restrict with the same declaration table. -/
theorem projStuck_source {h es n i} (p : ProjStuck W' h es n i) : ProjStuck W h es n i := by
  simpa only [ProjStuck, declarations] using p

omit declarations in
/-- Agreement restricts because every baseline occurrence remains an occurrence in the extension. -/
theorem agree_source {e σ σ'} (h : Agree W' e σ σ') : Agree W e σ σ' :=
  ⟨h.1, fun i mentioned => h.2 i (growth.mentions mentioned)⟩

omit declarations in
/-- Frozen closure roots retain their support agreement on restriction. -/
theorem sameClosure_source {x y} (h : SameClosure W' x y) (frozen : x.Frozen W) : SameClosure W x y := by
  obtain ⟨d, b, σ, σ', shape, _, _, subst, domain, body⟩ := h
  rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals cases frozen
  all_goals
      exact ⟨d, b, σ, σ', by simp, (by apply FrozenTerm.present; assumption), (by apply FrozenTerm.present; assumption), subst,
        fun i h => domain i (growth.mentions h), fun i h => body i (growth.mentions h)⟩

omit declarations in
/-- A frozen Π body retains its avoidance certificate on restriction. -/
theorem piAvoids_source (closed : W.Closed) {P} (h : PiAvoids W' P) (frozen : P.Frozen W) : PiAvoids W P := by
  cases P <;> simp only [PiAvoids] at h ⊢
  all_goals cases frozen
  all_goals exact growth.avoids_source closed h (by apply FrozenTerm.present; assumption)

omit declarations in
/-- A frozen Π body retains its variable metadata and binder occurrence on restriction. -/
theorem piUses_source (closed : W.Closed) {P} (h : PiUses W' P) (frozen : P.Frozen W) : PiUses W P := by
  cases P <;> simp only [PiUses] at h ⊢
  all_goals cases frozen
  all_goals
    have present : (W.node _).isSome := FrozenTerm.present (by assumption)
    obtain ⟨m, mask, small | mentioned⟩ := h
    · exact ⟨m, growth.variableMask_source closed mask present, .inl small⟩
    · exact ⟨m, growth.variableMask_source closed mask present, .inr (growth.mentions_back closed mentioned present)⟩
end WorldExtends

/-- Natural constructor expansions contain only frozen values. -/
theorem NatCtor.frozen_in {W k c} (h : NatCtor W k c) (target : World) : c.Frozen target := by
  cases k with
  | zero => obtain ⟨z, _, cl, _, rfl⟩ := h; exact CVal.frozen_const _ _ _ _
  | succ k =>
    obtain ⟨s, cl, _, _, rfl⟩ := h
    exact .neutral .const (by intro a mem; simp only [List.mem_singleton, CElim.app.injEq] at mem; subst a; exact .nat)

/-- Native arithmetic results contain only literals or known constant values. -/
theorem NativeResult.frozen_in {W op a b r} (h : NativeResult W op a b r) (target : World) : r.Frozen target := by
  cases op <;> simp only [NativeResult] at h
  all_goals first
  | solve | obtain ⟨k, _, cl, _, rfl⟩ := h; exact CVal.frozen_const _ _ _ _
  | solve | obtain ⟨_, rfl⟩ := h; exact .nat
  | solve | rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact .nat

end Kernel.Proof.Nbe
