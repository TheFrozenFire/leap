import Proof.Native.DependencyReading
import Proof.Native.PackageReading

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- Every explicit constant in a checked reference declaration's type becomes
a checked member of the same closed package, including when the expression
comparison reuses a memo entry. -/
theorem CheckedPackage.type_dependency {t e r ids}
    (actualNodes : Spec.ArenaWF t.scope.nodes) (actualLevels : Spec.ArenaWF t.u.levels)
    (referenceNodes : Spec.ArenaWF r.input.t.scope.nodes) (referenceLevels : Spec.ArenaWF r.input.t.u.levels)
    (h : CheckedPackage t e r ids)
    {n raw ci name_} (hn : n ∈ ids)
    (hd : r.declarations.contents.lookup n = some raw)
    (hr : Spec.DeclReads r.input.t r.input.env raw ci)
    (ho : ConstantOccurs name_ ci.toConstantVal.type) :
    ∃ k ∈ ids, Spec.CNameReads r.input.env k name_ := by
  obtain ⟨out, hc, hdeps, _⟩ := h n hn
  obtain ⟨actualId, actual, expected, memo, typed, display, _, _, he,
    _, hmemo, _, _, _, _, ht, hk⟩ := hc
  obtain rfl := Option.some.inj (hd.symm.trans he)
  cases hr with
  | decl hv hkind =>
    have hsig := kindReads_signature hkind
    rw [hsig] at ho
    obtain ⟨k, hmem, hname⟩ := match_expr_constant_dependency ⟨actualLevels, referenceLevels, actualNodes, referenceNodes⟩ hmemo hmemo ht hv.type ho
    have hg := (match_kind_trace hk).growth
    exact ⟨k, hdeps k (hg.dependencies k hmem), by
      simpa only [declarationMatcher] using hname⟩

/-- Every explicit constant in a fixed member's type belongs to the semantic
whole-package reading, not just to an implementation worklist. -/
theorem CheckedPackage.type_dependency_name {t e r ids pinned}
    (actualNodes : Spec.ArenaWF t.scope.nodes) (actualLevels : Spec.ArenaWF t.u.levels)
    (referenceNodes : Spec.ArenaWF r.input.t.scope.nodes) (referenceLevels : Spec.ArenaWF r.input.t.u.levels)
    (h : CheckedPackage t e r ids) (hp : ReferenceReads r pinned)
    {n raw ci name_} (hn : n ∈ ids)
    (hd : r.declarations.contents.lookup n = some raw)
    (hr : Spec.DeclReads r.input.t r.input.env raw ci)
    (ho : ConstantOccurs name_ ci.toConstantVal.type) :
    name_ ∈ packageNames r pinned ids := by
  classical
  obtain ⟨k, hk, hname⟩ := h.type_dependency actualNodes actualLevels referenceNodes referenceLevels hn hd hr ho
  obtain ⟨out, hc, _⟩ := h k hk
  obtain ⟨_, _, expected, _, _, _, _, _, he, _⟩ := hc
  obtain ⟨ci, hm, hn', _⟩ := hp.entry he
  obtain rfl := hn'.functional hname
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨ci, hm, rfl⟩, decide_eq_true ⟨k, hk, hname⟩⟩

end Kernel.Proof.Native
