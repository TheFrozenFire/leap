import Proof.Terms.ScopeOperations
import Proof.Terms.TermEffects
import Proof.Terms.RangeAbstraction
import Proof.Terms.InstanceLifecycle

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Canonical and imported construction retain all persistent scope caches. -/
theorem storage_node_all_scope_frame {s node leaf hints out}
    (h : scope_backend.Storage.node s node leaf hints = ok out) : ScopeFrame s out.2 := by
  cases node with
  | Free var => exact free_variable_scope_frame h
  | _ => exact storage_node_scope_frame (by intro i; simp) h

/-- Imported construction preserves the canonical free-local table. -/
theorem FreeNamesWF.import_node {t t' : term.Terms} {node result} (hw : FreeNamesWF t.scope)
    (h : term.Terms.import_node t node = ok (result, t')) : FreeNamesWF t'.scope := by
  unfold term.Terms.import_node scope_backend.Storage.import at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases node <;> exact hw.storage_node hc

/-- Importing syntax retains the scope-cache records and their argument context. -/
theorem import_node_scope_frame {t t' : term.Terms} {node result}
    (h : term.Terms.import_node t node = ok (result, t')) : ScopeFrame t.scope t'.scope := by
  unfold term.Terms.import_node scope_backend.Storage.import at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases node <;> exact storage_node_all_scope_frame hc

/-- Importing syntax retains the universe-instance context and memo. -/
theorem import_node_instance_frame {t t' : term.Terms} {node result}
    (h : term.Terms.import_node t node = ok (result, t')) : InstanceFrame t t' := by
  unfold term.Terms.import_node at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

/-- Appending imported syntax changes no scope-operation cache. -/
theorem append_scope_frame {s s' node metadata index}
    (h : scope_backend.Storage.append s node metadata = ok (index, s')) : ScopeFrame s s' := by
  unfold scope_backend.Storage.append at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Forking retains canonical free-local representatives. -/
theorem FreeNamesWF.terms_fork {t t' : term.Terms} (hw : FreeNamesWF t.scope)
    (h : term.Terms.fork t = ok t') : FreeNamesWF t'.scope := by
  unfold term.Terms.fork at h
  obtain ⟨_, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hw.fork hs

/-- Committing storage retains canonical free-local representatives. -/
theorem FreeNamesWF.terms_freeze {t t' : term.Terms} (hw : FreeNamesWF t.scope)
    (h : term.Terms.freeze t = ok t') : FreeNamesWF t'.scope := by
  unfold term.Terms.freeze at h
  obtain ⟨⟨flag, scope⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hw.freeze hs

/-- Rewinding retains the unique representatives of surviving free locals. -/
theorem FreeNamesWF.terms_rewind {t t' : term.Terms} {checkpoint} (hw : FreeNamesWF t.scope)
    (h : term.Terms.rewind t checkpoint = ok t') : FreeNamesWF t'.scope := by
  unfold term.Terms.rewind at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨flag, scope⟩, hs, h⟩ := bind_eq_ok h
  cases flag with
  | false => simp [massert] at h
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hw.rewind hs

/-- Capacity reservation retains scope-cache records and canonical free-local representatives. -/
theorem reserve_frames {t t' : term.Terms} {n}
    (h : term.Terms.reserve t n = ok t') :
    ScopeFrame t.scope t'.scope ∧ InstanceFrame t t' ∧
      (FreeNamesWF t.scope → FreeNamesWF t'.scope) := by
  unfold term.Terms.reserve at h
  obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro hw
  exact hw.frame (by simpa only [arena_reserve_eq hn] using hw.storage) rfl
    (fun _ _ hi => by simpa only [arena_reserve hn] using hi)

/-- Extending well-formed universes preserves the existing expression store and metadata. -/
theorem TermsWF.extend_universes {t env locals u'} (hw : TermsWF t env locals)
    (hu : Kernel.Proof.Levels.UniversesWF env.name_keys u')
    (he : ArenaExtends t.u.levels u'.levels) : TermsWF {t with u := u'} env locals := by
  have hg : ReadingExtends t {t with u := u'} env env := ⟨.refl _, he, .refl _⟩
  refine ⟨hu, hw.lengths, hw.earlier, ?_, ?_, hw.nodes, hw.metas⟩
  · intro index node hi
    obtain ⟨x, hr⟩ := hw.reads index node hi
    exact ⟨x, hr.mono hg⟩
  · intro index x metadata hr hm
    obtain ⟨node, hi, _⟩ := exprReads_node hr
    obtain ⟨y, hy⟩ := hw.reads index node hi
    rw [hr.functional (hy.mono hg)]
    exact hw.metadata index y metadata hy hm

end Kernel.Proof.Terms
