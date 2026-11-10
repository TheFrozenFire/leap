import Proof.Terms.NodeEq
import Proof.Terms.Interning
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Appending a syntax node preserves prior readings and gives the fresh handle its immediate constructor reading. -/
theorem node_append_reads {before after : term.Terms} {e : env.Environment}
    {locals node x id}
    (hr : Terms.NodeReads before e locals node x)
    (hn : arenaData after.scope.nodes = arenaData before.scope.nodes ++ [node])
    (hi : id.val = (arenaData before.scope.nodes).length)
    (hu : arenaData after.u.levels = arenaData before.u.levels) :
    ReadingExtends before after e e ∧ ExprReads after e locals id x := by
  have he : ReadingExtends before after e e :=
    ⟨arenaExtends_of_prefix (by rw [hn]; exact List.prefix_append _ _),
      fun _ _ h => hu ▸ h, .refl _⟩
  refine ⟨he, (hr.mono he).at ?_⟩
  rw [hn, hi]
  simp

/-- Successful closed-syntax node construction preserves readings and validates every reused hint. -/
theorem storage_node_reads {t : term.Terms} {e : env.Environment} {node leaf useHints x id storage}
    (hw : ArenaWF t.scope.nodes)
    (hr : Terms.NodeReads t e noLocals node x)
    (h : scope_backend.Storage.node t.scope node leaf useHints = ok (some id, storage)) :
    ReadingExtends t {t with scope := storage} e e ∧
      ExprReads {t with scope := storage} e noLocals id x := by
  obtain ⟨growth, reading⟩ := Terms.storage_node_spec hw hr h
  exact ⟨⟨growth, .refl _, .refl _⟩, reading id rfl⟩

/-- Importing a closed node validates reused leaves and appends compound syntax without changing its reading. -/
theorem storage_import_reads {t : term.Terms} {e : env.Environment} {node x id storage}
    (hw : ArenaWF t.scope.nodes)
    (hr : Terms.NodeReads t e noLocals node x)
    (h : scope_backend.Storage.import t.scope node t.u.levels = ok (some id, storage)) :
    ReadingExtends t {t with scope := storage} e e ∧
      ExprReads {t with scope := storage} e noLocals id x := by
  unfold scope_backend.Storage.import at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨leaf, _, h⟩ := step
  cases node <;> exact storage_node_reads hw hr h

/-- The generated importer preserves all existing readings and realizes the requested closed constructor. -/
theorem import_node_reads {before after : term.Terms} {e : env.Environment} {node x id}
    (hw : ArenaWF before.scope.nodes)
    (hr : Terms.NodeReads before e noLocals node x)
    (h : term.Terms.import_node before node = ok (id, after)) :
    ReadingExtends before after e e ∧ ExprReads after e noLocals id x := by
  unfold term.Terms.import_node at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨⟨result, storage⟩, hs, h⟩ := step
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases result with
  | none => simp [core.option.Option.expect] at h
  | some index =>
    simp only [core.option.Option.expect, Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    exact storage_import_reads hw hr hs

/-- The generated compound importer stores the supplied constructor without changing its children or universe store. -/
theorem import_compound_reads {before after : term.Terms} {e : env.Environment} {node x id}
    (hw : BaseWF (alloc.sync.Arc.deref before.scope.nodes.base))
    (hr : Terms.NodeReads before e noLocals node x)
    (h : term.Terms.import_compound before node = ok (id, after)) :
    ReadingExtends before after e e ∧ ExprReads after e noLocals id x := by
  unfold term.Terms.import_compound at h
  repeat' (first
    | (guard_cursor_call h scope_backend.Storage.append
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨index, storage⟩, hs, h⟩ := step
       cases Result.ok_injective h
       exact Terms.append_reads hw hr hs)
    | dependency_step h)

end
end Kernel.Proof.Reader
