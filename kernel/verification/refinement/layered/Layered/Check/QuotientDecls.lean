import Layered.Check.InstallDecls
import Layered.Check.QuotientDeclareSound
import Layered.Check.QuotientReplayFrame
import Layered.Check.WorkerRetry
import Layered.Check.StageLit
import Layered.Check.ValidateFrameProof
import Layered.Nbe.Physical.EngineTermsFrame
import Layered.Check.CallFacts

/-!
# Closed Declarations across `quotient::declare` (`quotient.rs:44-77`)

A quotient primitive's type is compared with the canonical signature of its kind, whose constants are the
prerequisites `Quot`, `Quot.mk` and `Eq` that `check_primitive` reads as declared rows, and which has no literal.
The checks intern the prerequisites' names and grow the term store, so the older rows and marks keep their
declarations and spellings, and the inserted row names only declared constants.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### Marks across a growing store -/

theorem DepClosed.present {a : parse.Input} (h : DepClosed a) {u : U32} (hm : DepMarked a u) :
    ∃ x, termCell a.t.scope u.val = some x := by
  unfold DepClosed at h
  unfold DepMarked at hm
  cases hr : a.recording_deps
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h hm
    exact (h.present u hm).resolve_left List.not_mem_nil
  · simp only [hr, ↓reduceIte] at h hm
    exact (h.1.2 u hm).resolve_left List.not_mem_nil


theorem nodeBelow_back {a b : scope_backend.Storage} {root e : U32}
    (growth : TermArenasExtend a b) {raw : RawTerm} (decoded : RawTermDenotes (termCell a) root raw)
    (below : NodeBelow (termCell b) root e) :
    NodeBelow (termCell a) root e ∧ ∃ x, termCell a e.val = some x := by
  suffices NodeBelow (termCell a) root e ∧ ∃ r, RawTermDenotes (termCell a) e r by
    obtain ⟨path, _, denotes⟩ := this
    exact ⟨path, rawTermDenotes_cell denotes⟩
  induction below with
  | root => exact ⟨.root, _, decoded⟩
  | child _ cell child ih =>
    obtain ⟨path, _, parent⟩ := ih
    obtain ⟨x, old⟩ := rawTermDenotes_cell parent
    have eq := Option.some.inj ((growth.cells _ _ old).symm.trans cell)
    subst x
    exact ⟨.child path old child, decode_child parent old child⟩


/-- Literal admission across a step that grows the store, keeps the marks and the string flag, and keeps every
spelling. -/
theorem LiteralAdmission.grow_cells {a b : parse.Input} (hok : StoreOK a.t.u.levels a.t.scope) (hdc : DepClosed a)
    (hlit : LiteralAdmission a) (hx : TermArenasExtend a.t.scope b.t.scope)
    (hmark : ∀ u, DepMarked b u → DepMarked a u) (hflag : b.string_package = a.string_package)
    (hsp : ∀ nm ∈ strLitNames, Spelled a.env nm → Spelled b.env nm) : LiteralAdmission b := by
  refine ⟨fun hf nm mem => hsp nm mem (hlit.cached (hflag ▸ hf) nm mem), fun u nm hm hl => ?_⟩
  have hma := hmark u hm
  obtain ⟨y, hy⟩ := hdc.present hma
  obtain ⟨raw, hraw⟩ := hok.terms.decodes u (termCell_some_lt hok.terms.store.packed hy)
  obtain ⟨e, below, needs⟩ := hl
  obtain ⟨below', x, hx'⟩ := nodeBelow_back hx hraw below
  have hcell : ∀ z, termCell b.t.scope e.val = some z → termCell a.t.scope e.val = some z :=
    fun z hz => by rw [hx' , Option.some.inj ((hx.cells _ _ hx').symm.trans hz)]
  have needs' : ((∃ k, termCell a.t.scope e.val = some (.Nat k)) ∧ nm ∈ natLitNames) ∨
      ((∃ s, termCell a.t.scope e.val = some (.Str s)) ∧ nm ∈ strLitNames) := by
    rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨s, cell⟩, mem⟩
    · exact .inl ⟨⟨k, hcell _ cell⟩, mem⟩
    · exact .inr ⟨⟨s, hcell _ cell⟩, mem⟩
  have hnm : nm ∈ strLitNames := by
    rcases needs with ⟨-, mem⟩ | ⟨-, mem⟩
    · exact natLit_strLit _ mem
    · exact mem
  exact hsp nm hnm (hlit.memo u nm hma ⟨e, below', needs'⟩)

end Layered.Check
