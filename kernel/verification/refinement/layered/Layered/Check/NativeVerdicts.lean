import Layered.Check.EngineWorld
import Layered.Check.VerifierCalls
import Layered.Nbe.Physical.InvBatchC1

/-! # Provenance of the native verifier's positive cache entries -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical
open Leap.Host Leap.Host.PureRun Leap.Statement

namespace Layered.Check

private theorem cells_of_values {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : ArenaWF a) (hb : ArenaWF b) (h : arenaVals a = arenaVals b) :
    arenaCell a = arenaCell b := by
  funext i
  rw [arenaCell_eq_vals ha, arenaCell_eq_vals hb, h]

theorem TermArenasEq.refl (a : scope_backend.Storage) : TermArenasEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TermArenasEq.symm {a b : scope_backend.Storage} (h : TermArenasEq a b) : TermArenasEq b a :=
  ⟨h.packed.symm, h.extra.symm, h.level_args.symm, h.wide_masks.symm, h.nats.symm, h.strs.symm⟩

theorem TermArenasEq.trans {a b c : scope_backend.Storage} (h : TermArenasEq a b) (k : TermArenasEq b c) :
    TermArenasEq a c :=
  ⟨h.packed.trans k.packed, h.extra.trans k.extra, h.level_args.trans k.level_args,
    h.wide_masks.trans k.wide_masks, h.nats.trans k.nats, h.strs.trans k.strs⟩

/-- Stores whose term arenas hold the same values extend each other cell for cell. -/
theorem TermArenasEq.extends {a b : scope_backend.Storage} (h : TermArenasEq a b) (wa : TermStoreWF a)
    (wb : TermStoreWF b) : TermArenasExtend a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i x hx
  · rwa [← cells_of_values wa.packed wb.packed h.packed]
  · rwa [← cells_of_values wa.extra wb.extra h.extra]
  · rwa [← cells_of_values wa.level_args wb.level_args h.level_args]
  · rwa [← cells_of_values wa.wide_masks wb.wide_masks h.wide_masks]
  · rwa [← cells_of_values wa.nats wb.nats h.nats]
  · rwa [← cells_of_values wa.strs wb.strs h.strs]

/-- Stores whose term arenas hold the same values read the same terms. -/
theorem TermArenasEq.cells_eq {a b : scope_backend.Storage} (h : TermArenasEq a b) (wa : TermStoreWF a)
    (wb : TermStoreWF b) : termCell a = termCell b := by
  have x := h.extends wa wb
  have y := h.symm.extends wb wa
  funext i
  cases ha : termCell a i with
  | none =>
    cases hb : termCell b i with
    | none => rfl
    | some v => rw [y.cells i v hb] at ha; cases ha
  | some v => exact (x.cells i v ha).symm

theorem NativeMatch.of_equal_cells {t t' : term.Terms} {ev ctx n}
    (hx : TermArenasEq t'.scope t.scope) (hw : TermStoreWF t.scope) (hw' : TermStoreWF t'.scope)
    (hl : arenaCell t'.u.levels = arenaCell t.u.levels)
    (h : NativeMatch t ev ctx n) : NativeMatch t' ev ctx n :=
  h.grow (hx.symm.extends hw hw') (fun _ _ hy => hl ▸ hy)
    (.refl _) (.refl _) (fun _ _ _ p => p) (fun _ d hd => ⟨d, hd, RowKept.refl d⟩)

/-- A returning verifier or recorder preserves its entry cells and carries its output verdicts. -/
structure NativeRecordPost (t out : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) (after : NativeVerdicts) : Prop where
  store : StoreOK out.u.levels out.scope
  levels : LevelArenaWF out.u.levels
  inst : InstOK out
  env : EnvOK out ev ctx rows
  closed : DeclsClosed out ev
  nodes : termCell out.scope = termCell t.scope
  levelCells : arenaCell out.u.levels = arenaCell t.u.levels
  arenas : TermArenasEq out.scope t.scope
  packing : PackingKeep t out
  bounds : out.scope.free_bounds = t.scope.free_bounds
  verdicts : VerdictsOK out ev ctx after

theorem NativeRecordPost.refl {t ev ctx rows vs} (store : StoreOK t.u.levels t.scope)
    (levels : LevelArenaWF t.u.levels) (inst : InstOK t) (env : EnvOK t ev ctx rows)
    (closed : DeclsClosed t ev) (verdicts : VerdictsOK t ev ctx vs) :
    NativeRecordPost t t ev ctx rows vs :=
  ⟨store, levels, inst, env, closed, rfl, rfl, .refl _, .refl _, rfl, verdicts⟩

theorem NativeRecordPost.trans {t mid out ev ctx rows before after}
    (first : NativeRecordPost t mid ev ctx rows before) (last : NativeRecordPost mid out ev ctx rows after) :
    NativeRecordPost t out ev ctx rows after :=
  ⟨last.store, last.levels, last.inst, last.env, last.closed, last.nodes.trans first.nodes,
    last.levelCells.trans first.levelCells, last.arenas.trans first.arenas, first.packing.trans last.packing,
    last.bounds.trans first.bounds, last.verdicts⟩

/-- The verifier's actual rewind preserves the entry cells and the verdicts created by its dependency subruns. -/
theorem native_verify_frameP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {kn : nbe.Known} {vs after : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (env : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = .ok kn) (resolved : KnownResolutions ev ctx kn)
    (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.verify t ev ctx vs n
      body.eval body.entry q = .ok ((accepted, out, after), rest)) :
    NativeRecordPost t out ev ctx rows after := by
  sorry

/-- A cached authorization reuses its receipt, and a successful miss records its generated verifier subrun. -/
theorem authorized_verdictsP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {kn : nbe.Known} {vs after : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (env : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = .ok kn) (resolved : KnownResolutions ev ctx kn)
    (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.authorized t ev ctx vs n
      body.eval body.entry q = .ok ((accepted, out, after), rest)) :
    NativeRecordPost t out ev ctx rows after ∧ (accepted = true → NativeMatch out ev ctx n) := by
  rcases nativeAuthorized_callsP run with ⟨found, rfl, rfl, _⟩ | ⟨_, next, previous, verified, insert⟩
  · exact ⟨.refl store levels inst env closed prior, fun yes => prior n (yes ▸ hashmap_get_mem_u32 found)⟩
  · have post := native_verify_frameP store levels inst env known resolved closed prior legal verified
    have root (yes : accepted = true) : NativeMatch out ev ctx n := by
      obtain ⟨used, _, receipt⟩ := NativeVerifierRun.of_run legal (yes ▸ verified)
      exact NativeMatch.of_equal_cells post.arenas store.terms.store post.store.terms.store post.levelCells
        (.run store levels inst env known resolved closed prior receipt)
    refine ⟨{ post with verdicts := ?_ }, root⟩
    intro m member
    rcases hashmap_insert_mem_u32 insert m true member with ⟨rfl, yes⟩ | old
    · exact root yes.symm
    · exact post.verdicts _ old

/-- The generated recording loop preserves the entry cells and supplies provenance for its entire output map. -/
theorem record_frame_verdictsP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {kn : nbe.Known} {vs after : NativeVerdicts} {ops : Slice U32}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (env : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = .ok kn) (resolved : KnownResolutions ev ctx kn)
    (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.record t ev ctx vs ops
      body.eval body.entry q = .ok ((out, after), rest)) :
    NativeRecordPost t out ev ctx rows after := by
  refine nativeRecord_frameP (P := fun next verdicts => NativeRecordPost t next ev ctx rows verdicts)
    (fun first legal step => ?_) (.refl store levels inst env closed prior) legal run
  exact first.trans (authorized_verdictsP first.store first.levels first.inst first.env known resolved
    first.closed first.verdicts legal step).1

end Layered.Check
