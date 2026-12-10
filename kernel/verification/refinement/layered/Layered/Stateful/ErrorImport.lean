import Layered.Stateful.Phys

/-!
# The error importer's term frame

`error::Importer` copies the terms an error refers to from its `source` store into its `target`
store: `Error::attach` imports from the checker's terms into a fresh `Terms`, and `Error::import`
from an attached error's private terms back into the caller's. Every node and level it writes is a
source cell with its children replaced by handles it wrote before, so the target stays a sound,
name-bounded extension of where it started whenever the source's names are bounded too.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check

namespace Layered.Stateful

/-- The importer reads `src` and its target is a sound, name-bounded extension of `t₀`. -/
structure ImporterOK (names : verified_arena.Arena (alloc.sync.Arc Str)) (src t₀ : term.Terms)
    (imp : error.Importer) : Prop where
  source : imp.source = src
  target : TermsPhysOK imp.target
  targetNames : TermNamesIn imp.target names
  grows : TermsPrefix t₀ imp.target

/-- A node `Storage::unpack` returns keeps the names of the store's cells. Route: `unpack` reads the
packed cell at `e` (`arenaCell_of_index`), so `e` is in range and `termCell sc e` is some `m`
(`hok.terms.decodes`); `m` and `n` decode the same packed cell, so they have the same constructor
and name field: follow the case split of `Leap.Refinement.Terms.termCell_of_unpack`, comparing only
the name of `Const` and `Proj` (no `constLevels`, so no 64-bit premise). -/
theorem unpack_cellNames {N : Nat} {L : verified_arena.Arena level_ast.Univ}
    {sc : scope_backend.Storage} {e : U32} {n : expr_ast.Node}
    (hok : StoreOK L sc) (hn : AllCellNames N sc)
    (h : scope_backend.Storage.unpack sc e = .ok n) : CellNamesIn N n := by
  sorry

/-- Writing a level whose names are bounded into the importer's target keeps `ImporterOK`, whatever
the level memo becomes. Route: `term.Terms.level self.target nd` unfolds to this write
(`hlev : term.Terms.level self.target nd = .ok (out, { self.target with u })` by unfolding and the
equation `h`), then `terms_level_phys_frame` and `TermsPrefix.trans`. -/
theorem importer_write_level_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {self : error.Importer} {nd : level_ast.Univ} {out : U32} {u : term.Universes}
    (hi : ImporterOK names src t₀ self) (hnd : UnivNamesIn (arenaLen names) nd)
    (h : term.Universes.level self.target.u nd = .ok (out, u))
    (hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ImporterOK names src t₀ { self with target := { self.target with u }, levels := hm } := by
  sorry

/-- The level import loop keeps `ImporterOK`. Route: `partial_induct error.Importer.level_loop`; a
`ready` entry writes `node1` by `importer_write_level_ok`: `node1` is `Zero`, the source's `Param`
read at `l` (`arenaCell_of_index`, then `hsn.levels`), or `Succ`/`Max`/`IMax` of handles (no
names); the other steps only push to the work list or read the map. -/
theorem importer_level_loop_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hsn : TermNamesIn src names) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (i i' : error.Importer),
      error.Importer.level_loop ret i = .ok i' → ImporterOK names src t₀ i → ImporterOK names src t₀ i' := by
  sorry

/-- `Importer::level` keeps `ImporterOK`. Route: unfold; `importer_level_loop_ok`. -/
theorem importer_level_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hsn : TermNamesIn src names) {i i' : error.Importer} {root r : U32}
    (h : error.Importer.level i root = .ok (r, i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  sorry

/-- The loop importing a constant's levels keeps `ImporterOK`. Route: `partial_induct
error.Importer.expr_loop0_loop0` with `importer_level_ok`. -/
theorem importer_expr_loop0_loop0_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hsn : TermNamesIn src names) :
    ∀ (iter : core.slice.iter.Iter U32) (self : error.Importer) (root : U32)
      (todo : alloc.vec.Vec (U32 × Bool)) (e : U32) (ready : Bool) (e1 : U32) (ready1 : Bool)
      (n n1 : U32) (us : expr_ast.universe_args.UniverseArgs) (imported : alloc.vec.Vec U32)
      (s : Slice U32) (t t1 : term.Terms) (out : error.Importer × alloc.vec.Vec U32),
      error.Importer.expr_loop0_loop0 iter self root todo e ready e1 ready1 n n1 us imported s t t1 =
        .ok out →
      ImporterOK names src t₀ self → ImporterOK names src t₀ out.1 := by
  sorry

/-- Writing a node whose names are bounded into the importer's target keeps `ImporterOK`, whatever
the memo map becomes. Route: `terms_node_phys_frame` on `self.target`, then `TermsPrefix.trans`;
`source` is untouched. -/
theorem importer_write_node_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {self : error.Importer} {nd : expr_ast.Node} {out : U32} {t2 : term.Terms}
    (hi : ImporterOK names src t₀ self) (hnd : NodeNamesIn (arenaLen names) nd)
    (h : term.Terms.node self.target nd = .ok (out, t2))
    (hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ImporterOK names src t₀ { self with target := t2, exprs := hm } := by
  sorry

/-- Writing a constant whose name is bounded into the importer's target keeps `ImporterOK`. Route:
`terms_constant_phys_frame`, then as `importer_write_node_ok`. -/
theorem importer_write_constant_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} {self : error.Importer} {n out : U32} {us : Slice U32} {t1 : term.Terms}
    (hi : ImporterOK names src t₀ self) (hn : n.val < arenaLen names)
    (h : term.Terms.constant self.target n us = .ok (out, t1))
    (hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ImporterOK names src t₀ { self with target := t1, exprs := hm } := by
  sorry

/-- The expression import loop keeps `ImporterOK`. Route: `partial_induct error.Importer.expr_loop0`.
A `ready` entry unpacks the source cell (`unpack_cellNames` with `hst.store` and
`allCellNames_of_termNamesIn hsn`), then each node kind is one sub-step and one write. `Sort`:
`importer_level_ok`, then `importer_write_node_ok`. `Const`: `importer_expr_loop0_loop0_ok`, then
`importer_write_constant_ok` (the name is the unpacked cell's). App/Lam/Pi/Let/Proj and the leaf
kinds: the children are map reads that leave the importer unchanged, then `importer_write_node_ok`
(the written node has the unpacked cell's names). The other steps only push to the work list or
read the map. -/
theorem importer_expr_loop0_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hst : TermsPhysOK src) (hsn : TermNamesIn src names) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (i : error.Importer) (root : U32) (t : term.Terms)
      (i' : error.Importer),
      error.Importer.expr_loop0 ret i root t = .ok i' →
      ImporterOK names src t₀ i → ImporterOK names src t₀ i' := by
  sorry

/-- `Importer::expr` keeps `ImporterOK`. Route: unfold; `importer_expr_loop0_ok`. -/
theorem importer_expr_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hst : TermsPhysOK src) (hsn : TermNamesIn src names) {i i' : error.Importer} {root r : U32}
    (h : error.Importer.expr i root = .ok (r, i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  sorry

/-- `LocalDeclaration::import_exprs` keeps `ImporterOK`. Route: unfold; `importer_expr_ok` on each
imported expression. -/
theorem localDeclaration_import_exprs_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names)
    {ld ld' : error.LocalDeclaration} {i i' : error.Importer}
    (h : error.LocalDeclaration.import_exprs ld i = .ok (ld', i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  sorry

/-- `LocalContext::import_exprs` keeps `ImporterOK`. Route: unfold; `partial_induct` on
`import_exprs_loop0` and `import_exprs_loop1` with `localDeclaration_import_exprs_ok`. -/
theorem localContext_import_exprs_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names)
    {lc lc' : error.LocalContext} {i i' : error.Importer}
    (h : error.LocalContext.import_exprs lc i = .ok (lc', i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  sorry

/-- `KernelException::import_exprs` keeps `ImporterOK`. Route: unfold and split on the exception;
each arm chains `importer_expr_ok` and `localContext_import_exprs_ok`. -/
theorem kernelException_import_exprs_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names)
    {ke ke' : error.KernelException} {i i' : error.Importer}
    (h : error.KernelException.import_exprs ke i = .ok (ke', i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  sorry

/-- `Error::import`'s loop over the provisional constants keeps `ImporterOK`. Route:
`partial_induct error.ErrorDiagnostic.import_loop` with `importer_expr_ok`. -/
theorem errorDiagnostic_import_loop_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names) :
    ∀ (v : alloc.vec.Vec declaration.Signature) (i : error.Importer) (index : Usize)
      (out : alloc.vec.Vec declaration.Signature × error.Importer),
      error.ErrorDiagnostic.import_loop v i index = .ok out →
      ImporterOK names src t₀ i → ImporterOK names src t₀ out.2 := by
  sorry

/-- `Diagnostic::attach`'s loop over the provisional constants keeps `ImporterOK`. Route:
`partial_induct error.Diagnostic.attach_loop0` with `importer_expr_ok`. -/
theorem diagnostic_attach_loop0_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names) :
    ∀ (i : error.Importer) (pcs : alloc.vec.Vec declaration.Signature) (index : Usize)
      (out : error.Importer × alloc.vec.Vec declaration.Signature × Usize),
      error.Diagnostic.attach_loop0 i pcs index = .ok out →
      ImporterOK names src t₀ i → ImporterOK names src t₀ out.1 := by
  sorry

/-- A fresh `Terms` is sound and holds no name. Route: `Check.terms_new_invariants` (no cells, so
`TermNamesIn` is vacuous; its level cells are `inputNewSrcLevels`, whose only cell is `Zero`). -/
theorem terms_new_phys_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {t : term.Terms}
    (h : term.Terms.new = .ok t) : TermsPhysOK t ∧ TermNamesIn t names := by
  sorry

end Layered.Stateful
