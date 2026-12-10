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

/-- The importer's memo map. -/
abbrev ImportMemo := std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- The memo read `m[k]` of the importer's arms. -/
noncomputable abbrev importerIndex (m : ImportMemo) (k : U32) : Result U32 :=
  std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k

/-- The memo write `m.insert k v` of the importer's arms. -/
noncomputable abbrev importerInsert (m : ImportMemo) (k v : U32) : Result (Option U32 × ImportMemo) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v

/-- What a `ready` arm of the expression import loop hands on: a node to write with the importer it
was read under, or (for a constant) an importer that already wrote it. -/
def ImporterReadyOK (names : verified_arena.Arena (alloc.sync.Arc Str)) (src t₀ : term.Terms) :
    (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool)) → Prop
  | .inl (self, _, nd) => ImporterOK names src t₀ self ∧ NodeNamesIn (arenaLen names) nd
  | .inr (self, _) => ImporterOK names src t₀ self

/-- The `Sort` arm. Route: `importer_level_ok`; `NodeNamesIn` of a `Sort` is `True`. -/
theorem importer_ready_sort_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hsn : TermNamesIn src names) {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {l : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let (i1, self) ← error.Importer.level i l
      Result.ok (Sum.inl (self, ret1, expr_ast.Node.Sort i1))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  sorry

/-- The `Const` arm: its levels are imported, then the constant is written. Route: the two `deref`s
and `Slice.iter` are pure; `importer_expr_loop0_loop0_ok`, then `importer_write_constant_ok` (the
name `n` is the unpacked cell's, `hn`). -/
theorem importer_ready_const_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hsn : TermNamesIn src names) {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)}
    {root e n : U32} {ready : Bool} {us : expr_ast.universe_args.UniverseArgs} {t : term.Terms}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i) (hn : n.val < arenaLen names)
    (h : (do
      let s4 ← expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us
      let i1 := Slice.len s4
      let imported := alloc.vec.Vec.with_capacity U32 i1
      let s5 ← expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us
      let iter ← core.slice.Slice.iter s5
      let (i2, us1) ← error.Importer.expr_loop0_loop0 iter i root ret1 e ready e ready n n us imported s5 t i.source
      let s6 := alloc.vec.Vec.deref us1
      let (out, t1) ← term.Terms.constant i2.target n s6
      let (_, hm) ← importerInsert i2.exprs e out
      Result.ok (Sum.inr ({ i2 with target := t1, exprs := hm }, ret1))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  sorry

/-- The `App` arm: two memo reads, the importer unchanged. Route: peel the reads (`bind_eq_ok`),
`hi`, `trivial`. -/
theorem importer_ready_app_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {a b1 : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let i1 ← importerIndex i.exprs a
      let i2 ← importerIndex i.exprs b1
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.App i1 i2))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  sorry

/-- The `Lam` arm. Route: as `importer_ready_app_ok`. -/
theorem importer_ready_lam_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {a b1 : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let i1 ← importerIndex i.exprs a
      let i2 ← importerIndex i.exprs b1
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.Lam i1 i2))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  sorry

/-- The `Pi` arm. Route: as `importer_ready_app_ok`. -/
theorem importer_ready_pi_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {a b1 : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let i1 ← importerIndex i.exprs a
      let i2 ← importerIndex i.exprs b1
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.Pi i1 i2))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  sorry

/-- The `Let` arm: three memo reads. Route: as `importer_ready_app_ok`. -/
theorem importer_ready_let_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {a b1 c : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let i1 ← importerIndex i.exprs a
      let i2 ← importerIndex i.exprs b1
      let i3 ← importerIndex i.exprs c
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.Let i1 i2 i3))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  sorry

/-- The `Proj` arm: one memo read; the projection keeps the cell's name. Route: as
`importer_ready_app_ok`, with `hn` for `NodeNamesIn`. -/
theorem importer_ready_proj_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {n i1 a : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i) (hn : n.val < arenaLen names)
    (h : (do
      let i2 ← importerIndex i.exprs a
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.Proj n i1 i2))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  sorry

/-- The write after an `inl` arm: the node is written and the importer hands on its target. Route:
`importer_write_node_ok` (the memo insert is pure for `ImporterOK`). -/
theorem importer_ready_write_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {self : error.Importer} {todo : alloc.vec.Vec (U32 × Bool)} {node1 : expr_ast.Node}
    {root e : U32} {t : term.Terms}
    {s : (error.Importer × alloc.vec.Vec (U32 × Bool)) ⊕
      (error.Importer × U32 × alloc.vec.Vec (U32 × Bool) × term.Terms)}
    (hr : ImporterReadyOK names src t₀ (.inl (self, todo, node1)))
    (h : (do
      let (out, t2) ← term.Terms.node self.target node1
      let (_, hm) ← importerInsert self.exprs e out
      Result.ok (Sum.inr ({ self with target := t2, exprs := hm }, root, todo, t))) = .ok s) :
    ∃ i' root' todo' t', s = .inr (i', root', todo', t') ∧ ImporterOK names src t₀ i' := by
  sorry

/-- The expression import loop keeps `ImporterOK`. Route: `partial_induct error.Importer.expr_loop0`. A
`ready` entry unpacks the source cell (`unpack_cellNames` with `hst.store` and
`allCellNames_of_termNamesIn hsn`). Then split on the `Sum` the node match returns before splitting
on the node kind, and do the kind analysis in its equation (`cases node` there): each kind is one
`importer_ready_*_ok` (the default arm hands on the unpacked node itself, with the importer
unchanged and the cell's names). An `inl` result is then written by `importer_ready_write_ok`; an
`inr` (`Const`) needs no write. The other steps only push to the work list or read the map. -/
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
