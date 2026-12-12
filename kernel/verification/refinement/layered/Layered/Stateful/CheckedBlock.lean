import Layered.Stateful.InductiveRunP
import Layered.Stateful.PackedPhys
import Layered.Stateful.FlushP
import Layered.Check.WriterDecodes

/-!
# The checked inductive block without the idle views (m3-inductive §1.8)

`inductive::add_typed` writes none of `views`, `root`, `root_view` and `transaction`. The checker proof is stated once,
over the generated run of `add_typed`, from an input that admits both storage representations and takes the reads of
the views as premises. `inductive_add_typed_runP` is its specialization under `Rep`; the module declaration consumes it
under `RepM`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host Leap.Host.PureRun Leap.Host.Accessors
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-- m3-inductive §1.8: the reads the block makes of the views. The S0 literal check and the S7 dependency walks read a
flat local map when it is nonempty and the closure table when a view is current; the copy-name screening reads the
copy maps. -/
structure BlockViewReads (s : parse.Input) : Prop where
  localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
    ∀ fm, s.views.«local».flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  closures : ∀ current, s.views.current = some current →
    FlatBaseOK GetKind.VecU64.kind.record s.views.closures
  copyMapsUnpacked : s.views.minted.flat = none ∧ s.views.copy_of.flat = none

/-- m3-inductive §1.8: the reads of the marks that the block makes. -/
structure BlockMarksReads (s : parse.Input) (g : RepGhost) : Prop where
  holders : s.env.decls_ledger.holders.val = []
  savedUndo : s.env.saved_decls_undo = 0#usize
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  readers : IndexIdle s.names ([0#u32]) g.marks.length ∧
    IndexIdle s.levels ([0#u32]) g.marks.length ∧
    IndexIdle s.exprs ([]) g.marks.length
  transaction : s.transaction = g.marks.head?.map (·.cp.owner)
  depUndo : ∀ m ∈ g.marks, DepUndoAt s m
  outermost : g.marks = [] → s.dependency_undo.val = []

/-- m3-inductive §1.8: the input fields the block does not write. -/
def BlockFrame (s s' : parse.Input) : Prop :=
  s'.views = s.views ∧ s'.root = s.root ∧ s'.root_view = s.root_view ∧ s'.transaction = s.transaction

/-- m3-inductive §1.8: the mark constants kept from the entry `s` to `s'`. -/
def BlockMarksKept (s s' : parse.Input) : Prop :=
  s'.base_verdicts = s.base_verdicts ∧ s'.threads = s.threads

/-- m3-inductive §1.8: UTF-8 validity of every string literal cell, as in `PackedTermsPhysOK.strsUtf8`. -/
def StrsUtf8 (t : term.Terms) : Prop :=
  ∀ (i : Nat) (str : alloc.sync.Arc String), arenaCell t.scope.strs i = some str →
    ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
      alloc.string.String.from_utf8 v = .ok (.Ok str)

/-- m3-inductive §1.8: UTF-8 validity of every display cell, as in `PackedNameKeysOK.displayUtf8`. -/
def DisplaysUtf8 (ev : env.Environment) : Prop :=
  ∀ (i : Nat) (nm : alloc.sync.Arc Str), arenaCell ev.names i = some nm → (strToUTF8? nm).isSome

/-- m3-inductive §1.8: what the block keeps of packed storage from the entry `s` to `s'`, on both exits. The flat
bases and maps are unchanged, the term store keeps its representation, and the packed-only facts of `RepPacked` carry
over, so the module caller rebuilds `RepPacked` and `RepMarksM` without a second walk over the run. -/
structure BlockPackedFrame (s s' : parse.Input) : Prop where
  terms : TermsBackingKept s.t s'.t
  termBases : s'.t.scope.packed.base.flat = s.t.scope.packed.base.flat ∧
    s'.t.scope.extra.base.flat = s.t.scope.extra.base.flat ∧
    s'.t.scope.level_args.base.flat = s.t.scope.level_args.base.flat ∧
    s'.t.scope.wide_masks.base.flat = s.t.scope.wide_masks.base.flat ∧
    s'.t.scope.nats.base.flat = s.t.scope.nats.base.flat ∧
    s'.t.scope.strs.base.flat = s.t.scope.strs.base.flat ∧
    s'.t.scope.free_bounds.base.flat = s.t.scope.free_bounds.base.flat ∧
    s'.t.u.levels.base.flat = s.t.u.levels.base.flat ∧
    s'.t.u.map.base.flat = s.t.u.map.base.flat
  envBases : s'.env.names.base.flat = s.env.names.base.flat ∧
    s'.env.name_keys.base.flat = s.env.name_keys.base.flat ∧
    s'.env.name_map.flat = s.env.name_map.flat ∧
    s'.env.name_intern.flat = s.env.name_intern.flat ∧
    s'.env.decls.flat = s.env.decls.flat
  strsUtf8 : StrsUtf8 s.t → StrsUtf8 s'.t
  displayUtf8 : DisplaysUtf8 s.env → DisplaysUtf8 s'.env
  hintIndex : HintIndexOK s.t.scope.hints s.t.scope s.env.names →
    HintIndexOK s'.t.scope.hints s'.t.scope s'.env.names
  hintChains : Layered.Check.HintChainsOK s.t.scope → Layered.Check.HintChainsOK s'.t.scope
  extending : ∀ img, Layered.Check.ExtendingBaseOK s img → Layered.Check.ExtendingBaseOK s' img

/-- m3-inductive §1.8: the resolutions and dependency witnesses of an accepted block at its output `out`, for the
module caller's view obligations. Rows at the entry `s` are told apart from the installed block rows. -/
structure BlockResolutionWitness (s out : parse.Input) (rows : U32 → Option env.Decl) (b : Model.BlockDecl)
    (sp : List Model.Name) (rs : List Model.Row) : Prop where
  spelled : ∀ n ∈ sp, n ∈ Model.fixedNames ∧ n ∈ Model.spelledNames ∧ ∃ h, DenotesName out h n ∧ Declared s h
  deps : ∀ n ∈ (Model.Decl.inductive b.params b.types).mentions ++ rs.flatMap Model.Row.refs,
    n ∈ rs.map (·.name) ∨ ∃ h, DenotesName out h n ∧ Declared s h
  natLit : (∃ r ∈ rs, r.safe = true ∧ Model.RowHasNatTree r) → ∀ nm ∈ Model.natLitNames,
    ∃ h d0, DenotesName out h nm ∧ rows h = some d0 ∧ d0.unsafe_ = false ∧ d0.«partial» = false ∧
      s.views.visible h = .ok true
  strLit : (∃ r ∈ rs, r.safe = true ∧ Model.RowHasStrTree r) → ∀ nm ∈ Model.strLitNames,
    ∃ h d0, DenotesName out h nm ∧ rows h = some d0 ∧ d0.unsafe_ = false ∧ d0.«partial» = false ∧
      s.views.visible h = .ok true

/-- m3-inductive §1.8: what the checked block reads, in either storage representation and any view state. `rows` is the
list of model rows the caller tracks (`Model.allRows k.entries` under `Rep`, `k.effectiveRows` under `RepM`). -/
structure BlockInputNeutral (s : parse.Input) (k : Model.K) (g : RepGhost) (rows : List Model.Row) : Prop where
  store : RepStoreCore s g.rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE g.rows
  checkers : EnvOK s.t s.env s.context g.rows
  identity : DeclIdentityOK s k.entries g.rows
  unpoisoned : s.transaction_failed = false
  forward : ∀ r ∈ rows, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r
  backward : ∀ h raw, g.rows h = some raw → ∃ r ∈ rows, DenotesRow s raw r
  rowsSafe : rows.filter Model.Row.safe = Model.logical k.entries
  rowNames : ∀ nm, nm ∈ rows.map (·.name) ↔ nm ∈ (Model.allRows k.entries).map (·.name)
  safeRefs : SafeRowRefs (Model.logical k.entries)
  strLitSafe : ∀ r ∈ Model.logical k.entries, Model.RowHasStrTree r →
    ∀ nm ∈ Model.strLitNames, nm ∈ (Model.logical k.entries).map (·.name)
  caches : RepCaches s g
  jobs : RepJobs s k g
  marks : BlockMarksReads s g
  context : ContextWellFormed s
  views : BlockViewReads s

/-- m3-inductive §1.8: the failed core without the views. `rows` are the caller's model rows, whose witnesses are
kept. -/
structure NeutralFailCore (s s' : parse.Input) (g : RepGhost) (rows : List Model.Row) : Prop where
  unpoisoned : s'.transaction_failed = false
  grow : ArenasExtend s s'
  table : ∃ rows', RepStoreCore s' rows' ∧ (∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)
  caches : RepCachesFailed s'
  marks : BlockMarksReads s' g
  kept : BlockMarksKept s s'
  frame : BlockFrame s s'

/-- m3-inductive §1.8: a generated `add_typed` run on a legal cursor, from the neutral input, accepts with the checked
block or refuses with the failed core without the views, cancellation included. On a session input (`RepPhys`) the
output keeps `RepPhys` on acceptance and `RepPhysFailed` on refusal. On both exits `BlockPackedFrame` gives what
the module caller needs to keep `RepPacked`. -/
theorem inductive_checked_block_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ (b : Model.BlockDecl) (sp : List Model.Name) (rs : List Model.Row) (raws : List env.Decl)
        (rows' : U32 → Option env.Decl),
        DenotesInductiveBlock s block b ∧
        sp ⊆ Model.spelledNames ∧
        s'.transaction_failed = false ∧
        List.Forall₂ (DenotesRow s') raws rs ∧
        (∀ d ∈ raws, g.rows d.«name» = none) ∧
        (∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.«name» = h)) ∧
        (raws.map (·.«name»)).Nodup ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
        (∀ d ∈ raws, d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
          ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
        BlockResolutionWitness s s' g.rows b sp rs ∧
        RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
        RepCaches s' { g with rows := rows' } ∧
        RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
          { g with rows := rows' } ∧
        DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
        StringPackageOK s' ∧ CachedContextOK s' ∧
        ArenasExtend s s' ∧ BlockFrame s s' ∧ BlockMarksReads s' g ∧ BlockMarksKept s s' ∧
        BlockPackedFrame s s' ∧
        (RepPhys s g.rows → RepPhys s' rows')) ∧
    (∀ err, result = .Err err →
      NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) := by
  sorry

end Layered.Stateful
