import Layered.Stateful.DeclareInstallP
import Layered.Stateful.NativeBackingP
import Layered.Stateful.PackedPhys
import Layered.Check.AddTyped

/-!
# The checked inductive block without the idle views (m3-inductive §1.8)

`inductive::add_typed` writes none of `views`, `root`, `root_view` and `transaction`. The checker proof is stated once,
over the generated run of `add_typed`, from an input that admits both storage representations and takes the reads of
the views as premises. `inductive_add_typed_runP` is its specialization under `Rep`, through `BlockInputNeutral.of_rep`.
The module declaration's generated run is to consume it under `RepM`; that connection is still owed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host Leap.Host.PureRun Leap.Host.Accessors
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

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
  nameMapTotal : NameMapTotal s.env
  spellingRoute : SpellingRouteTotal s

/-- The reserved spellings the checkers resolve are fixed spellings. -/
private theorem reservedSpellingText {text : Str} (member : text ∈ reservedTexts) : SpellingText text := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · refine ⟨11, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨13, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨12, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨3, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨2, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl

/-- The environment invariant at the cached context: the live invariant, with each reserved name resolved through the
cached spelling of the total name map and spelling route. -/
theorem EnvOK.of_live_cached {s : parse.Input} {rows : U32 → Option env.Decl}
    (live : EnvOK s.t s.env synthetic.Context.LIVE rows) (cached : CachedContextOK s)
    (names : NameMapTotal s.env) (route : SpellingRouteTotal s) : EnvOK s.t s.env s.context rows := by
  refine { live with reservedNamed := ?_ }
  intro text n member resolves
  have fixed := reservedSpellingText member
  obtain ⟨o, spelled⟩ := spelling_returns live.table names route fixed
  have out := Result.ok_injective ((cached.2.2.2 text fixed o spelled).symm.trans resolves)
  have read := (spelling_positive live.table (out ▸ spelled)).1
  apply live.reservedNamed text n member
  rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE]), read, Std.bind_ok]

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

/-- m3-inductive §1.8: a session input gives the neutral block input at its model rows. The views are idle, so the view
reads hold vacuously, the name map is unpacked and total, and the spelling route is the idle one. -/
theorem BlockInputNeutral.of_rep {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) : BlockInputNeutral s k g (Model.allRows k.entries) := by
  obtain ⟨unfailed, -, phys, rows, marks, caches, jobs⟩ := id hrep
  have unleased := phys.core.unleased
  have idle := marks.views
  have total : NameMapTotal s.env := NameMapTotal.of_unpacked phys.core.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
  have route : SpellingRouteTotal s := SpellingRouteTotal.idle idle.current idle.localMap.1
  exact
    { store := phys.core.storeCore, partialShape := phys.partialShape, live := phys.live,
      checkers := EnvOK.of_live_cached phys.live caches.cached total route,
      identity := rows.identityOK, unpoisoned := unfailed, forward := rows.complete, backward := rows.sound,
      rowsSafe := rfl, rowNames := fun _ => Iff.rfl,
      safeRefs := rep_safe_row_refs hrep,
      strLitSafe := rows.strLitSafe, caches := caches, jobs := jobs,
      marks :=
        { holders := unleased.1, savedUndo := unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          journaled := marks.journaled, readers := marks.readers, transaction := marks.transaction,
          depUndo := marks.depUndo, outermost := marks.outermost },
      context := ContextWellFormed.of_cached caches.cached,
      views :=
        { localMap := fun len hlen hne => absurd (Result.ok_injective (hlen.symm.trans idle.localMap.1)) hne
          closures := fun current hc => by rw [idle.current] at hc; cases hc
          copyMapsUnpacked := idle.copyMapsUnpacked },
      nameMapTotal := total, spellingRoute := route }

/-- The lowered input differs from the entry only in its terms, so the block frame from the lowered input is one from
the entry. -/
private theorem BlockFrame.of_lowered {s s₁ s' : parse.Input} (shape : s₁ = { s with t := s₁.t })
    (h : BlockFrame s₁ s') : BlockFrame s s' := by
  rw [shape] at h
  exact h

private theorem BlockMarksKept.of_lowered {s s₁ s' : parse.Input} (shape : s₁ = { s with t := s₁.t })
    (h : BlockMarksKept s₁ s') : BlockMarksKept s s' := by
  rw [shape] at h
  exact h

private theorem NeutralFailCore.of_lowered {s s₁ s' : parse.Input} {g : RepGhost} {rows : List Model.Row}
    (shape : s₁ = { s with t := s₁.t }) (grow : ArenasExtend s s₁) (h : NeutralFailCore s₁ s' g rows) :
    NeutralFailCore s s' g rows :=
  ⟨h.unpoisoned, grow.trans h.grow, h.table, h.caches, h.marks, BlockMarksKept.of_lowered shape h.kept,
    BlockFrame.of_lowered shape h.frame⟩

private theorem BlockResolutionWitness.of_lowered {s s₁ out : parse.Input} {rows : U32 → Option env.Decl}
    {b : Model.BlockDecl} {sp : List Model.Name} {rs : List Model.Row} (shape : s₁ = { s with t := s₁.t })
    (declared : ∀ h, Declared s₁ h ↔ Declared s h) (w : BlockResolutionWitness s₁ out rows b sp rs) :
    BlockResolutionWitness s out rows b sp rs := by
  have views : s₁.views = s.views := by rw [shape]
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun hn nm hnm => ?_, fun hn nm hnm => ?_⟩
  · obtain ⟨fixed, spelled, h, den, dec⟩ := w.spelled n hn
    exact ⟨fixed, spelled, h, den, (declared h).mp dec⟩
  · rcases w.deps n hn with mem | ⟨h, den, dec⟩
    · exact .inl mem
    · exact .inr ⟨h, den, (declared h).mp dec⟩
  · obtain ⟨h, d0, den, row, u, p, vis⟩ := w.natLit hn nm hnm
    exact ⟨h, d0, den, row, u, p, views ▸ vis⟩
  · obtain ⟨h, d0, den, row, u, p, vis⟩ := w.strLit hn nm hnm
    exact ⟨h, d0, den, row, u, p, views ▸ vis⟩

/-- m3-inductive §1.7: the records a successful lowering of `block` at `s` builds (`inductive.rs:724-759`). Each type
gives an `Ind` whose declaration is `Signature::into_decl` of its signature, with the block's parameters, the type's
indices, its constructor names in submission order and the names of all the block's types; each constructor, in
submission order, gives a `Ctor` whose declaration is `Signature::into_decl` of its signature, with its type's name
and its position among that type's constructors. `block_header` gives the header and the input `s₁` with the header's
levels interned; `ordered_ctors` orders the constructors by family. -/
structure LoweredBlock (s : parse.Input) (block : declaration.InductiveBlock) (inds : alloc.vec.Vec inductive.Ind)
    (ctors0 ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader) (s₁ : parse.Input) : Prop where
  types : List.Forall₂ (fun (tyb : declaration.Inductive) (ind : inductive.Ind) =>
      declaration.Signature.into_decl tyb.signature s .Axiom tyb.unsafe_ false = .ok (.Ok ind.d) ∧
      ind.params.val = block.params.val ∧ ind.indices.val = tyb.indices.val ∧
      ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧ ind.nested.val = 0 ∧
      ind.recursive = false ∧ ind.reflexive = false ∧ ind.all.val = block.types.val.map (·.signature.name))
    block.types.val inds.val
  submitted : List.Forall₂
    (fun (p : declaration.Inductive × Nat × declaration.Constructor) (c : inductive.Ctor) =>
      declaration.Signature.into_decl p.2.2.signature s .Axiom p.2.2.unsafe_ false = .ok (.Ok c.d) ∧
      c.induct = p.1.signature.name ∧ c.index.val = p.2.1 ∧ c.params.val = block.params.val ∧
      c.fields.val = p.2.2.fields.val)
    (block.types.val.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb)) ctors0.val
  header : inductive.block_header s (alloc.vec.Vec.deref inds) = .ok (.Ok header, s₁)
  ordered : inductive.ordered_ctors (alloc.vec.Vec.deref inds) ctors0 = .ok (.Ok ctors)

/-- m3-inductive §1.7, §1.8: the lowering of a generated `add_typed` run on a legal cursor. Either it refuses before
`check_block`, with the failed core, or it reaches `check_block` on a legal suffix of the cursor at the lowered input
`s₁`, which differs from `s` only in its terms (the header's universe levels), with the source facts of the lowering
(`LoweredBlock`). -/
theorem add_typed_lowering_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (∃ err, result = .Err err ∧ NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) ∨
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors0 ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (s₁ : parse.Input) (q₁ : Cursor pureSignature),
      (∃ used, q = used ++ q₁) ∧ AllReplies (LegalReply pureClosures o) q₁ ∧
      bodyAt (Twin.Body.Kernel.inductive.check_block s₁ inds ctors header .Generated) q₁ = .ok (result, s') ∧
      LoweredBlock s block inds ctors0 ctors header s₁ ∧
      s₁ = { s with t := s₁.t } ∧ (∀ h, Declared s₁ h ↔ Declared s h) ∧
      BlockInputNeutral s₁ k g rows ∧ ArenasExtend s s₁ ∧ BlockPackedFrame s s₁ ∧
      (RepPhys s g.rows → RepPhys s₁ g.rows) := by
  sorry

/-- m3-inductive §1.4, §1.7, §1.8: a generated `check_block` run (`.Generated`) on a legal cursor, from the neutral
input before and after the lowering, accepts with the checked block or refuses with the failed core without the views,
cancellation included. On acceptance the submitted block denotes the checked model block; a refusal carries no
denotation. Validation (S7) is part of this run. On acceptance the declaration map grows by the installed rows
when it has room (the `mapLen` conjunct), which the module route uses for its declaration count. -/
theorem check_block_neutral_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {s₀ : parse.Input} {block : declaration.InductiveBlock} {ctors0 : alloc.vec.Vec inductive.Ctor}
    (hin₀ : BlockInputNeutral s₀ k g rows) (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) (shape : s = { s₀ with t := s.t })
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ (b : Model.BlockDecl) (sp : List Model.Name) (rs : List Model.Row) (raws : List env.Decl)
        (rows' : U32 → Option env.Decl),
        DenotesInductiveBlock s₀ block b ∧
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
        (∀ n, Layered.Session.mapLen s.env.decls = .ok n → n.val + raws.length ≤ Usize.max →
          ∃ n', Layered.Session.mapLen s'.env.decls = .ok n' ∧ n'.val = n.val + raws.length) ∧
        (RepPhys s g.rows → RepPhys s' rows')) ∧
    (∀ err, result = .Err err →
      NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r))  := by
  sorry

/-- m3-inductive §1.8: a generated `add_typed` run on a legal cursor, from the neutral input, accepts with the checked
block or refuses with the failed core without the views, cancellation included, from the lowering (`add_typed_lowering_runP`) and the check-block run
(`check_block_neutral_runP`). On a session input (`RepPhys`) the output keeps `RepPhys` on acceptance and `RepPhysFailed` on refusal. On both exits `BlockPackedFrame` gives what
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
        (∀ n, Layered.Session.mapLen s.env.decls = .ok n → n.val + raws.length ≤ Usize.max →
          ∃ n', Layered.Session.mapLen s'.env.decls = .ok n' ∧ n'.val = n.val + raws.length) ∧
        (RepPhys s g.rows → RepPhys s' rows')) ∧
    (∀ err, result = .Err err →
      NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) := by
  rcases add_typed_lowering_runP hin hq hrun with ⟨err, rfl, fail, packed, phys⟩ |
    ⟨inds, ctors0, ctors, header, s₁, q₁, -, hq₁, hrun₁, lowered, shape, declared, hin₁, grow₁, packed₁, phys₁⟩
  · refine ⟨(fun bad => by cases bad), fun e he => ?_⟩
    cases he
    exact ⟨fail, packed, phys⟩
  have post := check_block_neutral_runP hin hin₁ hinv lowered shape hq₁ hrun₁
  have env : s₁.env = s.env := by rw [shape]
  refine ⟨fun accepted => ?_, fun err refused => ?_⟩
  · obtain ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, fresh, table, nodup, rowsOf, checks, cone,
      safeRefs, mentions, witness, store, partialShape, live, caches, jobs, identity, spk, cached, grow, frame,
      reads, kept, packed, count, physKeep⟩ := post.1 accepted
    refine ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, fresh, table, nodup, rowsOf, checks,
      cone, safeRefs, mentions, BlockResolutionWitness.of_lowered shape declared witness, store, partialShape, live,
      caches, jobs, identity, spk, cached, grow₁.trans grow, BlockFrame.of_lowered shape frame, reads,
      BlockMarksKept.of_lowered shape kept, packed₁.trans packed, fun n hn room => count n (by rw [env]; exact hn) room,
      fun p => physKeep (phys₁ p)⟩
  · obtain ⟨fail, packed, phys⟩ := post.2 err refused
    exact ⟨NeutralFailCore.of_lowered shape grow₁ fail, packed₁.trans packed, fun p => phys (phys₁ p)⟩


end Layered.Stateful
