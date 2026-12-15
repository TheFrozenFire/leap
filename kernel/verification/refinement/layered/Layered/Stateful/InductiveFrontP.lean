import Layered.Stateful.DeclareInstallP
import Layered.Stateful.NativeBackingP

/-! The recorded package-store prefix and literal checks of the generated inductive block. -/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.PureRun Leap.Host.Transfer
open Leap.Refinement.Terms
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check

private theorem stage_store_loop_generation :
    ∀ iter store out, parse.Input.stage_store_loop iter store = .ok out → out.generation = store.generation := by
  partial_induct parse.Input.stage_store_loop
  intro loop ih iter store out run
  obtain ⟨⟨o, iter1⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some p =>
    obtain ⟨n, verdict⟩ := p
    simp only [nbe.Store.verdicts, bind_ok] at run
    obtain ⟨⟨e, eb⟩, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨b, ob⟩, _, run⟩ := bind_eq_ok run
    dsimp only at run
    have h := ih _ _ _ run
    exact h

private theorem for_context_run_generation {st out : nbe.Store} {c : synthetic.Context}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Store.for_context st c).eval
      (Twin.Body.Kernel.nbe.Store.for_context st c).entry q = .ok (out, rest)) :
    out.generation = some c.generation := by
  rw [Twin.Body.Kernel.nbe.Store.for_context.eq_body] at run
  obtain ⟨b, _, run⟩ := body_bind_lift_ok run
  cases b with
  | true =>
    rw [body_dite_pos rfl] at run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨hv, -⟩ := body_lift_ok run
    obtain ⟨_, _, hv⟩ := bind_eq_ok hv
    obtain ⟨_, _, hv⟩ := bind_eq_ok hv
    cases Result.ok_injective hv; rfl
  | false =>
    rw [body_dite_neg Bool.false_ne_true] at run
    obtain ⟨hv, -⟩ := body_lift_ok run
    obtain ⟨_, _, hv⟩ := bind_eq_ok hv
    obtain ⟨_, _, hv⟩ := bind_eq_ok hv
    cases Result.ok_injective hv; rfl

private theorem stage_store_run_generation {self : parse.Input} {st : nbe.Store} {c : synthetic.Context}
    {q rest : Cursor pureSignature} {out : nbe.Store × nbe.Store}
    (run : (Twin.Body.Kernel.parse.Input.stage_store self st c).eval
      (Twin.Body.Kernel.parse.Input.stage_store self st c).entry q = .ok (out, rest)) :
    out.1.generation = some c.generation := by
  rw [Twin.Body.Kernel.parse.Input.stage_store.eq_body] at run
  obtain ⟨a, mid, _, run⟩ := body_bind_ok run
  obtain ⟨a1, mid1, fc, run⟩ := body_bind_ok run
  have g := for_context_run_generation fc
  obtain ⟨hv, -⟩ := body_lift_ok run
  obtain ⟨k, _, hv⟩ := bind_eq_ok hv
  rcases hbv : self.base_verdicts with ⟨k1, hm⟩
  rw [hbv] at hv
  obtain ⟨b, _, hv⟩ := bind_eq_ok hv
  cases b with
  | true =>
    simp only [↓reduceIte] at hv
    obtain ⟨iter, _, hv⟩ := bind_eq_ok hv
    obtain ⟨st1, hloop, hv⟩ := bind_eq_ok hv
    cases Result.ok_injective hv
    exact (stage_store_loop_generation _ _ _ hloop).trans g
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    cases Result.ok_injective hv
    exact g

/-- §1.4 S0 on the generated run: the store `take_package_store` records is selected at the context's generation
(`stage_store` runs `nbe.Store.for_context`, and `native::record` changes only the native verdicts), and the
recorded input keeps the context. -/
theorem package_store_tagP {s₁ s : parse.Input} {checks : nbe.Store}
    {q rest : Cursor pureSignature}
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store s₁
      body.eval body.entry q = .ok ((checks, s), rest)) :
    checks.generation = some s.context.generation := by
  dsimp only at run
  rw [Twin.Body.Kernel.parse.Input.take_package_store.eq_body] at run
  obtain ⟨ctx, hctx, run⟩ := body_bind_lift_ok run
  obtain ⟨hm, _, run⟩ := body_bind_lift_ok run
  obtain ⟨st0, mid0, _, run⟩ := body_bind_ok run
  obtain ⟨c, hc, run⟩ := body_bind_lift_ok run
  obtain ⟨st1, mid1, stageRun, run⟩ := body_bind_ok run
  obtain ⟨ops, mid2, _, run⟩ := body_bind_ok run
  obtain ⟨c1, _, run⟩ := body_bind_lift_ok run
  obtain ⟨pr, hv, run⟩ := body_bind_lift_ok run
  obtain ⟨tr, mid3, _, run⟩ := body_bind_ok run
  obtain ⟨hv2, -⟩ := body_lift_ok run
  have hgen := stage_store_run_generation stageRun
  unfold nbe.Store.verdicts at hv
  cases Result.ok_injective hv
  unfold parse.views.Input.context at hctx
  cases Result.ok_injective hctx
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hc
  cases Result.ok_injective hc
  obtain ⟨t', hm2⟩ := tr
  cases Result.ok_injective hv2
  exact hgen

private theorem recorded_core_frame {s : parse.Input} {t : term.Terms}
    {rows : U32 → Option env.Decl} {after : NativeVerdicts}
    (phys : RepStoreCore s rows)
    (post : NativeRecordPost s.t t s.env s.context rows after)
    (kept : TermsBackingKept s.t t) :
    ArenasExtend s { s with t } ∧ ArenasExtend { s with t } s ∧
      RepStoreCore { s with t } rows ∧ BlockPackedFrame s { s with t } := by
  let next := { s with t }
  have terms : TermsPhysOK t := ⟨post.store, post.levels, post.inst⟩
  have levelValues := arenaVals_eq_of_cells phys.terms.levels.mem post.levels.mem (congrFun post.levelCells)
  have extend : ArenasExtend s next :=
    ⟨Layered.Stateful.TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl _) post.arenas levelValues,
      NamesPrefix.refl _, post.arenas.symm.extends phys.terms.store.terms.store post.store.terms.store,
      fun i u h => congrFun post.levelCells i ▸ h, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have rewind : ArenasExtend next s :=
    ⟨Layered.Stateful.TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl _) post.arenas.symm levelValues.symm,
      NamesPrefix.refl _, post.arenas.extends post.store.terms.store phys.terms.store.terms.store,
      fun i u h => congrFun post.levelCells.symm i ▸ h, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have names : TermNamesIn t s.env.names :=
    ⟨fun i u read => phys.termNames.levels i u (post.levelCells ▸ read),
      fun i node read => phys.termNames.nodes i node (post.nodes ▸ read)⟩
  have map := post.packing.map arcGetMutLaw
  have nextCore := phys.of_terms_growth terms names extend.1 kept map
  have nodeLength := congrArg List.length post.arenas.packed
  rw [arenaVals_length post.store.terms.store.packed, arenaVals_length phys.terms.store.terms.store.packed] at nodeLength
  have levelLength := congrArg List.length levelValues
  rw [arenaVals_length post.levels.mem, arenaVals_length phys.terms.levels.mem] at levelLength
  have packedHints : t.scope.hints.packed = s.t.scope.hints.packed := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _⟩ := kept
    exact h
  have hints := post.store.hints
  refine ⟨extend, rewind, nextCore, {
    terms := kept
    termBases := ⟨post.packing.packed, post.packing.extra, post.packing.level_args, post.packing.wide_masks,
      post.packing.nats, post.packing.strs, post.packing.free_bounds, post.packing.levels, map⟩
    envBases := (BlockPackedFrame.refl s).envBases
    strsUtf8 := fun valid i value read => valid i value (rewind.2.2.1.strs i value read)
    displayUtf8 := id
    hintIndex := fun valid hi hit => ?_
    hintChains := fun _ => ⟨hints.headsIn, hints.prevDown, hints.prevKeysIn, hints.prevInj,
      hints.headNotPrev, hints.headsInj, hints.headsListed⟩
    extending := fun img => extendingBase_of_arena_growth phys.terms.store.terms.store post.store.terms.store
      extend.2.2.1 extend.2.2.2.1 extend.2.2.2.2.1 extend.2.2.2.2.2
      (le_of_eq levelLength.symm) le_rfl rfl
    }⟩
  obtain ⟨nodeBound, nameBound, sections⟩ := valid hi (packedHints.symm.trans hit)
  refine ⟨?_, nameBound, sections⟩
  change hi.nodes.val ≤ termLen t.scope
  rw [show termLen t.scope = termLen s.t.scope from nodeLength]
  exact nodeBound


/-- The generated package recording retains packed storage and supplies the physical checker-store frame. -/
theorem package_store_packed_backingP {s₁ s : parse.Input}
    {checks : nbe.Store} {rows : U32 → Option env.Decl} {o : Option InputId} {q rest : Cursor pureSignature}
    (phys : RepStoreCore s₁ rows)
    (envOK : EnvOK s₁.t s₁.env s₁.context rows) (cached : CachedContextOK s₁)
    (closed : DeclsClosed s₁.t s₁.env)
    (package : HolderOK s₁.t s₁.env s₁.package_verdicts.1 s₁.package_verdicts.2)
    (base : HolderOK s₁.t s₁.env s₁.base_verdicts.1 s₁.base_verdicts.2)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store s₁
      body.eval body.entry q = .ok ((checks, s), rest)) :
    ArenasExtend s₁ s ∧ ArenasExtend s s₁ ∧ StorePhysOK checks s.t.scope s.env.names ∧
    (∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks s.env ∧
      ((checks.generation = none ∨ checks.generation = some s.context.generation) →
        ∀ kn, nbe.Known.new s.env s.context = .ok kn →
          Layered.Nbe.WorldExtends W (staticWorld s.t s.env s.context kn))) ∧
    RepStoreCore s rows ∧ BlockPackedFrame s₁ s := by
  obtain ⟨ctx, empty, seeded, staged, _, _, _, _, _, _, capture, ⟨_, seedRun⟩,
    selectRun, selectLegal, recordLegal, recorded, storeEq, shape⟩ := take_package_store_fieldsP legal run
  obtain ⟨sameEnv, sameCtx, _, _, post, _⟩ :=
    take_package_store_frameP phys.terms.store phys.terms.levels phys.terms.inst envOK phys.keys.tables.2.1.base cached closed package base legal run
  have captureEq : ctx = s₁.context := by
    unfold parse.views.Input.context at capture
    exact (Result.ok_injective capture).symm
  subst ctx
  have selected := stage_store_replayP selectLegal selectRun
  obtain ⟨fresh, freshDefault, stagedShape⟩ := stage_store_fresh_fieldsP legal seedRun selected
  have storeShape : checks = { fresh with
      native := checks.native
      verdict_known := checks.verdict_known
      generation := checks.generation } := by
    rw [storeEq, stagedShape]
  let world := staticWorld s.t s.env s.context s.context.known
  have native : Layered.Nbe.Physical.NativeOK world ⟨checks, s.env⟩ :=
    VerdictsOK.nativeOK_static (sameEnv.symm ▸ sameCtx.symm ▸ post.verdicts)
  have storeInv : Layered.Nbe.Physical.StoreInv world Layered.Nbe.Physical.Ghost.init checks s.env := by
    rw [storeShape] at native ⊢
    have inv := (Layered.Nbe.Physical.store_default_inv (W := world) (env := s.env) freshDefault).1
    exact inv.transport (hnat := native) (by cases inv.clearable; constructor <;> assumption)
      (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid
  have physStore : StorePhysOK checks s.t.scope s.env.names := by
    obtain ⟨⟨t1, t2⟩, ⟨n1, n2⟩⟩ := storePhysOK_default (sc := s.t.scope) (names := s.env.names) freshDefault
    rw [storeShape]
    exact ⟨⟨t1, t2⟩, ⟨n1, n2⟩⟩
  have postKnown : nbe.Known.new s.env s.context = .ok s.context.known := by
    rw [sameEnv, sameCtx]
    simp [nbe.Known.new, synthetic.known, cached.2.1]
  have kept : Layered.Stateful.TermsBackingKept s₁.t s.t := by
    refine nativeRecord_frameP (P := fun next _ => Layered.Stateful.TermsBackingKept s₁.t next)
      (fun first legal call => first.trans (native_authorized_backingP legal call).1)
      (by simp [Layered.Stateful.TermsBackingKept]) recordLegal recorded
  obtain ⟨extend, rewind, core, frame⟩ := recorded_core_frame phys post kept
  refine ⟨?_, ?_, physStore, ⟨world, Layered.Nbe.Physical.Ghost.init, storeInv, ?_⟩, ?_, ?_⟩
  · rw [shape]
    exact extend
  · rw [shape]
    exact rewind
  · intro _ kn known
    have same := Result.ok_injective (known.symm.trans postKnown)
    subst kn
    exact Layered.Nbe.WorldExtends.refl _
  · rw [shape]
    exact { core with }
  · rw [shape]
    refine { frame with extending := ?_ }
    intro img base
    obtain ⟨witness⟩ := frame.extending img base
    exact ⟨{ witness with }⟩


/-- The generated recording prefix establishes the split at a neutral block input. -/
theorem package_store_split_runP {s₁ s : parse.Input} {g : RepGhost} {modelRows : List Model.Row}
    {checks : nbe.Store} {rows : U32 → Option env.Decl} {o : Option InputId} {q rest : Cursor pureSignature}
    (phys : RepStoreCore s₁ rows) (unpoisoned : s₁.transaction_failed = false)
    (forward : ∀ r ∈ modelRows, ∃ h raw, rows h = some raw ∧ DenotesRow s₁ raw r)
    (marks : BlockMarksReads s₁ g) (caches : RepCachesFailed s₁)
    (envOK : EnvOK s₁.t s₁.env s₁.context rows) (cached : CachedContextOK s₁)
    (closed : DeclsClosed s₁.t s₁.env)
    (package : HolderOK s₁.t s₁.env s₁.package_verdicts.1 s₁.package_verdicts.2)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store s₁
      body.eval body.entry q = .ok ((checks, s), rest)) :
    PackageStoreSplit g modelRows rows s₁ s checks := by
  obtain ⟨_, empty, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ := take_package_store_fieldsP legal run
  obtain ⟨-, -, -, known, record, holder⟩ :=
    take_package_store_frameP phys.terms.store phys.terms.levels phys.terms.inst
      envOK phys.keys.tables.2.1.base cached closed package caches.baseHolder legal run
  obtain ⟨grow, rewind, store, storeInv, out, packed⟩ :=
    package_store_packed_backingP phys envOK cached closed package caches.baseHolder legal run
  have nextCache : RepCachesFailed s := by
    refine ⟨?_, ?_⟩
    · rw [shape]
      exact caches.baseHolder.grow grow.2.2.1 grow.2.2.2.1
        (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)
    · rw [shape]
      exact caches.constant
  have core : NeutralFailCore s₁ s g modelRows := by
    refine ⟨?_, grow, ⟨rows, out, ?_⟩, nextCache, ?_, ?_, ?_⟩
    · rw [shape]
      exact unpoisoned
    · intro r hr
      obtain ⟨h, raw, present, den⟩ := forward r hr
      exact ⟨h, raw, present, den.mono grow⟩
    · rw [shape]
      exact ⟨marks.holders, marks.savedUndo, marks.journaled, marks.readers,
        marks.transaction, marks.depUndo, marks.outermost⟩
    · rw [shape]
      exact ⟨rfl, rfl⟩
    · rw [shape]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨empty, shape⟩, known, record, holder, package_store_tagP run, rewind, store, storeInv, core, packed⟩

/-- The literal walk carries the receipt of `string_support_receipt_lit`. -/
theorem check_string_walk_lit (s : parse.Input) (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_string_literals_loop todo s seen = .ok out →
        litOut out = { s with string_package := (litOut out).string_package } ∧
          ((litOut out).string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih todo seen out h
  have receipt {r out} (hr : parse.Input.string_literal_support s = .ok (r, out)) :=
    string_support_receipt_lit tables cached hr
  unwind h using [receipt]
  all_goals first
    | exact ih _ _ _ h
    | (cases Result.ok_injective h; exact ⟨rfl, cached⟩)
    | (cases Result.ok_injective h; assumption)

/-- A `check_string_literals` run changes only the string-package flag, and a set flag certifies that the fixed
literal names are spelled in the entry environment. -/
theorem check_string_literals_lit {s out : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (run : s.check_string_literals root = .ok (r, out)) :
    out = { s with string_package := out.string_package } ∧
      (out.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) := by
  unfold parse.Input.check_string_literals at run
  by_cases hsp : s.string_package = true
  · rw [ite_eq_left hsp] at run
    cases Result.ok_injective run
    exact ⟨rfl, cached⟩
  · rw [ite_eq_right (by simpa using hsp)] at run
    obtain ⟨seen, _, run⟩ := bind_eq_ok run
    obtain ⟨y, _, run⟩ := bind_eq_ok run
    obtain ⟨lo, loopRun, run⟩ := bind_eq_ok run
    have walk := check_string_walk_lit s tables cached _ _ lo loopRun
    cases lo with
    | inl i =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨walk.1, walk.2⟩
    | inr p =>
      obtain ⟨r', o'⟩ := p
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨walk.1, walk.2⟩

/-- The literal loop changes only the string-package flag, and a set flag certifies that the fixed literal
names are spelled in the entry environment. -/
theorem check_block_literals_loop0_lit {core : parse.Input}
    (tables : NameTablesOK core.env) :
    ∀ iter (input : parse.Input) s,
      inductive.check_block_literals_loop0 iter input = Result.ok s →
      input.env = core.env →
      (input.string_package = true → ∀ nm ∈ strLitNames, Spelled core.env nm) →
      litOut s = { input with string_package := (litOut s).string_package } ∧
      ((litOut s).string_package = true → ∀ nm ∈ strLitNames, Spelled core.env nm) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h henv hcached
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    cases Result.ok_injective h1
    exact ⟨rfl, hcached⟩
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_lit (s := input) (henv.symm ▸ tables)
      (fun (hh : input.string_package = true) => henv.symm ▸ hcached hh) hcs
    cases r with
    | Ok _ =>
      have henv1 : input1.env = core.env := by rw [hf.1]; exact henv
      have hrec := ih iter1 input1 s h2 henv1 (fun hh => henv ▸ hf.2 hh)
      refine ⟨?_, hrec.2⟩
      rw [hrec.1, hf.1]
    | Err _ =>
      cases Result.ok_injective h2
      refine ⟨hf.1, fun hh => henv ▸ hf.2 hh⟩

/-- `inductive.check_block_literals` at `.Generated` changes only the string-package flag, and a set flag
certifies that the fixed literal names are spelled in the entry environment. -/
theorem check_block_literals_lit {s s' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (hcall : inductive.check_block_literals s inds ctors .Generated = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧
      (s'.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) := by
  unfold inductive.check_block_literals at hcall
  unwind hcall
  all_goals first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
       exact check_block_literals_loop0_lit (core := s) tables _ s _ ‹_› rfl cached)

/-- A `.Generated` `check_block_literals` call that returns keeps the literal admission: it changes only the
string-package flag, and a flipped flag certifies the literal names. -/
theorem check_block_literals_litAdmission {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepStoreCore s rows) (hadm : Layered.Session.LiteralAdmission s)
    (hcall : inductive.check_block_literals s inds ctors .Generated = .ok (r, s')) :
    Layered.Session.LiteralAdmission s' := by
  obtain ⟨sp, hsp⟩ := check_block_literals_spk hcall
  have lit := check_block_literals_lit hp.keys.tables hadm.cached hcall
  refine ⟨fun hf nm hmem => ?_, fun root nm hdep hlt => ?_⟩
  · rw [hsp]
    exact lit.2 hf nm hmem
  · rw [hsp] at hdep hlt ⊢
    exact hadm.memo root nm hdep hlt

open Leap.Host.Occurrence Leap.Host.Accessors in
private theorem check_string_literals_src_of_fields {inp input input1 : parse.Input}
    {rows : U32 → Option env.Decl} {d : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore inp rows) (hv : BlockViewReads inp)
    (ht : input.t = inp.t) (henv : input.env = inp.env) (hvw : input.views = inp.views)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (clRun : (Twin.Body.Kernel.parse.Input.check_string_literals input d).eval
      (Twin.Body.Kernel.parse.Input.check_string_literals input d).entry q = Result.ok ((r, input1), rest)) :
    input.check_string_literals d = Result.ok (r, input1) := by
  have hpk : ArenaWF input.t.scope.packed := by rw [ht]; exact hp.terms.store.terms.store.packed
  have hex : ArenaWF input.t.scope.extra := by rw [ht]; exact hp.terms.store.terms.store.extra
  have hla : ArenaWF input.t.scope.level_args := by rw [ht]; exact hp.terms.store.terms.store.level_args
  have hlv : ArenaWF input.t.u.levels := by rw [ht]; exact hp.terms.store.terms.levelsWF
  have hnm : ArenaWF input.env.names := by rw [henv]; exact hp.keys.tables.1
  have hnm' : input.env.name_map = inp.env.name_map := by rw [henv]
  have hdc' : input.env.decls = inp.env.decls := by rw [henv]
  have hnmM : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    rw [hnm']; exact hp.nameMap
  have hdcM : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    rw [hdc']; exact hp.declMap
  have hlc : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.«local» = Result.ok len → len ≠ 0#usize →
      ∀ fm, input.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    rw [hvw]; exact hv.localMap
  have hcl : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures := by
    rw [hvw]; exact hv.closures
  exact parse.Input.check_string_literals_src hpk hex hla hlv hnm hnmM hdcM hlc hcl legal clRun

open Leap.Host.Occurrence Leap.Host.Accessors in
theorem check_block_literals_loop0_src {inp : parse.Input} {rows : U32 → Option env.Decl}
    {iter : core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_literals.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_literals.closure_1)}
    {out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore inp rows) (hv : BlockViewReads inp)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.check_block_literals_loop0 iter inp).eval
      (Twin.Body.Kernel.inductive.check_block_literals_loop0 iter inp).entry q = Result.ok (out, rest)) :
    inductive.check_block_literals_loop0 iter inp = Result.ok out := by
  rw [Twin.Body.Kernel.inductive.check_block_literals_loop0.eq_body] at run
  let spec (_ : Unit)
      (p : core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_literals.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_literals.closure_1)
        × parse.Input)
      (cursor : Cursor pureSignature)
      (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input))
      (tail : Cursor pureSignature) :=
    (∃ pre, cursor = pre ++ tail) ∧ (p.2.t = inp.t → p.2.env = inp.env → p.2.views = inp.views →
      AllReplies (LegalReply pureClosures o) cursor →
        inductive.check_block_literals_loop0 p.1 p.2 = Result.ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, inp) q out rest run).2 rfl rfl rfl legal
  intro _ ⟨iter, input⟩ calls ih cursor out tail run
  refine ⟨member_prefix (fun i a b c d run => (ih i a b c d run).1) _ _ run, ?_⟩
  intro ht henv hvw legal
  rw [inductive.check_block_literals_loop0.eq_def]
  obtain ⟨⟨o, iter1⟩, nextRun, run⟩ := bind_lift_ok run
  rw [nextRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none =>
    exact (MBody.evalWith_lift_ok run).1
  | some d =>
    dsimp only
    obtain ⟨⟨r, input1⟩, midB, bodyRun, run⟩ := Occurrence.MBody.evalWith_bind_ok run
    have clRun := Occurrence.MBody.evalWith_ofBody_ok bodyRun
    have srcEq := check_string_literals_src_of_fields hp hv ht henv hvw legal clRun
    obtain ⟨uB, preB⟩ := body_prefix _ _ clRun
    have legalB := allReplies_suffix (preB ▸ legal)
    rw [srcEq, bind_ok]
    cases r with
    | Ok u =>
      obtain ⟨sp, hsp⟩ := check_string_literals_spk srcEq
      have ht1 : input1.t = inp.t := by rw [hsp]; exact ht
      have henv1 : input1.env = inp.env := by rw [hsp]; exact henv
      have hvw1 : input1.views = inp.views := by rw [hsp]; exact hvw
      exact (ih () (iter1, input1) _ _ _ (Occurrence.MBody.evalWith_call_ok run)).2 ht1 henv1 hvw1 legalB
    | Err e =>
      exact (MBody.evalWith_lift_ok run).1

open Leap.Host.Occurrence Leap.Host.Accessors in
theorem check_block_literals_src {inp s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore inp rows) (hv : BlockViewReads inp)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.check_block_literals inp inds ctors .Generated).eval
      (Twin.Body.Kernel.inductive.check_block_literals inp inds ctors .Generated).entry q = Result.ok ((r, s'), rest)) :
    inductive.check_block_literals inp inds ctors .Generated = Result.ok (r, s') := by
  rw [Twin.Body.Kernel.inductive.check_block_literals.eq_body] at run
  obtain ⟨iter1, run1, run⟩ := body_bind_lift_ok run
  obtain ⟨m, run2, run⟩ := body_bind_lift_ok run
  obtain ⟨iter2, run3, run⟩ := body_bind_lift_ok run
  obtain ⟨m1, run4, run⟩ := body_bind_lift_ok run
  obtain ⟨iter3, run5, run⟩ := body_bind_lift_ok run
  obtain ⟨lo, midL, loopRun, run⟩ := body_bind_ok run
  have loopSrc := check_block_literals_loop0_src hp hv legal loopRun
  rw [inductive.check_block_literals.eq_def, run1, bind_ok, run2, bind_ok, run3, bind_ok,
    run4, bind_ok, run5, bind_ok, loopSrc, bind_ok]
  cases lo with
  | inl input1 =>
    dsimp only
    obtain ⟨h1, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    rfl
  | inr p =>
    dsimp only
    obtain ⟨h1, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    rfl

/-- §1.7, S0 literal check on the generated run (`inductive.rs:838-853`, `.Generated`): a run on a legal cursor is
the source call for the same result and input (so it changes only the string-package flag,
`check_block_literals_spk`), and an accepting run keeps the literal admission of its input. The common core and the
view reads supply the guarded backing of the row T transfer of `check_string_literals`; on a false-to-true flag change the
common core's key tables and the flag receipt certify the literal names. -/
theorem check_block_literals_runP {s s' : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {rows : U32 → Option env.Decl} {o : Option InputId} {q : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepStoreCore s rows) (hviews : BlockViewReads s)
    (hadm : Layered.Session.LiteralAdmission s)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block_literals s inds ctors .Generated) q = .ok (r, s')) :
    inductive.check_block_literals s inds ctors .Generated = .ok (r, s') ∧
      (r = .Ok () → Layered.Session.LiteralAdmission s') := by
  obtain ⟨rest, hrun'⟩ := of_bodyAt hrun
  have hsrc := check_block_literals_src hp hviews hq hrun'
  exact ⟨hsrc, fun _ => check_block_literals_litAdmission hp hadm hsrc⟩

end Layered.Stateful

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Host.Accessors
open Leap.Refinement.Terms
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check Layered.Stateful

/-- `inductive.validate_all` (`inductive.rs:1038-1055`): a returning legal twin run is the source's result. Each used
row is looked up, the dependencies of its type and of every rule right-hand side are walked, and the row is validated
against the reserved signatures on the updated input. -/
theorem inductive.validate_all_src {s out : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : RepStoreCore s rows)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.validate_all s used).eval
      (Twin.Body.Kernel.inductive.validate_all s used).entry q = .ok ((r, out), rest)) :
    inductive.validate_all s used = .ok (r, out) := by
  sorry

end Leap.Host.Transfer
