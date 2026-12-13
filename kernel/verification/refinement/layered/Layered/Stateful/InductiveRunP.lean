import Layered.Stateful.CheckedBlock

/-!
# The inductive arm on the generated run (m3-inductive §1.4, §1.7)

The entry statements of the inductive block take the generated run of the called body on a legal
cursor, as the other declare arms do. The `Arc::get_mut` reply of `save_decls` is the cursor's reply.
The run of `check_block` is split once at `take_package_store` (`take_package_store_frameP`); the
continuation is the `check_block_with_store` run at the recorded store and the remaining cursor,
then `return_package_verdicts`. The package recording may consume a true poll and record a negative
native verdict on an accepting run, so no all-false history of the whole run is assumed: the false-poll
simulation of §1.7 to the source function with the sealed load applies to the particular accepting
checking subruns where it is proved, its all-false premise concerns the consumed segment of that
subrun, and that a true poll there gives a refusal is its own obligation. Refusal and cancellation
frames are on the run.

The recorded prefix is handed to the continuation as one cursor-free record, `PackageStoreSplit`, supplied by
`package_store_split_runP`. The split forms in `Layered.Stateful.Inductive` (`check_block_split_safe`,
`check_block_split_safe_route`, `check_block_split_unsafe`, `check_block_split_frame`) take that record, the
continuation's equation at the recorded store and `return_package_verdicts`. Each caller-facing statement here is
composed from the split, the continuation bridge and its split form. The bridge takes the actual
`check_block_with_store` run at the recorded store, its legal suffix and the input invariants to the internal reply
witness and the continuation's equation for the same result, state and store, with the save reply and writeback where
reached, all-false polls on the eligible subsegments and the other transfers discharged inside it or by proved
suppliers at its call. It is stated against the locked false-poll simulation header, so the caller-facing statements
here are open until it is. On cancellation the frames hold without a source equation, and the split and the
`return_package_verdicts` frame hold on both exits.
-/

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
theorem package_store_tagP {s₁ s : parse.Input} {checks : nbe.Store} {o : Option InputId}
    {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures o) q)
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

/-- §1.4 S0 on the generated run, the physical backing of the recorded prefix: the recording rewinds the terms
around every operation it replays, so the arenas extend both ways, the recorded store is physically backed, carries
the `StoreInv` witness `BlockStageInv.storeInv` takes, and the failed core from the entry `s₀` holds at the recorded
input. -/
theorem package_store_backingP {s₀ s₁ s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {rows : U32 → Option env.Decl} {o : Option InputId} {q rest : Cursor pureSignature}
    (hs : Layered.Terms.StoreOK s₁.t.u.levels s₁.t.scope) (hl : Leap.Refinement.Levels.LevelArenaWF s₁.t.u.levels) (hi : InstOK s₁.t)
    (envOK : EnvOK s₁.t s₁.env s₁.context rows) (cached : CachedContextOK s₁)
    (closed : DeclsClosed s₁.t s₁.env)
    (package : HolderOK s₁.t s₁.env s₁.package_verdicts.1 s₁.package_verdicts.2)
    (base : HolderOK s₁.t s₁.env s₁.base_verdicts.1 s₁.base_verdicts.2)
    (hext₀ : ArenasExtend s₀ s₁) (hrep : Rep s₁ k g ctr)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store s₁
      body.eval body.entry q = .ok ((checks, s), rest)) :
    ArenasExtend s₁ s ∧ ArenasExtend s s₁ ∧ StorePhysOK checks s.t.scope s.env.names ∧
    (∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks s.env ∧
      ((checks.generation = none ∨ checks.generation = some s.context.generation) →
        ∀ kn, nbe.Known.new s.env s.context = .ok kn →
          Layered.Nbe.WorldExtends W (staticWorld s.t s.env s.context kn))) ∧
    IndFailCore s₀ k g ctr s := by
  obtain ⟨ctx, empty, seeded, staged, _, _, _, _, _, _, capture, ⟨_, seedRun⟩,
    selectRun, selectLegal, recordLegal, recorded, storeEq, shape⟩ := take_package_store_fieldsP legal run
  obtain ⟨sameEnv, sameCtx, _, _, post, _⟩ :=
    take_package_store_frameP hs hl hi envOK cached closed package base legal run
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
  have nextLevels := arenaVals_eq_of_cells hl.mem post.levels.mem (congrFun post.levelCells)
  let changed := { s₁ with t := s.t }
  have grow : ArenasExtend s₁ changed := by
    exact ⟨Layered.Stateful.TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl _) post.arenas nextLevels,
      NamesPrefix.refl _, post.arenas.symm.extends hs.terms.store post.store.terms.store,
      fun i u h => congrFun post.levelCells i ▸ h, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have rewind : ArenasExtend changed s₁ := by
    exact ⟨Layered.Stateful.TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl _) post.arenas.symm nextLevels.symm,
      NamesPrefix.refl _, post.arenas.extends post.store.terms.store hs.terms.store,
      fun i u h => congrFun post.levelCells.symm i ▸ h, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have kept : Layered.Stateful.TermsBackingKept s₁.t s.t := by
    refine nativeRecord_frameP (P := fun next _ => Layered.Stateful.TermsBackingKept s₁.t next)
      (fun first legal call => first.trans (native_authorized_backingP legal call).1)
      (by simp [Layered.Stateful.TermsBackingKept]) recordLegal recorded
  have oldPhys := hrep.2.2.1.core
  have names : TermNamesIn s.t s₁.env.names := by
    exact ⟨fun i u read => oldPhys.termNames.levels i u (post.levelCells ▸ read),
      fun i node read => oldPhys.termNames.nodes i node (post.nodes ▸ read)⟩
  have phys : RepPhysFailed changed g.rows :=
    oldPhys.of_terms_backing ⟨post.store, post.levels, post.inst⟩ names grow.1 kept
  have framed := (IndFailCore.of_rep_extend hext₀ hrep).of_terms_growth phys rfl rfl grow
  refine ⟨?_, ?_, physStore, ⟨world, Layered.Nbe.Physical.Ghost.init, storeInv, ?_⟩, ?_⟩
  · rw [shape]
    exact grow.trans (arenasExtend_of_packageVerdicts (s := changed))
  · rw [shape]
    exact (show ArenasExtend { changed with package_verdicts := (nbe.Known.NONE, empty) } changed from
      ArenasExtend.refl changed).trans rewind
  · intro _ kn known
    have same := Result.ok_injective (known.symm.trans postKnown)
    subst kn
    exact Layered.Nbe.WorldExtends.refl _
  · rw [shape]
    exact framed.of_packageVerdicts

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
    take_package_store_frameP phys.terms.store phys.terms.levels phys.terms.inst envOK cached closed package base legal run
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


/-- §1.4 S0 on the generated run, the supplier of `PackageStoreSplit`: the `take_package_store` prefix of a
`check_block` run on a legal cursor, at a represented input reached from the entry `s₀`, gives the split of the
recorded prefix. The output shape and the `take_package_store_frameP` facts are proved here; the generation tag is
`package_store_tagP` and the physical backing is `package_store_backingP`. -/
theorem package_store_split_runP {s₀ s₁ s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {rows : U32 → Option env.Decl} {o : Option InputId} {q rest : Cursor pureSignature}
    (hs : Layered.Terms.StoreOK s₁.t.u.levels s₁.t.scope) (hl : Leap.Refinement.Levels.LevelArenaWF s₁.t.u.levels) (hi : InstOK s₁.t)
    (envOK : EnvOK s₁.t s₁.env s₁.context rows) (cached : CachedContextOK s₁)
    (closed : DeclsClosed s₁.t s₁.env)
    (package : HolderOK s₁.t s₁.env s₁.package_verdicts.1 s₁.package_verdicts.2)
    (base : HolderOK s₁.t s₁.env s₁.base_verdicts.1 s₁.base_verdicts.2)
    (hext₀ : ArenasExtend s₀ s₁) (hrep : Rep s₁ k g ctr)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.parse.Input.take_package_store s₁
      body.eval body.entry q = .ok ((checks, s), rest)) :
    PackageStoreSplit s₀ k g ctr rows s₁ s checks := by
  obtain ⟨_, empty, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ := take_package_store_fieldsP legal run
  obtain ⟨-, -, -, known, record, holder⟩ :=
    take_package_store_frameP hs hl hi envOK cached closed package base legal run
  obtain ⟨grow, rewind, store, storeInv, core⟩ :=
    package_store_backingP hs hl hi envOK cached closed package base hext₀ hrep legal run
  exact ⟨⟨empty, shape⟩, known, record, holder,
    package_store_tagP legal run,
    grow, rewind, store, storeInv, core⟩

/-- m3-inductive §1.8: the marks of a session input stay valid after one more checked entry: the saved cuts are
bounded by the old entries, so the prefix each mark records is unchanged. -/
theorem RepMarks.append_entry {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : RepMarks s k g ctr) (e : Model.Entry) : RepMarks s { k with entries := k.entries ++ [e] } g ctr := by
  have take : ∀ (i : Nat) (hi : i < k.marks.length),
      (k.entries ++ [e]).take (k.marks[i]'hi) = k.entries.take (k.marks[i]'hi) := fun i hi =>
    List.take_append_of_le_length (h.model.markBounds _ (List.getElem_mem hi))
  refine
    { mark := h.mark, views := h.views, readers := h.readers, transaction := h.transaction, parents := h.parents,
      owners := h.owners, journaled := h.journaled, chain := h.chain, nameChain := h.nameChain,
      depUndo := h.depUndo, outermost := h.outermost, depUndoDesc := h.depUndoDesc,
      outermostUndo := h.outermostUndo, constant := h.constant,
      model :=
        { lenEq := h.model.lenEq,
          markBounds := fun c hc => (h.model.markBounds c hc).trans (by simp),
          markDesc := h.model.markDesc, markRows := ?_, markChecked := ?_ } }
  · intro i hi
    have rows := h.model.markRows i hi
    simp only at rows ⊢
    rw [take]
    exact rows
  · intro i hi
    have checked := h.model.markChecked i hi
    simp only at checked ⊢
    rw [take]
    exact checked

/-- m3-inductive §1.8: on refusal, the neutral failed core of the checked block and the session's physical frame give
the session failed core. -/
theorem IndFailCore.of_neutral_fail {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) (fail : NeutralFailCore s s' g (Model.allRows k.entries))
    (phys : RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
      ∀ r ∈ Model.allRows k.entries, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r) :
    IndFailCore s k g ctr s' := by
  obtain ⟨rows', physFailed, forward⟩ := phys hrep.2.2.1
  exact ⟨fail.unpoisoned, fail.grow, rows', physFailed, forward,
    hrep.2.2.2.2.1.of_block_frame fail.grow fail.frame fail.kept fail.marks rows', fail.caches⟩

/-- m3-inductive §1.8: the row representation of a session input after an accepted checked block. The old rows are kept
in the new table and denote at the output by growth, the block rows denote by the block's row equation, and the
identity, reference and literal clauses come from the block's conclusions. -/
theorem RepRows.of_checked_block {s s' : parse.Input} {k : Model.K} {g : RepGhost} {b : Model.BlockDecl}
    {sp : List Model.Name} {rs : List Model.Row} {raws : List env.Decl} {rows' : U32 → Option env.Decl}
    (rows : RepRows s k g) (grow : ArenasExtend s s') (store : RepStoreCore s' rows')
    (denote : List.Forall₂ (DenotesRow s') raws rs)
    (table : ∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.«name» = h))
    (mentions : ∀ d ∈ raws, d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
      ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false)
    (witness : BlockResolutionWitness s s' g.rows b sp rs)
    (identity : DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows') :
    RepRows s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
      { g with rows := rows' } := by
  sorry

/-- §1.7: a generated `add_typed` run on a legal cursor either accepts with the checked inductive entry or refuses
with the failed core, cancellation included. The lowering is followed by `check_block_safe_runP`,
`check_block_unsafe_runP` or `check_block_frame_runP`. -/
theorem inductive_add_typed_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ b sp rs g',
        DenotesInductiveBlock s block b ∧
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        ArenasExtend s s' ∧
        g'.marks = g.marks ∧
        Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s') := by
  have post := inductive_checked_block_runP (BlockInputNeutral.of_rep hrep) hinv hq hrun
  refine ⟨fun accepted => ?_, fun err refused => ?_⟩
  · obtain ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, -, table, -, rowsOf, checks, cone, -,
      mentions, witness, store, -, -, caches, jobs, identity, -, -, grow, frame, reads, kept, -, physKeep⟩ :=
      post.1 accepted
    refine ⟨b, sp, rs, { g with rows := rows' }, den, spelled, rowsOf, checks, cone, grow, rfl, ?_⟩
    exact ⟨unpoisoned, hrep.2.1, physKeep hrep.2.2.1,
      RepRows.of_checked_block hrep.2.2.2.1 grow store denote table mentions witness identity,
      (hrep.2.2.2.2.1.of_block_frame grow frame kept reads rows').append_entry _, caches, jobs⟩
  · obtain ⟨fail, -, phys⟩ := post.2 err refused
    exact IndFailCore.of_neutral_fail hrep fail phys

/-- §1.4 and §1.7: a safe block accepted by the generated `check_block` run on a legal cursor. Composed from
`package_store_split_runP`, the continuation bridge and `check_block_split_safe`. -/
theorem check_block_safe_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q =
      .ok (.Ok (), s')) :
    ∃ (rs : List Model.Row) (sp : List Model.Name) (syn : Model.BlockSyn b) (g' : RepGhost),
      sp ⊆ Model.spelledNames ∧
      (∀ nm, nm ∈ Model.spelledNames → (∃ r ∈ Model.logical k.entries, r.name = nm) → nm ∈ sp) ∧
      Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs ∧
      (∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) ∧
      Model.BlockLayoutPos (Model.logical k.entries) b syn rs ∧
      (Model.RowRefsClosed (Model.cone sp k.entries (.inductive b.params b.types) rs) →
        ∀ (P : Model.Pred) (ν : Model.Renaming),
        Model.Hosts P ν (Model.cone sp k.entries (.inductive b.params b.types) rs) → Model.RecStable ν rs →
        (∀ r ∈ rs, (r.rename ν).name ∉ P.rows.map (·.name)) →
        Nonempty (Model.BlockEv P (b.rename ν)
          ((syn.keep fun n => (Model.coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν))) ∧
      Model.RefsInCone sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      g'.marks = g.marks ∧
      Rep s' { k with entries := k.entries ++ [⟨(.inductive b.params b.types), rs, true, sp⟩] } g' ctr := by
  sorry

/-- §2.6 and §1.7: an unsafe block accepted by the generated `check_block` run on a legal cursor. Composed from
`package_store_split_runP`, the continuation bridge and `check_block_split_unsafe`. -/
theorem check_block_unsafe_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hunsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q =
      .ok (.Ok (), s')) :
    ∃ rs sp g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      g'.marks = g.marks ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  sorry

/-- §1.6 and §1.7: on every result of a generated `check_block` run on a legal cursor, refusal and cancellation
included, the arenas extend and the failed core from the entry input holds. It is composed from
`package_store_split_runP`, the run frame of the continuation and `return_package_verdicts_frame`, with no source
equation for a polling body; on an eligible accepting subrun the continuation bridge and `check_block_split_frame`
give the same. -/
theorem check_block_frame_runP {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hext₀ : ArenasExtend s₀ s) (hrep : Rep s k g ctr)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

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
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    cases Result.ok_injective h1
    exact ⟨rfl, hcached⟩
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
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

set_option maxHeartbeats 1000000 in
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
    have srcEq := parse.Input.check_string_literals_src hpk hex hla hlv hnm hnmM hdcM hlc hcl legal clRun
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

set_option maxHeartbeats 1000000 in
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
  rw [inductive.check_block_literals.eq_def]
  obtain ⟨iter1, run1, run⟩ := body_bind_lift_ok run
  rw [run1, bind_ok]
  obtain ⟨m, run2, run⟩ := body_bind_lift_ok run
  rw [run2, bind_ok]
  obtain ⟨iter2, run3, run⟩ := body_bind_lift_ok run
  rw [run3, bind_ok]
  obtain ⟨m1, run4, run⟩ := body_bind_lift_ok run
  rw [run4, bind_ok]
  obtain ⟨iter3, run5, run⟩ := body_bind_lift_ok run
  rw [run5, bind_ok]
  obtain ⟨lo, midL, loopRun, run⟩ := body_bind_ok run
  have loopSrc := check_block_literals_loop0_src hp hv legal loopRun
  rw [loopSrc, bind_ok]
  cases lo with
  | inl input1 =>
    dsimp only
    obtain ⟨h1, h2⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    rfl
  | inr p =>
    dsimp only
    obtain ⟨h1, h2⟩ := body_lift_ok run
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

/-- S7 of m3-inductive §2.2 on the generated run (`validate_all`, `inductive.rs:1038-1055`, called at `:817-818`): the
whole loop (`check_dependencies` on the type and every rule right-hand side, then `builtins::validate`) on a legal
cursor, on both Rust verdicts, keeps the environment, extends the arenas and keeps the failed core from the entry:
`check_dependencies` only marks `dependencies` and logs each flip in `dependency_undo` (with `recording_deps = false`
from `RepCachesFailed.constant`), and `builtins::validate` allocates only in-range terms. Its entry is the failed core
and the bound of the used names. -/
theorem validate_all_frame_runP {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hused : ∀ n, (used.map.contents.lookup n).isSome → n.val < arenaLen s.env.names)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.validate_all s used) q = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- §2.2, §2.9 and §1.7: the route of a safe block accepted by the generated `check_block` run on a legal cursor,
the conclusion of `check_block_split_safe_route`. Composed from `package_store_split_runP`, the continuation bridge
and `check_block_split_safe_route`. -/
theorem check_block_route_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q =
      .ok (.Ok (), s')) :
    ∃ (first : inductive.Ind) (recStage recursive reflexive : Bool) (nested : Usize) (result : U32)
      (idx : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl) (cur cur' out : parse.Input)
      (store : nbe.Store) (rsR : List Model.Row),
      (∀ i ∈ inds.val, i.d.unsafe_ = false ∧ i.d.«partial» = false) ∧
      idx.val.length = inds.val.length ∧ result.val < arenaLen cur.t.u.levels ∧
      BlockStageInv s k g ctr
        (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
          blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) cur store ∧
      List.Forall₂ (DenotesRow cur)
        (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
          blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) rsR ∧
      (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
          blockCtorRows first (alloc.vec.Vec.deref ctors), ∀ m, MentionsName cur.t d.ty m →
        ∃ d', rowsAfter g.rows (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
          blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) m = some d' ∧
          d'.unsafe_ = false ∧ d'.«partial» = false) ∧
      (∀ d ∈ generated.val, ∀ e ∈ d.ty :: (match d.kind with
          | .Recursor _ _ _ _ rules _ _ => rules.val.map (·.rhs)
          | _ => List.nil), ∀ m, MentionsName cur.t e m →
        ∃ d', rowsAfter g.rows (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
          blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) m = some d' ∧
          d'.unsafe_ = false ∧ d'.«partial» = false) ∧
      inductive.install_inductive_metadata cur (alloc.vec.Vec.deref inds) recursive reflexive nested result
        (alloc.vec.Vec.deref idx) = .ok cur' ∧
      (∃ used', inductive.validate_all cur' used' = .ok (.Ok (), out)) ∧
      s' = { out with package_verdicts := (store.verdict_known, store.native) } := by
  sorry

/-- m3-inductive §1.1–1.2 step 7 and §1.7: the inductive arm of `declare_inner` on the generated run. A new
inductive block is checked and installed by `add_typed` (`inductive_add_typed_runP`) and closed by
`finish_package` (`finish_package_frame`). -/
theorem declare_inductive_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {block : declaration.InductiveBlock}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Inductive block) = Result.ok (.Ok false))
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Inductive block)) q =
      Result.ok (result, s')) :
    DeclareInnerPost s k g ctr (.Inductive block) result s' := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨answer, mid, duplicate, run⟩ := body_bind_ok run
  have source := identical_redeclaration_src hrep hq duplicate
  have newRow : answer = .Ok false := Result.ok_injective (source.symm.trans hid)
  subst answer
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  obtain ⟨pre, hPre⟩ := body_prefix _ _ duplicate
  have legalMid : AllReplies (LegalReply pureClosures o) mid := allReplies_suffix (hPre ▸ hq)
  obtain ⟨⟨res, s₁⟩, q₁, addRun, finRun⟩ := body_bind_ok run
  have post := inductive_add_typed_runP hrep hinv legalMid (bodyAt_of addRun)
  have fin : parse.Input.finish_package s₁ res = Result.ok (result, s') := (body_lift_ok finRun).1
  obtain ⟨sameResult, okShape, -, -, -, -, -, failKeep, -⟩ :=
    finish_package_frame (s₀ := s) (k := k) (g := g) (ctr := ctr) fin
  subst sameResult
  cases result with
  | Err err =>
    have core := failKeep (post.2 err rfl)
    refine ⟨core.2.1, ?_, ?_⟩
    · intro bad
      cases bad
    · intro e he
      cases he
      exact core
  | Ok accepted =>
    cases accepted
    obtain ⟨b, sp, rs, g', den, spelled, rowsOf, checks, cone, grow, marks, rep⟩ := post.1 rfl
    have rep' := (finish_package_frame (s₀ := s) fin).2.2.2.2.2.2.2.2 rep
    have grow' : ArenasExtend s s' := by
      rw [okShape rfl]
      exact grow
    refine ⟨grow', fun _ => ⟨.inductive b.params b.types, _, g', den, ?_, ?_, marks, rep'⟩, ?_⟩
    · intro sig qk eq
      cases eq
    · exact .declareNow hrep.2.1 trivial spelled rowsOf checks (fun np types eq safe => by
        cases eq
        exact cone safe)
    · intro e bad
      cases bad

end Layered.Stateful
