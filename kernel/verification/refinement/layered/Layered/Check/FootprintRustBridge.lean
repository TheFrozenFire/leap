import Layered.Check.FootprintConsistent
import Layered.Check.EntryPointsSoundness

/-!
# Rust `parse.Input` → `RawOpTrace` Footprint Bridge (M4 Part II)

Connects the M4 Part II footprint structural-restriction and relative-consistency theorems
(`FootprintRestrict.lean`, `FootprintConsistent.lean`) directly to actual Rust `parse.Input`
execution (`parse.Input.new`, `parse.Input.str_name`, `parse.Input.num_name`,
`parse.Input.level`, `parse.Input.node`, `declaration.Input.declare`, `parse.Input.flush`):

1. **`check_declaration_derives_cert` & `flush_derives_certs`:** extract raw `Derives` checking
   certificates directly from `check.check_declaration` / `parse.Input.flush` via `check_typed_sound`
   — WITHOUT `ClassicalAxiomOK` or `hJobsKindOrName`, so arbitrary safe axioms (including `sorryAx`),
   opaques/theorems, and definitions are all certified directly from real Rust execution.
2. **`declDerivesCert_strengthen`:** strengthens a post-batch `Derives` certificate from
   `parse.Input.flush` (where `parse.Input.install` inserted the new declaration into `inp.env`
   before checking) down to the pre-declaration world `W₀` via `derives_strengthen_stage1`.
3. **`input_new_seed` & `input_new_restrictedSeed`:** construct `SeedData` and `RestrictedSeed`
   directly from `parse.Input.new threads = Result.ok inp` via `input_new_entry_sound`.
4. **`RustRawTrace` & `rust_input_footprint_sound_and_consistent`:** compile real Rust
   `parse.Input` operational traces directly into `RawOpTrace` and compose with Theorems II.A and
   II.B to prove footprint coverage, entry/body preservation, model existence, and consistency even
   when `sorryAx` or other dropped axioms/flagged declarations are declared and flushed in Rust
   outside `Keep`.
5. **`RustSorryAxDefWitness.rust_sorryAx_def_footprint_witness`:** concrete end-to-end Rust witness
   executing `parse.Input.new → str_name → level → node → declare (axiom sorryAx : ∀ P : Prop, P)
   → flush → declare (def myDef : Sort 1 := Sort 0) → flush`, dropping `sorryAx`, and deriving
   consistency + model existence for `myDef`'s restricted `Metalean` environment with clean axioms.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes UniverseArgs.toList)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind punitSigs punitEnv punitEnv_wf)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Builtins

namespace Layered.Check

/-! ### 1. Direct `Derives` Certificates from Rust `check_declaration` and `parse.Input.flush` -/

/-- Raw `Derives` checking certificate extracted from `check.check_typed` / `check.check_declaration`
WITHOUT `ClassicalAxiomOK` (so arbitrary safe axioms including `sorryAx` are covered). -/
def DeclDerivesCert (W : World) (d : env.Decl) (value : Option U32) (thm : Bool) : Prop :=
  ∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
    NoLocals Δ ∧
    Δ.unsafe_ = false ∧
    Δ.params = d.params.val ∧
    Derives W Δ (.infer .full CEnv.empty d.ty τ) ∧
    Derives W Δ (.whnf τ (.sort u)) ∧
    (thm = true → u = Lvl.zero) ∧
    (∀ v, value = some v → Derives W Δ (.checkValue true CEnv.empty v d.ty))

private theorem invWithDepthAndBudget_bridge {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) (dl : U32) (b : limits.Budget) :
    Inv W G Δ { { en with depth_limit := dl } with budget := b } := by
  have hx : StoreExtends (EngineRd en)
      (EngineRd { { en with depth_limit := dl } with budget := b }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hinv.clearable
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache
      valsRead := hinv.valsRead
      envsRead := hinv.envsRead
      envOrigin := hinv.envOrigin
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := hinv.localHead
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := hinv.localEval
      trialEvals := hinv.trialEvals
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

private theorem vec_clone_u32_val_bridge {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact (congrArg Slice.val hsp).symm

/-- Direct `Derives`-level soundness of `check.check_declaration`: mirrors
`check_declaration_engineWorld_metalean_sound_post` but calls `check_typed_sound` directly,
requiring NO `GenKnownMatch` and NO `ClassicalAxiomOK` (covering `sorryAx` and arbitrary safe
axioms, opaques, theorems, and definitions). -/
theorem check_declaration_derives_cert {G : Ghost}
    {t t' : term.Terms} {env1 : env.Environment} {context : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {store store' : nbe.Store} {d : env.Decl} {value : Option U32} {thm : Bool}
    {lim : limits.Limits}
    (hkn : nbe.Known.new env1 context = Result.ok kn)
    (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels)
    (hE : EnvOK t env1 context rows)
    (hdead : context.live = false → KnownOK env1 context context.known)
    (hNat : ∀ (n : U32), (staticWorld t env1 context kn).authorized n →
      (∀ z, (staticWorld t env1 context kn).known.nat_zero = some z →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_zero z) ∧
      (∀ s, (staticWorld t env1 context kn).known.nat_succ = some s →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_succ s))
    (hstore : StoreInv (staticWorld t env1 context kn) G store env1)
    (hfresh : ∀ lid, G.locals store.context.val lid = none)
    (huns : d.unsafe_ = false)
    (h : check.check_declaration t env1 context store d value thm lim = Result.ok (t', store', .Ok ())) :
    let W := staticWorld t env1 context kn
    ∃ G', StoreInv W G' store' env1 ∧
      (∀ lid, G'.locals store'.context.val lid = none) ∧
      t' = t ∧ store'.context = store.context ∧
      store'.generation = store.generation ∧
      DeclDerivesCert W d value thm := by
  unfold check.check_declaration at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨frozen, hfrozen, h⟩ := bind_eq_ok h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨en1, hlim, h⟩ := bind_eq_ok h
  unfold nbe.Engine.limit_recursion at hlim
  obtain ⟨dl, hdl, hlim⟩ := bind_eq_ok hlim
  cases Result.ok_injective hlim
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, en2⟩, hct, h⟩ := bind_eq_ok h
  obtain ⟨r1, hfin, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, s1⟩, hparts, h⟩ := bind_eq_ok h
  unfold nbe.Engine.into_parts at hparts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hparts)
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl, rfl⟩ : en2.t = t' ∧ en2.s = store' ∧ r2 = .Ok () := by
    cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  have hr1 : r1 = .Ok () := by
    cases r1 with
    | Ok _ => rfl
    | Err _ =>
      obtain ⟨_, _, hr2⟩ := bind_eq_ok hr2
      obtain ⟨_, _, hr2⟩ := bind_eq_ok hr2
      cases Result.ok_injective hr2
  subst hr1
  have hr : r = .Ok () := by
    unfold limits.Budget.finish at hfin
    split at hfin
    · exact Result.ok_injective hfin
    · obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
  subst hr
  obtain ⟨ht, henv, hctx, hkn', hnodes, hmeta, henLoc⟩ :=
    engine_new_frozen_fields hfrozen hb1 hb2 hnew
  have hknEq : en.known = kn := Result.ok_injective (hkn'.symm.trans hkn)
  have hWeq : engineWorld en = staticWorld t env1 context kn :=
    engineWorld_eq_staticWorld ht henv hctx hknEq
  have hwm : WorldMatches (staticWorld t env1 context kn) en := by
    have hnb : NodeOverlayOK en := nodeOverlayOK_of_base (ht ▸ hok.terms.nodesWF) (ht ▸ hnodes)
    have hmb : MetaOverlayOK en := metaOverlayOK_of_base (ht ▸ hok.terms.metasWF) (ht ▸ hmeta)
    have hK : KnownOK en.env en.context en.known := by
      rw [henv, hctx]
      exact knownOK_of_context hdead hkn'
    rw [← hWeq]
    exact engineWorld_matches (ht ▸ hok) (ht ▸ hlw) hnb hmb
      (ht ▸ henv ▸ hctx ▸ hE) hK (hWeq ▸ hNat)
  obtain ⟨G1, hinv, _, _, hctxEq, _⟩ := engine_new_of_store_inv hstore hfresh hnew hwm
  have hinv1 := invWithDepthAndBudget_bridge hinv dl b3
  have hvEq : v.val = d.params.val := vec_clone_u32_val_bridge hv
  obtain ⟨G', hp, hcert⟩ := check_typed_sound (staticWorld t env1 context kn) hinv1 hct
  have hstore' : StoreInv (staticWorld t env1 context kn) G' en2.s env1 := by
    have hs := hp.inv.toStoreInv
    have henv2 : en2.env = env1 := hp.sameEnv.trans henv
    rwa [henv2] at hs
  have hctx' : en2.s.context = store.context := hp.sameContext.trans hctxEq
  have hgen0 : en.s.generation = store.generation := engine_new_same_generation hnew
  have hgen' : en2.s.generation = store.generation := hp.sameGeneration.trans hgen0
  have hloc' : en2.locals.val = [] := by rw [hp.sameLocalsVec]; exact henLoc
  have hfresh' : ∀ lid, G'.locals en2.s.context.val lid = none := by
    intro lid
    cases hgl : G'.locals en2.s.context.val lid with
    | none => rfl
    | some l =>
      obtain ⟨_, hget, _⟩ := hp.inv.extra.openLocals lid l (by dsimp only; rw [hctxEq, ← hctx']; exact hgl)
      rw [hloc'] at hget
      cases hget
  -- Instantiate `DeclCertificate` at the empty-locals context `Δ'` via `noLocals_scopeFrame_of_empty_locals`.
  obtain ⟨Δ', hnl, hSf⟩ := noLocals_scopeFrame_of_empty_locals hp.inv hloc'
  obtain ⟨τ, u, htyD, hthm, hvalD⟩ := hcert
  obtain ⟨hInf, hWhnf⟩ := htyD Δ' hSf
  refine ⟨G', hstore', hfresh', hp.sameT.trans ht, hctx', hgen',
    Δ', τ, u, hnl, by rw [hSf.2.2.2.2.1]; exact huns, by rw [hSf.2.2.1]; exact hvEq,
    hInf, hWhnf, hthm, fun val hvEq' => ?_⟩
  exact hvalD val hvEq' Δ' hSf

private theorem envOK_of_cells_eq_bridge {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hD : ev'.decls = ev.decls) (hNM : ev'.name_map = ev.name_map)
    (hCC : ev'.checking_cache = ev.checking_cache)
    (hNWF : InMemoryArenaWF ev'.names) (hLenN : arenaLen ev'.names = arenaLen ev.names)
    (hCellsN : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hNodes : ∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k)
    (hLenL : arenaLen t'.u.levels = arenaLen t.u.levels) :
    EnvOK t' ev' ctx rows := by
  have hfnN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes := funext hNodes
  have hResEq : ∀ text, synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
    intro text
    unfold synthetic.resolve env.Environment.impl.name_map
    rw [hNM]
  refine
    { table :=
        { map := fun n => by unfold Leap.EndStatement.lookupDeclInMap; rw [hD]; exact hE.table.map n
          names := hE.table.names
          dense := fun c ds hc => hE.table.dense c ds (hCC ▸ hc)
          metaAbsent := fun c ms hc => hE.table.metaAbsent c ms (hCC ▸ hc)
          metaClass := fun c ms hc => hE.table.metaClass c ms (hCC ▸ hc)
          metaNonrec := fun c ms hc => hE.table.metaNonrec c ms (hCC ▸ hc)
          metaPresent := fun c ms hc => hE.table.metaPresent c ms (hCC ▸ hc) }
      tyClosed := fun n d hd => by
        obtain ⟨raw, hr, hb⟩ := hE.tyClosed n d hd
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      valueClosed := fun n d val hints hd hk => by
        obtain ⟨raw, hr, hb⟩ := hE.valueClosed n d val hints hd hk
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr' => by
        obtain ⟨raw, hr, hb⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr'
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      resLevel := fun n d np ni ctors rec refl nst all res idx hd hk => by
        rw [hLenL]; exact hE.resLevel n d np ni ctors rec refl nst all res idx hd hk
      ctorFields := hE.ctorFields
      reservedSafe := fun n d text hd hc ht => hE.reservedSafe n d text hd (by rw [← hCellsN]; exact hc) ht
      reservedNamed := fun text n ht hr => by
        rw [hCellsN]; exact hE.reservedNamed text n ht ((hResEq text).symm.trans hr)
      rowsNamed := fun n d hd => by rw [hLenN]; exact hE.rowsNamed n d hd
      namesWF := hNWF
      quotKind := hE.quotKind }

private theorem natOp_eq_of_names_cells {ev0 ev1 : env.Environment}
    (hwf0 : InMemoryArenaWF ev0.names) (hwf1 : InMemoryArenaWF ev1.names)
    (hcnE : ∀ k, arenaCell ev1.names k = arenaCell ev0.names k)
    (t0 t1 : term.Terms) (ctx0 ctx1 : synthetic.Context) (kn0 kn1 : nbe.Known) :
    (staticWorld t1 ev1 ctx1 kn1).natOp = (staticWorld t0 ev0 ctx0 kn0).natOp := by
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev1.names i = Result.ok (arenaCell ev1.names i.val) := by
      rw [arena_try_get_eq_append i hwf1, arenaCell_eq_append hwf1]
    have h2 : verified_arena.Arena.try_get ev0.names i = Result.ok (arenaCell ev0.names i.val) := by
      rw [arena_try_get_eq_append i hwf0, arenaCell_eq_append hwf0]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcnE]
  funext n
  unfold staticWorld; dsimp only
  have hNatEq :
      (∃ op s,
        (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧
        nbe.nat_op s = Result.ok (some op)) ↔
      (∃ op s,
        (do
          let a ← env.Environment.impl.names ev0
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧
        nbe.nat_op s = Result.ok (some op)) := by
    constructor <;> rintro ⟨op, s, hs, hnat⟩ <;> refine ⟨op, s, ?_, hnat⟩ <;>
      (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha
       obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi
       obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
    · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
  split
  · rename_i h1
    split
    · rename_i h2
      obtain ⟨s1, hs1, hn1⟩ := h1.choose_spec
      obtain ⟨s2, hs2, hn2⟩ := h2.choose_spec
      obtain ⟨_, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
      obtain ⟨_, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
      obtain ⟨_, ha1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, ha', hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective ha'
      obtain ⟨_, hi', hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective hi'
      obtain ⟨_, ha1', hs2⟩ := bind_eq_ok hs2
      rw [hIdxN] at ha1; rw [ha1] at ha1'; cases Result.ok_injective ha1'
      rw [hs1] at hs2; cases Result.ok_injective hs2
      rw [hn1] at hn2; rw [Option.some.inj (Result.ok_injective hn2)]
    · rename_i h2; exact (h2 (hNatEq.mp h1)).elim
  · rename_i h1
    split
    · rename_i h2; exact (h1 (hNatEq.mpr h2)).elim
    · rfl

private theorem staticWorld_congr_env_cells_bridge {t0 t1 : term.Terms}
    {ev0 ev1 : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    {rows : U32 → Option env.Decl}
    (hlive : ctx.live = false)
    (hE0 : EnvOK t0 ev0 ctx rows) (hE1 : EnvOK t1 ev1 ctx rows)
    (hcn : ∀ k, arenaCell t1.scope.nodes k = arenaCell t0.scope.nodes k)
    (hcl : ∀ k, arenaCell t1.u.levels k = arenaCell t0.u.levels k)
    (hcnE : ∀ k, arenaCell ev1.names k = arenaCell ev0.names k)
    (hckE : ∀ k, arenaCell ev1.name_keys k = arenaCell ev0.name_keys k) :
    staticWorld t1 ev1 ctx kn = staticWorld t0 ev0 ctx kn := by
  have hfnL : arenaCell t1.u.levels = arenaCell t0.u.levels := funext hcl
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev1.names i = Result.ok (arenaCell ev1.names i.val) := by
      rw [arena_try_get_eq_append i hE1.namesWF, arenaCell_eq_append hE1.namesWF]
    have h2 : verified_arena.Arena.try_get ev0.names i = Result.ok (arenaCell ev0.names i.val) := by
      rw [arena_try_get_eq_append i hE0.namesWF, arenaCell_eq_append hE0.namesWF]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcnE]
  have hGetEq : ∀ n d,
      (do
        let r ← env.Environment.get ev1 n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
      (do
        let r ← env.Environment.get ev0 n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) := by
    intro n d
    have hSide : ∀ (ev : env.Environment), EnvRows ev rows →
        ((do
          let r ← env.Environment.get ev n
          match r with
          | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
          | core.result.Result.Err e => do
            let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
            Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
         rows n = some d) := by
      intro ev hr
      constructor
      · intro h
        obtain ⟨r, hget, h⟩ := bind_eq_ok h
        cases r with
        | Ok v =>
          have hv := core.result.Result.Ok.inj (Result.ok_injective h)
          subst hv; exact (env_get_rows hr n v).mp hget
        | Err _ =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
      · intro hrn
        have hget := (env_get_rows hr n d).mpr hrn
        rw [hget, bind_ok]
    exact (hSide ev1 hE1.table).trans (hSide ev0 hE0.table).symm
  unfold staticWorld
  congr 1
  · funext e; exact hcn e.val
  · funext l; exact hcl l.val
  · funext l; rw [hfnL]
  · funext n
    split
    · rename_i h1
      split
      · rename_i h0
        have heq0 := (hGetEq n h1.choose).mp h1.choose_spec
        have hch : h1.choose = h0.choose := by
          have h1r := (env_get_rows hE0.table n h1.choose).mp (by
            obtain ⟨r, hg, he⟩ := bind_eq_ok heq0
            cases r with
            | Ok v => rw [← core.result.Result.Ok.inj (Result.ok_injective he)]; exact hg
            | Err _ => obtain ⟨_, _, he⟩ := bind_eq_ok he; cases Result.ok_injective he)
          have h0r := (env_get_rows hE0.table n h0.choose).mp (by
            obtain ⟨r, hg, he⟩ := bind_eq_ok h0.choose_spec
            cases r with
            | Ok v => rw [← core.result.Result.Ok.inj (Result.ok_injective he)]; exact hg
            | Err _ => obtain ⟨_, _, he⟩ := bind_eq_ok he; cases Result.ok_injective he)
          rw [h1r] at h0r; exact Option.some.inj h0r
        rw [hch]
      · rename_i h0; exact (h0 ⟨h1.choose, (hGetEq n h1.choose).mp h1.choose_spec⟩).elim
    · rename_i h1
      split
      · rename_i h0; exact (h1 ⟨h0.choose, (hGetEq n h0.choose).mpr h0.choose_spec⟩).elim
      · rfl
  · funext n
    have hCond :
        (∃ op s, (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)) ↔
        (∃ op s, (do
          let a ← env.Environment.impl.names ev0
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)) := by
      constructor <;> rintro ⟨op, s, hs, hnat⟩ <;> refine ⟨op, s, ?_, hnat⟩ <;>
        (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha;
         obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi;
         obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
      · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
      · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    split
    · rename_i h1
      split
      · rename_i h0
        obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
        obtain ⟨s0, hs0, hnat0⟩ := h0.choose_spec
        obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
        obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
        obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨a', ha', hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective ha'
        obtain ⟨i', hi', hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hi'
        obtain ⟨a1', ha1', hs0⟩ := bind_eq_ok hs0
        rw [hIdxN] at ha1; rw [ha1] at ha1'; cases Result.ok_injective ha1'
        rw [hs1] at hs0; cases Result.ok_injective hs0
        rw [hnat1] at hnat0; rw [Option.some.inj (Result.ok_injective hnat0)]
      · rename_i h0; exact (h0 (hCond.mp h1)).elim
    · rename_i h1
      split
      · rename_i h0; exact (h1 (hCond.mpr h0)).elim
      · rfl
  · funext n
    rw [nativeAuthorizedEnvFrame t0 t1 ev0 ev1 ctx rows n hlive hE0 hE1 hcn hcl hcnE hckE]
    apply propext
    constructor <;> rintro ⟨⟨op, s, hs, hnat⟩, hauth⟩ <;> refine ⟨⟨op, s, ?_, hnat⟩, hauth⟩ <;>
      (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha;
       obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi;
       obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
    · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs

private theorem storeInv_of_rows_extend_bridge {W : World} {G : Ghost} {s : nbe.Store}
    {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {rows rows' : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows')
    (hSub : ∀ n d, rows n = some d → rows' n = some d) :
    StoreInv W G s ev' := by
  refine h.transport h.clearable (fun _ _ h0 => h0) rfl rfl (fun _ _ h0 => h0)
    h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
  have ⟨d, hd⟩ : ∃ d, rows n = some d := by
    have h1 := (contains_decl_rows hE.table hcont).mp rfl
    cases hr : rows n with
    | none => simp [hr] at h1
    | some d => exact ⟨d, rfl⟩
  have hd' : rows' n = some d := hSub n d hd
  refine ⟨c, hslot, ?_, ?_⟩
  · intro vw hvw
    have hcl0 := hcls { vw with env := ev } rfl
    have hcl1 := view_class_rows_env hE.table (vw := { vw with env := ev }) rfl hcl0
    obtain ⟨c', hc'⟩ := view_class_total hE' hvw n
    have hc'Eq := view_class_rows_env hE'.table hvw hc'
    rw [hd] at hcl1; rw [hd'] at hc'Eq; rw [← hcl1] at hc'Eq
    rwa [hc'Eq] at hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have h2 := (contains_decl_rows hE'.table hb).mpr (by simp [hd'])
    rwa [h2] at hb

/-- **End-to-end `parse.Input.flush` `Derives`-certificate extraction (NO `ClassicalAxiomOK`):**
when `parse.Input.flush inp = Result.ok (.Ok (), inp')` with `inp.pending_batch = none`, every
queued job `job = inp.jobs.val[idx]` (including `sorryAx` and arbitrary safe non-reserved axioms,
opaques, theorems, and definitions) yields a real `DeclDerivesCert` at
`staticWorld inp'.t inp'.env job.context job.context.known` directly from `check_typed_sound`. -/
theorem flush_derives_certs
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {gOf : synthetic.Context → GenContextC}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env inp.context rows)
    (hNoPb : inp.pending_batch = none)
    (hStores : ∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s)
    (hJobsSafe : ∀ job ∈ inp.jobs.val, job.decl.unsafe_ = false)
    (hJobsKindOrName : ∀ job ∈ inp.jobs.val,
      (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
      (job.decl.kind = .Axiom ∧ ∀ s, arenaCell inp.env.names job.decl.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hJobsDeadCtx : ∀ job ∈ inp.jobs.val,
      job.context.live = false ∧
      job.context.generation.val ≤ inp.generations.val ∧
      (job.context.generation = inp.context.generation → job.context = inp.context))
    (hJobsDead : ∀ job ∈ inp.jobs.val, KnownOK inp.env job.context job.context.known)
    (hJobsEnv : ∀ job ∈ inp.jobs.val, EnvOK inp.t inp.env job.context rows)
    (hJobsGenUniq : ∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context)
    (hJobsWorld : ∀ job ∈ inp.jobs.val,
      (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.jobs.val = [] ∧
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧
    inp'.checks = inp.checks ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
    (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
    (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.name_intern = inp.env.name_intern ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
    (∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env inp'.context rows ∧
    (∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s) ∧
    ∀ idx : Nat, (hidx : idx < inp.jobs.val.length) →
      let job := inp.jobs.val[idx]'hidx
      DeclDerivesCert (staticWorld inp'.t inp'.env job.context job.context.known)
        job.decl job.value job.«theorem» := by
  -- Reuse `flush_metalean_sound` for all 25 framing conclusions!
  obtain ⟨htf0, htf', hjb', hpd', hpb', hvw', htr', hctx', hgen', hchk',
    hok', hlw', hinst', hcn', hcm', hcl', hdecls', hnm', hni', hcc', hcnE', hckE',
    hnt', hE', hStores', _⟩ :=
    flush_metalean_sound hPool hCatch hArcGetMut hMapErrOk hok hlw hinst hnt hE hNoPb
      hStores hJobsSafe hJobsKindOrName hJobsDeadCtx hJobsDead hJobsEnv hJobsGenUniq hJobsWorld h
  refine ⟨htf0, htf', hjb', hpd', hpb', hvw', htr', hctx', hgen', hchk',
    hok', hlw', hinst', hcn', hcm', hcl', hdecls', hnm', hni', hcc', hcnE', hckE',
    hnt', hE', hStores', ?_⟩
  let knOf : synthetic.Context → nbe.Known := fun c => c.known
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  obtain ⟨_, _, _, _, _, _, _, _, inp1, inp2, hfin1, hMid, hfin2⟩ := flush_ok hMapErr1 h
  obtain ⟨_, _, hjb1, _, _, _, hctx1, _, _, hok1, hlw1, hinst1, _, hll1,
    hcn1, hcm1, hcl1, hdecls1, hnm1, _, hcc1, hcnE1, hckE1, hnt1, hE1, hst1⟩ :=
    finish_framing hMapErrOk hok hlw hinst hnt hE hfin1
  have hLenFromCells : ∀ {α : Type} {a b : verified_arena.Arena α},
      InMemoryArenaWF a → InMemoryArenaWF b → (∀ k, arenaCell b k = arenaCell a k) →
      arenaLen b = arenaLen a := by
    intro α a b hwa hwb hce
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨x, hx⟩ := arenaCell_of_lt hwa hlt
      rw [← hce] at hx; have := arenaCell_some_lt hwb hx; omega
    · obtain ⟨x, hx⟩ := arenaCell_of_lt hwb hgt
      rw [hce] at hx; have := arenaCell_some_lt hwa hx; omega
  rcases hMid with ⟨hJ1Nil, rfl⟩ | ⟨_, sb, _, hsubJ⟩
  · intro idx hidx
    have hNil : inp.jobs.val = [] := by rw [← hjb1]; exact hJ1Nil
    rw [hNil] at hidx; cases hidx
  · have hStores1Mem : ∀ s ∈ inp1.stores.val, s ∈ inp.stores.val := by
      intro s hs
      rcases hst1 s hs with hs0 | ⟨d, hd, _, _, _, _⟩
      · exact hs0
      · exfalso
        unfold parse.Input.finish at hfin1
        simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hfin1
        obtain ⟨⟨r0, self1⟩, hset, hfin1⟩ := bind_eq_ok hfin1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin1)
        unfold parse.Input.settle_batch at hset
        simp only [core.option.Option.take, hNoPb, Aeneas.Std.uncurry_apply_pair,
          core.option.Option.as_ref, core.option.Option.map_or, bind_ok] at hset
        obtain ⟨_, _, hset⟩ := bind_eq_ok hset
        obtain ⟨⟨v, v1⟩, htk, hset⟩ := bind_eq_ok hset
        obtain ⟨iter, hit, hset⟩ := bind_eq_ok hset
        obtain ⟨⟨_, _, _, _, _, _⟩, hloop, hset⟩ := bind_eq_ok hset
        have hiterEq : iter.val = inp.pending.val := by
          unfold core.mem.take at htk
          simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htk
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htk)
          unfold alloc.vec.IntoIteratorVec.into_iter at hit
          cases Result.ok_injective hit; rfl
        cases hpend : inp.pending.val with
        | nil => rw [hpend] at hd; cases hd
        | cons d0 ds0 =>
          rw [← hiterEq] at hpend
          unfold parse.Input.settle_batch_loop at hloop
          obtain ⟨⟨o, iter1⟩, hnext, hloop⟩ := bind_eq_ok hloop
          rcases intoIter_next_cases hnext with ⟨_, hemp⟩ | ⟨d', rfl, _⟩
          · rw [hpend] at hemp; cases hemp
          · obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨⟨_, _, _, _, _⟩, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨⟨_, _⟩, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨o1, ho1, hloop⟩ := bind_eq_ok hloop
            unfold core.option.Option.as_ref at ho1
            cases Result.ok_injective ho1
            obtain ⟨_, hbad, _⟩ := bind_eq_ok hloop
            simp [core.option.Option.expect] at hbad
    let Pstore : nbe.Store → Prop := StorePoolEntryOK inp rows
    have hDefPstore : ∀ s, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s → Pstore s := by
      intro s hs
      obtain ⟨_, hctx, _, _⟩ := store_default_inv (W := staticWorld inp.t inp.env inp.context inp.context.known) (env := inp.env) hs
      have hgen : s.generation = none := (store_default_spec hs).2.2.2
      exact Or.inl ⟨hgen, fun W' ev' => ⟨(store_default_inv (W := W') (env := ev') hs).1,
        fun lid => by rw [hctx]; rfl⟩⟩
    obtain ⟨pb, tBase, hpb2, _, hpbJobs, hpbD, hpbNM, hpbNames, hpbKeys, hpbEnvOK,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hokB, hlwB, _, htnB, htmB, htlB, hcnB, hcmB, hclB, hllB,
      _, _, _, _, _, _, _, hWrk2⟩ :=
      submit_jobs_ok (inp := { inp1 with transaction_failed := true })
        (inp' := { inp2 with transaction_failed := true })
        hPool hArcGetMut Pstore hDefPstore (fun s hs => hStores s (hStores1Mem s hs))
        hok1 hlw1 hinst1 hnt1 hsubJ
    have hpb2' : inp2.pending_batch = some pb := hpb2
    have hpbJobsInp : pb.jobs.val = inp.jobs.val := by rw [hpbJobs, hjb1]
    have hpbNamesInp : ∀ k, arenaCell pb.env.names k = arenaCell inp.env.names k :=
      fun k => (hpbNames k).trans (hcnE1 k)
    have hpbKeysInp : ∀ k, arenaCell pb.env.name_keys k = arenaCell inp.env.name_keys k :=
      fun k => (hpbKeys k).trans (hckE1 k)
    have hcnBInp : ∀ k, arenaCell tBase.scope.nodes k = arenaCell inp.t.scope.nodes k :=
      fun k => (hcnB k).trans (hcn1 k)
    have hclBInp : ∀ k, arenaCell tBase.u.levels k = arenaCell inp.t.u.levels k :=
      fun k => (hclB k).trans (hcl1 k)
    have hLenE1 : arenaLen inp1.env.names = arenaLen inp.env.names :=
      hLenFromCells hE.namesWF hE1.namesWF hcnE1
    have hknPb : ∀ job ∈ pb.jobs.val, nbe.Known.new pb.env job.context = Result.ok (knOf job.context) := by
      intro job hmem; rw [hpbJobsInp] at hmem
      unfold nbe.Known.new synthetic.known
      simp only [(hJobsDeadCtx job hmem).1, Bool.false_eq_true, ↓reduceIte]; rfl
    have hdeadPb : ∀ job ∈ pb.jobs.val, job.context.live = false → KnownOK pb.env job.context job.context.known := by
      intro job hmem hcl; rw [hpbJobsInp] at hmem
      intro slot text hsm
      have h0 := hJobsDead job hmem slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
    have hSafePb : ∀ job ∈ pb.jobs.val, job.decl.unsafe_ = false := by
      intro job hmem; rw [hpbJobsInp] at hmem; exact hJobsSafe job hmem
    have hGenUniqPb : ∀ j1 ∈ pb.jobs.val, ∀ j2 ∈ pb.jobs.val,
        j1.context.generation = j2.context.generation → j1.context = j2.context := by
      intro j1 h1 j2 h2; rw [hpbJobsInp] at h1 h2; exact hJobsGenUniq j1 h1 j2 h2
    have hEnvOKPbOfDead : ∀ (ctx : synthetic.Context), EnvOK inp.t inp.env ctx rows →
        EnvOK tBase pb.env ctx rows := fun ctx hEc => by
      have hE1c : EnvOK inp1.t inp1.env ctx rows :=
        envOK_of_cells_eq_bridge hEc hdecls1 hnm1 hcc1 hE1.namesWF hLenE1 hcnE1 hcn1 hll1
      have hEBc : EnvOK tBase inp1.env ctx rows :=
        envOK_of_cells_eq_bridge hE1c rfl rfl rfl hE1.namesWF rfl (fun _ => rfl) hcnB hllB
      exact hpbEnvOK tBase ctx rows hEBc
    have hBaseOKPb : ∀ job ∈ pb.jobs.val,
        EnvOK tBase pb.env job.context rows ∧
        (∀ n, (staticWorld tBase pb.env job.context (knOf job.context)).authorized n →
          (∀ z, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero = some z →
            (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero z) ∧
          (∀ s, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ = some s →
            (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ s)) ∧
        GenKnownMatch (staticWorld tBase pb.env job.context (knOf job.context)) (gOf job.context) := by
      intro job hmem; rw [hpbJobsInp] at hmem
      have hEjob := hEnvOKPbOfDead job.context (hJobsEnv job hmem)
      have hWjobEq := staticWorld_congr_env_cells_bridge (kn := knOf job.context) (hJobsDeadCtx job hmem).1
        (hJobsEnv job hmem) hEjob hcnBInp hclBInp hpbNamesInp hpbKeysInp
      obtain ⟨hA, hG⟩ := hJobsWorld job hmem
      rw [hWjobEq]; exact ⟨hEjob, hA, hG⟩
    have hValEqPb : ∀ (t0 : term.Terms) (job : parse.Job) (t1 : term.Terms),
        job ∈ pb.jobs.val → builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1) →
        t1 = t0 := by
      intro t0 job t1 hmem hv; rw [hpbJobsInp] at hmem
      have hNwf : InMemoryArenaWF pb.env.names := (hBaseOKPb job (by rw [hpbJobsInp]; exact hmem)).1.namesWF
      refine builtins_validate_nonreserved_eq ?_ hNwf hv
      rcases hJobsKindOrName job hmem with ⟨v, h0, hk⟩ | hk | ⟨hk, hnm⟩
      · exact .inl ⟨v, h0, hk⟩
      · exact .inr (.inl hk)
      · exact .inr (.inr ⟨hk, fun s hs => hnm s (by rw [← hpbNamesInp]; exact hs)⟩)
    have hStepOK := batchWorkerInv_step (pb := pb) (tBase := tBase)
      (rowsOf := fun _ => rows) (knOf := knOf) (gOf := gOf)
      ⟨htnB, htmB, htlB⟩ hknPb hdeadPb hSafePb hGenUniqPb hValEqPb hBaseOKPb hokB hlwB
    have hWorkersPb : ∀ d ∈ inp2.pending.val, ∀ res,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
        ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
          (ranges : T0) (okFlag : Bool),
          BatchWorkerInv pb tBase knOf terms st ∧
          parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
            pb.store_budget = Result.ok (res, okFlag) := by
      intro d hd res hwait
      obtain ⟨T0, RangesInst, terms, st, ranges, okFlag, hPst, hokC, hlwC, hinstC,
        hpnc, hpmc, hplc, _, _, _, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hentry⟩ := hWrk2 d hd res hwait
      refine ⟨T0, RangesInst, terms, st, ranges, okFlag,
        batchWorkerInv_of_fork hokC hlwC hinstC hpnc hpmc hplc hbnc hbmc hblc hcnC hcmC hclC ?_ ?_, hentry⟩
      · intro hnone W'
        rcases hPst with ⟨_, hNone⟩ | ⟨_, _, hsome, _⟩
        · exact hNone W' pb.env
        · rw [hnone] at hsome; cases hsome
      · intro gen hgs job hmem hgen
        rcases hPst with ⟨hnone, _⟩ | ⟨ctx, G, hsome, hclive, _, _, hcjb, _, hcE, hcinv, hcloc⟩
        · rw [hnone] at hgs; cases hgs
        · rw [hsome] at hgs; cases Option.some.inj hgs
          have hctxEq : job.context = ctx := hcjb job (by rw [← hpbJobsInp]; exact hmem) hgen
          rw [hctxEq]
          have hEctxB : EnvOK tBase pb.env ctx rows := hEnvOKPbOfDead ctx hcE
          have hllC : arenaLen terms.u.levels = arenaLen tBase.u.levels :=
            hLenFromCells hlwB.mem hlwC.mem hclC
          have hEctxT : EnvOK terms pb.env ctx rows :=
            envOK_of_cells_eq_bridge hEctxB rfl rfl rfl hEctxB.namesWF rfl (fun _ => rfl) hcnC hllC
          have hWT := staticWorld_congr_env_cells_bridge (kn := ctx.known) hclive hcE hEctxT
            (fun k => (hcnC k).trans (hcnBInp k)) (fun k => (hclC k).trans (hclBInp k)) hpbNamesInp hpbKeysInp
          exact ⟨G, by rw [hWT]; exact storeInv_of_rows_extend_bridge hcinv hcE hEctxT (fun _ _ h0 => h0), hcloc⟩
    have hAllChk := finish_workers_all_jobs_checked (BatchWorkerInv pb tBase knOf)
      hMapErr1 hCatch hStepOK hWorkersPb hpb2' hfin2
    intro idx hidx
    have hidxPb : idx < pb.jobs.val.length := by rw [hpbJobsInp]; exact hidx
    obtain ⟨job, _, _, t0, _, st0, _, _, _, _, storeMid, tVal, tChk, stChk,
      _, _, hI0, _, hjobAt, _, hfc, hval, hcd⟩ := hAllChk idx hidxPb
    have hjobEq : job = inp.jobs.val[idx]'hidx := by
      have h1 : pb.jobs.val[idx]? = some (inp.jobs.val[idx]'hidx) := by
        rw [hpbJobsInp]; exact List.getElem?_eq_getElem hidx
      rw [hjobAt] at h1; exact Option.some.inj h1
    have hmemPb : job ∈ pb.jobs.val := List.mem_of_getElem? hjobAt
    have hmemInp : job ∈ inp.jobs.val := by rw [← hpbJobsInp]; exact hmemPb
    have htValEq : tVal = t0 := hValEqPb t0 job tVal hmemPb hval
    subst htValEq
    obtain ⟨hok0, hlw0, _, _, _, _, _, _, _, hcn0, _, hcl0, hst0None, hst0Some⟩ := hI0
    obtain ⟨hEBase, hAuthBase, _⟩ := hBaseOKPb job hmemPb
    have hll0 : arenaLen tVal.u.levels = arenaLen tBase.u.levels :=
      hLenFromCells hlwB.mem hlw0.mem hcl0
    have hE0 : EnvOK tVal pb.env job.context rows :=
      envOK_of_cells_eq_bridge hEBase rfl rfl rfl hEBase.namesWF rfl (fun _ => rfl) hcn0 hll0
    have hW0Eq : staticWorld tVal pb.env job.context (knOf job.context) =
        staticWorld tBase pb.env job.context (knOf job.context) :=
      staticWorld_congr_env_cells_bridge (hJobsDeadCtx job hmemInp).1 hEBase hE0 hcn0 hcl0
        (fun _ => rfl) (fun _ => rfl)
    have hStoreMid : ∃ G1, StoreInv (staticWorld tVal pb.env job.context (knOf job.context)) G1 storeMid pb.env ∧
        ∀ lid, G1.locals storeMid.context.val lid = none := by
      have hCond : st0.generation = none ∨ st0.generation = some job.context.generation →
          ∃ G0, StoreInv (staticWorld tVal pb.env job.context (knOf job.context)) G0 st0 pb.env ∧
            ∀ lid, G0.locals st0.context.val lid = none := by
        rintro (hnone | hsome)
        · exact ⟨Ghost.init, hst0None hnone _⟩
        · exact hst0Some _ hsome job hmemPb rfl
      cases hsg : st0.generation with
      | none =>
        obtain ⟨G0, hinv0, hfr0⟩ := hCond (.inl hsg)
        obtain ⟨G1, hinv1, _, hsame, _⟩ :=
          store_for_context_inv (W := staticWorld tVal pb.env job.context (knOf job.context)) (G := G0)
            (fun _ => hinv0) hfc
        obtain ⟨rfl, rfl⟩ := hsame (.inl hsg)
        exact ⟨G1, hinv1, hfr0⟩
      | some gen =>
        by_cases heq : gen = job.context.generation
        · subst heq
          obtain ⟨G0, hinv0, hfr0⟩ := hCond (.inr hsg)
          obtain ⟨G1, hinv1, _, hsame, _⟩ :=
            store_for_context_inv (W := staticWorld tVal pb.env job.context (knOf job.context)) (G := G0)
              (fun _ => hinv0) hfc
          obtain ⟨rfl, rfl⟩ := hsame (.inr hsg)
          exact ⟨G1, hinv1, hfr0⟩
        · obtain ⟨G1, hinv1, _, _, hdiff⟩ :=
            store_for_context_inv (W := staticWorld tVal pb.env job.context (knOf job.context)) (G := Ghost.init)
              (fun hc => by rcases hc with h1 | h2; rw [hsg] at h1; cases h1; rw [hsg] at h2; exact (heq (Option.some.inj h2)).elim) hfc
          obtain ⟨rfl, hctx0, _, _⟩ := hdiff gen hsg heq
          exact ⟨Ghost.init, hinv1, fun lid => by rw [hctx0]; rfl⟩
    obtain ⟨G1, hinv1, hfr1⟩ := hStoreMid
    obtain ⟨_, _, _, _, _, _, hCert0⟩ :=
      check_declaration_derives_cert (hknPb job hmemPb) hok0 hlw0 hE0 (hdeadPb job hmemPb)
        (by rw [hW0Eq]; exact hAuthBase) hinv1 hfr1 (hSafePb job hmemPb) hcd
    -- Transport `hCert0` from `staticWorld tVal pb.env` to `staticWorld inp'.t inp'.env`:
    have hE'job : EnvOK inp'.t inp'.env job.context rows :=
      envOK_of_cells_eq_bridge (hJobsEnv job hmemInp) hdecls' hnm' hcc' hE'.namesWF
        (hLenFromCells hE.namesWF hE'.namesWF hcnE') hcnE' hcn'
        (hLenFromCells hlw.mem hlw'.mem hcl')
    have hWFinalEq : staticWorld tVal pb.env job.context (knOf job.context) =
        staticWorld inp'.t inp'.env job.context job.context.known := by
      have h1 := staticWorld_congr_env_cells_bridge (kn := knOf job.context) (hJobsDeadCtx job hmemInp).1
        (hJobsEnv job hmemInp) hEBase hcnBInp hclBInp hpbNamesInp hpbKeysInp
      have h2 := staticWorld_congr_env_cells_bridge (kn := knOf job.context) (hJobsDeadCtx job hmemInp).1
        (hJobsEnv job hmemInp) hE'job hcn' hcl' hcnE' hckE'
      exact (hW0Eq.trans h1).trans h2.symm
    rw [hWFinalEq] at hCert0
    simpa only [← hjobEq] using hCert0

/-! ### 2. Post-Batch → Pre-Declaration `DeclDerivesCert` Strengthening -/

/-- Strengthen a `DeclDerivesCert` from a post-install/post-batch world `W` down to a
pre-declaration world `W₀` satisfying `WorldSubClosed W₀ W S_new` and `KnownClean W₀ S_new`,
whenever `d.ty` (and `value` if present) only references declarations outside `S_new`. -/
theorem declDerivesCert_strengthen {W₀ W : World} {S_new : U32 → Bool}
    {d : env.Decl} {value : Option U32} {thm : Bool}
    (hSub : WorldSubClosed W₀ W S_new)
    (hKnown : KnownClean W₀ S_new)
    (hCert : DeclDerivesCert W d value thm)
    (hTyClean : CleanTerm W₀ S_new (fun _ => False) d.ty)
    (hValClean : ∀ v, value = some v → CleanTerm W₀ S_new (fun _ => False) v) :
    DeclDerivesCert W₀ d value thm := by
  obtain ⟨Δ, τ, u, hnl, huns, hps, hInf, hWhnf, hthm, hChk⟩ := hCert
  have hLocSub : LocalsSubClosed W₀ S_new (fun _ => False) Δ Δ :=
    { depth_eq := rfl
      params_eq := rfl
      scope_eq := rfl
      unsafe_eq := rfl
      partial_eq := rfl
      context_eq := rfl
      index_closed := fun lid l h _ => (by rw [hnl lid] at h; cases h)
      clean_ty := fun lid l h _ => (by rw [hnl lid] at h; cases h)
      clean_val := fun lid l _ h _ _ => (by rw [hnl lid] at h; cases h) }
  have hEmptyClean : ∀ e, CleanEnvFor W₀ S_new (fun _ => False) e CEnv.empty := fun _ => trivial
  obtain ⟨cτ, hInf₀⟩ :=
    derives_strengthen_stage1 hSub hKnown hInf hLocSub ⟨hEmptyClean d.ty, hTyClean⟩
  obtain ⟨_, hWhnf₀⟩ :=
    derives_strengthen_stage1 hSub hKnown hWhnf hLocSub cτ
  refine ⟨Δ, maskVal W₀ S_new (fun _ => False) τ, u, hnl, huns, hps, ?_, ?_, hthm, ?_⟩
  · simpa [maskForm, maskEnv, maskCells, CEnv.empty] using hInf₀
  · simpa [maskForm, maskVal] using hWhnf₀
  · intro v hv
    obtain ⟨_, hChk₀⟩ :=
      derives_strengthen_stage1 hSub hKnown (hChk v hv) hLocSub
        ⟨hEmptyClean v, hEmptyClean d.ty, hValClean v hv, hTyClean⟩
    simpa [maskForm, maskEnv, maskCells, CEnv.empty] using hChk₀

/-! ### 3. `parse.Input` State Projection and `parse.Input.new` Seed Construction -/

/-- Settled physical state of an actual Rust `parse.Input` session paired with its generation
spelling map `g`, occurrence resolution map `resOcc`, and `Eq`/`Quot`/`Quot.mk` anchor metadata. -/
structure RustRawState where
  inp : parse.Input
  g : GenContextC
  resOcc : U32 → Option Occurrence
  eqAt : U32 → Occurrence → Prop := fun _ _ => False
  quotAt : U32 → Occurrence → U32 → Occurrence → Prop := fun _ _ _ _ => False
  quotMkAt : U32 → Occurrence → U32 → Occurrence → Prop := fun _ _ _ _ => False

/-- Project a concrete `RustRawState` to the abstract `RawState` consumed by `RawOpTrace` and
Theorems II.A / II.B. -/
noncomputable def RustRawState.toRawState (S : RustRawState) : RawState where
  W := staticWorld S.inp.t S.inp.env S.inp.context S.inp.context.known
  g := S.g
  nodes := arenaCell S.inp.t.scope.nodes
  srcLevels := arenaCell S.inp.t.u.levels
  resOcc := S.resOcc
  eqAt := S.eqAt
  quotAt := S.quotAt
  quotMkAt := S.quotMkAt

/-- Initial `RustRawState` right after `parse.Input.new threads = Result.ok inp`. -/
def RustRawState.ofNew (inp : parse.Input) : RustRawState where
  inp := inp
  g := emptyGen
  resOcc := fun _ => none
  eqAt := fun _ _ => False
  quotAt := fun _ _ _ _ => False
  quotMkAt := fun _ _ _ _ => False

private theorem staticWorld_decl_none_of_empty {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hE : EnvOK t ev ctx (fun _ => none)) (n : U32) :
    (staticWorld t ev ctx kn).decl n = none := by
  unfold staticWorld
  dsimp only
  split
  · rename_i h
    obtain ⟨d, hd⟩ := h
    obtain ⟨r, hget, hd⟩ := bind_eq_ok hd
    cases r with
    | Ok v =>
      have hv := core.result.Result.Ok.inj (Result.ok_injective hd)
      subst hv
      have hnone := (env_get_rows hE.table n v).mp hget
      cases hnone
    | Err _ =>
      obtain ⟨_, _, hd⟩ := bind_eq_ok hd; cases Result.ok_injective hd
  · rfl

/-- Construct `SeedData` directly from a real `parse.Input.new threads = Result.ok inp` call. -/
noncomputable def input_new_seed
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input}
    (hnew : parse.Input.new threads = Result.ok inp) :
    SeedData (RustRawState.ofNew inp).toRawState := by
  have hlive : inp.context.live = false := by
    unfold parse.Input.new at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
    simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    cases Result.ok_injective hnew
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc; rfl
  have hkn : nbe.Known.new inp.env inp.context = Result.ok inp.context.known := by
    unfold nbe.Known.new synthetic.known
    simp only [hlive, Bool.false_eq_true, ↓reduceIte]
  have hEnt := input_new_entry_sound (K := fun _ => True) hnew hkn
  have hWA := hEnt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNodesEq : (initLogicalWorld inputNewSrcLevels).nodes = arenaCell inp.t.scope.nodes :=
    hEnt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLvlsEq : (initLogicalWorld inputNewSrcLevels).srcLevels = arenaCell inp.t.u.levels :=
    hEnt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAg : WorldAgreesC (RustRawState.ofNew inp).toRawState.W emptyGen (fun _ => True)
      (LogicalWorld.mk punitSigs punitEnv punitEnv_wf .refl emptyBinding
        (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels) List.nil .nil false false) := by
    rw [← hNodesEq, ← hLvlsEq]
    exact hWA
  exact
    { ζ₀ := punitSigs
      E₀ := punitEnv
      hE₀ := punitEnv_wf
      preSeed := .refl
      B₀ := emptyBinding
      hAgrees := hAg
      hPropStable := propProjMotiveOKStable_punit
      hSupportEq := by funext sp; simp [emptyBinding, supportOf, RustRawState.toRawState, RustRawState.ofNew, emptyGen]
      hResOcc := fun n occ => by simp [emptyBinding, RustRawState.toRawState, RustRawState.ofNew]
      hCoordDom := fun _ _ h => by cases h
      hQuotCoord := fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      hEqAt := fun _ _ h => h.elim
      hQuotAt := fun _ _ _ _ h => h.elim
      hQuotMkAt := fun _ _ _ _ h => h.elim }

/-- Construct `RestrictedSeed (input_new_seed hnew) Keep` directly from `parse.Input.new`. -/
noncomputable def input_new_restrictedSeed
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input}
    (hnew : parse.Input.new threads = Result.ok inp)
    (Keep : Occurrence → Bool) :
    RestrictedSeed (input_new_seed hnew) Keep := by
  have hlive : inp.context.live = false := by
    unfold parse.Input.new at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
    simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    cases Result.ok_injective hnew
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc; rfl
  have hkn : nbe.Known.new inp.env inp.context = Result.ok inp.context.known := by
    unfold nbe.Known.new synthetic.known
    simp only [hlive, Bool.false_eq_true, ↓reduceIte]
  have hEnt := input_new_entry_sound (K := fun _ => True) hnew hkn
  have hE0 : EnvOK inp.t inp.env inp.context (fun _ => none) :=
    hEnt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDeclNone : ∀ n, (RustRawState.ofNew inp).toRawState.W.decl n = none :=
    staticWorld_decl_none_of_empty hE0
  have hMaskEq : maskWorld (RustRawState.ofNew inp).toRawState.W
      (dropOfKeep (RustRawState.ofNew inp).toRawState.resOcc Keep) =
      (RustRawState.ofNew inp).toRawState.W := by
    cases hW : (RustRawState.ofNew inp).toRawState.W with
    | mk nd sl lv dc kn no au =>
      unfold maskWorld
      congr 1; funext n
      have hdn : dc n = none := by
        have := hDeclNone n; rw [hW] at this; exact this
      split <;> [exact hdn.symm; rfl]
  exact
    { ζ₀' := punitSigs
      E₀' := punitEnv
      hE₀' := punitEnv_wf
      preSeed' := .refl
      ι₀ := .keep .nil
      B₀' := emptyBinding
      hSub₀ := .keep .nil (by simp [entryMapHead])
      hBMap₀ := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro _ _ _ h _; cases h
        · intro _ _ _ h; cases h
        · intro _ _ _ h _; cases h
      hAgrees' := by rw [hMaskEq]; exact (input_new_seed hnew).hAgrees
      hPropStable' := propProjMotiveOKStable_punit
      hSupportEq' := by
        rw [hMaskEq]; exact (input_new_seed hnew).hSupportEq
      hResKeep := fun _ _ => by simp [input_new_seed, emptyBinding]
      hCoordMap := fun _ _ h => by cases h
      hCoordDom' := fun _ _ h => by cases h
      hDecorInj := fun _ _ h => by cases h
      hEqAt' := fun _ _ h _ => h.elim
      hQuotAt' := fun _ _ _ _ h _ => h.elim
      hQuotMkAt' := fun _ _ _ _ h _ => h.elim }

/-! ### 4. Real Rust `parse.Input` Operational Trace → `RawOpTrace` & Headline Theorem -/

/-- Operational trace directly over real Rust `parse.Input` transitions:
- builder calls (`str_name`, `num_name`, `level`, `node`),
- flagged declarations (`declaration.Input.declare` with `unsafe_` or `partial`),
- safe axiom declarations (INCLUDING `sorryAx` — NO `ClassicalAxiomOK`!) + `parse.Input.flush`
  checked via `flush_derives_certs` + `declDerivesCert_strengthen`,
- safe opaque/theorem declarations + `parse.Input.flush`,
- safe definitions + `parse.Input.flush`,
- and quotient/inductive declaration steps (taking `declaration.Input.declare` directly). -/
inductive RustRawTrace : RustRawState → RustRawState → Type 1 where
  | nil (S : RustRawState) : RustRawTrace S S
  | snocStrName {S₀ S₁ S₂ : RustRawState} {pre n : U32} {part : Str}
      (prev : RustRawTrace S₀ S₁)
      (hcall : parse.Input.str_name S₁.inp pre part = Result.ok (n, S₂.inp))
      (hResEq : S₂.resOcc = S₁.resOcc)
      (hMono : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False))
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState) :
      RustRawTrace S₀ S₂
  | snocNumName {S₀ S₁ S₂ : RustRawState} {pre n : U32} {part : num_bigint.biguint.BigUint}
      (prev : RustRawTrace S₀ S₁)
      (hcall : parse.Input.num_name S₁.inp pre part = Result.ok (n, S₂.inp))
      (hResEq : S₂.resOcc = S₁.resOcc)
      (hMono : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False))
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState) :
      RustRawTrace S₀ S₂
  | snocLevel {S₀ S₁ S₂ : RustRawState} {lv : level_ast.Univ} {idx : U32}
      (prev : RustRawTrace S₀ S₁)
      (hcall : parse.Input.level S₁.inp lv = Result.ok (idx, S₂.inp))
      (hResEq : S₂.resOcc = S₁.resOcc)
      (hMono : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False))
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState) :
      RustRawTrace S₀ S₂
  | snocNode {S₀ S₁ S₂ : RustRawState} {nd : expr_ast.Node} {idx : U32}
      (prev : RustRawTrace S₀ S₁)
      (hcall : parse.Input.node S₁.inp nd = Result.ok (idx, S₂.inp))
      (hResEq : S₂.resOcc = S₁.resOcc)
      (hMono : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False))
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState) :
      RustRawTrace S₀ S₂
  | snocFlaggedDeclare {S₀ S₁ S₂ : RustRawState} {decl : declaration.Declaration}
      (prev : RustRawTrace S₀ S₁)
      (hcall : declaration.Input.declare S₁.inp decl = Result.ok (.Ok (), S₂.inp))
      (newNames : U32 → Prop)
      (hFlagged : ∀ n d, newNames n → S₂.toRawState.W.decl n = some d → ¬ d.Safe)
      (hResEq : ∀ n, S₂.resOcc n = S₁.resOcc n)
      (hMono : RawStepMono S₁.toRawState S₂.toRawState newNames)
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState) :
      RustRawTrace S₀ S₂
  | snocAxiomFlush {S₀ S₁ S₂ : RustRawState} {inpMid : parse.Input}
      {sig : declaration.Signature} {dRow : env.Decl}
      (prev : RustRawTrace S₀ S₁)
      (hdecl : declaration.Input.declare S₁.inp (.Axiom sig false) = Result.ok (.Ok (), inpMid))
      (hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp))
      (occNew : Occurrence)
      (hndNew : dRow.params.val.Nodup) (hSafe : (declInfo dRow).Safe) (hKind : dRow.kind = .Axiom)
      (hDeclNew : S₂.toRawState.W.decl dRow.name = some (declInfo dRow))
      (hResNew : S₂.resOcc dRow.name = some occNew)
      (hMono : RawStepMono S₁.toRawState S₂.toRawState (· = dRow.name))
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState)
      (hNotRes : S₂.g.resolve `Nat ≠ some dRow.name ∧ S₂.g.resolve `Nat.zero ≠ some dRow.name ∧
        S₂.g.resolve `Nat.succ ≠ some dRow.name ∧ S₂.g.resolve `Bool ≠ some dRow.name ∧
        S₂.g.resolve `Bool.true ≠ some dRow.name ∧ S₂.g.resolve `Bool.false ≠ some dRow.name ∧
        S₂.g.resolve `String.ofList ≠ some dRow.name)
      (hCert : DeclDerivesCert S₂.toRawState.W dRow none false)
      (hSub : WorldSubClosed S₁.toRawState.W S₂.toRawState.W (fun m => decide (m = dRow.name)))
      (hKnownClean : KnownClean S₁.toRawState.W (fun m => decide (m = dRow.name)))
      (hTyClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) dRow.ty) :
      RustRawTrace S₀ S₂
  | snocOpaqueFlush {S₀ S₁ S₂ : RustRawState} {inpMid : parse.Input}
      {decl : declaration.Declaration} {dRow : env.Decl} {val : U32} {thm : Bool}
      (prev : RustRawTrace S₀ S₁)
      (hdecl : declaration.Input.declare S₁.inp decl = Result.ok (.Ok (), inpMid))
      (hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp))
      (occNew : Occurrence)
      (hndNew : dRow.params.val.Nodup) (hSafe : (declInfo dRow).Safe) (hKind : dRow.kind = .Opaque)
      (hDeclNew : S₂.toRawState.W.decl dRow.name = some (declInfo dRow))
      (hResNew : S₂.resOcc dRow.name = some occNew)
      (hMono : RawStepMono S₁.toRawState S₂.toRawState (· = dRow.name))
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState)
      (hNotRes : S₂.g.resolve `Nat ≠ some dRow.name ∧ S₂.g.resolve `Nat.zero ≠ some dRow.name ∧
        S₂.g.resolve `Nat.succ ≠ some dRow.name ∧ S₂.g.resolve `Bool ≠ some dRow.name ∧
        S₂.g.resolve `Bool.true ≠ some dRow.name ∧ S₂.g.resolve `Bool.false ≠ some dRow.name ∧
        S₂.g.resolve `String.ofList ≠ some dRow.name)
      (hCert : DeclDerivesCert S₂.toRawState.W dRow (some val) thm)
      (hSub : WorldSubClosed S₁.toRawState.W S₂.toRawState.W (fun m => decide (m = dRow.name)))
      (hKnownClean : KnownClean S₁.toRawState.W (fun m => decide (m = dRow.name)))
      (hTyClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) dRow.ty)
      (hValClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) val) :
      RustRawTrace S₀ S₂
  | snocDefFlush {S₀ S₁ S₂ : RustRawState} {inpMid : parse.Input}
      {sig : declaration.Signature} {dRow : env.Decl} {val : U32} {hints : env.Hints}
      (prev : RustRawTrace S₀ S₁)
      (hdecl : declaration.Input.declare S₁.inp (.Definition sig val hints .Safe) = Result.ok (.Ok (), inpMid))
      (hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp))
      (occNew : Occurrence)
      (hndNew : dRow.params.val.Nodup) (hSafe : (declInfo dRow).Safe)
      (hKind : dRow.kind = .Definition val hints)
      (hDeclNew : S₂.toRawState.W.decl dRow.name = some (declInfo dRow))
      (hResNew : S₂.resOcc dRow.name = some occNew)
      (hMono : RawStepMono S₁.toRawState S₂.toRawState (· = dRow.name))
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState)
      (hNotRes : S₂.g.resolve `Nat ≠ some dRow.name ∧ S₂.g.resolve `Nat.zero ≠ some dRow.name ∧
        S₂.g.resolve `Nat.succ ≠ some dRow.name ∧ S₂.g.resolve `Bool ≠ some dRow.name ∧
        S₂.g.resolve `Bool.true ≠ some dRow.name ∧ S₂.g.resolve `Bool.false ≠ some dRow.name)
      (hCert : DeclDerivesCert S₂.toRawState.W dRow (some val) false)
      (hSub : WorldSubClosed S₁.toRawState.W S₂.toRawState.W (fun m => decide (m = dRow.name)))
      (hKnownClean : KnownClean S₁.toRawState.W (fun m => decide (m = dRow.name)))
      (hTyClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) dRow.ty)
      (hValClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) val)
      (hStrOfList : S₂.g.resolve `String.ofList = some dRow.name →
        ∃ (nStr : U32) (dStr : DeclInfo) (dom cod : U32) (us : expr_ast.universe_args.UniverseArgs),
          S₁.toRawState.W.decl nStr = some dStr ∧ dStr.Safe ∧ dStr.params = List.nil ∧
          dRow.params.val = List.nil ∧ S₂.g.resolve `String = some nStr ∧
          S₁.toRawState.nodes dRow.ty.val = some (.Pi dom cod) ∧
          S₁.toRawState.nodes cod.val = some (.Const nStr us) ∧
          UniverseArgs.toList us = List.nil)
      (hNatAuth : S₂.toRawState.W.authorized dRow.name →
        ∃ op, S₂.toRawState.W.natOp dRow.name = some op ∧
          dRow.params.val = List.nil ∧
          (∃ (dom₁ cod₁ dom₂ cod₂ nNat nRet : U32) (dNat dRet : DeclInfo)
             (us₁ us₂ us₃ : expr_ast.universe_args.UniverseArgs),
             S₁.toRawState.W.decl nNat = some dNat ∧ dNat.Safe ∧ dNat.params = List.nil ∧
             S₁.toRawState.W.decl nRet = some dRet ∧ dRet.Safe ∧ dRet.params = List.nil ∧
             S₂.g.resolve `Nat = some nNat ∧
             (if natOpReturnsBool op then S₂.g.resolve `Bool = some nRet else nRet = nNat) ∧
             S₁.toRawState.nodes dRow.ty.val = some (.Pi dom₁ cod₁) ∧
             S₁.toRawState.nodes dom₁.val = some (.Const nNat us₁) ∧ UniverseArgs.toList us₁ = List.nil ∧
             S₁.toRawState.nodes cod₁.val = some (.Pi dom₂ cod₂) ∧
             S₁.toRawState.nodes dom₂.val = some (.Const nNat us₂) ∧ UniverseArgs.toList us₂ = List.nil ∧
             S₁.toRawState.nodes cod₂.val = some (.Const nRet us₃) ∧ UniverseArgs.toList us₃ = List.nil) ∧
          (∀ x y r, NativeResult S₂.toRawState.W op x y r →
            ∃ Δn : Ctx, NoLocals Δn ∧ Δn.unsafe_ = false ∧ Δn.params = List.nil ∧
              Derives (S₂.toRawState.W.withoutAuth dRow.name) Δn
                (.conv (.neutral (.const dRow.name List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) r))) :
      RustRawTrace S₀ S₂
  | snocRawDeclare {S₀ S₁ S₂ : RustRawState} {decl : declaration.Declaration}
      (prev : RustRawTrace S₀ S₁)
      (hdecl : declaration.Input.declare S₁.inp decl = Result.ok (.Ok (), S₂.inp))
      (step : RawOpTrace S₁.toRawState S₂.toRawState) :
      RustRawTrace S₀ S₂

private def rawOpTraceAppend {S₀ S₁ S₂ : RawState} :
    RawOpTrace S₀ S₁ → RawOpTrace S₁ S₂ → RawOpTrace S₀ S₂
  | tr, .nil _ => tr
  | tr, .snocAxiom p a b c d e f g h i j k l m n o q r s t =>
      .snocAxiom (rawOpTraceAppend tr p) a b c d e f g h i j k l m n o q r s t
  | tr, .snocOpaque p a b c d e f g h i j k l m n o q r s t u v w x =>
      .snocOpaque (rawOpTraceAppend tr p) a b c d e f g h i j k l m n o q r s t u v w x
  | tr, .snocDef p a b c d e f g h i j k l m n o q r s t u v w x y =>
      .snocDef (rawOpTraceAppend tr p) a b c d e f g h i j k l m n o q r s t u v w x y
  | tr, .snocQuotTy p a b c d e f g h i j k l m n o q r s t u v w x y z =>
      .snocQuotTy (rawOpTraceAppend tr p) a b c d e f g h i j k l m n o q r s t u v w x y z
  | tr, .snocQuotRole p a b c d e f g h i j k l m n o q r s t u v w x y z a1 a2 a3 a4 a5 a6 a7 =>
      .snocQuotRole (rawOpTraceAppend tr p) a b c d e f g h i j k l m n o q r s t u v w x y z a1 a2 a3 a4 a5 a6 a7
  | tr, .snocInductive p a b c d e f g h i j k l m n o q r s =>
      .snocInductive (rawOpTraceAppend tr p) a b c d e f g h i j k l m n o q r s
  | tr, .snocFlagged p a b c d e =>
      .snocFlagged (rawOpTraceAppend tr p) a b c d e

/-- Compile any real Rust `parse.Input` trace `RustRawTrace S₀ S₁` into an unfiltered
`RawOpTrace S₀.toRawState S₁.toRawState`, discharging every safe axiom/opaque/definition
`Derives` premise via `declDerivesCert_strengthen`. -/
noncomputable def rustRawTrace_to_rawOpTrace :
    ∀ {S₀ S₁ : RustRawState}, RustRawTrace S₀ S₁ → RawOpTrace S₀.toRawState S₁.toRawState
  | _, _, .nil S => .nil S.toRawState
  | _, _, .snocStrName prev _ hResEq hMono hMeta =>
      .snocFlagged (rustRawTrace_to_rawOpTrace prev) (fun _ => False) (fun _ _ h => h.elim)
        (fun n => by dsimp [RustRawState.toRawState]; rw [hResEq]) hMono hMeta
  | _, _, .snocNumName prev _ hResEq hMono hMeta =>
      .snocFlagged (rustRawTrace_to_rawOpTrace prev) (fun _ => False) (fun _ _ h => h.elim)
        (fun n => by dsimp [RustRawState.toRawState]; rw [hResEq]) hMono hMeta
  | _, _, .snocLevel prev _ hResEq hMono hMeta =>
      .snocFlagged (rustRawTrace_to_rawOpTrace prev) (fun _ => False) (fun _ _ h => h.elim)
        (fun n => by dsimp [RustRawState.toRawState]; rw [hResEq]) hMono hMeta
  | _, _, .snocNode prev _ hResEq hMono hMeta =>
      .snocFlagged (rustRawTrace_to_rawOpTrace prev) (fun _ => False) (fun _ _ h => h.elim)
        (fun n => by dsimp [RustRawState.toRawState]; rw [hResEq]) hMono hMeta
  | _, _, .snocFlaggedDeclare prev _ newNames hFlagged hResEq hMono hMeta =>
      .snocFlagged (rustRawTrace_to_rawOpTrace prev) newNames hFlagged hResEq hMono hMeta
  | _, _, .snocAxiomFlush prev _ _ occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
      hCert hSub hKnownClean hTyClean =>
      let hPre := declDerivesCert_strengthen hSub hKnownClean hCert hTyClean (fun _ h => by cases h)
      let Δ := Classical.choose hPre
      let h1 := Classical.choose_spec hPre
      let τ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let u := Classical.choose h2
      let h3 := Classical.choose_spec h2
      .snocAxiom (rustRawTrace_to_rawOpTrace prev) _ (declInfo _) occNew
        hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
        Δ h3.1 h3.2.1 h3.2.2.1 τ u h3.2.2.2.1 h3.2.2.2.2.1
  | _, _, .snocOpaqueFlush prev _ _ occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
      hCert hSub hKnownClean hTyClean hValClean =>
      let hPre := declDerivesCert_strengthen hSub hKnownClean hCert hTyClean (fun _ h => by cases h; exact hValClean)
      let Δ := Classical.choose hPre
      let h1 := Classical.choose_spec hPre
      let τ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let u := Classical.choose h2
      let h3 := Classical.choose_spec h2
      .snocOpaque (rustRawTrace_to_rawOpTrace prev) _ (declInfo _) occNew _ _
        hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
        Δ h3.1 h3.2.1 h3.2.2.1 τ u h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2.1 (h3.2.2.2.2.2.2 _ rfl)
  | _, _, .snocDefFlush prev _ _ occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
      hCert hSub hKnownClean hTyClean hValClean hStrOfList hNatAuth =>
      let hPre := declDerivesCert_strengthen hSub hKnownClean hCert hTyClean (fun _ h => by cases h; exact hValClean)
      let Δ := Classical.choose hPre
      let h1 := Classical.choose_spec hPre
      let τ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let u := Classical.choose h2
      let h3 := Classical.choose_spec h2
      .snocDef (rustRawTrace_to_rawOpTrace prev) _ (declInfo _) occNew _ _
        hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
        Δ h3.1 h3.2.1 h3.2.2.1 τ u h3.2.2.2.1 h3.2.2.2.2.1 (h3.2.2.2.2.2.2 _ rfl) hStrOfList hNatAuth
  | _, _, .snocRawDeclare prev _ step =>
      rawOpTraceAppend (rustRawTrace_to_rawOpTrace prev) step

private theorem preErasureClosed_snocDefFlush_of {S₀ S₁ S₂ : RustRawState} {inpMid : parse.Input}
    {sig : declaration.Signature} {dRow : env.Decl} {val : U32} {hints : env.Hints}
    {prev : RustRawTrace S₀ S₁}
    {hdecl : declaration.Input.declare S₁.inp (.Definition sig val hints .Safe) = Result.ok (.Ok (), inpMid)}
    {hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp)}
    {occNew : Occurrence}
    {hndNew : dRow.params.val.Nodup} {hSafe : (declInfo dRow).Safe}
    {hKind : dRow.kind = .Definition val hints}
    {hDeclNew : S₂.toRawState.W.decl dRow.name = some (declInfo dRow)}
    {hResNew : S₂.resOcc dRow.name = some occNew}
    {hMono : RawStepMono S₁.toRawState S₂.toRawState (· = dRow.name)}
    {hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState}
    {hNotRes : S₂.g.resolve `Nat ≠ some dRow.name ∧ S₂.g.resolve `Nat.zero ≠ some dRow.name ∧
      S₂.g.resolve `Nat.succ ≠ some dRow.name ∧ S₂.g.resolve `Bool ≠ some dRow.name ∧
      S₂.g.resolve `Bool.true ≠ some dRow.name ∧ S₂.g.resolve `Bool.false ≠ some dRow.name}
    {hCert : DeclDerivesCert S₂.toRawState.W dRow (some val) false}
    {hSub : WorldSubClosed S₁.toRawState.W S₂.toRawState.W (fun m => decide (m = dRow.name))}
    {hKnownClean : KnownClean S₁.toRawState.W (fun m => decide (m = dRow.name))}
    {hTyClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) dRow.ty}
    {hValClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) val}
    {hStrOfList hNatAuth} {Keep : Occurrence → Bool}
    (h1 : PreErasureClosed (rustRawTrace_to_rawOpTrace prev) Keep)
    (h2 : StatePreErasureClosed S₁.toRawState Keep)
    (h3 : StatePreErasureClosed S₂.toRawState Keep)
    (h4 : Keep occNew = true →
      let S_drop := dropOfKeep S₁.toRawState.resOcc Keep
      CleanTerm (maskWorld S₁.toRawState.W S_drop) S_drop (fun _ => False) (declInfo dRow).ty ∧
      CleanTerm (maskWorld S₁.toRawState.W S_drop) S_drop (fun _ => False) val ∧
      (S₂.toRawState.W.authorized dRow.name →
        KnownClean (maskWorld S₂.toRawState.W (dropOfKeep S₂.toRawState.resOcc Keep))
          (dropOfKeep S₂.toRawState.resOcc Keep)) ∧
      (KnownClean (maskWorld S₁.toRawState.W S_drop) S_drop ∨
        (CleanNoNatWorld S₁.toRawState.W S_drop ∧
          NoNatTerm S₁.toRawState.W (declInfo dRow).ty ∧ NoNatTerm S₁.toRawState.W val))) :
    PreErasureClosed (rustRawTrace_to_rawOpTrace
      (.snocDefFlush prev hdecl hflush occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta
        hNotRes hCert hSub hKnownClean hTyClean hValClean hStrOfList hNatAuth)) Keep := by
  unfold rustRawTrace_to_rawOpTrace
  exact ⟨h1, h2, h3, h4⟩

private theorem traceHasPreBody_snocDefFlush {S₀ S₁ S₂ : RustRawState} {inpMid : parse.Input}
    {sig : declaration.Signature} {dRow : env.Decl} {val : U32} {hints : env.Hints}
    {prev : RustRawTrace S₀ S₁}
    {hdecl : declaration.Input.declare S₁.inp (.Definition sig val hints .Safe) = Result.ok (.Ok (), inpMid)}
    {hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp)}
    {occNew : Occurrence}
    {hndNew : dRow.params.val.Nodup} {hSafe : (declInfo dRow).Safe}
    {hKind : dRow.kind = .Definition val hints}
    {hDeclNew : S₂.toRawState.W.decl dRow.name = some (declInfo dRow)}
    {hResNew : S₂.resOcc dRow.name = some occNew}
    {hMono : RawStepMono S₁.toRawState S₂.toRawState (· = dRow.name)}
    {hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState}
    {hNotRes : S₂.g.resolve `Nat ≠ some dRow.name ∧ S₂.g.resolve `Nat.zero ≠ some dRow.name ∧
      S₂.g.resolve `Nat.succ ≠ some dRow.name ∧ S₂.g.resolve `Bool ≠ some dRow.name ∧
      S₂.g.resolve `Bool.true ≠ some dRow.name ∧ S₂.g.resolve `Bool.false ≠ some dRow.name}
    {hCert : DeclDerivesCert S₂.toRawState.W dRow (some val) false}
    {hSub : WorldSubClosed S₁.toRawState.W S₂.toRawState.W (fun m => decide (m = dRow.name))}
    {hKnownClean : KnownClean S₁.toRawState.W (fun m => decide (m = dRow.name))}
    {hTyClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) dRow.ty}
    {hValClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) val}
    {hStrOfList hNatAuth} :
    TraceHasPreBody (rustRawTrace_to_rawOpTrace
      (.snocDefFlush prev hdecl hflush occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta
        hNotRes hCert hSub hKnownClean hTyClean hValClean hStrOfList hNatAuth))
      dRow.name (declInfo dRow) val := by
  unfold rustRawTrace_to_rawOpTrace
  exact Or.inl ⟨rfl, rfl, rfl⟩

private theorem preErasureClosed_snocAxiomFlush_of {S₀ S₁ S₂ : RustRawState} {inpMid : parse.Input}
    {sig : declaration.Signature} {dRow : env.Decl}
    {prev : RustRawTrace S₀ S₁}
    {hdecl : declaration.Input.declare S₁.inp (.Axiom sig false) = Result.ok (.Ok (), inpMid)}
    {hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp)}
    {occNew : Occurrence}
    {hndNew : dRow.params.val.Nodup} {hSafe : (declInfo dRow).Safe} {hKind : dRow.kind = .Axiom}
    {hDeclNew : S₂.toRawState.W.decl dRow.name = some (declInfo dRow)}
    {hResNew : S₂.resOcc dRow.name = some occNew}
    {hMono : RawStepMono S₁.toRawState S₂.toRawState (· = dRow.name)}
    {hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState}
    {hNotRes : S₂.g.resolve `Nat ≠ some dRow.name ∧ S₂.g.resolve `Nat.zero ≠ some dRow.name ∧
      S₂.g.resolve `Nat.succ ≠ some dRow.name ∧ S₂.g.resolve `Bool ≠ some dRow.name ∧
      S₂.g.resolve `Bool.true ≠ some dRow.name ∧ S₂.g.resolve `Bool.false ≠ some dRow.name ∧
      S₂.g.resolve `String.ofList ≠ some dRow.name}
    {hCert : DeclDerivesCert S₂.toRawState.W dRow none false}
    {hSub : WorldSubClosed S₁.toRawState.W S₂.toRawState.W (fun m => decide (m = dRow.name))}
    {hKnownClean : KnownClean S₁.toRawState.W (fun m => decide (m = dRow.name))}
    {hTyClean : CleanTerm S₁.toRawState.W (fun m => decide (m = dRow.name)) (fun _ => False) dRow.ty}
    {Keep : Occurrence → Bool}
    (h1 : PreErasureClosed (rustRawTrace_to_rawOpTrace prev) Keep)
    (h2 : StatePreErasureClosed S₁.toRawState Keep)
    (h3 : Keep occNew = true →
      let S_drop := dropOfKeep S₁.toRawState.resOcc Keep
      CleanTerm (maskWorld S₁.toRawState.W S_drop) S_drop (fun _ => False) (declInfo dRow).ty ∧
      (KnownClean (maskWorld S₁.toRawState.W S_drop) S_drop ∨
        (CleanNoNatWorld S₁.toRawState.W S_drop ∧ NoNatTerm S₁.toRawState.W (declInfo dRow).ty))) :
    PreErasureClosed (rustRawTrace_to_rawOpTrace
      (.snocAxiomFlush prev hdecl hflush occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta
        hNotRes hCert hSub hKnownClean hTyClean)) Keep := by
  unfold rustRawTrace_to_rawOpTrace
  exact ⟨h1, h2, h3⟩

private theorem preErasureClosed_nil_of {S : RustRawState} {Keep : Occurrence → Bool}
    (h : StatePreErasureClosed S.toRawState Keep) :
    PreErasureClosed (rustRawTrace_to_rawOpTrace (.nil S)) Keep := by
  unfold rustRawTrace_to_rawOpTrace
  exact h

private theorem preErasureClosed_snocStrName_of {S₀ S₁ S₂ : RustRawState} {pre n : U32} {part : Str}
    {prev : RustRawTrace S₀ S₁}
    {hcall : parse.Input.str_name S₁.inp pre part = Result.ok (n, S₂.inp)}
    {hResEq : S₂.resOcc = S₁.resOcc}
    {hMono : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False)}
    {hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState}
    {Keep : Occurrence → Bool}
    (h : PreErasureClosed (rustRawTrace_to_rawOpTrace prev) Keep) :
    PreErasureClosed (rustRawTrace_to_rawOpTrace (.snocStrName prev hcall hResEq hMono hMeta)) Keep := by
  unfold rustRawTrace_to_rawOpTrace
  exact h

private theorem preErasureClosed_snocLevel_of {S₀ S₁ S₂ : RustRawState} {lv : level_ast.Univ} {idx : U32}
    {prev : RustRawTrace S₀ S₁}
    {hcall : parse.Input.level S₁.inp lv = Result.ok (idx, S₂.inp)}
    {hResEq : S₂.resOcc = S₁.resOcc}
    {hMono : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False)}
    {hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState}
    {Keep : Occurrence → Bool}
    (h : PreErasureClosed (rustRawTrace_to_rawOpTrace prev) Keep) :
    PreErasureClosed (rustRawTrace_to_rawOpTrace (.snocLevel prev hcall hResEq hMono hMeta)) Keep := by
  unfold rustRawTrace_to_rawOpTrace
  exact h

private theorem preErasureClosed_snocNode_of {S₀ S₁ S₂ : RustRawState} {nd : expr_ast.Node} {idx : U32}
    {prev : RustRawTrace S₀ S₁}
    {hcall : parse.Input.node S₁.inp nd = Result.ok (idx, S₂.inp)}
    {hResEq : S₂.resOcc = S₁.resOcc}
    {hMono : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False)}
    {hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState}
    {Keep : Occurrence → Bool}
    (h : PreErasureClosed (rustRawTrace_to_rawOpTrace prev) Keep) :
    PreErasureClosed (rustRawTrace_to_rawOpTrace (.snocNode prev hcall hResEq hMono hMeta)) Keep := by
  unfold rustRawTrace_to_rawOpTrace
  exact h

/-- **End-to-End Rust `parse.Input` Footprint Soundness & Relative Consistency:**
starting from a real `parse.Input.new threads = Result.ok inp₀` and any `RustRawTrace` to `S₁`,
for any pre-erasure-closed selection `Keep : Occurrence → Bool` whose retained entries are
modeled (`PreModeledOn`), the restricted `Metalean` environment `R.E'` has exact footprint
coverage, embeds into `R.E`, preserves target entries and bodies, admits a `Metalean.Env.Model.{0}`,
and is logically consistent (`R.E'.Con ∧ ¬ ∃ e, R.E'[.nil] ⊢ e : Expr.falseTy`) — even when
`sorryAx` or other dropped axioms/flagged declarations were executed and flushed in `parse.Input`
outside `Keep`. -/
theorem rust_input_footprint_sound_and_consistent
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} {S₁ : RustRawState}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : RustRawTrace (RustRawState.ofNew inp₀) S₁)
    (Keep : Occurrence → Bool)
    (hClosed : PreErasureClosed (rustRawTrace_to_rawOpTrace tr) Keep)
    (hSupp' :
      let R := footprint_structural_restriction (rustRawTrace_to_rawOpTrace tr) Keep
        (input_new_restrictedSeed hnew Keep) hClosed
      PreModeledOn R.pre') :
    let rawTr := rustRawTrace_to_rawOpTrace tr
    let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
    (∃ (_m' : Env.Model.{0} R.E'),
      R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
    (∀ n occ, R.B'.resolve n = some occ ↔ R.B.resolve n = some occ ∧ Keep occ = true) ∧
    (∀ {n : U32} {occ : Occurrence} {d : DeclInfo},
      S₁.toRawState.W.decl n = some d → S₁.resOcc n = some occ → d.Safe → Keep occ = true →
      ∃ rc' : RoleCoord (ζ := R.ζ'),
        R.B'.resolve n = some occ ∧
        R.B'.coord occ = some rc' ∧
        R.B.resolve n = some occ ∧
        R.B.coord occ = some (roleCoordMapHead R.ι.toHeadRen rc')) := by
  intro rawTr R
  obtain ⟨m', hCon', hNoFalse', _, _, _⟩ :=
    footprint_relative_soundness_and_consistency rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
      punitModel hSupp'
  refine ⟨⟨m', hCon', hNoFalse'⟩, (footprint_exact_coverage rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed).2.1, ?_⟩
  intro n occ d hd hro hsafe hk
  have hResFull : R.B.resolve n = some occ := (R.hResOcc n occ).mpr ⟨hro, d, hd, hsafe⟩
  have hRes' : R.B'.resolve n = some occ := (R.hResKeep n occ).mpr ⟨hResFull, hk⟩
  have hd' : (maskWorld S₁.toRawState.W (dropOfKeep S₁.resOcc Keep)).decl n = some d := by
    simp [maskWorld, dropOfKeep, KeepName, hro, hk, hd]
  obtain ⟨rc', _, _, _, hCo', _⟩ := R.hAgrees'.declSound n d occ hd' hRes'
  exact ⟨rc', hRes', hCo', hResFull, R.hCoordMap occ rc' hCo'⟩

/-! ### 5. Concrete End-to-End Rust Witness: `parse.Input` with `axiom sorryAx : ∀ P : Prop, P` + `def myDef : Sort 1 := Sort 0` -/

namespace RustSorryAxDefWitness

private theorem staticWorld_decl_of_rows {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) (n : U32) :
    (staticWorld t ev ctx kn).decl n = (rows n).map declInfo := by
  unfold staticWorld; dsimp only
  cases hr : rows n with
  | none =>
    split
    · rename_i hex
      obtain ⟨d, hd⟩ := hex
      obtain ⟨r, hget, hd⟩ := bind_eq_ok hd
      cases r with
      | Ok v =>
        have hv := core.result.Result.Ok.inj (Result.ok_injective hd); subst hv
        have hr' := (env_get_rows hE.table n v).mp hget
        rw [hr] at hr'; cases hr'
      | Err _ => obtain ⟨_, _, hd⟩ := bind_eq_ok hd; cases Result.ok_injective hd
    · rfl
  | some d =>
    have hget := (env_get_rows hE.table n d).mpr hr
    have hex : ∃ d', (do
        let r ← env.Environment.get ev n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d') :=
      ⟨d, by rw [hget, bind_ok]⟩
    split
    · rename_i h
      simp only [Option.map_some]
      congr 1; congr 1
      have hspec := h.choose_spec
      obtain ⟨r, hg, hs⟩ := bind_eq_ok hspec
      rw [hget] at hg; cases Result.ok_injective hg
      exact (core.result.Result.Ok.inj (Result.ok_injective hs)).symm
    · rename_i h; exact (h hex).elim

private theorem head_position_lt_len : ∀ {ζ : Sigs} {s : Sig} (η : Head ζ s), η.position < ζ.length
  | _, _, .here => Nat.lt_succ_self _
  | _, _, .there η => Nat.lt_trans (head_position_lt_len η) (Nat.lt_succ_self _)

private theorem head_sig_eq_of_position {ζ : Sigs} {s₁ s₂ : Sig}
    {η₁ : Head ζ s₁} {η₂ : Head ζ s₂} (h : η₁.position = η₂.position) : s₁ = s₂ := by
  induction η₁ with
  | here =>
    cases η₂ with
    | here => rfl
    | there η₂' => have := head_position_lt_len η₂'; simp only [Head.position] at h; omega
  | there η₁' ih =>
    cases η₂ with
    | here => have := head_position_lt_len η₁'; simp only [Head.position] at h; omega
    | there η₂' => exact ih h

private theorem known_eq_empty_of_genKnownMatch {W : World} (h : GenKnownMatch W emptyGen) :
    W.known = emptyKnown := by
  cases h
  cases hkn : W.known with
  | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    simp only [hkn, emptyKnown, emptyGen] at *
    congr 1

private theorem genKnownMatch_empty_of_resolve_none {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context}
    (hkn : KnownOK ev ctx ctx.known)
    (hEag : synthetic.resolve ev ctx nbe.EAGER_REDUCE_NAME = Result.ok ctx.known.eager_reduce)
    (hAnd : synthetic.resolve ev ctx (toStr "And") = Result.ok ctx.known.and)
    (hNo : ∀ K ∈ knownTexts, ∀ n, synthetic.resolve ev ctx (toStr K) ≠ Result.ok (some n)) :
    GenKnownMatch (staticWorld t ev ctx ctx.known) emptyGen := by
  have hSlot : ∀ (o : Option U32) (K : String),
      (o, toStr K) ∈ knownSlots ctx.known → K ∈ knownTexts → o = none := by
    intro o K hm hK
    cases ho : o with
    | none => rfl
    | some n =>
      subst ho
      exact (hNo K hK n (hkn (some n) (toStr K) hm)).elim
  have hEagN : ctx.known.eager_reduce = none := by
    cases he : ctx.known.eager_reduce with
    | none => rfl
    | some n =>
      rw [he, nbe.EAGER_REDUCE_NAME] at hEag
      exact (hNo "eagerReduce" (by decide) n hEag).elim
  have hAndN : ctx.known.and = none := by
    cases ha : ctx.known.and with
    | none => rfl
    | some n => rw [ha] at hAnd; exact (hNo "And" (by decide) n hAnd).elim
  refine
    { nat := hSlot ctx.known.nat "Nat" (by simp [knownSlots]) (by decide)
      nat_zero := hSlot ctx.known.nat_zero "Nat.zero" (by simp [knownSlots]) (by decide)
      nat_succ := hSlot ctx.known.nat_succ "Nat.succ" (by simp [knownSlots]) (by decide)
      string := hSlot ctx.known.string "String" (by simp [knownSlots]) (by decide)
      string_of_list := hSlot ctx.known.string_of_list "String.ofList" (by simp [knownSlots]) (by decide)
      char_ := hSlot ctx.known.char_ "Char" (by simp [knownSlots]) (by decide)
      char_of_nat := hSlot ctx.known.char_of_nat "Char.ofNat" (by simp [knownSlots]) (by decide)
      list := hSlot ctx.known.list "List" (by simp [knownSlots]) (by decide)
      list_nil := hSlot ctx.known.list_nil "List.nil" (by simp [knownSlots]) (by decide)
      list_cons := hSlot ctx.known.list_cons "List.cons" (by simp [knownSlots]) (by decide)
      bool_true := hSlot ctx.known.bool_true "Bool.true" (by simp [knownSlots]) (by decide)
      bool_false := hSlot ctx.known.bool_false "Bool.false" (by simp [knownSlots]) (by decide)
      eager_reduce := hEagN
      and_ := hAndN }

private theorem leaf_no_const (W : World) (e : U32)
    (hleaf : (∃ u, W.node e = some (.«Sort» u)) ∨ (∃ k, W.node e = some (.Bound k))) :
    (∀ m, ¬ CTermNames W.node e m) ∧ (∀ f, ¬ CTermFrees W.node e f) ∧ (¬ CTermHasStr W.node e) := by
  refine ⟨fun m hc => ?_, fun f hf => ?_, fun hs => ?_⟩
  · cases hc <;> (rcases hleaf with ⟨_, hl⟩ | ⟨_, hl⟩ <;> simp_all)
  · cases hf <;> (rcases hleaf with ⟨_, hl⟩ | ⟨_, hl⟩ <;> simp_all)
  · cases hs <;> (rcases hleaf with ⟨_, hl⟩ | ⟨_, hl⟩ <;> simp_all)

private theorem sort_clean (W : World) (Sd : U32 → Bool) (e u : U32)
    (hnd : W.node e = some (.«Sort» u)) : CleanTerm W Sd (fun _ => False) e := by
  have hL := leaf_no_const W e (.inl ⟨u, hnd⟩)
  exact ⟨fun m hct => (hL.1 m hct).elim, fun f hcf => (hL.2.1 f hcf).elim, fun hcs => (hL.2.2 hcs).elim⟩

private theorem pi_sort_bound_clean (W : World) (Sd : U32 → Bool) (e tS bS u kB : U32)
    (h1 : W.node e = some (.Pi tS bS))
    (h2 : W.node tS = some (.«Sort» u))
    (h3 : W.node bS = some (.Bound kB)) :
    CleanTerm W Sd (fun _ => False) e := by
  have hT := leaf_no_const W tS (.inl ⟨u, h2⟩)
  have hB := leaf_no_const W bS (.inr ⟨kB, h3⟩)
  refine ⟨fun m hct => ?_, fun k hcf => ?_, fun hcs => ?_⟩
  · cases hct with
    | piDom hp h' => rw [h1] at hp; cases hp; exact (hT.1 m h').elim
    | piBody hp h' => rw [h1] at hp; cases hp; exact (hB.1 m h').elim
    | const hc | appL hc _ | appR hc _ | lamDom hc _ | lamBody hc _ | letTy hc _ | letVal hc _
    | letBody hc _ | projRecv hc _ | projOwner hc => rw [h1] at hc; cases hc
  · cases hcf with
    | piDom hp h' => rw [h1] at hp; cases hp; exact (hT.2.1 k h').elim
    | piBody hp h' => rw [h1] at hp; cases hp; exact (hB.2.1 k h').elim
    | free hc | appL hc _ | appR hc _ | lamDom hc _ | lamBody hc _ | letTy hc _ | letVal hc _
    | letBody hc _ | projRecv hc _ => rw [h1] at hc; cases hc
  · exfalso; cases hcs with
    | piDom hp h' => rw [h1] at hp; cases hp; exact hT.2.2 h'
    | piBody hp h' => rw [h1] at hp; cases hp; exact hB.2.2 h'
    | str hc | appL hc _ | appR hc _ | lamDom hc _ | lamBody hc _ | letTy hc _ | letVal hc _
    | letBody hc _ | projRecv hc _ => rw [h1] at hc; cases hc

/-- Concrete end-to-end Rust witness chaining REAL `parse.Input.new → str_name ("sorryAx") →
str_name ("myDef") → level .Zero → level (.Succ u0) → node (.Sort u0) → node (.Sort u1) →
node (.Bound 0) → node (.Pi eProp eB0) → declare (axiom sorryAx : ∀ P : Prop, P) → flush →
declare (def myDef : Sort 1 := Sort 0) → flush`, dropping `sorryAx` outside `Keep`, and proving
via `flush_derives_certs` + `rust_input_footprint_sound_and_consistent` that:
1. `sorryAx` is admitted in the full Rust environment (`R.B.resolve nmSorry = some occSorry`) and
   erased from the restricted environment (`R.B'.resolve nmSorry = none`),
2. `myDef` survives in `R.B'` (`R.B'.resolve nmDef = some occDef`) at coordinate `.const .def 0 η'`
   with its exact body in `R.E'`, and
3. `R.E'` has a `Metalean.Env.Model.{0}` and is logically consistent
   (`R.E'.Con ∧ ¬ ∃ e, R.E'[.nil] ⊢ e : Expr.falseTy`). -/
theorem rust_sorryAx_def_footprint_witness
    (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
      (f : F) (h : parse.checkers.Handle T0) (res : T0),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ inp₂ inp₃ inp₄ inp₅ inp₆ inp₇ inp₈ inp₉ inp₁₀ inp₁₁ inp₁₂ : parse.Input}
    {nmSorry nmDef u0 u1 eProp eType0 eB0 eSorryTy : U32} {hints : env.Hints}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hnameS : parse.Input.str_name inp₀ 0#u32 (toStr "sorryAx") = Result.ok (nmSorry, inp₁))
    (hnameD : parse.Input.str_name inp₁ 0#u32 (toStr "myDef") = Result.ok (nmDef, inp₂))
    (hlev0 : parse.Input.level inp₂ .Zero = Result.ok (u0, inp₃))
    (hlev1 : parse.Input.level inp₃ (.Succ u0) = Result.ok (u1, inp₄))
    (hndProp : parse.Input.node inp₄ (.«Sort» u0) = Result.ok (eProp, inp₅))
    (hndType0 : parse.Input.node inp₅ (.«Sort» u1) = Result.ok (eType0, inp₆))
    (hndB0 : parse.Input.node inp₆ (.Bound 0#u32) = Result.ok (eB0, inp₇))
    (hndSorryTy : parse.Input.node inp₇ (.Pi eProp eB0) = Result.ok (eSorryTy, inp₈))
    (hFreshS : declaration.identical.Input.identical_redeclaration inp₈
      (.Axiom { «name» := nmSorry, params := alloc.vec.Vec.new U32, ty := eSorryTy } false) =
      Result.ok (.Ok false))
    (hdeclS : declaration.Input.declare inp₈
      (.Axiom { «name» := nmSorry, params := alloc.vec.Vec.new U32, ty := eSorryTy } false) =
      Result.ok (.Ok (), inp₉))
    (hflushS : parse.Input.flush inp₉ = Result.ok (.Ok (), inp₁₀))
    (hFreshD : declaration.identical.Input.identical_redeclaration inp₁₀
      (.Definition { «name» := nmDef, params := alloc.vec.Vec.new U32, ty := eType0 } eProp hints .Safe) =
      Result.ok (.Ok false))
    (hdeclD : declaration.Input.declare inp₁₀
      (.Definition { «name» := nmDef, params := alloc.vec.Vec.new U32, ty := eType0 } eProp hints .Safe) =
      Result.ok (.Ok (), inp₁₁))
    (hflushD : parse.Input.flush inp₁₁ = Result.ok (.Ok (), inp₁₂))
    (hNoAuth : ∀ inp (m : U32),
      inp = inp₀ ∨ inp = inp₁ ∨ inp = inp₂ ∨ inp = inp₃ ∨ inp = inp₄ ∨ inp = inp₅ ∨
      inp = inp₆ ∨ inp = inp₇ ∨ inp = inp₈ ∨ inp = inp₉ ∨ inp = inp₁₀ ∨ inp = inp₁₁ ∨ inp = inp₁₂ →
      ¬ (staticWorld inp.t inp.env inp.context inp.context.known).authorized m) :
    let occSorry : Occurrence := ⟨0, 0, 0⟩
    let occDef : Occurrence := ⟨0, 1, 0⟩
    let Keep : Occurrence → Bool := fun o => o == occDef
    ∃ (S₁₂ : RustRawState) (tr : RustRawTrace (RustRawState.ofNew inp₀) S₁₂)
      (hClosed : PreErasureClosed (rustRawTrace_to_rawOpTrace tr) Keep),
      S₁₂.inp = inp₁₂ ∧
      let R := footprint_structural_restriction (rustRawTrace_to_rawOpTrace tr) Keep
        (input_new_restrictedSeed hnew Keep) hClosed
      Keep occSorry = false ∧
      R.B.resolve nmSorry = some occSorry ∧
      R.B'.resolve nmSorry = none ∧
      R.B'.resolve nmDef = some occDef ∧
      (∃ (_m' : Env.Model.{0} R.E'),
        R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) := by
  intro occSorry occDef Keep
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  -- Step 0: unpack `parse.Input.new`
  have hlive0 : inp₀.context.live = false := by
    unfold parse.Input.new at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
    simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    cases Result.ok_injective hnew
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc; cases Result.ok_injective hc; rfl
  have hkn0 : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
    unfold nbe.Known.new synthetic.known; simp only [hlive0, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hJobs0, _, hNoPb0, hStores0, _, _, hNoMod0, hNoLoc0, _, hGen0, hCtxGen0,
    hok0, hlw0, hinst0, hE0, _, hknOK0, hnt0, _, hWA0, _, _, _⟩ :=
    input_new_entry_sound (K := fun _ => True) hnew hkn0
  have hDecl0 : ∀ n, (staticWorld inp₀.t inp₀.env inp₀.context inp₀.context.known).decl n = none :=
    staticWorld_decl_none_of_empty hE0
  -- Helper: `GenKnownMatch` preserved when `context` is unchanged!
  have hKnownSame : ∀ {t0 t1 : term.Terms} {ev0 ev1 : env.Environment} {ctx : synthetic.Context},
      GenKnownMatch (staticWorld t0 ev0 ctx ctx.known) emptyGen →
      GenKnownMatch (staticWorld t1 ev1 ctx ctx.known) emptyGen := fun h => by
    cases h; constructor <;> assumption
  have hKm0 : GenKnownMatch (staticWorld inp₀.t inp₀.env inp₀.context inp₀.context.known) emptyGen :=
    hWA0.knownMatch
  -- Helper: `RawUnivEval` for any `staticWorld`:
  have hLvlEval : ∀ {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context},
      LevelArenaWF t.u.levels →
      ∀ l u, (staticWorld t ev ctx ctx.known).level l = some u →
        RawUnivEval (arenaCell t.u.levels) l u := fun _ l u hl =>
    staticWorld_levels_eval l u hl
  -- Helper: `toStr` equality on short literals implies `String` equality:
  have hToStrInj : ∀ {A B : String}, A.length ≤ 1000 → B.length ≤ 1000 → toStr A = toStr B → A = B := by
    intro A B hA hB hEq
    exact (strOfString_eq_toStr (strOfString_toStr (lit_fits A hA)) (lit_fits B hB)).mp hEq
  -- Helper: `keyDisplay` of a literal `p` avoids every `K` that doesn't equal or end with `.p` / `.«p»`:
  have hLitDisplayNe : ∀ {ev : env.Environment} {pre : U32} {p K : String} {d : alloc.sync.Arc Str},
      p.length ≤ 1000 → K.length ≤ 1000 →
      K ≠ p → K ≠ "«" ++ p ++ "»" →
      ¬ ('.' :: p.toList) <:+ K.toList → ¬ ('.' :: ("«" ++ p ++ "»").toList) <:+ K.toList →
      keyDisplay ev (.Str pre (toStr p)) = Result.ok (some d) → d ≠ toStr K := by
    intro ev pre p K d hpl hKl h1 h2 h3 h4 hkd hdK
    obtain ⟨S, hS, hd⟩ := keyDisplay_lit (by have := lit_size p; rw [u32_max_val]; omega) hkd
    have hK := lit_fits K hKl
    rcases hd with hd | ⟨P, hd⟩
    · have hSK := (strOfString_eq_toStr hd hK).mp hdK
      rcases hS with rfl | rfl
      · exact h1 hSK.symm
      · exact h2 hSK.symm
    · have hP := (strOfString_eq_toStr hd hK).mp hdK
      have hsuf : ('.' :: S.toList) <:+ K.toList :=
        ⟨P.toList, by rw [← hP]; simp [String.toList_append, String.toList_push]⟩
      rcases hS with rfl | rfl
      · exact h3 hsuf
      · exact h4 hsuf
  have hKnownNotEmpty : ∀ K ∈ knownTexts, K.length ≤ 1000 ∧ K ≠ "" := by decide
  have hSorryNotKnown : ∀ K ∈ knownTexts ++ ["propext", "Classical.choice", "Quot.sound", "Lean.trustCompiler"],
      K.length ≤ 1000 ∧ K ≠ "sorryAx" ∧ K ≠ "«sorryAx»" ∧
      ¬ ('.' :: "sorryAx".toList) <:+ K.toList ∧ ¬ ('.' :: "«sorryAx»".toList) <:+ K.toList := by decide
  have hDefNotKnown : ∀ K ∈ knownTexts,
      K.length ≤ 1000 ∧ K ≠ "myDef" ∧ K ≠ "«myDef»" ∧
      ¬ ('.' :: "myDef".toList) <:+ K.toList ∧ ¬ ('.' :: "«myDef»".toList) <:+ K.toList := by decide
  -- Helper: `nameGet` on `inp₀` only matches `""` at `0`:
  have hNoKnown0 : ∀ K ∈ knownTexts, ∀ n, nameGet inp₀.env (toStr K) ≠ Result.ok (some n) := by
    intro K hK n hng
    have h0len : arenaCell inp₀.env.names n.val = some (toStr K) :=
      hnt0.2.2.2.2.2.1 (toStr K) n hng
    have hlen1 : arenaLen inp₀.env.names = 1 := by
      unfold parse.Input.new at hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      cases Result.ok_injective hnew
      unfold env.Environment.new at he
      obtain ⟨e0, he0, he⟩ := bind_eq_ok he
      obtain ⟨a0, ha0, he⟩ := bind_eq_ok he
      obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
      obtain ⟨_, _, he⟩ := bind_eq_ok he
      obtain ⟨_, _, he⟩ := bind_eq_ok he
      obtain ⟨⟨m1, back⟩, hnm, he⟩ := bind_eq_ok he
      obtain ⟨_, _, he⟩ := bind_eq_ok he
      cases Result.ok_injective he
      unfold env.Environment.name_map_mut at hnm
      obtain ⟨⟨lab, lab1⟩, _, hnm⟩ := bind_eq_ok hnm
      obtain ⟨⟨m1', mkBack⟩, hmk, hnm⟩ := bind_eq_ok hnm
      unfold alloc.sync.Arc.make_mut at hmk
      have hmkEq := Result.ok_injective hmk
      simp only [Prod.mk.injEq] at hmkEq
      obtain ⟨rfl, rfl⟩ := hmkEq
      have hnmEq := Result.ok_injective hnm
      simp only [Prod.mk.injEq] at hnmEq
      obtain ⟨rfl, rfl⟩ := hnmEq
      unfold env.Environment.Insts.CoreDefaultDefault.default at he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      obtain ⟨an, han, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      have he0Eq := Result.ok_injective he0
      rw [← he0Eq] at ha1
      have hwn0 : InMemoryArenaWF an ∧ arenaLen an = 0 := by
        unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at han
        obtain ⟨b, hb, han⟩ := bind_eq_ok han
        simp only [lift, alloc.sync.Arc.new, bind_ok] at han
        cases Result.ok_injective han
        unfold storage.Base.new at hb
        cases Result.ok_injective hb
        exact ⟨⟨rfl, rfl, by simp [arenaLen, alloc.vec.Vec.new]⟩, rfl⟩
      obtain ⟨_, _, hln1, _, _⟩ := arena_push_spec hwn0.1 (by rw [hwn0.2]; scalar_tac) ha1
      rw [hwn0.2] at hln1; exact hln1
    have hnlt : n.val < arenaLen inp₀.env.names := arenaCell_some_lt hE0.namesWF h0len
    have hn0 : n.val = 0 := by omega
    rw [hn0, hnt0.2.2.2.2.1] at h0len
    have hstr : toStr K = toStr "" := (Option.some.inj h0len).symm
    have ⟨hKl, hKne⟩ := hKnownNotEmpty K hK
    exact hKne (hToStrInj hKl (by decide) hstr)
  -- Steps 1–2: `str_name "sorryAx"` and `str_name "myDef"`
  obtain ⟨hinp1, _, _, hNKeep1, hNewCells1, hxN1, hnt1, hE1, _⟩ := input_str_name_sound hnt0 hE0 hnameS
  obtain ⟨hinp2, _, _, hNKeep2, hNewCells2, hxN2, hnt2, hE2, _⟩ := input_str_name_sound hnt1 hE1 hnameD
  have hSKey1 : arenaCell inp₁.env.name_keys nmSorry.val = some (.Str 0#u32 (toStr "sorryAx")) ∧
      (∀ q, nameGet inp₁.env q = nameGet inp₀.env q ∨
        ∃ d, keyDisplay inp₀.env (.Str 0#u32 (toStr "sorryAx")) = Result.ok (some d) ∧ q = d ∧
          nameGet inp₁.env q = Result.ok (some nmSorry)) := by
    unfold parse.Input.str_name at hnameS
    obtain ⟨⟨n', ev'⟩, hs, hnameS⟩ := bind_eq_ok hnameS
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnameS)
    have hst := str_name_tables hnt0 hs
    exact ⟨hst.2.2.1, hst.2.1⟩
  have hDKey2 : arenaCell inp₂.env.name_keys nmDef.val = some (.Str 0#u32 (toStr "myDef")) ∧
      (∀ q, nameGet inp₂.env q = nameGet inp₁.env q ∨
        ∃ d, keyDisplay inp₁.env (.Str 0#u32 (toStr "myDef")) = Result.ok (some d) ∧ q = d ∧
          nameGet inp₂.env q = Result.ok (some nmDef)) := by
    unfold parse.Input.str_name at hnameD
    obtain ⟨⟨n', ev'⟩, hs, hnameD⟩ := bind_eq_ok hnameD
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnameD)
    have hst := str_name_tables hnt1 hs
    exact ⟨hst.2.2.1, hst.2.1⟩
  have hSName1 : ∃ d, keyDisplay inp₁.env (.Str 0#u32 (toStr "sorryAx")) = Result.ok (some d) ∧
      arenaCell inp₁.env.names nmSorry.val = some d := by
    have hpos : 0 < nmSorry.val := by
      rcases Nat.eq_zero_or_pos nmSorry.val with h0 | h0
      · rw [h0, hnt1.2.2.2.1] at hSKey1; cases hSKey1.1
      · exact h0
    exact hnt1.2.2.2.2.2.2.2.2 nmSorry.val _ hpos hSKey1.1
  have hSName2 : ∃ d, keyDisplay inp₁.env (.Str 0#u32 (toStr "sorryAx")) = Result.ok (some d) ∧
      arenaCell inp₂.env.names nmSorry.val = some d := by
    obtain ⟨d, hkd, hc⟩ := hSName1
    exact ⟨d, hkd, hxN2 nmSorry.val d hc⟩
  have hDName2 : ∃ d, keyDisplay inp₂.env (.Str 0#u32 (toStr "myDef")) = Result.ok (some d) ∧
      arenaCell inp₂.env.names nmDef.val = some d := by
    have hpos : 0 < nmDef.val := by
      rcases Nat.eq_zero_or_pos nmDef.val with h0 | h0
      · rw [h0, hnt2.2.2.2.1] at hDKey2; cases hDKey2.1
      · exact h0
    exact hnt2.2.2.2.2.2.2.2.2 nmDef.val _ hpos hDKey2.1
  have hNoKnown2 : ∀ K ∈ knownTexts, ∀ n, nameGet inp₂.env (toStr K) ≠ Result.ok (some n) := by
    intro K hK n hng
    rcases hDKey2.2 (toStr K) with hEq2 | ⟨d, hkd, hq, _⟩
    · rw [hEq2] at hng
      rcases hSKey1.2 (toStr K) with hEq1 | ⟨d, hkd, hq, _⟩
      · rw [hEq1] at hng; exact hNoKnown0 K hK n hng
      · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown K (List.mem_append_left _ hK)
        exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd hq.symm
    · obtain ⟨hKl, h1, h2, h3, h4⟩ := hDefNotKnown K hK
      exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd hq.symm
  -- Steps 3–8: `level` and `node` builders
  have hok2 : StoreOK inp₂.t.u.levels inp₂.t.scope := by rw [hinp2, hinp1]; exact hok0
  have hlw2 : LevelArenaWF inp₂.t.u.levels := by rw [hinp2, hinp1]; exact hlw0
  have hinst2 : InstOK inp₂.t := by rw [hinp2, hinp1]; exact hinst0
  obtain ⟨hinp3, ht3, hok3, hlw3, hinst3, hxL3, hu0Cell3, hE3⟩ := input_level_sound hok2 hlw2 hinst2 hE2 hlev0
  obtain ⟨hinp4, ht4, hok4, hlw4, hinst4, hxL4, hu1Cell4, hE4⟩ := input_level_sound hok3 hlw3 hinst3 hE3 hlev1
  have hBoundInv : ∀ {nodes : Nat → Option expr_ast.Node} {e : U32} {n : Nat},
      RawTermDenotes nodes e (.bound n) → ∃ k : U32, nodes e.val = some (.Bound k) := by
    intro nodes e n h; cases h with | bound hc => exact ⟨_, hc⟩
  have hPiInv : ∀ {nodes : Nat → Option expr_ast.Node} {e : U32} {r1 r2 : RawTerm},
      RawTermDenotes nodes e (.pi r1 r2) →
      ∃ tS bS, nodes e.val = some (.Pi tS bS) ∧ RawTermDenotes nodes tS r1 ∧ RawTermDenotes nodes bS r2 := by
    intro nodes e r1 r2 h; cases h with | pi hc h1 h2 => exact ⟨_, _, hc, h1, h2⟩
  obtain ⟨hinp5, ht5, hok5, hlw5, hinst5, hxN5, _, hDenProp5, hE5⟩ :=
    input_node_sound (nd := .«Sort» u0) (raw := .sort u0) hok4 hlw4 hinst4 hE4 rfl hndProp
  obtain ⟨hinp6, ht6, hok6, hlw6, hinst6, hxN6, _, hDenType6, hE6⟩ :=
    input_node_sound (nd := .«Sort» u1) (raw := .sort u1) hok5 hlw5 hinst5 hE5 rfl hndType0
  obtain ⟨hinp7, ht7, hok7, hlw7, hinst7, hxN7, _, hDenB07, hE7⟩ :=
    input_node_sound (nd := .Bound 0#u32) (raw := .bound 0) hok6 hlw6 hinst6 hE6 rfl hndB0
  have hPropCell5 : arenaCell inp₅.t.scope.nodes eProp.val = some (.«Sort» u0) :=
    match hDenProp5 with | .sort h => h
  have hType0Cell6 : arenaCell inp₆.t.scope.nodes eType0.val = some (.«Sort» u1) :=
    match hDenType6 with | .sort h => h
  have hPropCell7 : arenaCell inp₇.t.scope.nodes eProp.val = some (.«Sort» u0) :=
    hxN7 _ _ (hxN6 _ _ hPropCell5)
  have hType0Cell7 : arenaCell inp₇.t.scope.nodes eType0.val = some (.«Sort» u1) :=
    hxN7 _ _ hType0Cell6
  obtain ⟨hinp8, ht8, hok8, hlw8, hinst8, hxN8, _, hDenSorry8, hE8⟩ :=
    input_node_sound (nd := .Pi eProp eB0) (raw := .pi (.sort u0) (.bound 0)) hok7 hlw7 hinst7 hE7
      ⟨.sort u0, .bound 0, rfl, .sort hPropCell7, hDenB07⟩ hndSorryTy
  have hPropCell8 : arenaCell inp₈.t.scope.nodes eProp.val = some (.«Sort» u0) := hxN8 _ _ hPropCell7
  have hType0Cell8 : arenaCell inp₈.t.scope.nodes eType0.val = some (.«Sort» u1) := hxN8 _ _ hType0Cell7
  obtain ⟨tSorry, bSorry, hSorryTyCell8, hDenTSorry8, hDenBSorry8⟩ := hPiInv hDenSorry8
  have hTSorryCell8 : arenaCell inp₈.t.scope.nodes tSorry.val = some (.«Sort» u0) :=
    match hDenTSorry8 with | .sort h => h
  obtain ⟨kBSorry, hBSorryCell8⟩ := hBoundInv hDenBSorry8
  -- Define states `S0..S8` (all with `emptyGen`, `resOcc = fun _ => none`):
  let mkBuilder (i : parse.Input) : RustRawState := ⟨i, emptyGen, fun _ => none, fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
  have hMonoBuilder : ∀ {iA iB : parse.Input},
      EnvOK iA.t iA.env iA.context (fun _ => none) →
      EnvOK iB.t iB.env iB.context (fun _ => none) →
      LevelArenaWF iB.t.u.levels →
      iB.context = iA.context →
      GenKnownMatch (staticWorld iA.t iA.env iA.context iA.context.known) emptyGen →
      ArenaExtends iA.t.scope.nodes iB.t.scope.nodes →
      ArenaExtends iA.t.u.levels iB.t.u.levels →
      RawStepMono (mkBuilder iA).toRawState (mkBuilder iB).toRawState (fun _ => False) := by
    intro iA iB hEA hEB hlwB hctxAB hkmA hxN hxL
    have hDA := staticWorld_decl_none_of_empty (kn := iA.context.known) hEA
    have hDB := staticWorld_decl_none_of_empty (kn := iB.context.known) hEB
    refine ⟨(fun n d h => by dsimp [RustRawState.toRawState, mkBuilder] at h; rw [hDA] at h; cases h),
      (fun n d h => by dsimp [RustRawState.toRawState, mkBuilder] at h; rw [hDB] at h; cases h),
      (fun _ h => h.elim), hxN, hxL, (fun _ _ => Iff.rfl), (fun _ _ h => h), hLvlEval hlwB,
      (by dsimp [RustRawState.toRawState, mkBuilder]; rw [hctxAB]; exact hKnownSame hkmA),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun n d h => by dsimp [RustRawState.toRawState, mkBuilder] at h; rw [hDA] at h; cases h),
      (fun _ _ h => by cases h), (fun _ _ => rfl),
      (fun _ h => h.elim), (fun _ _ _ h => by cases h)⟩
  have hctx8 : inp₈.context = inp₀.context := by
    rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3, hinp2, hinp1]
  have hnt8 : NameTablesOK inp₈.env := by
    rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3]; exact hnt2
  have hlive8 : inp₈.context.live = false := by rw [hctx8]; exact hlive0
  have hknOK8 : KnownOK inp₈.env inp₈.context inp₈.context.known := by
    rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3, hinp2, hinp1]
    intro slot text hsm
    have h0 := hknOK0 slot text hsm
    unfold synthetic.resolve at h0 ⊢
    simp only [hlive0, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
  have hNoMod8 : inp₈.views.current = none := by rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3, hinp2, hinp1]; exact hNoMod0
  have hNoLoc8 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp₈.views.«local» = Result.ok 0#usize := by
    rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3, hinp2, hinp1]; exact hNoLoc0
  have hJobs8 : inp₈.jobs.val = [] := by rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3, hinp2, hinp1]; exact hJobs0
  have hNoPb8 : inp₈.pending_batch = none := by rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3, hinp2, hinp1]; exact hNoPb0
  have hStores8 : inp₈.stores.val = [] := by rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3, hinp2, hinp1]; exact hStores0
  have hGen8 : inp₈.generations = 0#u64 := by rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3, hinp2, hinp1]; exact hGen0
  have hCtxGen8 : inp₈.context.generation = 0#u64 := by rw [hctx8]; exact hCtxGen0
  have hctx1 : inp₁.context = inp₀.context := by rw [hinp1]
  have hctx2 : inp₂.context = inp₁.context := by rw [hinp2]
  have hctx3 : inp₃.context = inp₂.context := by rw [hinp3]
  have hctx4 : inp₄.context = inp₃.context := by rw [hinp4]
  have hctx5 : inp₅.context = inp₄.context := by rw [hinp5]
  have hctx6 : inp₆.context = inp₅.context := by rw [hinp6]
  have hctx7 : inp₇.context = inp₆.context := by rw [hinp7]
  have hctx8' : inp₈.context = inp₇.context := by rw [hinp8]
  have hE1' : EnvOK inp₁.t inp₁.env inp₁.context (fun _ => none) := by rw [hctx1]; exact hE1
  have hE2' : EnvOK inp₂.t inp₂.env inp₂.context (fun _ => none) := by rw [hctx2, hctx1]; exact hE2
  have hE3' : EnvOK inp₃.t inp₃.env inp₃.context (fun _ => none) := by rw [hctx3, hctx2, hctx1]; exact hE3
  have hE4' : EnvOK inp₄.t inp₄.env inp₄.context (fun _ => none) := by rw [hctx4, hctx3, hctx2, hctx1]; exact hE4
  have hE5' : EnvOK inp₅.t inp₅.env inp₅.context (fun _ => none) := by rw [hctx5, hctx4, hctx3, hctx2, hctx1]; exact hE5
  have hE6' : EnvOK inp₆.t inp₆.env inp₆.context (fun _ => none) := by rw [hctx6, hctx5, hctx4, hctx3, hctx2, hctx1]; exact hE6
  have hE7' : EnvOK inp₇.t inp₇.env inp₇.context (fun _ => none) := by rw [hctx7, hctx6, hctx5, hctx4, hctx3, hctx2, hctx1]; exact hE7
  have hE8' : EnvOK inp₈.t inp₈.env inp₈.context (fun _ => none) := by rw [hctx8', hctx7, hctx6, hctx5, hctx4, hctx3, hctx2, hctx1]; exact hE8
  let tr1 : RustRawTrace (mkBuilder inp₀) (mkBuilder inp₁) :=
    .snocStrName (.nil _) hnameS rfl
      (hMonoBuilder hE0 hE1' (by rw [hinp1]; exact hlw0) hctx1 hKm0
        (by rw [hinp1]; exact ArenaExtends.refl _) (by rw [hinp1]; exact ArenaExtends.refl _)) ⟨rfl, rfl, rfl⟩
  let tr2 : RustRawTrace (mkBuilder inp₀) (mkBuilder inp₂) :=
    .snocStrName tr1 hnameD rfl
      (hMonoBuilder hE1' hE2' hlw2 hctx2 (by rw [hctx1]; exact hKnownSame hKm0)
        (by rw [hinp2]; exact ArenaExtends.refl _) (by rw [hinp2]; exact ArenaExtends.refl _)) ⟨rfl, rfl, rfl⟩
  let tr3 : RustRawTrace (mkBuilder inp₀) (mkBuilder inp₃) :=
    .snocLevel tr2 hlev0 rfl
      (hMonoBuilder hE2' hE3' hlw3 hctx3 (by rw [hctx2, hctx1]; exact hKnownSame hKm0)
        (by rw [hinp3, ht3]; exact ArenaExtends.refl _) hxL3) ⟨rfl, rfl, rfl⟩
  let tr4 : RustRawTrace (mkBuilder inp₀) (mkBuilder inp₄) :=
    .snocLevel tr3 hlev1 rfl
      (hMonoBuilder hE3' hE4' hlw4 hctx4 (by rw [hctx3, hctx2, hctx1]; exact hKnownSame hKm0)
        (by rw [hinp4, ht4]; exact ArenaExtends.refl _) hxL4) ⟨rfl, rfl, rfl⟩
  let tr5 : RustRawTrace (mkBuilder inp₀) (mkBuilder inp₅) :=
    .snocNode tr4 hndProp rfl
      (hMonoBuilder hE4' hE5' hlw5 hctx5 (by rw [hctx4, hctx3, hctx2, hctx1]; exact hKnownSame hKm0)
        hxN5 (by rw [hinp5, ht5]; exact ArenaExtends.refl _)) ⟨rfl, rfl, rfl⟩
  let tr6 : RustRawTrace (mkBuilder inp₀) (mkBuilder inp₆) :=
    .snocNode tr5 hndType0 rfl
      (hMonoBuilder hE5' hE6' hlw6 hctx6 (by rw [hctx5, hctx4, hctx3, hctx2, hctx1]; exact hKnownSame hKm0)
        hxN6 (by rw [hinp6, ht6]; exact ArenaExtends.refl _)) ⟨rfl, rfl, rfl⟩
  let tr7 : RustRawTrace (mkBuilder inp₀) (mkBuilder inp₇) :=
    .snocNode tr6 hndB0 rfl
      (hMonoBuilder hE6' hE7' hlw7 hctx7 (by rw [hctx6, hctx5, hctx4, hctx3, hctx2, hctx1]; exact hKnownSame hKm0)
        hxN7 (by rw [hinp7, ht7]; exact ArenaExtends.refl _)) ⟨rfl, rfl, rfl⟩
  let tr8 : RustRawTrace (RustRawState.ofNew inp₀) (mkBuilder inp₈) :=
    .snocNode tr7 hndSorryTy rfl
      (hMonoBuilder hE7' hE8' hlw8 hctx8' (by rw [hctx7, hctx6, hctx5, hctx4, hctx3, hctx2, hctx1]; exact hKnownSame hKm0)
        hxN8 (by rw [hinp8, ht8]; exact ArenaExtends.refl _)) ⟨rfl, rfl, rfl⟩
  -- Step 9–10: `declare (axiom sorryAx : ∀ P : Prop, P)` + `flush`!
  let sigSorry : declaration.Signature := { «name» := nmSorry, params := alloc.vec.Vec.new U32, ty := eSorryTy }
  obtain ⟨_, _, _, _, hDisjS⟩ := declare_ok_dispatch hMapErr1 hNoMod8 hdeclS
  rcases hDisjS with ⟨hIdT, _⟩ | ⟨_, hArmS⟩
  · rw [hFreshS] at hIdT; cases core.result.Result.Ok.inj (Result.ok_injective hIdT)
  obtain ⟨d0S, hsigS, hinstS⟩ := hArmS
  obtain ⟨hd0Sn, hd0Sp, hd0Sty, hd0Sk, hd0Su, hd0Spt, _, _, _, _⟩ := signature_into_decl_ok hsigS
  have hNamedS8 : d0S.name.val < arenaLen inp₈.env.names := by
    rw [hd0Sn, hinp8, hinp7, hinp6, hinp5, hinp4, hinp3]
    exact arenaCell_some_lt hE2.namesWF hSName2.choose_spec.2
  obtain ⟨_, _, _, dRowS, inpMidS, limS, hd1Sn, hd1Sp, hd1Sty, hd1Sk, hd1Su, hd1Spt,
    htMS, _, _, hpbMS, hstMS, hvwMS, _, _, _, heN_MS, heNM_MS, heNK_MS, heNI_MS,
    hntMS, hliveMS, hgenStepMS, hknOKMS, _, hEMS, hjbMS, hPostS⟩ :=
    input_install_safe_ok hok8 hnt8 hE8' hlive8 hknOK8 hNoLoc8 ⟨hd0Su, hd0Spt⟩ (.inl hd0Sk) hNamedS8 hinstS
  have hinp9Eq : inp₉ = { inpMidS with count := inp₉.count } := by
    rcases hPostS with h1 | ⟨_, hge, _⟩
    · exact h1
    · exfalso; rw [hjbMS, hJobs8] at hge; simp [parse.BATCH] at hge
  have hRowS : dRowS.name = nmSorry ∧ dRowS.params.val = [] ∧ dRowS.ty = eSorryTy ∧
      dRowS.kind = .Axiom ∧ dRowS.unsafe_ = false ∧ dRowS.«partial» = false :=
    ⟨hd1Sn.trans hd0Sn, by rw [hd1Sp, hd0Sp]; rfl, hd1Sty.trans hd0Sty, hd1Sk.trans hd0Sk, hd1Su, hd1Spt⟩
  have hKm9 : GenKnownMatch (staticWorld inp₉.t inp₉.env inp₉.context inp₉.context.known) emptyGen := by
    rcases hgenStepMS with ⟨hce, _⟩ | ⟨_, _, hResGet, hEag, hAnd⟩
    · rw [hinp9Eq]; dsimp only; rw [hce, hctx8]; exact hKnownSame hKm0
    · have hNoKnMS : ∀ K ∈ knownTexts, ∀ n,
          synthetic.resolve inpMidS.env inpMidS.context (toStr K) ≠ Result.ok (some n) := by
        intro K hK n hres
        have hng := hResGet (toStr K) n hres
        unfold nameGet at hng; rw [heNM_MS, hinp8, hinp7, hinp6, hinp5, hinp4, hinp3] at hng
        exact hNoKnown2 K hK n hng
      rw [hinp9Eq]
      exact genKnownMatch_empty_of_resolve_none (t := inpMidS.t) hknOKMS hEag hAnd hNoKnMS
  let rowsS : U32 → Option env.Decl := Function.update (fun _ => none) nmSorry (some dRowS)
  have hE9 : EnvOK inp₉.t inp₉.env inp₉.context rowsS := by
    rw [hinp9Eq]; dsimp only; rw [hd0Sn] at hEMS; exact hEMS
  have hjb9 : inp₉.jobs.val = [{ decl := dRowS, value := none, «theorem» := false, limits := limS, context := inp₉.context }] := by
    rw [hinp9Eq]; dsimp only; rw [hjbMS, hJobs8, List.nil_append]
  have hok9 : StoreOK inp₉.t.u.levels inp₉.t.scope := by rw [hinp9Eq]; dsimp only; rw [htMS]; exact hok8
  have hlw9 : LevelArenaWF inp₉.t.u.levels := by rw [hinp9Eq]; dsimp only; rw [htMS]; exact hlw8
  have hinst9 : InstOK inp₉.t := by rw [hinp9Eq]; dsimp only; rw [htMS]; exact hinst8
  have hnt9 : NameTablesOK inp₉.env := by rw [hinp9Eq]; exact hntMS
  have hNoPb9 : inp₉.pending_batch = none := by rw [hinp9Eq]; dsimp only; rw [hpbMS]; exact hNoPb8
  have hStores9 : ∀ s ∈ inp₉.stores.val, StorePoolEntryOK inp₉ rowsS s := by
    intro s hs; rw [hinp9Eq] at hs; dsimp only at hs; rw [hstMS, hStores8] at hs; cases hs
  have hlive9 : inp₉.context.live = false := by rw [hinp9Eq]; exact hliveMS
  have hCtxGen9 : inp₉.context.generation.val ≤ inp₉.generations.val := by
    rw [hinp9Eq]; dsimp only
    rcases hgenStepMS with ⟨hce, hge⟩ | ⟨_, hcg, _⟩
    · rw [hce, hge, hCtxGen8, hGen8]
    · rw [hcg]
  have hknOK9 : KnownOK inp₉.env inp₉.context inp₉.context.known := by rw [hinp9Eq]; exact hknOKMS
  have hSName9 : ∃ d, keyDisplay inp₁.env (.Str 0#u32 (toStr "sorryAx")) = Result.ok (some d) ∧
      arenaCell inp₉.env.names nmSorry.val = some d := by
    obtain ⟨d, hkd, hc⟩ := hSName2
    exact ⟨d, hkd, by rw [hinp9Eq]; dsimp only; rw [heN_MS, hinp8, hinp7, hinp6, hinp5, hinp4, hinp3]; exact hc⟩
  -- Flush `sorryAx` via `flush_derives_certs`!
  obtain ⟨_, _, hJobs10, _, hNoPb10, hvw10, _, hctx10, hgen10, _,
    hok10, hlw10, hinst10, hcn10, _, hcl10, hdecls10, hnm10, _, _, hcnE10, hckE10,
    hnt10, hE10, hStores10, hCerts10⟩ :=
    flush_derives_certs (gOf := fun _ => emptyGen) hPool hCatch hArcGetMut hMapErrOk
      hok9 hlw9 hinst9 hnt9 hE9 hNoPb9 hStores9
      (fun j hj => by rw [hjb9, List.mem_singleton] at hj; subst hj; exact hRowS.2.2.2.2.1)
      (fun j hj => by
        rw [hjb9, List.mem_singleton] at hj; subst hj
        refine .inr (.inr ⟨hRowS.2.2.2.1, fun s hs => ?_⟩)
        obtain ⟨d, hkd, hcd⟩ := hSName9
        rw [hRowS.1, hcd] at hs; cases Option.some.inj hs
        refine ⟨?_, ?_, ?_, ?_⟩
        · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown "propext" (by decide)
          exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd
        · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown "Classical.choice" (by decide)
          exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd
        · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown "Quot.sound" (by decide)
          exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd
        · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown "Lean.trustCompiler" (by decide)
          exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd)
      (fun j hj => by rw [hjb9, List.mem_singleton] at hj; subst hj; exact ⟨hlive9, hCtxGen9, fun _ => rfl⟩)
      (fun j hj => by rw [hjb9, List.mem_singleton] at hj; subst hj; exact hknOK9)
      (fun j hj => by rw [hjb9, List.mem_singleton] at hj; subst hj; exact hE9)
      (fun j1 h1 j2 h2 _ => by rw [hjb9, List.mem_singleton] at h1 h2; rw [h1, h2])
      (fun j hj => by
        rw [hjb9, List.mem_singleton] at hj; subst hj
        exact ⟨fun m hm => (hNoAuth inp₉ m (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) hm).elim, hKm9⟩)
      hflushS
  have hCertS10 : DeclDerivesCert (staticWorld inp₁₀.t inp₁₀.env inp₁₀.context inp₁₀.context.known) dRowS none false := by
    have h0 := hCerts10 0 (by rw [hjb9]; simp)
    simpa [hjb9, hctx10] using h0
  have hDecl10 : ∀ n, (staticWorld inp₁₀.t inp₁₀.env inp₁₀.context inp₁₀.context.known).decl n =
      if n = nmSorry then some (declInfo dRowS) else none := fun n => by
    rw [staticWorld_decl_of_rows hE10 n]
    by_cases hn : n = nmSorry <;> simp [rowsS, hn]
  let resOcc10 : U32 → Option Occurrence := fun n => if n = nmSorry then some occSorry else none
  let S10 : RustRawState := ⟨inp₁₀, emptyGen, resOcc10, fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
  have hcn10_8 : ∀ k, arenaCell inp₁₀.t.scope.nodes k = arenaCell inp₈.t.scope.nodes k := fun k => by
    rw [hcn10, hinp9Eq]; dsimp only; rw [htMS]
  have hcl10_8 : ∀ k, arenaCell inp₁₀.t.u.levels k = arenaCell inp₈.t.u.levels k := fun k => by
    rw [hcl10, hinp9Eq]; dsimp only; rw [htMS]
  have hKnown10 : (staticWorld inp₁₀.t inp₁₀.env inp₁₀.context inp₁₀.context.known).known = emptyKnown :=
    known_eq_empty_of_genKnownMatch (by rw [hctx10]; exact hKnownSame hKm9)
  have hKnown8 : (staticWorld inp₈.t inp₈.env inp₈.context inp₈.context.known).known = emptyKnown :=
    known_eq_empty_of_genKnownMatch (by rw [hctx8]; exact hKnownSame hKm0)
  have hSub8_10 : WorldSubClosed (mkBuilder inp₈).toRawState.W S10.toRawState.W (fun m => decide (m = dRowS.name)) := by
    have hD8 := staticWorld_decl_none_of_empty (kn := inp₈.context.known) hE8'
    refine
      { node_eq := funext fun e => (hcn10_8 e.val).symm
        srcLevel_eq := funext fun l => (hcl10_8 l.val).symm
        level_eq := funext fun l => by
          unfold RustRawState.toRawState staticWorld; dsimp only
          have hfn : arenaCell inp₈.t.u.levels = arenaCell inp₁₀.t.u.levels :=
            funext fun k => (hcl10_8 k).symm
          rw [hfn]
        known_eq := by dsimp [RustRawState.toRawState]; rw [hKnown8, hKnown10]
        natOp_eq := (natOp_eq_of_names_cells hE8'.namesWF hE10.namesWF
          (fun k => by rw [hcnE10, hinp9Eq]; dsimp only; rw [heN_MS])
          inp₈.t inp₁₀.t inp₈.context inp₁₀.context inp₈.context.known inp₁₀.context.known).symm
        authorized_eq := funext fun n => propext
          ⟨fun h => (hNoAuth inp₈ n (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) h).elim,
           fun h => (hNoAuth inp₁₀ n (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) h).elim⟩
        decl_clean := fun n hn => by
          dsimp [RustRawState.toRawState]; rw [hD8, hDecl10]
          have hne : n ≠ nmSorry := by rw [← hRowS.1]; simpa using hn
          simp only [hne, ↓reduceIte]
        decl_new := fun n _ => hD8 n
        row_closed := fun n d _ hd _ => by dsimp [RustRawState.toRawState, mkBuilder] at hd; rw [hD8] at hd; cases hd
        decl_ty_clean := fun n d hd => by dsimp [RustRawState.toRawState, mkBuilder] at hd; rw [hD8] at hd; cases hd
        decl_def_clean := fun n d _ _ hd _ _ => by dsimp [RustRawState.toRawState, mkBuilder] at hd; rw [hD8] at hd; cases hd
        decl_rec_clean := fun n d _ _ _ _ _ _ _ _ hd _ _ => by dsimp [RustRawState.toRawState, mkBuilder] at hd; rw [hD8] at hd; cases hd }
  have hKnownClean8 : KnownClean (mkBuilder inp₈).toRawState.W (fun m => decide (m = dRowS.name)) := by
    dsimp [KnownClean, RustRawState.toRawState]; rw [hKnown8]; simp [emptyKnown]
  have hMono8_10 : RawStepMono (mkBuilder inp₈).toRawState S10.toRawState (· = dRowS.name) := by
    have hD8 := staticWorld_decl_none_of_empty (kn := inp₈.context.known) hE8'
    refine ⟨(fun n d h => by dsimp [RustRawState.toRawState, mkBuilder] at h; rw [hD8] at h; cases h),
      (fun n d h => by
        dsimp [RustRawState.toRawState, S10] at h; rw [hDecl10] at h
        split at h
        · rename_i heq; exact .inr (heq.trans hRowS.1.symm)
        · cases h),
      (fun n _ => ⟨hD8 n, rfl⟩),
      (fun e nd h => by dsimp [RustRawState.toRawState, mkBuilder, S10] at h ⊢; rw [hcn10_8]; exact h),
      (fun l u h => by dsimp [RustRawState.toRawState, mkBuilder, S10] at h ⊢; rw [hcl10_8]; exact h),
      (fun _ _ => Iff.rfl), (fun _ _ h => h), hLvlEval hlw10,
      (by dsimp [RustRawState.toRawState, S10]; rw [hctx10]; exact hKnownSame hKm9),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun n d h => by dsimp [RustRawState.toRawState, mkBuilder] at h; rw [hD8] at h; cases h),
      (fun _ _ h => by cases h),
      (fun n hne => by
        dsimp [RustRawState.toRawState, S10, resOcc10, mkBuilder]
        have hne' : n ≠ nmSorry := by rw [← hRowS.1]; exact hne
        simp only [hne', ↓reduceIte]),
      (fun _ _ _ _ h => by cases h),
      (fun n₁ n₂ o h1 h2 => by
        dsimp [RustRawState.toRawState, S10, resOcc10] at h1 h2
        split at h1
        · rename_i e1
          split at h2
          · rename_i e2; exact e1.trans e2.symm
          · cases h2
        · cases h1)⟩
  let tr10 : RustRawTrace (RustRawState.ofNew inp₀) S10 :=
    .snocAxiomFlush tr8 hdeclS hflushS occSorry
      (by rw [hRowS.2.1]; exact List.nodup_nil) ⟨hRowS.2.2.2.2.1, hRowS.2.2.2.2.2⟩ hRowS.2.2.2.1
      (by dsimp [RustRawState.toRawState, S10]; rw [hDecl10, hRowS.1]; simp only [↓reduceIte])
      (by dsimp [S10, resOcc10]; rw [hRowS.1]; simp only [↓reduceIte])
      hMono8_10 ⟨rfl, rfl, rfl⟩ ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
      hCertS10 hSub8_10 hKnownClean8
      (by rw [hRowS.2.2.1]; exact pi_sort_bound_clean _ _ eSorryTy tSorry bSorry u0 kBSorry hSorryTyCell8 hTSorryCell8 hBSorryCell8)
  -- Step 11–12: `declare (def myDef : Sort 1 := Sort 0)` + `flush`!
  let sigDef : declaration.Signature := { «name» := nmDef, params := alloc.vec.Vec.new U32, ty := eType0 }
  have hNoMod10 : inp₁₀.views.current = none := by rw [hvw10, hinp9Eq]; dsimp only; rw [hvwMS]; exact hNoMod8
  have hNoLoc10 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp₁₀.views.«local» = Result.ok 0#usize := by
    rw [hvw10, hinp9Eq]; dsimp only; rw [hvwMS]; exact hNoLoc8
  have hlive10 : inp₁₀.context.live = false := by rw [hctx10]; exact hlive9
  have hknOK10 : KnownOK inp₁₀.env inp₁₀.context inp₁₀.context.known := by
    rw [hctx10]
    intro slot text hsm
    have h0 := hknOK9 slot text hsm
    unfold synthetic.resolve at h0 ⊢
    simp only [hlive9, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
  obtain ⟨_, _, _, _, hDisjD⟩ := declare_ok_dispatch hMapErr1 hNoMod10 hdeclD
  rcases hDisjD with ⟨hIdT, _⟩ | ⟨_, hArmD⟩
  · rw [hFreshD] at hIdT; cases core.result.Result.Ok.inj (Result.ok_injective hIdT)
  obtain ⟨_, d0D, hsigD, hinstD⟩ := hArmD
  obtain ⟨hd0Dn, hd0Dp, hd0Dty, hd0Dk, hd0Du, hd0Dpt, _, _, _, _⟩ := signature_into_decl_ok hsigD
  have hDName10 : ∃ d, arenaCell inp₁₀.env.names nmDef.val = some d := by
    obtain ⟨d, _, hc⟩ := hDName2
    exact ⟨d, by rw [hcnE10, hinp9Eq]; dsimp only; rw [heN_MS, hinp8, hinp7, hinp6, hinp5, hinp4, hinp3]; exact hc⟩
  have hNamedD10 : d0D.name.val < arenaLen inp₁₀.env.names := by
    rw [hd0Dn]; exact arenaCell_some_lt hE10.namesWF hDName10.choose_spec
  obtain ⟨hFreshRowD, _, _, dRowD, inpMidD, limD, hd1Dn, hd1Dp, hd1Dty, hd1Dk, hd1Du, hd1Dpt,
    htMD, _, _, hpbMD, hstMD, _, _, _, _, heN_MD, heNM_MD, heNK_MD, heNI_MD,
    hntMD, hliveMD, hgenStepMD, hknOKMD, _, hEMD, hjbMD, hPostD⟩ :=
    input_install_safe_ok hok10 hnt10 hE10 hlive10 hknOK10 hNoLoc10 ⟨hd0Du, hd0Dpt⟩
      (.inr (.inl ⟨eProp, hints, hd0Dk, rfl⟩)) hNamedD10 hinstD
  have hNeqDS : nmDef ≠ nmSorry := by
    intro heq
    rw [hd0Dn, heq] at hFreshRowD
    simp [rowsS] at hFreshRowD
  have hinp11Eq : inp₁₁ = { inpMidD with count := inp₁₁.count } := by
    rcases hPostD with h1 | ⟨_, hge, _⟩
    · exact h1
    · exfalso; rw [hjbMD, hJobs10] at hge; simp [parse.BATCH] at hge
  have hRowD : dRowD.name = nmDef ∧ dRowD.params.val = [] ∧ dRowD.ty = eType0 ∧
      dRowD.kind = .Definition eProp hints ∧ dRowD.unsafe_ = false ∧ dRowD.«partial» = false :=
    ⟨hd1Dn.trans hd0Dn, by rw [hd1Dp, hd0Dp]; rfl, hd1Dty.trans hd0Dty, hd1Dk.trans hd0Dk, hd1Du, hd1Dpt⟩
  have hKm11 : GenKnownMatch (staticWorld inp₁₁.t inp₁₁.env inp₁₁.context inp₁₁.context.known) emptyGen := by
    rcases hgenStepMD with ⟨hce, _⟩ | ⟨_, _, hResGet, hEag, hAnd⟩
    · rw [hinp11Eq]; dsimp only; rw [hce, hctx10]; exact hKnownSame hKm9
    · have hNoKnMD : ∀ K ∈ knownTexts, ∀ n,
          synthetic.resolve inpMidD.env inpMidD.context (toStr K) ≠ Result.ok (some n) := by
        intro K hK n hres
        have hng := hResGet (toStr K) n hres
        unfold nameGet at hng
        rw [heNM_MD, hnm10, hinp9Eq] at hng; dsimp only at hng
        rw [heNM_MS, hinp8, hinp7, hinp6, hinp5, hinp4, hinp3] at hng
        exact hNoKnown2 K hK n hng
      rw [hinp11Eq]
      exact genKnownMatch_empty_of_resolve_none (t := inpMidD.t) hknOKMD hEag hAnd hNoKnMD
  let rowsD : U32 → Option env.Decl := Function.update rowsS nmDef (some dRowD)
  have hE11 : EnvOK inp₁₁.t inp₁₁.env inp₁₁.context rowsD := by
    rw [hinp11Eq]; dsimp only; rw [hd0Dn] at hEMD; exact hEMD
  have hjb11 : inp₁₁.jobs.val = [{ decl := dRowD, value := some eProp, «theorem» := false, limits := limD, context := inp₁₁.context }] := by
    rw [hinp11Eq]; dsimp only; rw [hjbMD, hJobs10, List.nil_append]
  have hok11 : StoreOK inp₁₁.t.u.levels inp₁₁.t.scope := by rw [hinp11Eq]; dsimp only; rw [htMD]; exact hok10
  have hlw11 : LevelArenaWF inp₁₁.t.u.levels := by rw [hinp11Eq]; dsimp only; rw [htMD]; exact hlw10
  have hinst11 : InstOK inp₁₁.t := by rw [hinp11Eq]; dsimp only; rw [htMD]; exact hinst10
  have hnt11 : NameTablesOK inp₁₁.env := by rw [hinp11Eq]; exact hntMD
  have hNoPb11 : inp₁₁.pending_batch = none := by rw [hinp11Eq]; dsimp only; rw [hpbMD]; exact hNoPb10
  have hlive11 : inp₁₁.context.live = false := by rw [hinp11Eq]; exact hliveMD
  have hCtxGen11 : inp₁₁.context.generation.val ≤ inp₁₁.generations.val := by
    rw [hinp11Eq]; dsimp only
    rcases hgenStepMD with ⟨hce, hge⟩ | ⟨_, hcg, _⟩
    · rw [hce, hge, hctx10, hgen10]; exact hCtxGen9
    · rw [hcg]
  have hknOK11 : KnownOK inp₁₁.env inp₁₁.context inp₁₁.context.known := by rw [hinp11Eq]; exact hknOKMD
  have hStores11 : ∀ s ∈ inp₁₁.stores.val, StorePoolEntryOK inp₁₁ rowsD s := by
    have hcSub : ∀ n d, rowsS n = some d → rowsD n = some d := by
      intro n d hn
      by_cases hnd : n = nmDef
      · subst hnd; simp [rowsS, hNeqDS] at hn
      · simp [rowsD, hnd, hn]
    have hNames11 : inp₁₁.env.names = inp₁₀.env.names := by rw [hinp11Eq]; exact heN_MD
    have hKeys11 : inp₁₁.env.name_keys = inp₁₀.env.name_keys := by rw [hinp11Eq]; exact heNK_MD
    have hMap11 : inp₁₁.env.name_map = inp₁₀.env.name_map := by rw [hinp11Eq]; exact heNM_MD
    have ht11 : inp₁₁.t = inp₁₀.t := by rw [hinp11Eq]; exact htMD
    refine storePool_extend_rows hE11
      (by rw [ht11]; exact ArenaExtends.refl _)
      (by rw [ht11]; exact ArenaExtends.refl _)
      (by rw [hNames11]; exact ArenaExtends.refl _)
      hcSub (by rw [hinp11Eq]; exact hstMD)
      (by
        rw [hinp11Eq]; dsimp only
        rcases hgenStepMD with ⟨_, hge⟩ | ⟨hgt, _, _⟩
        · rw [hge]
        · omega)
      (by
        rw [hinp11Eq]; dsimp only
        rcases hgenStepMD with ⟨hce, _⟩ | ⟨hgt, hcg, _⟩
        · exact .inl hce
        · exact .inr (by rw [hcg]; exact hgt))
      (fun j hj => by rw [hjb11, List.mem_singleton] at hj; subst hj; exact .inr rfl)
      (fun s _ _ ctx _ _ hcE n hn => by
        refine NativeMatch.mono
          (by rw [ht11]; exact ArenaExtends.refl _)
          (by rw [ht11]; exact ArenaExtends.refl _)
          (by rw [hKeys11]; exact IndexExtends.refl _)
          (by rw [hNames11]; exact IndexExtends.refl _)
          (fun text m hres => by
            have hget : ∀ q, nameGet inp₁₁.env q = nameGet inp₁₀.env q := fun q => by
              unfold nameGet; rw [hMap11]
            exact (resolve_congr hget ctx text).trans hres)
          (fun m d hd => by
            have h1 := hcE.table.map m
            rw [hd] at h1
            rw [hE11.table.map m, hcSub m d (Result.ok_injective h1).symm])
          hn)
      hStores10
  -- Flush `myDef` via `flush_derives_certs`!
  obtain ⟨_, _, _, _, _, _, _, hctx12, _, _,
    _, hlw12, _, hcn12, _, hcl12, _, _, _, _, hcnE12, _,
    _, hE12, _, hCerts12⟩ :=
    flush_derives_certs (gOf := fun _ => emptyGen) hPool hCatch hArcGetMut hMapErrOk
      hok11 hlw11 hinst11 hnt11 hE11 hNoPb11 hStores11
      (fun j hj => by rw [hjb11, List.mem_singleton] at hj; subst hj; exact hRowD.2.2.2.2.1)
      (fun j hj => by
        rw [hjb11, List.mem_singleton] at hj; subst hj
        exact .inl ⟨eProp, hints, hRowD.2.2.2.1⟩)
      (fun j hj => by rw [hjb11, List.mem_singleton] at hj; subst hj; exact ⟨hlive11, hCtxGen11, fun _ => rfl⟩)
      (fun j hj => by rw [hjb11, List.mem_singleton] at hj; subst hj; exact hknOK11)
      (fun j hj => by rw [hjb11, List.mem_singleton] at hj; subst hj; exact hE11)
      (fun j1 h1 j2 h2 _ => by rw [hjb11, List.mem_singleton] at h1 h2; rw [h1, h2])
      (fun j hj => by
        rw [hjb11, List.mem_singleton] at hj; subst hj
        exact ⟨fun m hm => (hNoAuth inp₁₁ m (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) hm).elim, hKm11⟩)
      hflushD
  have hCertD12 : DeclDerivesCert (staticWorld inp₁₂.t inp₁₂.env inp₁₂.context inp₁₂.context.known) dRowD (some eProp) false := by
    have h0 := hCerts12 0 (by rw [hjb11]; simp)
    simpa [hjb11, hctx12] using h0
  have hDecl12 : ∀ n, (staticWorld inp₁₂.t inp₁₂.env inp₁₂.context inp₁₂.context.known).decl n =
      if n = nmDef then some (declInfo dRowD)
      else if n = nmSorry then some (declInfo dRowS)
      else none := fun n => by
    rw [staticWorld_decl_of_rows hE12 n]
    by_cases hnd : n = nmDef
    · subst n; simp [rowsD]
    · by_cases hns : n = nmSorry
      · subst n; simp [rowsD, rowsS, hnd]
      · simp [rowsD, rowsS, hnd, hns]
  let resOcc12 : U32 → Option Occurrence :=
    fun n => if n = nmDef then some occDef else if n = nmSorry then some occSorry else none
  let S12 : RustRawState := ⟨inp₁₂, emptyGen, resOcc12, fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
  have hcn12_10 : ∀ k, arenaCell inp₁₂.t.scope.nodes k = arenaCell inp₁₀.t.scope.nodes k := fun k => by
    rw [hcn12, hinp11Eq]; dsimp only; rw [htMD]
  have hcl12_10 : ∀ k, arenaCell inp₁₂.t.u.levels k = arenaCell inp₁₀.t.u.levels k := fun k => by
    rw [hcl12, hinp11Eq]; dsimp only; rw [htMD]
  have hKnown12 : (staticWorld inp₁₂.t inp₁₂.env inp₁₂.context inp₁₂.context.known).known = emptyKnown :=
    known_eq_empty_of_genKnownMatch (by rw [hctx12]; exact hKnownSame hKm11)
  have hPropCell10 : arenaCell inp₁₀.t.scope.nodes eProp.val = some (.«Sort» u0) := by
    rw [hcn10_8]; exact hPropCell8
  have hType0Cell10 : arenaCell inp₁₀.t.scope.nodes eType0.val = some (.«Sort» u1) := by
    rw [hcn10_8]; exact hType0Cell8
  have hTSorryCell10 : arenaCell inp₁₀.t.scope.nodes tSorry.val = some (.«Sort» u0) := by
    rw [hcn10_8]; exact hTSorryCell8
  have hBSorryCell10 : arenaCell inp₁₀.t.scope.nodes bSorry.val = some (.Bound kBSorry) := by
    rw [hcn10_8]; exact hBSorryCell8
  have hSorryTyCell10 : arenaCell inp₁₀.t.scope.nodes eSorryTy.val = some (.Pi tSorry bSorry) := by
    rw [hcn10_8]; exact hSorryTyCell8
  have hSub10_12 : WorldSubClosed S10.toRawState.W S12.toRawState.W (fun m => decide (m = dRowD.name)) := by
    refine
      { node_eq := funext fun e => (hcn12_10 e.val).symm
        srcLevel_eq := funext fun l => (hcl12_10 l.val).symm
        level_eq := funext fun l => by
          unfold RustRawState.toRawState staticWorld; dsimp only
          have hfn : arenaCell inp₁₀.t.u.levels = arenaCell inp₁₂.t.u.levels :=
            funext fun k => (hcl12_10 k).symm
          rw [hfn]
        known_eq := by dsimp [RustRawState.toRawState]; rw [hKnown10, hKnown12]
        natOp_eq := (natOp_eq_of_names_cells hE10.namesWF hE12.namesWF
          (fun k => by rw [hcnE12, hinp11Eq]; dsimp only; rw [heN_MD])
          inp₁₀.t inp₁₂.t inp₁₀.context inp₁₂.context inp₁₀.context.known inp₁₂.context.known).symm
        authorized_eq := funext fun n => propext
          ⟨fun h => (hNoAuth inp₁₀ n (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) h).elim,
           fun h => (hNoAuth inp₁₂ n (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) h).elim⟩
        decl_clean := fun n hn => by
          dsimp [RustRawState.toRawState, S10, S12]
          have hne : n ≠ nmDef := by rw [← hRowD.1]; simpa using hn
          rw [hDecl10, hDecl12]; simp only [hne, ↓reduceIte]
        decl_new := fun n hn => by
          dsimp [RustRawState.toRawState, S10]
          have hEq : n = nmDef := by rw [← hRowD.1]; simpa using hn
          subst hEq; rw [hDecl10]; simp only [hNeqDS, ↓reduceIte]
        row_closed := fun n d m hd hedge => by
          dsimp [RustRawState.toRawState, S10] at hd
          rw [hDecl10] at hd
          split at hd
          · rename_i hns; subst hns; cases Option.some.inj hd
            cases hedge with
            | ty hd' hct =>
              dsimp [RustRawState.toRawState, S10] at hd'
              rw [hDecl10] at hd'; simp only [↓reduceIte] at hd'; cases Option.some.inj hd'
              have hcl := pi_sort_bound_clean S10.toRawState.W (fun k => decide (k = dRowD.name))
                eSorryTy tSorry bSorry u0 kBSorry hSorryTyCell10 hTSorryCell10 hBSorryCell10
              exact hcl.1 m (by simpa [declInfo, hRowS.2.2.1] using hct)
            | defVal hd' _ hk _ | recRuleCtor hd' hk _ | recRuleRhs hd' hk _ _
            | ctorInduct hd' hk | recInduct hd' hk | indCtor hd' hk _ | indAll hd' hk _ =>
              dsimp [RustRawState.toRawState, S10] at hd'
              rw [hDecl10] at hd'; simp only [↓reduceIte] at hd'; cases Option.some.inj hd'
              simp [declInfo, hRowS.2.2.2.1] at hk
          · cases hd
        decl_ty_clean := fun n d hd => by
          dsimp [RustRawState.toRawState, S10] at hd
          rw [hDecl10] at hd
          split at hd
          · cases Option.some.inj hd
            simpa [declInfo, hRowS.2.2.1] using
              pi_sort_bound_clean S10.toRawState.W (fun k => decide (k = dRowD.name))
                eSorryTy tSorry bSorry u0 kBSorry hSorryTyCell10 hTSorryCell10 hBSorryCell10
          · cases hd
        decl_def_clean := fun n d _ _ hd _ hk => by
          dsimp [RustRawState.toRawState, S10] at hd
          rw [hDecl10] at hd
          split at hd
          · cases Option.some.inj hd; simp [declInfo, hRowS.2.2.2.1] at hk
          · cases hd
        decl_rec_clean := fun n d _ _ _ _ _ _ _ _ hd hk _ => by
          dsimp [RustRawState.toRawState, S10] at hd
          rw [hDecl10] at hd
          split at hd
          · cases Option.some.inj hd; simp [declInfo, hRowS.2.2.2.1] at hk
          · cases hd }
  have hKnownClean10 : KnownClean S10.toRawState.W (fun m => decide (m = dRowD.name)) := by
    dsimp [KnownClean, RustRawState.toRawState, S10]; rw [hKnown10]; simp [emptyKnown]
  have hNeOcc : occDef ≠ occSorry := by decide
  have hMono10_12 : RawStepMono S10.toRawState S12.toRawState (· = dRowD.name) := by
    refine
      ⟨(fun n d hd => by
        dsimp [RustRawState.toRawState, S10, S12] at hd ⊢
        rw [hDecl10] at hd; rw [hDecl12]
        split at hd
        · rename_i hns; subst hns; simp only [hNeqDS.symm, ↓reduceIte]; exact hd
        · cases hd),
       (fun n d hd => by
        dsimp [RustRawState.toRawState, S10, S12] at hd ⊢
        rw [hDecl12] at hd
        split at hd
        · rename_i hnd; exact .inr (hnd.trans hRowD.1.symm)
        · rename_i hnd
          split at hd
          · rename_i hns; subst hns; exact .inl (by rw [hDecl10]; simp only [↓reduceIte]; exact hd)
          · cases hd),
       (fun n hn => by
        subst hn
        refine ⟨by dsimp [RustRawState.toRawState, S10]; rw [hDecl10, hRowD.1]; simp only [hNeqDS, ↓reduceIte],
                by dsimp [RustRawState.toRawState, S10, resOcc10]; rw [hRowD.1]; simp only [hNeqDS, ↓reduceIte]⟩),
       (fun e nd h => by dsimp [RustRawState.toRawState, S10, S12] at h ⊢; rw [hcn12_10]; exact h),
       (fun l u h => by dsimp [RustRawState.toRawState, S10, S12] at h ⊢; rw [hcl12_10]; exact h),
       (fun _ _ => Iff.rfl), (fun _ _ h => h), hLvlEval hlw12,
       (by dsimp [RustRawState.toRawState, S12]; rw [hctx12]; exact hKnownSame hKm11),
       (fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun n _ _ => ⟨(congrFun hSub10_12.natOp_eq n).symm, (iff_of_eq (congrFun hSub10_12.authorized_eq n)).symm⟩),
       (fun n occ ho => by
        dsimp [RustRawState.toRawState, S10, S12, resOcc10, resOcc12] at ho ⊢
        by_cases hns : n = nmSorry
        · subst n; simp only [↓reduceIte, hNeqDS.symm] at ho ⊢; exact ho
        · simp only [hns, ↓reduceIte] at ho; cases ho),
       (fun n hne => by
        dsimp [RustRawState.toRawState, S10, S12, resOcc10, resOcc12]
        have hne' : n ≠ nmDef := by rw [← hRowD.1]; exact hne
        simp only [hne', ↓reduceIte]),
       (fun n hn m occ hm => by
        subst hn
        dsimp [RustRawState.toRawState, S10, S12, resOcc10, resOcc12] at hm ⊢
        by_cases hms : m = nmSorry
        · subst m; simp only [↓reduceIte] at hm; cases Option.some.inj hm
          rw [hRowD.1]; simp only [↓reduceIte]; intro hEq; exact hNeOcc (Option.some.inj hEq)
        · simp only [hms, ↓reduceIte] at hm; cases hm),
       (fun n₁ n₂ o h1 h2 => by
        dsimp [RustRawState.toRawState, S12, resOcc12] at h1 h2
        by_cases h1d : n₁ = nmDef <;> by_cases h2d : n₂ = nmDef
        · rw [h1d, h2d]
        · simp only [h1d, h2d, ↓reduceIte] at h1 h2
          split at h2
          · exact (hNeOcc ((Option.some.inj h1).trans (Option.some.inj h2).symm)).elim
          · cases h2
        · simp only [h1d, h2d, ↓reduceIte] at h1 h2
          split at h1
          · exact (hNeOcc ((Option.some.inj h2).trans (Option.some.inj h1).symm)).elim
          · cases h1
        · simp only [h1d, h2d, ↓reduceIte] at h1 h2
          split at h1
          · rename_i e1
            split at h2
            · rename_i e2; exact e1.trans e2.symm
            · cases h2
          · cases h1)⟩
  let tr12 : RustRawTrace (RustRawState.ofNew inp₀) S12 :=
    .snocDefFlush tr10 hdeclD hflushD occDef
      (by rw [hRowD.2.1]; exact List.nodup_nil) ⟨hRowD.2.2.2.2.1, hRowD.2.2.2.2.2⟩ hRowD.2.2.2.1
      (by dsimp [RustRawState.toRawState, S12]; rw [hDecl12, hRowD.1]; simp only [↓reduceIte])
      (by dsimp [S12, resOcc12]; rw [hRowD.1]; simp only [↓reduceIte])
      hMono10_12 ⟨rfl, rfl, rfl⟩ ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
      hCertD12 hSub10_12 hKnownClean10
      (by rw [hRowD.2.2.1]; exact sort_clean _ _ eType0 u1 hType0Cell10)
      (sort_clean _ _ eProp u0 hPropCell10)
      nofun
      (fun hauth => (hNoAuth inp₁₂ dRowD.name (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) hauth).elim)
  have hClosed : PreErasureClosed (rustRawTrace_to_rawOpTrace tr12) Keep := by
    have hSt0 : StatePreErasureClosed (RustRawState.ofNew inp₀).toRawState Keep := fun n d hd _ => by
      dsimp [RustRawState.toRawState, RustRawState.ofNew] at hd; rw [hDecl0] at hd; cases hd
    have hSt8 : StatePreErasureClosed (mkBuilder inp₈).toRawState Keep := fun n d hd _ => by
      dsimp [RustRawState.toRawState, mkBuilder] at hd
      rw [staticWorld_decl_none_of_empty (kn := inp₈.context.known) hE8'] at hd; cases hd
    have hSt10 : StatePreErasureClosed S10.toRawState Keep := fun n d hd hndrop => by
      dsimp [RustRawState.toRawState, S10] at hd
      rw [hDecl10] at hd
      by_cases hns : n = nmSorry
      · subst n
        simp [dropOfKeep, KeepName, RustRawState.toRawState, S10, resOcc10, Keep, occSorry, occDef] at hndrop
      · simp only [hns, ↓reduceIte] at hd; cases hd
    have hSt12 : StatePreErasureClosed S12.toRawState Keep := fun n d hd hndrop => by
      dsimp [RustRawState.toRawState, S12] at hd
      rw [hDecl12] at hd
      by_cases hnd : n = nmDef
      · subst n; simp only [↓reduceIte] at hd; cases Option.some.inj hd
        have hTyL := leaf_no_const S12.toRawState.W dRowD.ty
          (.inl ⟨u1, by rw [hRowD.2.2.1]; unfold RustRawState.toRawState staticWorld; dsimp only [S12]; rw [hcn12_10]; exact hType0Cell10⟩)
        have hValL := leaf_no_const S12.toRawState.W eProp
          (.inl ⟨u0, by unfold RustRawState.toRawState staticWorld; dsimp only [S12]; rw [hcn12_10]; exact hPropCell10⟩)
        refine ⟨fun m hedge => ?_, fun m hct => (hTyL.1 m hct).elim,
          fun k hcf => (hTyL.2.1 k hcf).elim, fun hcs => (hTyL.2.2 hcs).elim,
          fun v hi hk => ?_, fun _ _ _ _ _ _ _ hk => ?_⟩
        · cases hedge with
          | ty hd' hct =>
            dsimp [RustRawState.toRawState, S12] at hd'; rw [hDecl12] at hd'; simp only [↓reduceIte] at hd'; cases Option.some.inj hd'
            exact (hTyL.1 m hct).elim
          | defVal hd' _ hk hct =>
            dsimp [RustRawState.toRawState, S12] at hd'; rw [hDecl12] at hd'; simp only [↓reduceIte] at hd'; cases Option.some.inj hd'
            simp [declInfo, hRowD.2.2.2.1] at hk; obtain ⟨rfl, _⟩ := hk
            exact (hValL.1 m hct).elim
          | recRuleCtor hd' hk _ | recRuleRhs hd' hk _ _ | ctorInduct hd' hk
          | recInduct hd' hk | indCtor hd' hk _ | indAll hd' hk _ =>
            dsimp [RustRawState.toRawState, S12] at hd'; rw [hDecl12] at hd'; simp only [↓reduceIte] at hd'; cases Option.some.inj hd'
            simp [declInfo, hRowD.2.2.2.1] at hk
        · simp [declInfo, hRowD.2.2.2.1] at hk; obtain ⟨rfl, _⟩ := hk
          exact ⟨fun m hct => (hValL.1 m hct).elim, fun k hcf => (hValL.2.1 k hcf).elim,
            fun hcs => (hValL.2.2 hcs).elim⟩
        · simp [declInfo, hRowD.2.2.2.1] at hk
      · simp only [hnd, ↓reduceIte] at hd
        by_cases hns : n = nmSorry
        · subst n
          simp [dropOfKeep, KeepName, RustRawState.toRawState, S12, resOcc12, hnd, Keep, occSorry, occDef] at hndrop
        · simp only [hns, ↓reduceIte] at hd; cases hd
    have hCl8 : PreErasureClosed (rustRawTrace_to_rawOpTrace tr8) Keep :=
      preErasureClosed_snocNode_of (preErasureClosed_snocNode_of (preErasureClosed_snocNode_of
        (preErasureClosed_snocNode_of (preErasureClosed_snocLevel_of (preErasureClosed_snocLevel_of
          (preErasureClosed_snocStrName_of (preErasureClosed_snocStrName_of
            (preErasureClosed_nil_of hSt0))))))))
    have hCl10 : PreErasureClosed (rustRawTrace_to_rawOpTrace tr10) Keep :=
      preErasureClosed_snocAxiomFlush_of hCl8 hSt8 (fun hk => by simp [Keep, occSorry, occDef] at hk)
    refine preErasureClosed_snocDefFlush_of hCl10 hSt10 hSt12 (fun _ => ?_)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact sort_clean _ _ dRowD.ty u1 (by rw [hRowD.2.2.1]; exact hType0Cell10)
    · exact sort_clean _ _ eProp u0 hPropCell10
    · intro _; dsimp [KnownClean, maskWorld, RustRawState.toRawState, S12]; rw [hKnown12]; simp [emptyKnown]
    · exact .inl (by dsimp [KnownClean, maskWorld, RustRawState.toRawState, S10]; rw [hKnown10]; simp [emptyKnown])
  let R := footprint_structural_restriction (rustRawTrace_to_rawOpTrace tr12) Keep
    (input_new_restrictedSeed hnew Keep) hClosed
  have hDropSorry : Keep occSorry = false := by decide
  have hKeepDef : Keep occDef = true := by decide
  have hResSorryFull : R.B.resolve nmSorry = some occSorry :=
    (R.hResOcc nmSorry occSorry).mpr
      ⟨by dsimp [RustRawState.toRawState, S12, resOcc12]; simp only [hNeqDS.symm, ↓reduceIte],
       declInfo dRowS, by dsimp [RustRawState.toRawState, S12]; rw [hDecl12]; simp only [hNeqDS.symm, ↓reduceIte],
       ⟨hRowS.2.2.2.2.1, hRowS.2.2.2.2.2⟩⟩
  have hResSorry' : R.B'.resolve nmSorry = none := by
    cases h : R.B'.resolve nmSorry with
    | none => rfl
    | some o =>
      have ⟨hFull, hKo⟩ := (R.hResKeep nmSorry o).mp h
      rw [hResSorryFull] at hFull; cases Option.some.inj hFull
      rw [hDropSorry] at hKo; cases hKo
  have hResDefFull : R.B.resolve nmDef = some occDef :=
    (R.hResOcc nmDef occDef).mpr
      ⟨by dsimp [RustRawState.toRawState, S12, resOcc12]; simp only [↓reduceIte],
       declInfo dRowD, by dsimp [RustRawState.toRawState, S12]; rw [hDecl12]; simp only [↓reduceIte],
       ⟨hRowD.2.2.2.2.1, hRowD.2.2.2.2.2⟩⟩
  have hResDef' : R.B'.resolve nmDef = some occDef :=
    (R.hResKeep nmDef occDef).mpr ⟨hResDefFull, hKeepDef⟩
  have hPreBodyDef : TraceHasPreBody (rustRawTrace_to_rawOpTrace tr12) nmDef (declInfo dRowD) eProp := by
    rw [← hRowD.1]; exact traceHasPreBody_snocDefFlush
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨kD, ηD', hkD, hcoD'⟩, _⟩ :=
    R.hPreBody nmDef (declInfo dRowD) eProp hPreBodyDef occDef hResDefFull hKeepDef
  have hSupp' : PreModeledOn R.pre' :=
    preModeledOn_of_entriesCovered R fun {sig} η' n occ rc' hres hk hco hidx {ζ₁} {E₁} e q _ => by
      have hro := ((R.hResOcc n occ).mp ((R.hResKeep n occ).mp hres).1).1
      dsimp [RustRawState.toRawState, S12, resOcc12] at hro
      by_cases hnd : n = nmDef
      · subst hnd; simp only [↓reduceIte] at hro; cases Option.some.inj hro
        rw [hcoD'] at hco; cases hco
        have hsig : sig = .const kD (declInfo dRowD).params.length := (head_sig_eq_of_position hidx).symm
        subst hsig
        rcases hkD with rfl | rfl <;> cases e <;> trivial
      · simp only [hnd, ↓reduceIte] at hro
        by_cases hns : n = nmSorry
        · subst hns; simp only [↓reduceIte] at hro; cases Option.some.inj hro
          rw [hDropSorry] at hk; cases hk
        · simp only [hns, ↓reduceIte] at hro; cases hro
  obtain ⟨⟨m', hCon', hNoFalseTy'⟩, _, _⟩ :=
    rust_input_footprint_sound_and_consistent hnew tr12 Keep hClosed hSupp'
  exact ⟨S12, tr12, hClosed, rfl, hDropSorry, hResSorryFull, hResSorry', hResDef',
    ⟨m', hCon', hNoFalseTy'⟩⟩

end RustSorryAxDefWitness

#print axioms check_declaration_derives_cert
#print axioms flush_derives_certs
#print axioms declDerivesCert_strengthen
#print axioms input_new_seed
#print axioms input_new_restrictedSeed
#print axioms rustRawTrace_to_rawOpTrace
#print axioms rust_input_footprint_sound_and_consistent
#print axioms RustSorryAxDefWitness.rust_sorryAx_def_footprint_witness

end Layered.Check
