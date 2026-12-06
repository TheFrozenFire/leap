import Layered.Check.GenerateInnerOk

/-!
# The recorded store

`record_package_verdicts` (`parse.rs`) captures the context, selects the checking store for it and records the receipts of the visible operations. From an entry whose checking store satisfies the store invariant in every world that authorizes its verdict map, and whose receipts hold, the recorded store satisfies the store invariant in the static world of the recorded terms at the captured context.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `W` without native operations. -/
def worldWithoutNative (W : World) : World := { W with natOp := fun _ => none, authorized := fun _ => False }

theorem worldWithoutNative_extends (W : World) : WorldExtends (worldWithoutNative W) W :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, (fun _ _ h => by cases h),
    (fun _ h => h.elim)⟩

/-- A store satisfying the invariant in every world that authorizes its verdict map satisfies it, with its
map cleared, in any world. -/
theorem storeInv_of_guard {s : nbe.Store} {ev : env.Environment}
    (guard : ∀ W' ev', NativeOK W' ⟨s, ev'⟩ → StoreInv W' Ghost.init s ev') (W : World) :
    ∃ vs, StoreInv W Ghost.init { s with native := vs } ev := by
  obtain ⟨vs0, hent⟩ : ∃ vs0 : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global,
      vs0.contents.entries = [] := by
    have hspec := KernelModel.map_clear_spec s.native
    rw [show std.collections.hash.map.HashMap.clear s.native = ok _ from rfl, WP.spec_ok] at hspec
    exact ⟨_, hspec⟩
  have h0 := guard (worldWithoutNative W) ev (fun _ _ _ _ _ hop => by cases hop)
  exact ⟨vs0, h0.mono_world_with_native (worldWithoutNative_extends W) (fun _ _ hm => by simp [hent] at hm)⟩

/-- The store `record_package_verdicts` leaves satisfies the store invariant at the recorded context. -/
theorem record_package_store_inv (vf : VerifierFrame) {inp recorded : parse.Input} {rows : U32 → Option env.Decl}
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (live : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (cached : CachedContextOK inp)
    (closed : DeclsClosed inp.t inp.env) (unpacked : inp.env.name_map.flat = none) (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize)
    (guard : ∀ W' ev', NativeOK W' ⟨inp.checks, ev'⟩ → StoreInv W' Ghost.init inp.checks ev')
    (checks : HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : parse.Input.record_package_verdicts inp = ok recorded) :
    recorded.context.live = false ∧ EnvOK recorded.t inp.env recorded.context rows ∧
      VerdictsOK recorded.t inp.env recorded.context recorded.checks.native ∧
      ∃ G, StoreInv (staticWorld recorded.t inp.env recorded.context recorded.context.known) G recorded.checks
        inp.env := by
  obtain ⟨ctx, u, store, taken, ops, capture, select, -, -, shape, cont⟩ :=
    record_package_verdicts_frame (rows := rows) vf hs hl hi cached.1 closed checks base h
  have hE := input_context_envOK live cached unpacked (SpellingRouteTotal.idle idle localLen) capture
  obtain ⟨-, -, -, hER, hcells, hlev, hv, -⟩ := cont hE
  obtain ⟨ushape, hctx, -⟩ := input_context_progress capture
  have hrctx : recorded.context = ctx := by rw [shape]; exact hctx.symm
  obtain ⟨_, selected, -, -, hfc, hst⟩ := package_store_fields select
  have huc : u.checks = inp.checks := by rw [ushape]
  rw [huc] at hfc
  have hres : KnownResolutions inp.env ctx ctx.known := by
    have := (input_context_fields cached.1 capture).2.2.1
    have hue : u.env = inp.env := by rw [ushape]
    rw [hue] at this; exact this
  have hxN : ArenaExtends inp.t.scope.nodes recorded.t.scope.nodes := fun i x h => by rw [hcells]; exact h
  have hxL : ArenaExtends inp.t.u.levels recorded.t.u.levels := fun i x h => by rw [hlev]; exact h
  have hnat : synthetic.Context.impl.known ctx = ok inp.checks.verdict_known →
      NativeOK (staticWorld recorded.t inp.env ctx ctx.known) ⟨inp.checks, inp.env⟩ := by
    intro hk
    unfold synthetic.Context.impl.known at hk
    obtain ⟨_, _, hk⟩ := bind_eq_ok hk
    have hvk := Result.ok_injective hk
    have hv0 : VerdictsOK inp.t inp.env ctx inp.checks.native := checks ctx (by rw [← hvk]; exact hres.headsAt)
    exact VerdictsOK.nativeOK_static (VerdictsOK.grow hv0 hxN hxL (IndexExtends.refl _) (IndexExtends.refl _)
      (fun _ _ _ h => h) (rowsKept_refl _))
  obtain ⟨G', hsel, -⟩ := store_for_context_inv (W := staticWorld recorded.t inp.env ctx ctx.known) (G := Ghost.init)
    (env := inp.env) (fun _ => storeInv_of_guard guard _) hnat hfc
  have hlive : ctx.live = false := by
    obtain ⟨-, -, c'⟩ := input_context_cached cached capture
    rw [hctx]; exact c'.2.1
  rw [hrctx]
  refine ⟨hlive, hER, hv, G', ?_⟩
  have hrc : recorded.checks = { selected with native := recorded.checks.native } := by
    conv_lhs => rw [shape]
    rw [hst]
  rw [hrc]
  exact hsel.mono_world_with_native (WorldExtends.refl _)
    (VerdictsOK.nativeOK_static (s := { selected with native := recorded.checks.native }) hv)

/-- The declarations of a static world are its rows. -/
theorem staticWorld_decl_rows {t : term.Terms} {ev : env.Environment}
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

/-- The static world at a captured context grows with the terms, the name tables and the rows. -/
theorem staticWorld_extends_grow {t0 t1 : term.Terms} {ev0 ev1 : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows0 rows1 : U32 → Option env.Decl}
    (hlive : ctx.live = false)
    (hE0 : EnvOK t0 ev0 ctx rows0) (hE1 : EnvOK t1 ev1 ctx rows1)
    (hxN : ArenaExtends t0.scope.nodes t1.scope.nodes)
    (hxL : ArenaExtends t0.u.levels t1.u.levels)
    (hxNm : ArenaExtends ev0.names ev1.names)
    (hxK : ArenaExtends ev0.name_keys ev1.name_keys)
    (hSub : ∀ n d, rows0 n = some d → rows1 n = some d) :
    WorldExtends (staticWorld t0 ev0 ctx kn) (staticWorld t1 ev1 ctx kn) := by
  have hIdxMono : ∀ i v,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names i = Result.ok v →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names i = Result.ok v :=
    IndexExtends.of_extends hxNm
  have hNatMono : ∀ n op,
      (staticWorld t0 ev0 ctx kn).natOp n = some op →
      (staticWorld t1 ev1 ctx kn).natOp n = some op := by
    intro n op hnop
    unfold staticWorld at hnop ⊢; dsimp only at hnop ⊢
    split at hnop
    · rename_i h0
      have hEqOp : h0.choose = op := Option.some.inj hnop
      obtain ⟨s0, hs0, hn0⟩ := h0.choose_spec
      obtain ⟨_, ha, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective ha
      obtain ⟨_, hi, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hi
      obtain ⟨a1, ha1, hs0⟩ := bind_eq_ok hs0
      have hs1 : (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s0 := by
        rw [env.Environment.impl.names, bind_ok, lift, bind_ok, hIdxMono _ _ ha1, bind_ok]; exact hs0
      split
      · rename_i h1
        obtain ⟨s1, hs1', hn1⟩ := h1.choose_spec
        rw [hs1] at hs1'; cases Result.ok_injective hs1'
        rw [hn0] at hn1; rw [← Option.some.inj (Result.ok_injective hn1), hEqOp]
      · rename_i h1; exact (h1 ⟨h0.choose, s0, hs1, hn0⟩).elim
    · cases hnop
  refine
    { node := fun e nd h => hxN e.val nd h
      srcLevel := fun l lv h => hxL l.val lv h
      level := fun l u h => by
        have hev : LvlEval (arenaCell t0.u.levels) l u := by
          unfold staticWorld at h; dsimp only at h
          split at h
          · rename_i hex; cases Option.some.inj h; exact hex.choose_spec
          · cases h
        have hev1 : LvlEval (arenaCell t1.u.levels) l u := hev.mono hxL
        unfold staticWorld; dsimp only
        have hex : ∃ u', LvlEval (arenaCell t1.u.levels) l u' := ⟨u, hev1⟩
        simp only [hex, ↓reduceDIte]
        congr 1; exact LvlEval.functional hex.choose_spec hev1
      decl := fun n d hd => by
        rw [staticWorld_decl_rows hE0] at hd
        rw [staticWorld_decl_rows hE1]
        cases hr : rows0 n with
        | none => rw [hr] at hd; cases hd
        | some r =>
          rw [hr] at hd; simp only [Option.map_some] at hd
          rw [hSub n r hr]; exact hd
      known := rfl
      natOp := hNatMono
      authorized := fun n ⟨⟨op, s0, hs0, hn0⟩, hnm0⟩ => by
        obtain ⟨_, ha, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective ha
        obtain ⟨_, hi, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hi
        obtain ⟨a1, ha1, hs0⟩ := bind_eq_ok hs0
        refine ⟨⟨op, s0, ?_, hn0⟩, ?_⟩
        · rw [env.Environment.impl.names, bind_ok, lift, bind_ok, hIdxMono _ _ ha1, bind_ok]; exact hs0
        · refine NativeMatch.mono hxN hxL (IndexExtends.of_extends hxK) (IndexExtends.of_extends hxNm)
            (fun text m h => by
              unfold synthetic.resolve at h ⊢
              simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
            (fun m d hd => by
              have hr := hE0.table.map m
              rw [hd] at hr
              rw [hE1.table.map m, hSub m d (Result.ok_injective hr).symm]) hnm0 }

/-- An environment invariant at a captured context carries to a grown environment satisfying the live
invariant: a captured context resolves independently of the environment. -/
theorem EnvOK.nonlive_grow {t0 t1 : term.Terms} {ev0 ev1 : env.Environment} {ctx : synthetic.Context}
    {rows0 rows1 : U32 → Option env.Decl} (hlive : ctx.live = false) (hE0 : EnvOK t0 ev0 ctx rows0)
    (hE1 : EnvOK t1 ev1 synthetic.Context.LIVE rows1) (hxNm : ArenaExtends ev0.names ev1.names) :
    EnvOK t1 ev1 ctx rows1 :=
  { hE1 with
    reservedNamed := fun text n htx hres =>
      hxNm _ _ (hE0.reservedNamed text n htx (by rw [resolve_nonlive_env (ev := ev1) hlive]; exact hres)) }

/-- A store invariant at a captured context carries to a grown environment over the same terms. -/
theorem storeInv_static_grow {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows rows' : U32 → Option env.Decl} {G : Ghost} {s : nbe.Store} (hlive : ctx.live = false)
    (hE : EnvOK t ev ctx rows) (hE' : EnvOK t ev' ctx rows') (hxNm : ArenaExtends ev.names ev'.names)
    (hxK : ArenaExtends ev.name_keys ev'.name_keys) (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hv : VerdictsOK t ev ctx s.native) (h : StoreInv (staticWorld t ev ctx ctx.known) G s ev) :
    StoreInv (staticWorld t ev' ctx ctx.known) G s ev' := by
  have hX := staticWorld_extends_grow (kn := ctx.known) hlive hE hE' (ArenaExtends.refl _) (ArenaExtends.refl _)
    hxNm hxK hsub
  have hv' : VerdictsOK t ev' ctx s.native :=
    VerdictsOK.grow hv (ArenaExtends.refl _) (ArenaExtends.refl _) (IndexExtends.of_extends hxK)
      (IndexExtends.of_extends hxNm) (fun text _ m hm => by rw [resolve_nonlive_env (ev := ev) hlive]; exact hm)
      (rowsKept_of_rows hE.table hE'.table hsub)
  have h1 := h.mono_world_with_native hX (VerdictsOK.nativeOK_static (s := { s with native := s.native }) hv')
  exact Layered.Check.StoreInv.env_grow h1 hE hE' hsub

end Layered.Check
