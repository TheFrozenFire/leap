import Layered.Nbe.Physical.OuterNbe

/-!
# Declaration Checking (`check.rs`: `check_typed`)

`check_typed` (`check.rs:72-137`) checks a definition, theorem, opaque constant or axiom on an
engine under the declaration's universe parameters. An accepted declaration has a certificate: its
type infers to a type whose weak head is a sort (the sort of a proposition for a theorem), and its
value, if any, checks against the type, in every frame of the engine's checking scope.

The one accepting path not covered is the standard-path re-check after `check_value` failed with a
pending diagnostic: building that diagnostic reads values back into the term arena, which the
engine invariant does not follow. The theorem states it as an explicit alternative.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Leap.EndStatement Leap.Refinement.Levels

namespace Layered.Check

/-! ### 1. `verdict` at the checking boundary -/

theorem verdict_ok {T : Type} {en en' : nbe.Engine} {v : T}
    {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    (h : nbe.diagnostic.verdict en (.Ok v) = ok (r, en')) : r = .Ok v ∧ en' = en := by
  unfold nbe.diagnostic.verdict at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

theorem verdict_err {T : Type} {en en' : nbe.Engine} {f : nbe.Failure}
    {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    (h : nbe.diagnostic.verdict en (.Err f) = ok (r, en')) : ∃ e, r = .Err e := by
  unfold nbe.diagnostic.verdict at h
  obtain ⟨⟨e1, en1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨o, back⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, rfl⟩
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, rfl⟩

/-- A failure that carries no pending diagnostic leaves the engine untouched. -/
theorem verdict_error_engine {T : Type} {en en' : nbe.Engine} {e0 : error_ast.Error error.Diagnostic}
    {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    (h : nbe.diagnostic.verdict en (.Err (.Error e0)) = ok (r, en')) : en' = en := by
  unfold nbe.diagnostic.verdict nbe.diagnostic.exception at h
  obtain ⟨⟨e1, en1⟩, hex, h⟩ := bind_eq_ok h
  unfold nbe.diagnostic.exception_loop0 at hex
  simp only [bind_ok] at hex
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hex)
  obtain ⟨⟨o, back⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl

/-! ### 2. The certificate of an accepted declaration -/

/-- What `check_typed` establishes for declaration `d` in the frames of `Δ`'s scope current
under `T`: the type infers to `τ` whose weak head is the sort of `u` (`u = 0` for a theorem),
and the value, if any, checks against the type. -/
def DeclCertificate (W : World) (T : LocalTable) (Δ : Ctx) (d : env.Decl) (value : Option U32)
    (thm : Bool) : Prop :=
  ∃ τ u, (∀ Δ', ScopeFrame T Δ Δ' →
      Derives W Δ' (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ' (.whnf τ (.sort u))) ∧
    (thm = true → u = Lvl.zero) ∧
    (∀ v, value = some v → ∀ Δ', ScopeFrame T Δ Δ' →
      Derives W Δ' (.checkValue true CEnv.empty v d.ty))

/-- The accepting re-check of `check_typed` on engine `en`: after checking the type of `d` (and,
for a theorem, that its level is zero), `check_value` failed with a pending diagnostic. -/
def DiagnosticFallback (en : nbe.Engine) (d : env.Decl) (value : Option U32) (thm : Bool) : Prop :=
  ∃ v l en1 en2 pending e3, value = some v ∧
    nbe.Engine.check_decl_type en d.ty = ok (.Ok l, en1) ∧
    (thm = true → nbe.Engine.is_level_zero en1 l = ok (true, en2)) ∧
    (thm = false → en2 = en1) ∧
    nbe.Engine.check_value en2 v d.ty = ok (.Err (.Diagnostic pending), e3)

theorem replay_mono_and {W : World} {T T' : LocalTable} {Δ : Ctx} {f g : Form}
    (hg : LocalTable.Grows T T')
    (h : ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' f ∧ Derives W Δ' g) :
    ∀ Δ', ScopeFrame T' Δ Δ' → Derives W Δ' f ∧ Derives W Δ' g := fun _ hf =>
  let ⟨hs, he⟩ := ScopeFrame.shrink hg hf
  let ⟨h1, h2⟩ := h _ hs
  ⟨h1.mono_locals he, h2.mono_locals he⟩

private theorem grows_post {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (hp : EnginePost W G Δ en en' G') : LocalTable.Grows G.locals G'.locals :=
  fun c i l h => hp.ghost.locals c i l h

private theorem grows_trans {T T' T'' : LocalTable} (h1 : LocalTable.Grows T T')
    (h2 : LocalTable.Grows T' T'') : LocalTable.Grows T T'' :=
  fun c i l h => h2 c i l (h1 c i l h)

set_option hygiene false in
/-- The rejecting tail of `check_typed` after a type mismatch (`check.rs:101-133`). -/
local macro "mismatch_tail" : tactic => `(tactic| (
  obtain ⟨⟨r3, en5⟩, _, h⟩ := bind_eq_ok h
  cases r3 with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    obtain ⟨⟨r4, en6⟩, _, h⟩ := bind_eq_ok h
    cases r4 with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h))

/-! ### 3. `check_typed` -/

theorem check_typed_sound (W : World) (hPinD2 : PinD2StringFallback W)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hinv : Inv W G Δ en) (h : check.check_typed en d value thm = ok (.Ok (), en')) :
    (∃ G', EnginePost W G Δ en en' G' ∧ DeclCertificate W G'.locals Δ d value thm) ∨
      DiagnosticFallback en d value thm := by
  have hEval : EvalFnSpec W nbe.Engine.eval := engine_eval_sound W hPinD2
  have hInfer : InferSpec W nbe.Engine.infer := engine_infer_sound W hPinD2
  have hConv : ConvTypesSpec W nbe.Engine.conv_types := engine_conv_types_sound W hPinD2
  unfold check.check_typed at h
  obtain ⟨⟨r0, en1⟩, hdt, h⟩ := bind_eq_ok h
  have hdt0 := hdt
  unfold nbe.Engine.check_decl_type at hdt
  obtain ⟨⟨rt, ent⟩, htel, hdt⟩ := bind_eq_ok hdt
  obtain ⟨G1, hp1, htelOut⟩ := check_telescope_sound W hPinD2 hinv htel
  obtain ⟨r1, hme, h⟩ := bind_eq_ok h
  cases rt with
  | Err f =>
    obtain ⟨e, rfl⟩ := verdict_err hdt
    unfold core.result.Result.map_err at hme
    obtain ⟨_, _, hme⟩ := bind_eq_ok hme
    cases Result.ok_injective hme
    cases Result.ok_injective h
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := verdict_ok hdt
    unfold core.result.Result.map_err at hme
    cases Result.ok_injective hme
    obtain ⟨τ, u, hlR, hinfE, hwhE⟩ := htelOut l rfl
    have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
    have hoA : (evalOrigin W Δ G.handles nbe.ROOT d.ty).Allows Δ :=
      evalOrigin_allows_of_env (by rw [hinv.cache.substRootsOrigin.1]; trivial)
    -- The type part of the certificate, in the frames of `G1`.
    have htyD : ∀ Δ', ScopeFrame G1.locals Δ Δ' →
        Derives W Δ' (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ' (.whnf τ (.sort u)) :=
      fun Δ' hf => ⟨ScopedEvidence.replay hp1.inv.frame.scopeEntry hinfE hoA Δ' hf,
        Evidence.replay hwhE hoA Δ' hf⟩
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    -- The theorem check.
    have hS : ∀ en2, s = .inl en2 → ∃ G2, EnginePost W G Δ en en2 G2 ∧
        LocalTable.Grows G1.locals G2.locals ∧ (thm = true → u = Lvl.zero) ∧
        (thm = true → nbe.Engine.is_level_zero en1 l = ok (true, en2)) ∧
        (thm = false → en2 = en1) := by
      intro en2 hsEq
      subst hsEq
      cases thm with
      | false =>
        cases Result.ok_injective hs
        exact ⟨G1, hp1, fun _ _ _ h' => h', fun hc => (by cases hc), fun hc => (by cases hc),
          fun _ => rfl⟩
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨⟨b, en2'⟩, hlz, hs⟩ := bind_eq_ok hs
        have hlz0 := hlz
        unfold nbe.Engine.is_level_zero at hlz
        have h0R : (EngineRd en1).LvlReads 0#u32 Lvl.zero := LvlEval.zero_of_wf hp1.inv.levels
        obtain ⟨hp2, hbeq, _⟩ := Inv.of_level_eq hp1.inv hlR h0R hlz
        cases b with
        | true =>
          cases Result.ok_injective hs
          exact ⟨G1, hp1.trans hp2, fun _ _ _ h' => h', fun _ => hbeq rfl, fun _ => hlz0,
            fun hc => (by cases hc)⟩
        | false =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
    cases s with
    | inr p =>
      have hp : p.1 ≠ .Ok () := by
        cases thm with
        | false => cases Result.ok_injective hs
        | true =>
          simp only [↓reduceIte] at hs
          obtain ⟨⟨b, _⟩, _, hs⟩ := bind_eq_ok hs
          cases b with
          | true => cases Result.ok_injective hs
          | false =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            exact fun hc => by cases hc
      cases Result.ok_injective h
      exact absurd rfl hp
    | inl en2 =>
      obtain ⟨G2, hp2, hg12, hthm, hlz2, heq2⟩ := hS en2 rfl
      cases value with
      | none =>
        cases Result.ok_injective h
        refine .inl ⟨G2, hp2, τ, u, replay_mono_and hg12 htyD, hthm, fun v hv => by cases hv⟩
      | some v =>
        obtain ⟨⟨r2, en3⟩, hcdv, h⟩ := bind_eq_ok h
        unfold nbe.Engine.check_decl_value at hcdv
        obtain ⟨⟨rv, en3'⟩, hcv, hcdv⟩ := bind_eq_ok hcdv
        obtain ⟨G3, hp3, hcvOut⟩ := check_value_sound W hPinD2 hp2.inv hcv
        have hg13 : LocalTable.Grows G1.locals G3.locals := grows_trans hg12 (grows_post hp3)
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases rv with
        | Ok b =>
          obtain ⟨rfl, rfl⟩ := verdict_ok hcdv
          cases b with
          | true =>
            cases Result.ok_injective hs1
            cases Result.ok_injective h
            refine .inl ⟨G3, hp2.trans hp3, τ, u, replay_mono_and hg13 htyD, hthm,
              fun v' hv' => ?_⟩
            cases hv'
            exact ScopedEvidence.replay hp3.inv.frame.scopeEntry (hcvOut rfl) rfl
          | false =>
            cases Result.ok_injective hs1
            exfalso
            dsimp only at h
            mismatch_tail
        | Err f =>
          obtain ⟨e, rfl⟩ := verdict_err hcdv
          cases f with
          | Diagnostic pending => exact .inr ⟨v, l, _, en2, pending, en3', rfl, hdt0, hlz2, heq2, hcv⟩
          | Error e0 =>
            have hen3 := verdict_error_engine hcdv
            subst hen3
            cases e with
            | Unsupported _ =>
              cases Result.ok_injective hs1
              cases Result.ok_injective h
            | Invalid _ =>
              have hp23 := hp2.trans hp3
              have hroot3 : EnvRep (EngineRd en3) nbe.ROOT CEnv.empty := hroot.mono hp23.ext
              have hrootA3 : (G3.handles.env nbe.ROOT).Allows Δ := by
                rw [hp3.inv.cache.substRootsOrigin.1]; trivial
              obtain ⟨⟨r3, en4⟩, hit, hs1⟩ := bind_eq_ok hs1
              unfold nbe.Engine.infer_term at hit
              obtain ⟨⟨ri, eni⟩, hinf, hit⟩ := bind_eq_ok hit
              obtain ⟨G4, hp4, hinfOut⟩ := hInfer hp3.inv hroot3 CEnv.Below.root hrootA3 hinf
              cases ri with
              | Err _ =>
                obtain ⟨_, rfl⟩ := verdict_err hit
                cases Result.ok_injective hs1
                cases Result.ok_injective h
              | Ok val1 =>
                obtain ⟨rfl, rfl⟩ := verdict_ok hit
                obtain ⟨vt, hvtR, hvtSc, hvtUs, hvtEv⟩ := hinfOut
                have hvtEv' : ScopedEvidence W G4 (evalOrigin W Δ G3.handles nbe.ROOT v) Δ.scope
                    (.infer .full CEnv.empty v vt) := hvtEv
                obtain ⟨⟨r4, en5⟩, het, hs1⟩ := bind_eq_ok hs1
                unfold nbe.Engine.eval_term at het
                obtain ⟨⟨re, ene⟩, hev, het⟩ := bind_eq_ok het
                have hrootA4 : (G4.handles.env nbe.ROOT).Allows Δ := by
                  rw [hp4.inv.cache.substRootsOrigin.1]; trivial
                obtain ⟨G5, hp5, hevOut⟩ := hEval hp4.inv (hroot3.mono hp4.ext) CEnv.Below.root
                  hrootA4 hev
                cases re with
                | Err _ =>
                  obtain ⟨_, rfl⟩ := verdict_err het
                  cases Result.ok_injective hs1
                  cases Result.ok_injective h
                | Ok val2 =>
                  obtain ⟨rfl, rfl⟩ := verdict_ok het
                  obtain ⟨tv, htvR, htvSc, htvUs, htvEv⟩ := hevOut
                  obtain ⟨⟨r5, en6⟩, hta, hs1⟩ := bind_eq_ok hs1
                  unfold nbe.Engine.types_agree at hta
                  obtain ⟨⟨rc, enc⟩, hcvt, hta⟩ := bind_eq_ok hta
                  have hvA : (evalOrigin W Δ G3.handles nbe.ROOT v).Allows Δ :=
                    evalOrigin_allows_of_env hrootA3
                  have htA : (evalOrigin W Δ G5.handles nbe.ROOT d.ty).Allows Δ :=
                    evalOrigin_allows_of_env (by rw [hp5.inv.cache.substRootsOrigin.1]; trivial)
                  have hvtA5 : (G5.handles.val val1).Allows Δ := by
                    rw [hp5.ghost.valOrigin hvtR]; exact hvtUs Δ hvA
                  obtain ⟨G6, hp6, hcvtOut⟩ := hConv hp5.inv (hvtR.mono hp5.ext) htvR
                    (by rw [hp5.sameD]; exact hvtSc _ CEnv.Below.root)
                    (htvSc _ CEnv.Below.root) hvtA5 (htvUs Δ htA) hcvt
                  cases rc with
                  | Err _ =>
                    obtain ⟨_, rfl⟩ := verdict_err hta
                    cases Result.ok_injective hs1
                    cases Result.ok_injective h
                  | Ok val3 =>
                    obtain ⟨rfl, rfl⟩ := verdict_ok hta
                    cases Result.ok_injective hs1
                    dsimp only at h
                    cases val3 with
                    | false =>
                      exfalso
                      mismatch_tail
                    | true =>
                      cases Result.ok_injective h
                      have hg36 : LocalTable.Grows G3.locals G6.locals :=
                        grows_trans (grows_post hp4) (grows_trans (grows_post hp5) (grows_post hp6))
                      refine .inl ⟨G6, ((hp23.trans hp4).trans hp5).trans hp6, τ, u,
                        replay_mono_and (grows_trans hg13 hg36) htyD, hthm, fun v' hv' Δ' hf => ?_⟩
                      cases hv'
                      have hinfD := replay_mono (grows_trans (grows_post hp5) (grows_post hp6))
                        (ScopedEvidence.replay hp4.inv.frame.scopeEntry hvtEv' hvA) Δ' hf
                      have hevD := replay_mono (grows_post hp6) (Evidence.replay htvEv htA) Δ' hf
                      rcases ConversionEvidence.replay (hcvtOut rfl)
                          (LocalOrigin.join_allows_refines hvtA5 (htvUs Δ htA)).1 Δ' hf with hc | hc
                      · exact .checkValueBase (dir := true) hinfD hevD (fun _ => hc)
                          (fun hd => by cases hd)
                      · exact .checkValueBase (dir := false) hinfD hevD (fun hd => by cases hd)
                          (fun _ => hc)

/-! ### 4. `check_declaration` -/

private theorem Inv.withDepthLimit {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) (dl : U32) : Inv W G Δ { en with depth_limit := dl } := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with depth_limit := dl }) :=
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

private theorem Inv.withBudget {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) (b : limits.Budget) : Inv W G Δ { en with budget := b } := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with budget := b }) :=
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

private theorem vec_clone_u32_val {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact (congrArg Slice.val hsp).symm

/-- The engine `check_declaration` checks declaration `d` on (`check.rs:16-38`). -/
def DeclEngine (t : term.Terms) (env1 : env.Environment) (context : synthetic.Context)
    (store : nbe.Store) (d : env.Decl) (lim : limits.Limits) (en0 : nbe.Engine) : Prop :=
  ∃ frozen b1 b2 v en i dl b3, term.Terms.frozen t = ok frozen ∧
    term.Frozen.impl.nodes frozen = ok b1 ∧ term.Frozen.impl.meta frozen = ok b2 ∧
    alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = ok v ∧
    nbe.Engine.new t (some b1) (some b2) env1 context store v d.unsafe_ d.partial = ok en ∧
    limits.Limits.impl.max_rec_depth lim = ok i ∧ limits.recursion_limit i nbe.DEPTH_LIMIT = ok dl ∧
    limits.Budget.from lim = ok b3 ∧ en0 = { { en with depth_limit := dl } with budget := b3 }

/-- `check_declaration` (`check.rs:16-53`): over a store satisfying `StoreInv` and an engine world
`W` matching the engine it builds, an accepted declaration has a certificate
in the root frame of its checking scope (depth `0`, its universe parameters and safety), unless it
was accepted by the standard-path re-check after a pending diagnostic. The returned store and terms
are an engine's that satisfies `Inv` for the certificate's ghost. -/
theorem check_declaration_sound (W : World) (hPinD2 : PinD2StringFallback W)
    {G : Ghost} {t t' : term.Terms} {env1 : env.Environment} {context : synthetic.Context}
    {store store' : nbe.Store} {d : env.Decl} {value : Option U32} {thm : Bool}
    {lim : limits.Limits}
    (hstore : StoreInv W G store env1) (hfresh : ∀ lid, G.locals store.context.val lid = none)
    (hw : ∀ frozen b1 b2 v en, term.Terms.frozen t = ok frozen →
      term.Frozen.impl.nodes frozen = ok b1 → term.Frozen.impl.meta frozen = ok b2 →
      alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = ok v →
      nbe.Engine.new t (some b1) (some b2) env1 context store v d.unsafe_ d.partial = ok en →
      WorldMatches W en)
    (h : check.check_declaration t env1 context store d value thm lim = ok (t', store', .Ok ())) :
    ∃ Δ : Ctx, Δ.depth = 0 ∧ Δ.params = d.params.val ∧ Δ.unsafe_ = d.unsafe_ ∧
      Δ.partial_ = d.partial ∧
      ((∃ G' en', Inv W G' Δ en' ∧ en'.t = t' ∧ en'.s = store' ∧
          DeclCertificate W G'.locals Δ d value thm) ∨
        ∃ en0, DeclEngine t env1 context store d lim en0 ∧ DiagnosticFallback en0 d value thm) := by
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
  obtain ⟨G1, hinv, _, _, _, _⟩ := engine_new_of_store_inv hstore hfresh hnew (hw _ _ _ _ _ hfrozen hb1 hb2 hv hnew)
  have hinv1 := Inv.withBudget (Inv.withDepthLimit hinv dl) b3
  let Δ0 : Ctx :=
    { depth := 0, context := en.s.context.val, params := v.val, scope := en.scope.val,
      unsafe_ := d.unsafe_, partial_ := d.partial, locals := G.locals en.s.context.val }
  refine ⟨Δ0, rfl, vec_clone_u32_val hv, rfl, rfl, ?_⟩
  rcases check_typed_sound W hPinD2 hinv1 hct with ⟨G2, hp, hcert⟩ | hfb
  · exact .inl ⟨G2, en2, hp.inv, rfl, rfl, hcert⟩
  · exact .inr ⟨_, ⟨frozen, b1, b2, v, en, i, dl, b3, hfrozen, hb1, hb2, hv, hnew, hi, hdl, hb3, rfl⟩,
      hfb⟩

#print axioms check_typed_sound
#print axioms check_declaration_sound

end Layered.Check
