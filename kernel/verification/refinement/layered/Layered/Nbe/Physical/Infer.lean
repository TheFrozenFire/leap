import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD
import Layered.Nbe.Physical.KeyEnv
import Layered.Nbe.LookupPeelBE
import Layered.Nbe.Rescope

/-!
# Batch D: `check_argument`, `infer_compound*`, and `infer*`

Proves step preservation on `Proof.Core` for all 11 inference components:
- `nbe.Engine.check_argument` (`CheckArgumentSpec`),
- `nbe.Engine.infer_compound.closure` / `closure_2` (`UnderInferFullClosureSpec`),
- `nbe.Engine.infer_compound.closure_4` (`InferCompoundClosure4Spec`),
- `nbe.Engine.infer_compound_loop0` (`InferCompoundLoop0Spec`),
- `nbe.Engine.infer_compound_loop1` (`InferCompoundLoop1Spec`),
- `nbe.Engine.infer_compound` (`InferSpec`),
- `nbe.Engine.infer.closure` (`InferClosureSpec`),
- `nbe.Engine.infer.closure_1` / `closure_2` (`InferCompoundClosureFnSpec`),
- `nbe.Engine.infer` (`InferSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem pack_inj_u32_inf {a b c d : U32}
    (h : a.val * 2 ^ 32 + b.val = c.val * 2 ^ 32 + d.val) : a = c ∧ b = d := by
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hd : d.val < 2 ^ 32 := d.hBounds
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

private theorem forall₂_unique_inf {α β : Type} {P : α → β → Prop}
    (hf : ∀ x y₁ y₂, P x y₁ → P x y₂ → y₁ = y₂) :
    ∀ {xs : List α} {ys₁ ys₂ : List β}, List.Forall₂ P xs ys₁ → List.Forall₂ P xs ys₂ → ys₁ = ys₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [hf _ _ _ h1 h2, forall₂_unique_inf hf t1 t2]

private theorem substReads_functional_inf {R : Rd} {s : U32} {f₁ f₂ : Assign → Assign}
    (h₁ : R.SubstReads s f₁) (h₂ : R.SubstReads s f₂) : f₁ = f₂ := by
  rcases h₁ with ⟨hn1, hf1⟩ | ⟨hne1, sb1, us1, hg1, hl1, hf1⟩
  · rcases h₂ with ⟨_, hf2⟩ | ⟨hne2, _⟩
    · exact hf1.trans hf2.symm
    · exact absurd hn1 hne2
  · rcases h₂ with ⟨hn2, _⟩ | ⟨_, sb2, us2, hg2, hl2, hf2⟩
    · exact absurd hn2 hne1
    · rw [hg1] at hg2; cases hg2
      have hus : us1 = us2 := by
        obtain ⟨l1, h1, hf1'⟩ := hl1
        obtain ⟨l2, h2, hf2'⟩ := hl2
        rw [h1] at h2; cases h2
        exact forall₂_unique_inf (P := R.LvlReads) (fun _ _ _ ha hb => LvlEval.functional ha hb) hf1' hf2'
      subst hus
      exact hf1.trans hf2.symm

/-- The head of a non-empty application chain is an application node. -/
private theorem AppChain.node_isSome {W : World} {h e : U32} {args : List U32} (hc : AppChain W h args e)
    (hne : args ≠ []) : (W.node e).isSome := by
  cases hc with
  | nil => exact absurd rfl hne
  | snoc _ hn => rw [hn]; rfl

/-- An application's function is a node of the world. -/
private theorem app_fun_node {W : World} {en : nbe.Engine} (hw : WorldMatches W en) {p f a : U32}
    (hn : W.node p = some (.App f a)) : (W.node f).isSome := by
  obtain ⟨N, hN⟩ := hw.nodeAvoids p _ hn
  cases hN with
  | app h1 h2 _ =>
    rw [hn] at h1
    cases h1
    have hf : ∃ n, W.node f = some n := by cases h2 <;> exact ⟨_, ‹_›⟩
    obtain ⟨n, hn'⟩ := hf
    rw [hn']
    rfl
  | _ => simp_all

/-- The function the refusal of an application records (`nbe.rs`, the prefix walk of `infer_compound`)
is a node of the world when the application is. -/
private theorem loop1_walk_node {W : World} {G : Ghost} {Δ : Ctx} {e : nbe.Engine} (hinv : Inv W G Δ e)
    {check1 : Bool} {env1 : nbe.EnvId} {e0 : U32} {p : scope_backend.PackedNode} {first_f first_a head : U32}
    {hp : scope_backend.PackedNode} {args : Slice U32} {head_env : nbe.EnvId} {args_len : Usize}
    {t : nbe.Ty} {idx : Usize} {i : U32} {e1 : env.Environment} {c : synthetic.Context} {args1 : Slice U32}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e2 : env.Environment} {c1 : synthetic.Context} {s3 : Slice scope_backend.PackedNode}
    {s4 : Slice (Array U32 2#usize)} {s5 : Slice env.DeclMeta} {e3 : env.Environment}
    {c2 : synthetic.Context} :
    ∀ {iter : core.ops.range.Range Usize} {function : U32} {en' : nbe.Engine} {f' : U32},
      nbe.Engine.infer_compound_loop1_loop0 iter e check1 env1 e0 p first_f first_a head hp args
        head_env args_len t idx function i e1 c args1 s s1 s2 e2 c1 s3 s4 s5 e3 c2 = ok (en', f') →
      (W.node function).isSome → (W.node f').isSome := by
  partial_induct nbe.Engine.infer_compound_loop1_loop0
  intro loop ih iter function en' f' h h3
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => exact (Prod.mk.inj (Result.ok_injective h)).2 ▸ h3
  | some _ =>
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨fp, hfp, h⟩ := bind_eq_ok h
    obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hpkEq : pk = fp.kind := (Result.ok_injective hpk).symm
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨f1, x⟩, hbin, h⟩ := bind_eq_ok h
      unfold scope_backend.PackedNode.binary at hbin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin)
      have hk : fp.kind = .App := by
        rw [← hpkEq]
        unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb
        have := Result.ok_injective hb
        cases pk <;> first | rfl | exact absurd this (by decide)
      obtain ⟨n, hWn, -, -, -, -, hA, -⟩ := hinv.world.packed vw function fp hvw hfp
      exact ih h (app_fun_node hinv.world (hA hk ▸ hWn))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ih h h3

private theorem packedKind_ne_false_inf {k k' : scope_backend.PackedKind}
    (h : core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
      k k' = ok false) : k = k' := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases c with
  | true =>
    change scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok true at hc
    unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hc
    have := Result.ok_injective hc
    cases k <;> cases k' <;> first | rfl | exact absurd this (by decide)
  | false => simp at h

private theorem dependent_of_usable {o : LocalOrigin} {c : Nat} (h : UsableBy o (.dependent c)) :
    ∃ c', o = .dependent c' := by
  cases o with
  | dependent c' => exact ⟨c', rfl⟩
  | independent =>
    have h0 := h (Δ := ⟨0, [], 0, false, false, fun _ => none, c + 1⟩) trivial
    change c + 1 = c at h0
    omega

private theorem packed_meta_short_bound_iff_inf {p : scope_backend.PackedNode}
    {m : scope_backend.PackedMeta} {sb : U16} (hm : scope_backend.PackedNode.meta p = ok m)
    (hsb : scope_backend.PackedMeta.short_bound m = ok sb) :
    scope_backend.PackedNode.short_bound p = ok sb := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hsb

private theorem packed_meta_has_free_iff_inf {p : scope_backend.PackedNode}
    {m : scope_backend.PackedMeta} {b : Bool} (hm : scope_backend.PackedNode.meta p = ok m)
    (hb : scope_backend.PackedMeta.has_free m = ok b) :
    scope_backend.PackedNode.has_free p = ok b := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hb

private theorem packed_meta_polymorphic_iff_inf {p : scope_backend.PackedNode}
    {m : scope_backend.PackedMeta} {b : Bool} (hm : scope_backend.PackedNode.meta p = ok m)
    (hb : scope_backend.PackedMeta.polymorphic m = ok b) :
    scope_backend.PackedNode.polymorphic p = ok b := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hb

private theorem packedAt_post_inf {en en' : nbe.Engine} {e : U32} {p : scope_backend.PackedNode}
    (hpat : PackedAt en e p) (ht : en'.t = en.t) (hp : en'.packed = en.packed) : PackedAt en' e p := by
  obtain ⟨vw, hvw, hget⟩ := hpat
  refine ⟨{ t := en'.t, s := en'.s, packed := en'.packed, extra := en'.extra,
            decl_meta := en'.decl_meta, env := en'.env, known := en'.known }, rfl, ?_⟩
  unfold nbe.Engine.view at hvw
  have hvwEq := (Result.ok_injective hvw).symm
  subst hvwEq
  unfold nbe.View.impl.packed at hget ⊢
  simpa only [ht, hp] using hget

private theorem Derives.constType_decl_inf {W Δ n us T}
    (h : Derives W Δ (.constType n us T)) :
    ∃ d, W.decl n = some d ∧ d.params.length = us.length := by
  cases h with
  | constType hd hlen _ _ => exact ⟨_, hd, hlen⟩

private theorem Derives.eval_node_inf {W : World} {Δ : Ctx} {σ : CEnv} {e : U32} {v : CVal}
    (h : Derives W Δ (.eval σ e v)) : (W.node e).isSome := by
  generalize hj : Form.eval σ e v = j at h
  induction h generalizing σ e v
  all_goals first
    | (cases hj; done)
    | (cases hj; exact Option.isSome_iff_exists.mpr ⟨_, by assumption⟩)
    | (cases hj; rename_i ih; exact ih rfl)

private theorem array16_update_zero_take {a : U32} {buf1 : Array U32 16#usize}
    (h : Array.update (Array.repeat 16#usize 0#u32) 0#usize a = ok buf1) : buf1.val.take 1 = [a] := by
  unfold Array.update at h
  split at h
  · simp at h
  · cases Result.ok_injective h
    simp [Array.repeat, Slice.from_val, Array.from_val]

private theorem array_index_usize_get_inf {α : Type} {n : Usize} {a : Std.Array α n} {i : Usize} {x : α}
    (h : Std.Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Std.Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

private theorem engine_lookup_inf {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {i : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (henv : EnvRep (EngineRd en) env1 σ)
    (h : nbe.Engine.lookup en env1 i = ok (r, en')) :
    EnginePost W G Δ en en' G ∧
      (∀ v, r = .Ok v → en' = en ∧ EnvHasCell (EngineRd en) env1 i.val v ∧
        ∃ τ, σ.cell i.val = some τ ∧ ReadsVal (EngineRd en) v τ) := by
  unfold nbe.Engine.lookup at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Ok v1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.refl hinv, fun v hv => by
      cases hv; exact ⟨rfl, view_lookup_spec hvw hinv.cache.envChain henv hr0⟩⟩
  | Err err =>
    obtain ⟨⟨f, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.of_fail_lookup hinv hf, fun _ hc => by cases hc⟩

private theorem vtype_loc_inv_inf {W Δ g id idx ty val τ}
    (h : Derives W Δ (.vtype g (.neutral (.loc id idx ty val) []) τ)) : τ = ty := by
  generalize hJ : Form.vtype g (.neutral (.loc id idx ty val) []) τ = J at h
  induction h generalizing g id idx ty val τ with
  | vPiIO hpi _ => cases hJ; cases hpi
  | vNeutral hhd hsp =>
    cases hJ
    cases hhd with
    | headLoc =>
      cases hsp with
      | spineNil => rfl
  | vtypeVariant hv _ ih =>
    cases hJ
    cases hv with
    | neutral hh hsp =>
      cases hh
      cases hsp
      exact ih rfl
  | vtypeIOOfFull _ ih =>
    cases hJ
    exact ih rfl
  | _ => cases hJ

private theorem map_err_spec {T E F O : Type}
    {inst : core.ops.function.FnOnce O E F}
    {r : core.result.Result T E} {op : O} {r' : core.result.Result T F}
    (h : core.result.Result.map_err inst r op = ok r') :
    match r with
    | .Ok v => r' = .Ok v
    | .Err _ => ∃ f, r' = .Err f := by
  unfold core.result.Result.map_err at h
  cases r with
  | Ok v => exact (Result.ok_injective h).symm
  | Err e =>
    obtain ⟨f, _, h⟩ := bind_eq_ok h
    exact ⟨f, (Result.ok_injective h).symm⟩

private theorem piRep_lift_origin_inf {W G} {Δ : Ctx} {R pi P o₁ o₂}
    (hpi : PiRep W G R pi P o₁) (href : o₁.Refines o₂) :
    PiRep W G R pi P o₂ := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpi
    refine ⟨σ, henv, rfl, huE.trans href, ?_, ?_⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfd hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfb hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, σ, hsv, hpR, rfl, henv, huP.trans href⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP.trans href⟩

private theorem piRep_mono_post_inf {W G1 G2 Δ en1 en2 pi P o}
    (hp : EnginePost W G1 Δ en1 en2 G2) (hpi : PiRep W G1 (EngineRd en1) pi P o) :
    PiRep W G2 (EngineRd en2) pi P o := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpi
    exact ⟨σ, henv.mono hp.ext, rfl, by rw [hp.ghost.envOrigin henv]; exact huE, hfd, hfb⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, σ, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, D, env1, σ, b, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩

private theorem pi_uses_binder_avoids_inf {W G Δ en en' pi P o uses}
    (hinv : Inv W G Δ en) (hpi : PiRep W G (EngineRd en) pi P o)
    (h : nbe.Engine.pi_uses_binder en pi = ok (uses, en')) :
    en' = en ∧ (uses = false → PiAvoids W P) := by
  obtain ⟨heq, hmatch⟩ := pi_uses_binder_spec hinv h
  refine ⟨heq, fun hf => ?_⟩
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, _, rfl, _, _, _⟩ := hpi
    exact hmatch hf
  | Closure p env1 b =>
    obtain ⟨d, σ, _, _, rfl, _, _⟩ := hpi
    exact hmatch hf
  | Value p =>
    obtain ⟨d, D, env1, σ, b, _, hpR, rfl, _, _⟩ := hpi
    exact hmatch _ hpR hf

private theorem slice_index_range_to_val {α : Type} {s s' : Slice α} {k : Usize}
    (h : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := k } = ok s') :
    s'.val = s.val.take k.val := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp [Slice.from_val]
  · simp at h

private theorem slice_is_empty_iff {α : Type} {s : Slice α} {b : Bool}
    (h : core.slice.Slice.is_empty s = ok b) :
    b = decide (s.val = []) := by
  unfold core.slice.Slice.is_empty at h
  cases Result.ok_injective h
  cases hs : s.val <;> simp [hs]

private theorem slice_index_usize_eq_inf {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hget : s.val[i.val]? with
  | none => simp [hget] at h
  | some y =>
    simp [hget] at h
    subst h; rfl

private theorem list_take_succ_reverse {α : Type} {xs : List α} {k : Nat} {x : α}
    (hget : xs[k]? = some x) :
    (xs.take (k + 1)).reverse = x :: (xs.take k).reverse := by
  have hk : k < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  have hx : xs[k]'hk = x := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)
  rw [List.take_succ_eq_append_getElem hk, hx, List.reverse_append]
  rfl

private theorem envRep_noSubst_iff_none {R : Rd} {e : nbe.EnvId} {σ : CEnv} {nd : nbe.EnvNode}
    (hrep : EnvRep R e σ) (hnd : R.envAt e = some (Rd.EnvCore.ofNode nd)) :
    σ.noSubst = true ↔ nd.subst = nbe.NONE := by
  have hsubIff : ∀ {s : U32} {so : Option (Assign → Assign)},
      R.SubstOptReads s so → (so.isNone = true ↔ s = nbe.NONE) := by
    intro s so hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, _, _, _, _, h2⟩
    · simp [h1, h2]
    · simp [h1, h2]
  cases hrep with
  | root he _ _ hs | cons he _ _ hs _ _ | dense he _ _ _ hs _ _ _ _
  | frame he _ _ _ _ hs _ _ _ _ _ | chain he _ _ _ _ hs _ _ _ _ _ _ _ =>
    rw [he] at hnd
    cases Option.some.inj hnd
    exact hsubIff hs

private theorem evalOrigin_subterm_usable {W Δ H env1 e sub}
    (hallow : (H.env env1).Allows Δ) (hsub : HasFree W sub → HasFree W e) :
    UsableBy (evalOrigin W Δ H env1 e) (evalOrigin W Δ H env1 sub) := by
  by_cases hs : HasFree W sub
  · rw [evalOrigin_has_free hs, evalOrigin_has_free (hsub hs)]
    exact LocalOrigin.Refines.refl _
  · rw [evalOrigin_no_free hs]
    by_cases he : HasFree W e
    · rw [evalOrigin_has_free he]
      intro Δ' hΔ'
      cases ho : H.env env1 with
      | independent => trivial
      | dependent c =>
        rw [ho] at hallow
        exact hΔ'.trans hallow
    · rw [evalOrigin_no_free he]; exact LocalOrigin.Refines.refl _

private theorem evalOrigin_env_usable {W Δ H env1 e}
    (hallow : (H.env env1).Allows Δ) :
    UsableBy (evalOrigin W Δ H env1 e) (H.env env1) := by
  by_cases he : HasFree W e
  · rw [evalOrigin_has_free he]
    intro Δ' hΔ'
    cases ho : H.env env1 with
    | independent => trivial
    | dependent c =>
      rw [ho] at hallow
      exact hΔ'.trans hallow
  · rw [evalOrigin_no_free he]; exact LocalOrigin.Refines.refl _

private theorem evalOrigin_allows {W Δ H env1 e}
    (hallow : (H.env env1).Allows Δ) :
    (evalOrigin W Δ H env1 e).Allows Δ := by
  by_cases he : HasFree W e
  · rw [evalOrigin_has_free he]; rfl
  · rw [evalOrigin_no_free he]; exact hallow

private theorem evalOrigin_hasFree_dep {W Δ H env1 e sub}
    (hsub : HasFree W sub → HasFree W e) :
    HasFree W sub → ∃ c, evalOrigin W Δ H env1 e = .dependent c := fun hf =>
  ⟨Δ.context, evalOrigin_has_free (hsub hf)⟩

private theorem evalOrigin_mono_post {W G1 G2 Δ en1 en2 env1 e σ}
    (hp : EnginePost W G1 Δ en1 en2 G2) (hrep : EnvRep (EngineRd en1) env1 σ) :
    evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G1.handles env1 e := by
  by_cases hf : HasFree W e
  · rw [evalOrigin_has_free hf, evalOrigin_has_free hf]
  · rw [evalOrigin_no_free hf, evalOrigin_no_free hf, hp.ghost.envOrigin hrep]

private theorem scopedEvidence_mono_origin {W G o₁ o₂ sc f}
    (href : o₁.Refines o₂) (h : ScopedEvidence W G o₁ sc f) :
    ScopedEvidence W G o₂ sc f := by
  obtain ⟨info, hsc, hd⟩ := h
  exact ⟨info, hsc, fun Δ' hcur hp hsc' hu hpa hΔ' => hd Δ' hcur hp hsc' hu hpa (href Δ' hΔ')⟩

private theorem evidence_mono_origin {W T o₁ o₂ f}
    (href : o₁.Refines o₂) (h : Evidence W T o₁ f) :
    Evidence W T o₂ f :=
  fun Δ' hcur hΔ' => h Δ' hcur (href Δ' hΔ')

private theorem scopedEv_mono_ghost {W G G' R o sc f} (hg : GhostExtends G G' R)
    (h : ScopedEvidence W G o sc f) : ScopedEvidence W G' o sc f :=
  h.mono hg.locals hg.scopes

private theorem convTypes_to_ev {W T o₁ o₂ a b} (href : o₁.Refines o₂)
    (h : ConversionEvidence W T o₁ a b) :
    ConversionEvidence W T o₂ a b :=
  fun Δ' hcur hΔ' => h Δ' hcur (href Δ' hΔ')

private theorem fail_panic_ne_ok {α : Type} {x : α} (h : fail Error.panic = ok x) : False := by
  simp at h

private theorem scopedEvidence_to_anyScope {W G Δ en o σ e τ}
    (hinv : Inv W G Δ en) (hunsafe : Δ.unsafe_ = false) (hmono : TermMonomorphic W e)
    (h : ScopedEvidence W G o Δ.scope (.infer .full σ e τ)) :
    Evidence W G.locals o (.infer .full σ e τ) := by
  obtain ⟨info, hsc, hd⟩ := h
  have hinfo : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ :=
    Option.some.inj (hsc.symm.trans hinv.frame.scopeEntry)
  subst hinfo
  intro Δ' hcur hΔ'
  let Δ0 : Ctx := { Δ' with params := Δ.params, scope := Δ.scope, unsafe_ := Δ.unsafe_, partial_ := Δ.partial_ }
  have hd0 : Derives W Δ0 (.infer .full σ e τ) :=
    hd Δ0 hcur rfl rfl rfl rfl (by cases o <;> exact hΔ')
  have hres := Layered.Nbe.scopeIndependentInfer_of_mono
    Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ (show Δ0.unsafe_ = false from hunsafe) hmono hd0
  have hEq : Δ0.rescope Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ = Δ' := by
    cases Δ'; rfl
  rwa [hEq] at hres

private theorem inferEvidence_to_io {W G o stamp σ e τ}
    (h : InferEvidence W G o stamp σ e τ) :
    Evidence W G.locals o (.infer .io σ e τ) := by
  by_cases h0 : stamp = 0
  · exact h.1 h0
  · by_cases ha : stamp = anyScope
    · intro Δ' hcur hΔ'
      have hfull := h.2.1 ha Δ' hcur hΔ'
      have hEq : Δ'.rescope Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ = Δ' := by
        cases Δ'; rfl
      exact .ioOfFull (hEq.symm ▸ hfull)
    · obtain ⟨info, _, hd⟩ := h.2.2 h0 ha
      intro Δ' hcur hΔ'
      let Δ0 := Δ'.rescope info.params stamp info.unsafe_ info.partial_
      have hd0 : Derives W Δ0 (.infer .full σ e τ) :=
        hd Δ0 hcur rfl rfl rfl rfl (by cases o <;> exact hΔ')
      exact .ioOfFull hd0

private theorem scoped_below_of_closed {σ : CEnv} {τ : CVal} (hcl : τ.Below 0) :
    ScopedBy σ.Below τ := fun k _ => CVal.Below.mono (Nat.zero_le k) hcl

/-! ### 1. `check_argument` -/

/-- Batch D step theorem for `nbe.Engine.check_argument` on `Proof.Core`. -/
theorem check_argument_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckArgumentSpec W (Proof.Core.check_argument (Proof.Core.body fs)) := by
  rw [Proof.Core.check_argument.eq_body]
  intro G Δ en en' e env1 a dom fn_type rem σ D o r hinv hrep hDR hσBel hDBel hoA hEnvUs hDomUs hFreeA
    hnodeE htyAt hcall
  core_opaque dsimp only [Proof.Core.check_argument.body] at hcall
  obtain ⟨vw, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨b, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨r0, self1⟩, hinf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨self2, r1⟩, hs2, hcall⟩ := bind_eq_ok hcall
  have hpE0 : EnginePost W G Δ en { en with eager := en.eager || b } G := hinv.withEager (en.eager || b)
  obtain ⟨G1, hp1, hinfOut⟩ := hc.infer hpE0.inv hrep hσBel (hEnvUs Δ hoA) hinf
  have hp01 := hpE0.trans hp1
  have huArg : UsableBy o (evalOrigin W Δ G.handles env1 a) := by
    by_cases hf : HasFree W a
    · obtain ⟨c, hcEq⟩ := hFreeA hf
      rw [evalOrigin_has_free hf, hcEq]
      intro Δ' hΔ'
      rw [hcEq] at hoA
      exact hΔ'.trans hoA.symm
    · rw [evalOrigin_no_free hf]; exact hEnvUs
  have hmid :
      ∃ G2, EnginePost W G Δ en self2 G2 ∧
        match r1 with
        | .Err f => FailureIn W G2 Δ self2 f
        | .Ok false => True
        | .Ok true =>
          ∃ ta, ScopedEvidence W G2 o Δ.scope (.infer .full σ a ta) ∧
            ConversionEvidence W G2.locals o D ta := by
    cases r0 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
      exact ⟨G1, hp01, by receipt⟩
    | Ok atV =>
      obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hinfOut
      obtain ⟨⟨r2, self3⟩, hconv, hs2⟩ := bind_eq_ok hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
      have hDomUs1 : UsableBy o (G1.handles.val dom) := by
        rw [hp01.ghost.valOrigin hDR]; exact hDomUs
      have huTaO : UsableBy o (G1.handles.val atV) := huTa.trans huArg
      obtain ⟨G2, hp2, hconvOut⟩ := hc.conv_types hp1.inv (hDR.mono hp01.ext) htaR
        (hp01.sameD ▸ hDBel) (hp01.sameD ▸ hscTa en.d.val hσBel)
        (hDomUs1 Δ hoA) (huTaO Δ hoA) hconv
      have hp02 := hp01.trans hp2
      refine ⟨G2, hp02, ?_⟩
      cases r2 with
      | Err _ => receipt
      | Ok eqB =>
        cases eqB with
        | false => trivial
        | true =>
          have hjoinRef : ((G1.handles.val dom).join (G1.handles.val atV)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines (hDomUs1 Δ' hΔ') (huTaO Δ' hΔ')).1
          exact ⟨ta, scopedEvidence_mono_origin huArg (scopedEv_mono_ghost hp2.ghost hevTa),
            convTypes_to_ev hjoinRef (hconvOut rfl)⟩
  obtain ⟨G2, hp02, hr1Out⟩ := hmid
  have hpRest : EnginePost W G2 Δ self2 { self2 with eager := en.eager } G2 :=
    hp02.inv.withEager en.eager
  have hp02R := hp02.trans hpRest
  cases r1 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G2, hp02R, by receipt⟩
  | Ok eqB =>
    cases eqB with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp02R, hr1Out⟩
    | false =>
      obtain ⟨⟨r2, self3⟩, hinf2, hcall⟩ := bind_eq_ok hcall
      have hEnvUs2 : UsableBy o (G2.handles.env env1) := by
        rw [hp02R.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, hinf2Out⟩ := hc.infer hpRest.inv (hrep.mono hp02R.ext)
        (hp02R.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hinf2
      have hp03 := hp02R.trans hp3
      cases r2 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G3, hp03, by receipt⟩
      | Ok atV =>
        obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinf2Out
        obtain ⟨⟨fd, self4⟩, hdiag, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        refine ⟨G3, hp03.trans (EnginePost.of_diagnostic hp03.inv hdiag), diagnostic_failureOK ?_ hdiag⟩
        simp only [KindAt]
        refine ⟨ValAt.post hp03 ⟨D, hDR, hDBel, hDomUs Δ hoA⟩,
          ⟨ta2, hta2R, by rw [hp03.sameD]; exact hscTa2 en.d.val hσBel,
            huTa2 Δ (evalOrigin_allows_of_env (hEnvUs2 Δ hoA))⟩,
          TyAt.post hp03 htyAt, EnvAt.post hp03 ⟨σ, hrep, hσBel, hEnvUs Δ hoA⟩, hnodeE⟩

/-! ### 2. `infer_compound` Closures (`closure`, `closure_1`, `closure_2`) -/

/-- Batch D step theorem for `nbe.Engine.infer_compound.closure` on `Proof.Core`. -/
theorem infer_compound_c_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnderInferFullClosureSpec W
      (Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) hcall
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok v =>
    obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    exact ⟨τ, hvR, fun k hk => hscτ k (CEnv.Below.push hk.1 hk.2),
      huτ.trans huOrig, scopedEvidence_mono_origin huOrig hevτ⟩

/-- Batch D step theorem for `nbe.Engine.infer_compound.closure_1` on `Proof.Core`. -/
theorem infer_compound_c1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnderInferFullClosureSpec W
      (Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) hcall
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok v =>
    obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    exact ⟨τ, hvR, fun k hk => hscτ k (CEnv.Below.push hk.1 hk.2),
      huτ.trans huOrig, scopedEvidence_mono_origin huOrig hevτ⟩

/-- Batch D step theorem for `nbe.Engine.infer_compound.closure_2` on `Proof.Core`. -/
theorem infer_compound_c2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundClosure4Spec W
      (Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.eq_body]
  intro G Δ en en' env1 check1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨⟨r0, en2⟩, hinf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) hinf
  have hp12 := hp1.trans hp2
  cases r0 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G2, hp12, (by receipt)⟩
  | Ok btV =>
    obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    have huBtO : UsableBy o (G2.handles.val btV) := huBt.trans huOrig
    obtain ⟨G3, hp3, hsslOut⟩ := hc.source_sort_level hp2.inv hbtR
      (hp12.sameD ▸ hscBt en.d.val (CEnv.Below.push hσBel hvxBel)) (huBtO Δ hoA)
      (EnvAt.post hp2 ⟨_, hinnerRep, hp1.sameD ▸ CEnv.Below.push hσBel hvxBel, hinnerUs Δ hoA⟩)
      (infer_out_node (huOrig Δ hoA) hevBt) hcall
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok l =>
      obtain ⟨u, hlR, hevWh⟩ := hsslOut
      refine ⟨u, bt, hlR, ?_, evidence_mono_origin huBtO hevWh⟩
      cases check1 with
      | true =>
        simp only [↓reduceIte] at hevBt ⊢
        exact scopedEvidence_mono_origin huOrig (scopedEv_mono_ghost hp3.ghost hevBt)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hevBt ⊢
        exact evidence_mono_origin huOrig (Evidence.mono_locals hp3.ghost.locals hevBt)

/-! ### 3. `infer_compound_loop0` and `infer_compound_loop1` -/

/-- Batch D step theorem for `nbe.Engine.infer_compound_loop0` on `Proof.Core`. -/
theorem infer_compound_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundLoop0Spec W (Proof.Core.infer_compound_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound_loop0.eq_body]
  intro G Δ en check1 env1 e p first_f first_a head hp args head_env args_len i0 e1 c1 σ σ_h eHead out
    hinv hrep hrepH hσBel hσHBel hallow hHUs hpk hlenLe hchain hhfH hhfArgs hbridge hcall
  core_opaque dsimp only [Proof.Core.infer_compound_loop0.body] at hcall
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have handleStop : s = .inl () →
      (∀ r en', out = .inl (r, en') →
        ∃ G', EnginePost W G Δ en en' G' ∧
          match r with
          | .Err f => FailureIn W G' Δ en' f
          | .Ok v =>
            ∃ τ, ReadsVal (EngineRd en') v τ ∧ ScopedBy σ.Below τ ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val v) ∧
              Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ)) ∧
      (∀ en' head' hp' args1 head_env' args_len', out = .inr (en', head', hp', args1, head_env', args_len') →
        ∃ G' σ_h' eHead', EnginePost W G Δ en en' G' ∧
          EnvRep (EngineRd en') head_env' σ_h' ∧
          PackedAt en' head' hp' ∧
          (∀ k, σ.Below k → σ_h'.Below k) ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.env head_env') ∧
          args_len'.val = args1.val.length ∧
          AppChain W eHead' (args1.val.take args_len'.val).reverse e ∧
          (HasFree W head' → HasFree W e) ∧
          (∀ a ∈ args1.val.take args_len'.val, HasFree W a → HasFree W e) ∧
          (∀ Δ' τ, LocalsExtends (G'.locals Δ'.context) Δ'.locals → (evalOrigin W Δ G.handles env1 e).Allows Δ' →
            Derives W Δ' (.infer .io σ_h' head' τ) → Derives W Δ' (.infer .io σ eHead' τ))) := by
    intro hsEq
    subst hsEq
    obtain ⟨args1, hidx, hcall'⟩ := bind_eq_ok hcall
    obtain ⟨b, hb, hcall'⟩ := bind_eq_ok hcall'
    have hargs1Val : args1.val = args.val.take args_len.val := slice_index_range_to_val hidx
    have hbEq : b = decide (args1.val = []) := slice_is_empty_iff hb
    cases b with
    | true =>
      simp only [↓reduceIte] at hcall'
      have hargs1Nil : args1.val = [] := of_decide_eq_true hbEq.symm
      have htakeNil : (args.val.take args_len.val).reverse = [] := by
        rw [← hargs1Val, hargs1Nil]; rfl
      rw [htakeNil] at hchain
      have heEq : eHead = e := hchain.nil_eq
      subst eHead
      obtain ⟨⟨r0, self1⟩, hinf, hcall'⟩ := bind_eq_ok hcall'
      cases Result.ok_injective hcall'
      obtain ⟨G1, hp1, hinfOut⟩ := hc.infer hinv hrepH (hσHBel en.d.val hσBel) (hHUs Δ hoA) hinf
      refine ⟨fun r en' heq => ?_, fun _ _ _ _ _ _ heq => (nomatch heq)⟩
      cases heq
      refine ⟨G1, hp1, ?_⟩
      cases r0 with
      | Err _ => receipt
      | Ok v =>
        obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
        have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles head_env head) := by
          by_cases hf : HasFree W head
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfH hf)]; exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hHUs
        refine ⟨τ, hvR, fun k hk => hscτ k (hσHBel k hk), huτ.trans huHOrig, ?_⟩
        intro Δ' hcur hΔ'
        have hhd := hevτ Δ' hcur (huHOrig Δ' hΔ')
        have hExt : LocalsExtends (G.locals Δ'.context) Δ'.locals := fun j l hl => by
          rw [hcur j]; exact hp1.ghost.locals Δ'.context j l hl
        exact hbridge Δ' τ hExt hΔ' hhd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall'
      cases Result.ok_injective hcall'
      refine ⟨fun _ _ heq => (nomatch heq), fun en' head' hp' args1' head_env' args_len' heq => ?_⟩
      cases heq
      have htt : (args1.val.take args_len.val) = args.val.take args_len.val := by
        rw [hargs1Val, List.take_take, Nat.min_self]
      exact ⟨G, σ_h, eHead, EnginePost.refl hinv, hrepH, hpk, hσHBel, hHUs,
        by rw [hargs1Val, List.length_take]; omega, htt ▸ hchain, hhfH, htt ▸ hhfArgs, hbridge⟩
  by_cases hposU : args_len > 0#usize
  · rw [if_pos hposU] at hs
    obtain ⟨pk, hpkk, hs⟩ := bind_eq_ok hs
    have hpkEq : pk = hp.kind := (Result.ok_injective hpkk).symm
    obtain ⟨bk, hbk, hs⟩ := bind_eq_ok hs
    cases bk with
    | true =>
      simp only [↓reduceIte] at hs
      exact handleStop (Result.ok_injective hs).symm
    | false =>
      have hkind : hp.kind = .Lam := hpkEq ▸ packedKind_ne_false_inf hbk
      obtain ⟨vw0, hvw0, hpp⟩ := hpk
      obtain ⟨n0, hWn0, -, -, -, -, -, hL0, -⟩ := hinv.world.packed vw0 head hp hvw0 hpp
      have hndW : W.node head = some (.Lam hp.a hp.b) := hL0 hkind ▸ hWn0
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨⟨dom, body⟩, hbin, hs⟩ := bind_eq_ok hs
      unfold scope_backend.PackedNode.binary at hbin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin)
      obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
      obtain ⟨arg, harg, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨r0, self1⟩, hevDom, hs⟩ := bind_eq_ok hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have hpos : 0 < args_len.val := hposU
      have hi1Val : i1.val = args_len.val - 1 := by
        rw [← Result.ok_injective hi1]
        exact Leap.Refinement.Models.uscalar_wrapping_sub_val args_len 1#usize
          (by change 1 ≤ args_len.val; omega)
      have hargGet : args.val[i1.val]? = some arg := slice_index_usize_eq_inf harg
      have htakeRev : (args.val.take args_len.val).reverse = arg :: (args.val.take i1.val).reverse := by
        have hEq : args_len.val = i1.val + 1 := by omega
        rw [hEq]
        exact list_take_succ_reverse hargGet
      rw [htakeRev] at hchain
      obtain ⟨eNext, hndNext, hchainNext⟩ := hchain.uncons
      have hargMem : arg ∈ args.val.take args_len.val := by
        have h1 : arg ∈ (args.val.take args_len.val).reverse := by rw [htakeRev]; simp
        exact List.mem_reverse.mp h1
      have hhfArg : HasFree W arg → HasFree W e := hhfArgs arg hargMem
      have hhfDom : HasFree W hp.a → HasFree W e := fun hf => hhfH (.lamD hndW hf)
      have hhfBody : HasFree W hp.b → HasFree W e := fun hf => hhfH (.lamB hndW hf)
      obtain ⟨G1, hp1, hevDomOut⟩ := hc.eval hinv hrepH (hσHBel en.d.val hσBel) (hHUs Δ hoA) hevDom
      cases r0 with
      | Err e0 =>
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, (by receipt)⟩,
               fun _ _ _ _ _ _ heq => (nomatch heq)⟩
      | Ok domV =>
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
        obtain ⟨vw1, hvw1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨maskBits, hmask, hs1⟩ := bind_eq_ok hs1
        simp only [lift, bind_ok] at hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles head_env hp.a) := by
          rw [evalOrigin_mono_post hp1 hrepH]
          by_cases hf : HasFree W hp.a
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfDom hf)]; exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hHUs
        have hs2Spec :
            (∃ G2 self2 av avVal, s2 = .inl (self2, av) ∧
              EnginePost W G1 Δ self1 self2 G2 ∧
              ReadsVal (EngineRd self2) av avVal ∧
              ScopedBy σ.Below avVal ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val av) ∧
              (Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.eval σ arg avVal) ∨
               (avVal = .unused ∧ Avoids W hp.b 0))) ∨
            (∃ G2 rErr self2, s2 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
              ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
          by_cases h0 : (maskBits &&& 1#u64) = 0#u64
          · have hneF : ((maskBits &&& 1#u64) != 0#u64) = false := by simp [h0]
            simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs2
            cases Result.ok_injective hs2
            have havoid := view_mask_zero_avoids hp1.inv hvw1 hmask h0
            exact .inl ⟨G1, self1, nbe.UNUSED, .unused, rfl, EnginePost.refl hp1.inv,
              .unused hp1.inv.extra.unused0.1, fun _ _ => .unused,
              by rw [hp1.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
              .inr ⟨rfl, havoid⟩⟩
          · have hneT : ((maskBits &&& 1#u64) != 0#u64) = true := by simp [h0]
            simp only [hneT, ↓reduceIte] at hs2
            obtain ⟨⟨r1, self2⟩, hevArg, hs2⟩ := bind_eq_ok hs2
            have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
              rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G2, hp2, hevArgOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
              (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevArg
            cases r1 with
            | Err e1 =>
              cases Result.ok_injective hs2
              exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, by receipt⟩
            | Ok av =>
              cases Result.ok_injective hs2
              obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
              have huArgOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 arg) := by
                rw [evalOrigin_mono_post (hp1.trans hp2) hrep]
                exact evalOrigin_subterm_usable hallow hhfArg
              exact .inl ⟨G2, self2, av, A, rfl, hp2, hAR, hscA, huA.trans huArgOrig,
                .inl (evidence_mono_origin huArgOrig hevA)⟩
        rcases hs2Spec with ⟨G2, self2, av, avVal, rfl, hp2, havR, hscAv, huAv, havKind⟩ |
            ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf_hp2⟩
        · have hp12 := hp1.trans hp2
          obtain ⟨⟨head_env1, self3⟩, hext, hs1⟩ := bind_eq_ok hs1
          obtain ⟨vwN, hvwN, hs1⟩ := bind_eq_ok hs1
          obtain ⟨hp1N, hhp1N, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          cases Result.ok_injective hs
          have hHUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env head_env) := by
            rw [hp12.ghost.envOrigin hrepH]; exact hHUs
          obtain ⟨G3, hp3, hrepH1, hGH1⟩ := Inv.of_extend hp2.inv (hrepH.mono hp12.ext) havR
            (hHUs2 Δ hoA) (huAv Δ hoA) hext
          have hp13 := hp12.trans hp3
          have hH1Us : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env head_env1) :=
            hGH1.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hHUs2 Δ' hΔ') (huAv Δ' hΔ')).1)
          have hEnv3Eq : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
            evalOrigin_mono_post hp13 hrep
          have hEnv3Allow : (G3.handles.env env1).Allows Δ := by
            rw [hp13.ghost.envOrigin hrep]; exact hallow
          have hargsTakeSub : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := by
            intro a ha
            have hmem : a ∈ args.val.take args_len.val := by
              have : a ∈ (args.val.take i1.val).reverse := List.mem_reverse.mpr ha
              have : a ∈ arg :: (args.val.take i1.val).reverse := List.mem_cons_of_mem _ this
              rw [← htakeRev] at this
              exact List.mem_reverse.mp this
            exact hhfArgs a hmem
          have hbridgeNext : ∀ Δ' τ, LocalsExtends (G3.locals Δ'.context) Δ'.locals →
              (evalOrigin W Δ G3.handles env1 e).Allows Δ' →
              Derives W Δ' (.infer .io (σ_h.push avVal) hp.b τ) →
              Derives W Δ' (.infer .io σ eNext τ) := by
            rw [hEnv3Eq]
            intro Δ' τ hExt3 hΔ' hbody
            have hExt0 : LocalsExtends (G.locals Δ'.context) Δ'.locals := fun j l hl =>
              hExt3 j l (hp13.ghost.locals Δ'.context j l hl)
            have hg13 : LocalTable.Grows G1.locals G3.locals :=
              (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have hExt1 : LocalsExtends (G1.locals Δ'.context) Δ'.locals := fun j l hl =>
              hExt3 j l (hg13 Δ'.context j l hl)
            have hdomEv : Derives W Δ' (.eval σ_h hp.a D) :=
              (evidence_mono_origin huHOrig hevD { Δ' with locals := G1.locals Δ'.context }
                (fun _ => rfl) (by revert hΔ'; cases evalOrigin W Δ G.handles env1 e <;> intro hΔ' <;> exact hΔ')).mono_locals hExt1
            have hlam : Derives W Δ' (.infer .io σ_h head (.lamType D σ_h hp.b)) :=
              .lamIO hndW hdomEv ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
            have hhead : Derives W Δ' (.infer .io σ eHead (.lamType D σ_h hp.b)) :=
              hbridge Δ' _ hExt0 hΔ' hlam
            have hinst : Derives W Δ' (.inst (.lamType D σ_h hp.b) avVal τ) := .instLamType hbody
            rcases havKind with hevArg | ⟨rfl, havoid⟩
            · have hExt2 : LocalsExtends (G2.locals Δ'.context) Δ'.locals := fun j l hl =>
                hExt3 j l (hp3.ghost.locals Δ'.context j l hl)
              have hargEv : Derives W Δ' (.eval σ arg avVal) :=
                (hevArg { Δ' with locals := G2.locals Δ'.context }
                  (fun _ => rfl) (by revert hΔ'; cases evalOrigin W Δ G.handles env1 e <;> intro hΔ' <;> exact hΔ')).mono_locals hExt2
              exact .appIOUses hndNext hhead .whnfRefl trivial hargEv hinst
            · exact .appIOAvoids hndNext hhead .whnfRefl trivial havoid hinst
          rw [Result.ok_injective hi1] at hcall
          have hrec := hc.infer_compound_loop0 hp3.inv (hrep.mono hp13.ext) hrepH1
            (hp13.sameD ▸ hσBel) (fun k hk => CEnv.Below.push (hσHBel k hk) (hscAv k hk))
            hEnv3Allow (hEnv3Eq.symm ▸ hH1Us) ⟨vwN, hvwN, hhp1N⟩ (by omega) hchainNext hhfBody
            hargsTakeSub hbridgeNext hcall
          refine ⟨fun r en' heq => ?_, fun en' head' hp' args1' head_env' args_len' heq => ?_⟩
          · obtain ⟨G4, hp4, hOut⟩ := hrec.1 r en' heq
            refine ⟨G4, hp13.trans hp4, ?_⟩
            cases r with
            | Err _ => receipt
            | Ok v =>
              obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hOut
              exact ⟨τ, hvR, hscτ, hEnv3Eq ▸ huτ, hEnv3Eq ▸ hevτ⟩
          · obtain ⟨G4, σ_h', eHead', hp4, hrepH', hpk', hσH'Bel, hH'Us, hlen', hch', hhfH', hhfA', hbr'⟩ :=
              hrec.2 en' head' hp' args1' head_env' args_len' heq
            exact ⟨G4, σ_h', eHead', hp13.trans hp4, hrepH', hpk', hσH'Bel, hEnv3Eq ▸ hH'Us,
              hlen', hch', hhfH', hhfA', hEnv3Eq ▸ hbr'⟩
        · cases Result.ok_injective hs1
          cases Result.ok_injective hs
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp1.trans hp2, (by receipt)⟩,
                 fun _ _ _ _ _ _ heq => (nomatch heq)⟩
  · rw [if_neg hposU] at hs
    exact handleStop (Result.ok_injective hs).symm

/-- Batch D step theorem for `nbe.Engine.infer_compound_loop1` on `Proof.Core`. -/
theorem infer_compound_loop1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundLoop1Spec W (Proof.Core.infer_compound_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound_loop1.eq_body]
  intro G Δ en check1 env1 e p first_f first_a head hp args head_env args_len t idx i0 e1 c1 args1
    s s1 s2 e2 c2 σ tc eCur out hinv hrep hσBel hallow heNode hidxLe hchain hhfSlice htyR htcBel
    htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.infer_compound_loop1.body] at hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  by_cases hpos : idx > 0#usize
  swap
  · rw [if_neg hpos] at hcall
    have hidx0 : idx.val = 0 := by have : ¬ (0 < idx.val) := hpos; omega
    rw [hidx0, List.take_zero, List.reverse_nil] at hchain
    have heEq : eCur = e := hchain.nil_eq
    subst heEq
    obtain ⟨⟨r0, self1⟩, htyv, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    obtain ⟨G1, hp1, htyvOut⟩ := hc.ty_value hinv htyR (htcBel en.d.val hσBel) htyA htyv
    refine ⟨G1, hp1, ?_⟩
    cases r0 with
    | Err _ => exact htyvOut
    | Ok outV =>
      obtain ⟨T0, houtR, hscT0, huT0, htyEv0⟩ := htyvOut
      refine ⟨T0, T0, houtR, fun k hk => hscT0 k (htcBel k hk), huT0.trans htyUs,
        htyEv0.mono_origin htyUs, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun _ _ _ h => h
      | true =>
        simp only [↓reduceIte]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry, fun _ _ _ _ _ _ _ h => h⟩
  rw [if_pos hpos] at hcall
  have hidxPos : 0 < idx.val := hpos
  obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
  simp only [Aeneas.Std.uncurry_apply_pair] at hcall
  obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val hσBel) htyA htypi
  cases r0 with
  | Err e3 =>
    cases Result.ok_injective hs3
    cases Result.ok_injective hcall
    exact ⟨G1, hp1, htypiOut⟩
  | Ok opi =>
  cases opi with
  | none =>
    obtain ⟨i1, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨e3, fn⟩, hloop0, hs3⟩ := bind_eq_ok hs3
    simp only [Aeneas.Std.uncurry_apply_pair] at hs3
    have he3 := infer_compound_loop1_loop0_eq hloop0
    have hfn := loop1_walk_node hp1.inv hloop0 heNode
    subst e3
    obtain ⟨e4, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨f, self2⟩, hdiag, hs3⟩ := bind_eq_ok hs3
    cases Result.ok_injective hs3
    cases Result.ok_injective hcall
    refine ⟨G1, hp1.trans (EnginePost.of_diagnostic hp1.inv hdiag), diagnostic_failureOK ?_ hdiag⟩
    simp only [KindAt, ExprAt]
    exact ⟨EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩, hfn⟩
  | some pi =>
  obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
  have hpiR_o : PiRep W G1 (EngineRd self1) pi P (evalOrigin W Δ G.handles env1 e) :=
    piRep_lift_origin_inf (Δ := Δ) hpiR htyUs
  have htyEv0_o : TyEvalEv W G1.locals (evalOrigin W Δ G.handles env1 e) tc T0 :=
    htyEv0.mono_origin htyUs
  have hwh0_o : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf T0 P) :=
    evidence_mono_origin htyUs hwh0
  have hPBel : P.Below self1.d.val := hp1.sameD ▸ hscP en.d.val (htcBel en.d.val hσBel)
  have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
    rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
  have hrep1 := hrep.mono hp1.ext
  have hσBel1 : σ.Below self1.d.val := hp1.sameD ▸ hσBel
  obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
  cases pi with
  | Term pe_env d b =>
    have hpiRc := hpiR_o
    obtain ⟨σ_pi, hpeRep, rfl, hpeUs, hfd, hfb⟩ := hpiR_o
    have hPIsPi : IsPi (CVal.pi d σ_pi b) := trivial
    dsimp only at hs4
    obtain ⟨cpe, hcpe, hs4⟩ := bind_eq_ok hs4
    split at hs4
    · rename_i h1
      have hidx1 : idx.val = 1 := by rw [h1]; rfl
      obtain ⟨a, ha, hs4⟩ := bind_eq_ok hs4
      have haGet : args.val[0]? = some a := slice_index_usize_eq_inf ha
      have htake1 : args.val.take idx.val = [a] := by
        rw [hidx1]
        cases hl : args.val with
        | nil => rw [hl] at haGet; cases haGet
        | cons x xs => rw [hl] at haGet; cases haGet; rfl
      have hchain1 := hchain
      rw [htake1, List.reverse_singleton] at hchain1
      obtain ⟨eNext, hndNext, hchainNext⟩ := hchain1.uncons
      have heNextEq : eNext = e := hchainNext.nil_eq
      subst eNext
      have hhfA : HasFree W a → HasFree W e := hhfSlice a (by rw [htake1]; exact List.mem_singleton_self _)
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
      have hs5Spec :
          (∃ G2 self2, s5 = .inl (self2, a) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            (check1 = true → ∃ D ta,
              Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.dom (.pi d σ_pi b) D) ∧
              ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
              ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
          (∃ G2 rErr self2, s5 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs5
          cases Result.ok_injective hs5
          exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => (nomatch hc0)⟩
        | true =>
          simp only [↓reduceIte] at hs5
          obtain ⟨⟨r1, self2⟩, hdom, hs5⟩ := bind_eq_ok hs5
          obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiRc hPBel hoA hdom
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs5
            exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, hdomOut⟩
          | Ok domV =>
            obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
            obtain ⟨⟨r2, self3⟩, hchk, hs5⟩ := bind_eq_ok hs5
            have hp12 := hp1.trans hp2
            have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
              rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G3, hp3, hchkOut⟩ := hc.check_argument hp2.inv (hrep.mono hp12.ext) hDR
              (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val (hp1.sameD ▸ hPBel))
              hoA hEnvUs2 huD (evalOrigin_hasFree_dep hhfA) heNode
              (TyAt.post hp12 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) hchk
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err e3 =>
              cases Result.ok_injective hs5
              exact .inr ⟨G3, .Err e3, self3, rfl, hp23, e3, rfl, hchkOut⟩
            | Ok u0 =>
              cases u0
              cases Result.ok_injective hs5
              obtain ⟨ta, htaEv, hconvEv⟩ := hchkOut
              exact .inl ⟨G3, self3, rfl, hp23, fun _ =>
                ⟨D, ta, Evidence.mono_locals hp3.ghost.locals hevDom, htaEv, hconvEv⟩⟩
      rcases hs5Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
      swap
      · obtain ⟨⟨r1, self3⟩, hb1, hs4⟩ := bind_eq_ok hs4
        cases Result.ok_injective hb1
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        cases Result.ok_injective hcall
        exact ⟨G2, hp1.trans hp2, hf2⟩
      have hp12 := hp1.trans hp2
      obtain ⟨⟨r1, self3⟩, hbody, hs4⟩ := bind_eq_ok hs4
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      simp only [Aeneas.Std.uncurry_apply_pair] at hbody
      have hpeRep2 := hpeRep.mono hp2.ext
      have hpeUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env pe_env) := by
        rw [hp2.ghost.envOrigin hpeRep]; exact hpeUs
      have hσpi2 : σ_pi.Below self2.d.val := hp12.sameD ▸ hσpiBel en.d.val hσBel
      obtain ⟨vw, hvw, hbody⟩ := bind_eq_ok hbody
      obtain ⟨bp, hbp, hbody⟩ := bind_eq_ok hbody
      obtain ⟨pm, hpm, hbody⟩ := bind_eq_ok hbody
      obtain ⟨sb, hsb, hbody⟩ := bind_eq_ok hbody
      have hres : ∃ G3, EnginePost W G2 Δ self2 self3 G3 ∧
          match r1 with
          | .Err f => FailureIn W G3 Δ self3 f
          | .Ok v => ∃ τ X, ReadsVal (EngineRd self3) v τ ∧ ScopedBy σ.Below τ ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val v) ∧
              Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.inst (.pi d σ_pi b) X τ) ∧
              (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a X) ∨
               (X = .unused ∧ PiAvoids W (.pi d σ_pi b))) := by
        by_cases hsb0 : sb = 0#u16
        · rw [if_pos hsb0] at hbody
          obtain ⟨vw1, hvw1, hbody⟩ := bind_eq_ok hbody
          obtain ⟨ei, hei, hbody⟩ := bind_eq_ok hbody
          have havoid : ∀ i, Avoids W b i :=
            hp2.inv.world.packedShortBoundZero vw b bp hvw hbp
              (packed_meta_short_bound_iff_inf hpm (hsb0 ▸ hsb))
          obtain ⟨hrootRep, hrootInd⟩ := view_root_of_spec hp2.inv hvw1 hpeRep2 hei
          obtain ⟨G3, hp3, hevOut⟩ := hc.eval hp2.inv hrootRep CEnv.Below.root
            (by rw [hrootInd]; trivial) hbody
          refine ⟨G3, hp3, ?_⟩
          cases r1 with
          | Err _ => exact hevOut
          | Ok v =>
            obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hevOut
            have huOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                (evalOrigin W Δ G3.handles ei b) := by
              by_cases hf : HasFree W b
              · obtain ⟨c, hcEq⟩ := hfb hf
                rw [evalOrigin_has_free hf, hcEq]
                intro Δ' hΔ'
                have hoA' := hoA
                rw [hcEq] at hoA'
                exact hΔ'.trans hoA'.symm
              · rw [evalOrigin_no_free hf, hp3.ghost.envOrigin hrootRep, hrootInd]
                exact LocalOrigin.Refines.independent _
            have hAgree : Agree W b (.mk σ_pi.substOpt []) (σ_pi.push .unused) :=
              ⟨rfl, fun i hna => absurd (havoid i) hna⟩
            have hRestr : (CEnv.mk σ_pi.substOpt []).Restricts (σ_pi.push .unused) :=
              ⟨rfl, fun i a ha => by cases ha⟩
            refine ⟨τ, .unused, hvR, fun k _ => hscτ k CEnv.Below.root, huτ.trans huOrig, ?_,
              .inr ⟨rfl, havoid 0⟩⟩
            intro Δ' hcur hΔ'
            exact .instPi (Derives.eval_agree (hevτ Δ' hcur (huOrig Δ' hΔ')) rfl hAgree hRestr)
        · rw [if_neg hsb0] at hbody
          obtain ⟨vw1, hvw1, hbody⟩ := bind_eq_ok hbody
          obtain ⟨bits, hmask, hbody⟩ := bind_eq_ok hbody
          obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
          have hi3Eq : i3 = bits &&& 1#u64 := (Result.ok_injective hi3).symm
          subst hi3Eq
          obtain ⟨s6, hs6, hbody⟩ := bind_eq_ok hbody
          have hs6Spec :
              (∃ G3 self4 av avVal, s6 = .inl (self4, av) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
                ReadsVal (EngineRd self4) av avVal ∧ ScopedBy σ.Below avVal ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
                (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
                 (avVal = .unused ∧ PiAvoids W (.pi d σ_pi b)))) ∨
              (∃ G3 rErr self4, s6 = .inr (rErr, self4) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
                ∃ err, rErr = .Err err ∧ FailureIn W G3 Δ self4 err) := by
            by_cases h0 : (bits &&& 1#u64) = 0#u64
            · have hneF : ((bits &&& 1#u64) != 0#u64) = false := by simp [h0]
              simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs6
              cases Result.ok_injective hs6
              exact .inl ⟨G2, self2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
                .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
                by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
                .inr ⟨rfl, view_mask_zero_avoids hp2.inv hvw1 hmask h0⟩⟩
            · have hneT : ((bits &&& 1#u64) != 0#u64) = true := by simp [h0]
              simp only [hneT, ↓reduceIte] at hs6
              obtain ⟨⟨r2, self4⟩, hevArg, hs6⟩ := bind_eq_ok hs6
              have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
                rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
              obtain ⟨G3, hp3, hevArgOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
                (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevArg
              cases r2 with
              | Err e1 =>
                cases Result.ok_injective hs6
                exact .inr ⟨G3, .Err e1, self4, rfl, hp3, e1, rfl, hevArgOut⟩
              | Ok av =>
                cases Result.ok_injective hs6
                obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
                have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                    (evalOrigin W Δ G3.handles env1 a) := by
                  rw [evalOrigin_mono_post (hp12.trans hp3) hrep]
                  exact evalOrigin_subterm_usable hallow hhfA
                exact .inl ⟨G3, self4, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
                  .inl (evidence_mono_origin huXOrig hevA)⟩
          rcases hs6Spec with ⟨G3, self4, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
              ⟨G3, rErr, self4, rfl, hp3, err, rfl, hf3⟩
          swap
          · cases Result.ok_injective hbody
            exact ⟨G3, hp3, hf3⟩
          simp only [Aeneas.Std.uncurry_apply_pair] at hbody
          obtain ⟨sl, hsl, hbody⟩ := bind_eq_ok hbody
          have hslVal : sl.val = [av] := by
            rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
          have hp23 := hp2.trans hp3
          obtain ⟨G4, hp4, heuaOut⟩ := hc.eval_under_args
            (o := evalOrigin W Δ G.handles env1 e) (as_ := [avVal]) hp3.inv
            (hpeRep2.mono hp3.ext) (hp3.sameD ▸ hσpi2) (by rw [hslVal]; exact .cons havR .nil)
            (by intro x hx; simp at hx; subst hx; exact hscAv _ ((hp12.trans hp3).sameD ▸ hσBel))
            hoA (by rw [hp3.ghost.envOrigin hpeRep2]; exact hpeUs2)
            (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact huAv)
            hfb hbody
          refine ⟨G4, hp3.trans hp4, ?_⟩
          cases r1 with
          | Err _ => exact heuaOut
          | Ok v =>
            obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := heuaOut
            refine ⟨τ, avVal, hvR,
              fun k hk => hscτ k (CEnv.Below.push (hσpiBel k hk) (hscAv k hk)), huτ,
              fun Δ' hcur hΔ' => .instPi (hevτ Δ' hcur hΔ'), ?_⟩
            rcases havKind with hev | h
            · exact .inl (Evidence.mono_locals hp4.ghost.locals hev)
            · exact .inr h
      obtain ⟨G3, hp3, hres⟩ := hres
      refine ⟨G3, hp12.trans hp3, ?_⟩
      cases r1 with
      | Err _ => exact hres
      | Ok v =>
        obtain ⟨τ, X, hvR, hscτ, huτ, hinstEv, hkind⟩ := hres
        have hg13 : LocalTable.Grows G1.locals G3.locals := (hp2.ghost.trans hp3.ghost hp2.ext).locals
        refine ⟨τ, T0, hvR, hscτ, huτ, htyEv0_o.mono_locals hg13, ?_⟩
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro Δ' hcur hΔ' hcurDer
          have hwh := Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ'
          have hinst := hinstEv Δ' hcur hΔ'
          rcases hkind with hevArg | ⟨rfl, havoids⟩
          · exact .appIOUses hndNext hcurDer hwh hPIsPi (hevArg Δ' hcur hΔ') hinst
          · exact .appIOAvoids hndNext hcurDer hwh hPIsPi havoids hinst
        | true =>
          simp only [↓reduceIte]
          obtain ⟨D, ta, hdomEv, htaEv, hconvEv⟩ := hchkEv rfl
          obtain ⟨info2, hsc2, htaDer⟩ := scopedEv_mono_ghost hp3.ghost htaEv
          refine ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' hcurDer => ?_⟩
          have hwh := Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ'
          have hdom := Evidence.mono_locals hp3.ghost.locals hdomEv Δ' hcur hΔ'
          have hta := htaDer Δ' hcur hp hsc hu hpa hΔ'
          have hconv := ConversionEvidence.mono_locals hp3.ghost.locals hconvEv Δ' hcur hΔ'
          have hinst := hinstEv Δ' hcur hΔ'
          rcases hconv with hcT | hcF
          · rcases hkind with hevArg | ⟨rfl, havoids⟩
            · exact .appFullUses (dir := true) hndNext hcurDer hwh hPIsPi hdom hta
                (fun _ => hcT) (fun h => (nomatch h)) (hevArg Δ' hcur hΔ') hinst
            · exact .appFullAvoids (dir := true) hndNext hcurDer hwh hPIsPi hdom hta
                (fun _ => hcT) (fun h => (nomatch h)) havoids hinst
          · rcases hkind with hevArg | ⟨rfl, havoids⟩
            · exact .appFullUses (dir := false) hndNext hcurDer hwh hPIsPi hdom hta
                (fun h => (nomatch h)) (fun _ => hcF) (hevArg Δ' hcur hΔ') hinst
            · exact .appFullAvoids (dir := false) hndNext hcurDer hwh hPIsPi hdom hta
                (fun h => (nomatch h)) (fun _ => hcF) havoids hinst
    · rename_i h1
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
      have hEnv1Eq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
        evalOrigin_mono_post hp1 hrep
      have hallow1 : (G1.handles.env env1).Allows Δ := by
        rw [hp1.ghost.envOrigin hrep]; exact hallow
      have hcpeNode : ∀ pe, cpe = some pe → (W.node pe).isSome := by
        intro pe hpe
        cases t with
        | Value v =>
          cases Result.ok_injective hcpe
          cases hpe
        | Term envT peT =>
          cases Result.ok_injective hcpe
          obtain rfl := Option.some.inj hpe
          cases htyR with
          | term henvT =>
            have hev : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.eval _ _ T0) := htyEv0_o
            exact Derives.eval_node_inf (hev { Δ with locals := G1.locals Δ.context } (fun _ => rfl)
              (LocalOrigin.allows_of_context (Δ := Δ) rfl hoA))
      have hinner := hc.infer_compound_loop1_1 (preVals := []) hp1.inv hrep1 hσBel1 hallow1 heNode hidxPos hidxLe
        hchain hhfSlice (by simp) hpeRep (by simp) hσpiBel (by rw [hEnv1Eq]; exact hpeUs)
        (by simp) (fun hf => by rw [hEnv1Eq]; exact hfd hf) (fun hf => by rw [hEnv1Eq]; exact hfb hf)
        hcpeNode (TyAt.post hp1 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) hs5
      cases s5 with
      | inl pr =>
        rcases pr with ⟨rr, en2⟩
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        cases Result.ok_injective hcall
        obtain ⟨G2, hp2, hout⟩ := hinner.1 rr en2 rfl
        refine ⟨G2, hp1.trans hp2, ?_⟩
        cases rr with
        | Err _ => exact hout
        | Ok v =>
          obtain ⟨τ, hvR, hscτ, huτ, himp⟩ := hout
          rw [hEnv1Eq] at huτ himp
          have hg12 := hp2.ghost.locals
          refine ⟨τ, T0, hvR, hscτ, huτ, htyEv0_o.mono_locals hg12, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at himp ⊢
            intro Δ' hcur hΔ' hcurDer
            exact himp Δ' hcur hΔ' T0 (Evidence.mono_locals hg12 hwh0_o Δ' hcur hΔ') hcurDer
          | true =>
            simp only [↓reduceIte] at himp ⊢
            obtain ⟨info, hsc, himp1⟩ := himp
            exact ⟨info, hsc, fun Δ' hcur hp hsc' hu hpa hΔ' hcurDer =>
              himp1 Δ' hcur hp hsc' hu hpa hΔ' T0 (Evidence.mono_locals hg12 hwh0_o Δ' hcur hΔ') hcurDer⟩
      | inr tr =>
        rcases tr with ⟨en2, t2, idx2⟩
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        simp only [Aeneas.Std.uncurry_apply_pair] at hs5'
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        simp only [Aeneas.Std.uncurry_apply_pair] at hcall
        obtain ⟨G2, tc2, eCur2, hp2, hidx2Le, hchain2, hhf2, htyR2, htcBel2, htyUs2, htyA2, hbridge⟩ :=
          hinner.2 en2 t2 idx2 rfl
        rw [hEnv1Eq] at htyUs2 hbridge
        have hp12 := hp1.trans hp2
        have hEnv2Eq : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
          evalOrigin_mono_post hp12 hrep
        have hrec := hc.infer_compound_loop1 hp2.inv (hrep.mono hp12.ext) (hp12.sameD ▸ hσBel)
          (by rw [hp12.ghost.envOrigin hrep]; exact hallow) heNode hidx2Le hchain2 hhf2 htyR2 htcBel2
          (by rw [hEnv2Eq]; exact htyUs2) htyA2 hcall
        cases out with
        | inl pp | inr pp =>
          rcases pp with ⟨rOut, enOut⟩
          dsimp only at hrec ⊢
          obtain ⟨G3, hp3, hrecOut⟩ := hrec
          refine ⟨G3, hp12.trans hp3, ?_⟩
          cases rOut with
          | Err _ => exact hrecOut
          | Ok outV =>
            obtain ⟨τ, T', houtR, hscτ, huτ, htyEv', himpNext⟩ := hrecOut
            rw [hEnv2Eq] at huτ htyEv' himpNext
            have hg13 : LocalTable.Grows G1.locals G3.locals := (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have hbr := hbridge G3.locals T' hp3.ghost.locals htyEv'
            refine ⟨τ, T0, houtR, hscτ, huτ, htyEv0_o.mono_locals hg13, ?_⟩
            cases check1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hbr himpNext ⊢
              intro Δ' hcur hΔ' hcurDer
              exact himpNext Δ' hcur hΔ'
                (hbr Δ' hcur hΔ' T0 (Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ') hcurDer)
            | true =>
              simp only [↓reduceIte] at hbr himpNext ⊢
              obtain ⟨info1, hsc1, himp1⟩ := hbr
              obtain ⟨info2, hsc2, himp2⟩ := himpNext
              have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans (hp3.ghost.scopes _ _ hsc1))
              subst hinfoEq
              exact ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' hcurDer =>
                himp2 Δ' hcur hp hsc hu hpa hΔ'
                  (himp1 Δ' hcur hp hsc hu hpa hΔ' T0 (Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ') hcurDer)⟩
  | Closure p1 pe_env b =>
    have hpiRc := hpiR_o
    obtain ⟨d, σ_pi, hslotP, hpR, rfl, hpeRep, huP⟩ := hpiR_o
    obtain ⟨hEnvP, hFreeD, hFreeB⟩ := hp1.inv.closureOrigin.1 p1 d pe_env b (.inr hslotP)
    have hpeUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env pe_env) := hEnvP.trans huP
    have hfb : HasFree W b → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c := fun hf => by
      obtain ⟨c, hc⟩ := hFreeB hf
      exact dependent_of_usable (hc ▸ huP)
    have hfd : HasFree W d → ∃ c, evalOrigin W Δ G.handles env1 e = .dependent c := fun hf => by
      obtain ⟨c, hc⟩ := hFreeD hf
      exact dependent_of_usable (hc ▸ huP)
    have hPIsPi : IsPi (CVal.pi d σ_pi b) := trivial
    dsimp only at hs4
    split at hs4
    · rename_i h1
      have hidx1 : idx.val = 1 := by rw [h1]; rfl
      obtain ⟨a, ha, hs4⟩ := bind_eq_ok hs4
      have haGet : args.val[0]? = some a := slice_index_usize_eq_inf ha
      have htake1 : args.val.take idx.val = [a] := by
        rw [hidx1]
        cases hl : args.val with
        | nil => rw [hl] at haGet; cases haGet
        | cons x xs => rw [hl] at haGet; cases haGet; rfl
      have hchain1 := hchain
      rw [htake1, List.reverse_singleton] at hchain1
      obtain ⟨eNext, hndNext, hchainNext⟩ := hchain1.uncons
      have heNextEq : eNext = e := hchainNext.nil_eq
      subst eNext
      have hhfA : HasFree W a → HasFree W e := hhfSlice a (by rw [htake1]; exact List.mem_singleton_self _)
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
      have hs5Spec :
          (∃ G2 self2, s5 = .inl (self2, a) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            (check1 = true → ∃ D ta,
              Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.dom (.pi d σ_pi b) D) ∧
              ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
              ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
          (∃ G2 rErr self2, s5 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs5
          cases Result.ok_injective hs5
          exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => (nomatch hc0)⟩
        | true =>
          simp only [↓reduceIte] at hs5
          obtain ⟨⟨r1, self2⟩, hdom, hs5⟩ := bind_eq_ok hs5
          obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiRc hPBel hoA hdom
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs5
            exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, hdomOut⟩
          | Ok domV =>
            obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
            obtain ⟨⟨r2, self3⟩, hchk, hs5⟩ := bind_eq_ok hs5
            have hp12 := hp1.trans hp2
            have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
              rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G3, hp3, hchkOut⟩ := hc.check_argument hp2.inv (hrep.mono hp12.ext) hDR
              (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val (hp1.sameD ▸ hPBel))
              hoA hEnvUs2 huD (evalOrigin_hasFree_dep hhfA) heNode
              (TyAt.post hp12 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) hchk
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err e3 =>
              cases Result.ok_injective hs5
              exact .inr ⟨G3, .Err e3, self3, rfl, hp23, e3, rfl, hchkOut⟩
            | Ok u0 =>
              cases u0
              cases Result.ok_injective hs5
              obtain ⟨ta, htaEv, hconvEv⟩ := hchkOut
              exact .inl ⟨G3, self3, rfl, hp23, fun _ =>
                ⟨D, ta, Evidence.mono_locals hp3.ghost.locals hevDom, htaEv, hconvEv⟩⟩
      rcases hs5Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
      swap
      · obtain ⟨⟨r1, self3⟩, hb1, hs4⟩ := bind_eq_ok hs4
        cases Result.ok_injective hb1
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        cases Result.ok_injective hcall
        exact ⟨G2, hp1.trans hp2, hf2⟩
      have hp12 := hp1.trans hp2
      obtain ⟨⟨r1, self3⟩, hbody, hs4⟩ := bind_eq_ok hs4
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      simp only [Aeneas.Std.uncurry_apply_pair] at hbody
      have hpeRep2 := hpeRep.mono hp2.ext
      have hpeUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env pe_env) := by
        rw [hp2.ghost.envOrigin hpeRep]; exact hpeUs
      have hσpi2 : σ_pi.Below self2.d.val := hp12.sameD ▸ hσpiBel en.d.val hσBel
      obtain ⟨vw, hvw, hbody⟩ := bind_eq_ok hbody
      obtain ⟨bp, hbp, hbody⟩ := bind_eq_ok hbody
      obtain ⟨pm, hpm, hbody⟩ := bind_eq_ok hbody
      obtain ⟨sb, hsb, hbody⟩ := bind_eq_ok hbody
      have hres : ∃ G3, EnginePost W G2 Δ self2 self3 G3 ∧
          match r1 with
          | .Err f => FailureIn W G3 Δ self3 f
          | .Ok v => ∃ τ X, ReadsVal (EngineRd self3) v τ ∧ ScopedBy σ.Below τ ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val v) ∧
              Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.inst (.pi d σ_pi b) X τ) ∧
              (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a X) ∨
               (X = .unused ∧ PiAvoids W (.pi d σ_pi b))) := by
        by_cases hsb0 : sb = 0#u16
        · rw [if_pos hsb0] at hbody
          obtain ⟨vw1, hvw1, hbody⟩ := bind_eq_ok hbody
          obtain ⟨ei, hei, hbody⟩ := bind_eq_ok hbody
          have havoid : ∀ i, Avoids W b i :=
            hp2.inv.world.packedShortBoundZero vw b bp hvw hbp
              (packed_meta_short_bound_iff_inf hpm (hsb0 ▸ hsb))
          obtain ⟨hrootRep, hrootInd⟩ := view_root_of_spec hp2.inv hvw1 hpeRep2 hei
          obtain ⟨G3, hp3, hevOut⟩ := hc.eval hp2.inv hrootRep CEnv.Below.root
            (by rw [hrootInd]; trivial) hbody
          refine ⟨G3, hp3, ?_⟩
          cases r1 with
          | Err _ => exact hevOut
          | Ok v =>
            obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hevOut
            have huOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                (evalOrigin W Δ G3.handles ei b) := by
              by_cases hf : HasFree W b
              · obtain ⟨c, hcEq⟩ := hfb hf
                rw [evalOrigin_has_free hf, hcEq]
                intro Δ' hΔ'
                have hoA' := hoA
                rw [hcEq] at hoA'
                exact hΔ'.trans hoA'.symm
              · rw [evalOrigin_no_free hf, hp3.ghost.envOrigin hrootRep, hrootInd]
                exact LocalOrigin.Refines.independent _
            have hAgree : Agree W b (.mk σ_pi.substOpt []) (σ_pi.push .unused) :=
              ⟨rfl, fun i hna => absurd (havoid i) hna⟩
            have hRestr : (CEnv.mk σ_pi.substOpt []).Restricts (σ_pi.push .unused) :=
              ⟨rfl, fun i a ha => by cases ha⟩
            refine ⟨τ, .unused, hvR, fun k _ => hscτ k CEnv.Below.root, huτ.trans huOrig, ?_,
              .inr ⟨rfl, havoid 0⟩⟩
            intro Δ' hcur hΔ'
            exact .instPi (Derives.eval_agree (hevτ Δ' hcur (huOrig Δ' hΔ')) rfl hAgree hRestr)
        · rw [if_neg hsb0] at hbody
          obtain ⟨vw1, hvw1, hbody⟩ := bind_eq_ok hbody
          obtain ⟨bits, hmask, hbody⟩ := bind_eq_ok hbody
          obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
          have hi3Eq : i3 = bits &&& 1#u64 := (Result.ok_injective hi3).symm
          subst hi3Eq
          obtain ⟨s6, hs6, hbody⟩ := bind_eq_ok hbody
          have hs6Spec :
              (∃ G3 self4 av avVal, s6 = .inl (self4, av) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
                ReadsVal (EngineRd self4) av avVal ∧ ScopedBy σ.Below avVal ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
                (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
                 (avVal = .unused ∧ PiAvoids W (.pi d σ_pi b)))) ∨
              (∃ G3 rErr self4, s6 = .inr (rErr, self4) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
                ∃ err, rErr = .Err err ∧ FailureIn W G3 Δ self4 err) := by
            by_cases h0 : (bits &&& 1#u64) = 0#u64
            · have hneF : ((bits &&& 1#u64) != 0#u64) = false := by simp [h0]
              simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs6
              cases Result.ok_injective hs6
              exact .inl ⟨G2, self2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
                .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
                by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
                .inr ⟨rfl, view_mask_zero_avoids hp2.inv hvw1 hmask h0⟩⟩
            · have hneT : ((bits &&& 1#u64) != 0#u64) = true := by simp [h0]
              simp only [hneT, ↓reduceIte] at hs6
              obtain ⟨⟨r2, self4⟩, hevArg, hs6⟩ := bind_eq_ok hs6
              have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
                rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
              obtain ⟨G3, hp3, hevArgOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
                (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevArg
              cases r2 with
              | Err e1 =>
                cases Result.ok_injective hs6
                exact .inr ⟨G3, .Err e1, self4, rfl, hp3, e1, rfl, hevArgOut⟩
              | Ok av =>
                cases Result.ok_injective hs6
                obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
                have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                    (evalOrigin W Δ G3.handles env1 a) := by
                  rw [evalOrigin_mono_post (hp12.trans hp3) hrep]
                  exact evalOrigin_subterm_usable hallow hhfA
                exact .inl ⟨G3, self4, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
                  .inl (evidence_mono_origin huXOrig hevA)⟩
          rcases hs6Spec with ⟨G3, self4, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
              ⟨G3, rErr, self4, rfl, hp3, err, rfl, hf3⟩
          swap
          · cases Result.ok_injective hbody
            exact ⟨G3, hp3, hf3⟩
          simp only [Aeneas.Std.uncurry_apply_pair] at hbody
          obtain ⟨sl, hsl, hbody⟩ := bind_eq_ok hbody
          have hslVal : sl.val = [av] := by
            rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
          have hp23 := hp2.trans hp3
          obtain ⟨G4, hp4, heuaOut⟩ := hc.eval_under_args
            (o := evalOrigin W Δ G.handles env1 e) (as_ := [avVal]) hp3.inv
            (hpeRep2.mono hp3.ext) (hp3.sameD ▸ hσpi2) (by rw [hslVal]; exact .cons havR .nil)
            (by intro x hx; simp at hx; subst hx; exact hscAv _ ((hp12.trans hp3).sameD ▸ hσBel))
            hoA (by rw [hp3.ghost.envOrigin hpeRep2]; exact hpeUs2)
            (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact huAv)
            hfb hbody
          refine ⟨G4, hp3.trans hp4, ?_⟩
          cases r1 with
          | Err _ => exact heuaOut
          | Ok v =>
            obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := heuaOut
            refine ⟨τ, avVal, hvR,
              fun k hk => hscτ k (CEnv.Below.push (hσpiBel k hk) (hscAv k hk)), huτ,
              fun Δ' hcur hΔ' => .instPi (hevτ Δ' hcur hΔ'), ?_⟩
            rcases havKind with hev | h
            · exact .inl (Evidence.mono_locals hp4.ghost.locals hev)
            · exact .inr h
      obtain ⟨G3, hp3, hres⟩ := hres
      refine ⟨G3, hp12.trans hp3, ?_⟩
      cases r1 with
      | Err _ => exact hres
      | Ok v =>
        obtain ⟨τ, X, hvR, hscτ, huτ, hinstEv, hkind⟩ := hres
        have hg13 : LocalTable.Grows G1.locals G3.locals := (hp2.ghost.trans hp3.ghost hp2.ext).locals
        refine ⟨τ, T0, hvR, hscτ, huτ, htyEv0_o.mono_locals hg13, ?_⟩
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro Δ' hcur hΔ' hcurDer
          have hwh := Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ'
          have hinst := hinstEv Δ' hcur hΔ'
          rcases hkind with hevArg | ⟨rfl, havoids⟩
          · exact .appIOUses hndNext hcurDer hwh hPIsPi (hevArg Δ' hcur hΔ') hinst
          · exact .appIOAvoids hndNext hcurDer hwh hPIsPi havoids hinst
        | true =>
          simp only [↓reduceIte]
          obtain ⟨D, ta, hdomEv, htaEv, hconvEv⟩ := hchkEv rfl
          obtain ⟨info2, hsc2, htaDer⟩ := scopedEv_mono_ghost hp3.ghost htaEv
          refine ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' hcurDer => ?_⟩
          have hwh := Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ'
          have hdom := Evidence.mono_locals hp3.ghost.locals hdomEv Δ' hcur hΔ'
          have hta := htaDer Δ' hcur hp hsc hu hpa hΔ'
          have hconv := ConversionEvidence.mono_locals hp3.ghost.locals hconvEv Δ' hcur hΔ'
          have hinst := hinstEv Δ' hcur hΔ'
          rcases hconv with hcT | hcF
          · rcases hkind with hevArg | ⟨rfl, havoids⟩
            · exact .appFullUses (dir := true) hndNext hcurDer hwh hPIsPi hdom hta
                (fun _ => hcT) (fun h => (nomatch h)) (hevArg Δ' hcur hΔ') hinst
            · exact .appFullAvoids (dir := true) hndNext hcurDer hwh hPIsPi hdom hta
                (fun _ => hcT) (fun h => (nomatch h)) havoids hinst
          · rcases hkind with hevArg | ⟨rfl, havoids⟩
            · exact .appFullUses (dir := false) hndNext hcurDer hwh hPIsPi hdom hta
                (fun h => (nomatch h)) (fun _ => hcF) (hevArg Δ' hcur hΔ') hinst
            · exact .appFullAvoids (dir := false) hndNext hcurDer hwh hPIsPi hdom hta
                (fun h => (nomatch h)) (fun _ => hcF) havoids hinst
    · rename_i h1
      have hσpiBel : ∀ k, σ.Below k → σ_pi.Below k := fun k hk =>
        CVal.Below.pi_inv (hscP k (htcBel k hk))
      obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
      have hEnv1Eq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
        evalOrigin_mono_post hp1 hrep
      have hallow1 : (G1.handles.env env1).Allows Δ := by
        rw [hp1.ghost.envOrigin hrep]; exact hallow
      have hinner := hc.infer_compound_loop1_2 (preVals := []) (d0 := d) hp1.inv hrep1 hσBel1 hallow1
        heNode hidxPos hidxLe hchain hhfSlice (by simp) hpeRep (by simp) hσpiBel
        (by rw [hEnv1Eq]; exact hpeUs) (by simp) (fun hf => by rw [hEnv1Eq]; exact hfd hf)
        (fun hf => by rw [hEnv1Eq]; exact hfb hf)
        (fun _ => ⟨rfl, hpR, by rw [hEnv1Eq]; exact huP⟩) (fun h => by simp at h) (fun _ h => by simp at h)
        (TyAt.post hp1 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) hs5
      cases s5 with
      | inl pr =>
        rcases pr with ⟨rr, en2⟩
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        cases Result.ok_injective hcall
        obtain ⟨G2, hp2, hout⟩ := hinner.1 rr en2 rfl
        refine ⟨G2, hp1.trans hp2, ?_⟩
        cases rr with
        | Err _ => exact hout
        | Ok v =>
          obtain ⟨τ, hvR, hscτ, huτ, himp⟩ := hout
          rw [hEnv1Eq] at huτ himp
          have hg12 := hp2.ghost.locals
          refine ⟨τ, T0, hvR, hscτ, huτ, htyEv0_o.mono_locals hg12, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at himp ⊢
            intro Δ' hcur hΔ' hcurDer
            exact himp Δ' hcur hΔ' T0 (Evidence.mono_locals hg12 hwh0_o Δ' hcur hΔ') hcurDer
          | true =>
            simp only [↓reduceIte] at himp ⊢
            obtain ⟨info, hsc, himp1⟩ := himp
            exact ⟨info, hsc, fun Δ' hcur hp hsc' hu hpa hΔ' hcurDer =>
              himp1 Δ' hcur hp hsc' hu hpa hΔ' T0 (Evidence.mono_locals hg12 hwh0_o Δ' hcur hΔ') hcurDer⟩
      | inr tr =>
        rcases tr with ⟨en2, t2, idx2⟩
        cases Result.ok_injective hs4
        obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
        simp only [Aeneas.Std.uncurry_apply_pair] at hs5'
        cases Result.ok_injective hs5'
        cases Result.ok_injective hs3
        simp only [Aeneas.Std.uncurry_apply_pair] at hcall
        obtain ⟨G2, tc2, eCur2, hp2, hidx2Le, hchain2, hhf2, htyR2, htcBel2, htyUs2, htyA2, hbridge⟩ :=
          hinner.2 en2 t2 idx2 rfl
        rw [hEnv1Eq] at htyUs2 hbridge
        have hp12 := hp1.trans hp2
        have hEnv2Eq : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
          evalOrigin_mono_post hp12 hrep
        have hrec := hc.infer_compound_loop1 hp2.inv (hrep.mono hp12.ext) (hp12.sameD ▸ hσBel)
          (by rw [hp12.ghost.envOrigin hrep]; exact hallow) heNode hidx2Le hchain2 hhf2 htyR2 htcBel2
          (by rw [hEnv2Eq]; exact htyUs2) htyA2 hcall
        cases out with
        | inl pp | inr pp =>
          rcases pp with ⟨rOut, enOut⟩
          dsimp only at hrec ⊢
          obtain ⟨G3, hp3, hrecOut⟩ := hrec
          refine ⟨G3, hp12.trans hp3, ?_⟩
          cases rOut with
          | Err _ => exact hrecOut
          | Ok outV =>
            obtain ⟨τ, T', houtR, hscτ, huτ, htyEv', himpNext⟩ := hrecOut
            rw [hEnv2Eq] at huτ htyEv' himpNext
            have hg13 : LocalTable.Grows G1.locals G3.locals := (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have hbr := hbridge G3.locals T' hp3.ghost.locals htyEv'
            refine ⟨τ, T0, houtR, hscτ, huτ, htyEv0_o.mono_locals hg13, ?_⟩
            cases check1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hbr himpNext ⊢
              intro Δ' hcur hΔ' hcurDer
              exact himpNext Δ' hcur hΔ'
                (hbr Δ' hcur hΔ' T0 (Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ') hcurDer)
            | true =>
              simp only [↓reduceIte] at hbr himpNext ⊢
              obtain ⟨info1, hsc1, himp1⟩ := hbr
              obtain ⟨info2, hsc2, himp2⟩ := himpNext
              have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans (hp3.ghost.scopes _ _ hsc1))
              subst hinfoEq
              exact ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' hcurDer =>
                himp2 Δ' hcur hp hsc hu hpa hΔ'
                  (himp1 Δ' hcur hp hsc hu hpa hΔ' T0 (Evidence.mono_locals hg13 hwh0_o Δ' hcur hΔ') hcurDer)⟩
  | Value p1 =>
    obtain ⟨d, D0, envL, σL, bL, hslotP, hpR, rfl, henvL, huP⟩ := hpiR_o
    simp only [lift, bind_ok] at hs4
    obtain ⟨a, ha, hs4⟩ := bind_eq_ok hs4
    have hidx1Val : (Usize.wrapping_sub idx 1#usize).val = idx.val - 1 :=
      Leap.Refinement.Models.uscalar_wrapping_sub_val idx 1#usize hidxPos
    have haGet : args.val[idx.val - 1]? = some a := hidx1Val ▸ slice_index_usize_eq_inf ha
    have htakeRev : (args.val.take idx.val).reverse = a :: (args.val.take (idx.val - 1)).reverse := by
      have hEq : idx.val = (idx.val - 1) + 1 := by omega
      conv_lhs => rw [hEq]
      exact list_take_succ_reverse haGet
    rw [htakeRev] at hchain
    obtain ⟨eNext, hndNext, hchainNext⟩ := hchain.uncons
    have haMem : a ∈ args.val.take idx.val := by
      have h1 : a ∈ (args.val.take idx.val).reverse := by rw [htakeRev]; simp
      exact List.mem_reverse.mp h1
    have hhfA : HasFree W a → HasFree W e := hhfSlice a haMem
    have hhfNext : ∀ a' ∈ args.val.take (idx.val - 1), HasFree W a' → HasFree W e := by
      intro a' ha'
      apply hhfSlice
      exact List.take_subset_take_left _ (by omega) ha'
    have hPIsPi : IsPi (CVal.lamType D0 σL bL) := trivial
    have hpU1 : (G1.handles.val p1).Allows Δ := huP Δ hoA
    obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
    have hs5Spec :
        (∃ G2 self2, s5 = .inl (self2, Usize.wrapping_sub idx 1#usize, p1, a) ∧
          EnginePost W G1 Δ self1 self2 G2 ∧
          (check1 = true → ∃ D ta,
            Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.dom (.lamType D0 σL bL) D) ∧
            ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
            ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
        (∃ G2 rErr self2, s5 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
          ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs5
        cases Result.ok_injective hs5
        exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => (nomatch hc0)⟩
      | true =>
        simp only [↓reduceIte] at hs5
        obtain ⟨⟨r1, self2⟩, hdom, hs5⟩ := bind_eq_ok hs5
        obtain ⟨G2, hp2, hdomOut⟩ := hc.lam_domain hp1.inv hpR (.inr hPIsPi) hPBel hpU1 hdom
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hs5
          exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, hdomOut⟩
        | Ok domV =>
          obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
          obtain ⟨⟨r2, self3⟩, hchk, hs5⟩ := bind_eq_ok hs5
          have hp12 := hp1.trans hp2
          have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
            rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
          obtain ⟨G3, hp3, hchkOut⟩ := hc.check_argument hp2.inv (hrep.mono hp12.ext) hDR
            (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val (hp1.sameD ▸ hPBel))
            hoA hEnvUs2 (huD.trans huP) (evalOrigin_hasFree_dep hhfA) heNode
            (TyAt.post hp12 (TyAt.of_rep htyR (htcBel en.d.val hσBel) htyA)) hchk
          have hp23 := hp2.trans hp3
          cases r2 with
          | Err e3 =>
            cases Result.ok_injective hs5
            exact .inr ⟨G3, .Err e3, self3, rfl, hp23, e3, rfl, hchkOut⟩
          | Ok u0 =>
            cases u0
            cases Result.ok_injective hs5
            obtain ⟨ta, htaEv, hconvEv⟩ := hchkOut
            exact .inl ⟨G3, self3, rfl, hp23, fun _ =>
              ⟨D, ta, Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huP hevDom),
                htaEv, hconvEv⟩⟩
    rcases hs5Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
    swap
    · obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
      cases Result.ok_injective hs6
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      exact ⟨G2, hp1.trans hp2, hf2⟩
    have hp12 := hp1.trans hp2
    obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
    simp only [Aeneas.Std.uncurry_apply_pair] at hs6
    obtain ⟨⟨bu, self3⟩, hbu, hs6⟩ := bind_eq_ok hs6
    obtain ⟨hself3, hbuT⟩ := binds_unused_spec hp2.inv (hpR.mono hp2.ext) hbu
    subst self3
    obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
    have hs7Spec :
        (∃ G3 self4 av avVal, s7 = .inl (self4, av) ∧
          EnginePost W G2 Δ self2 self4 G3 ∧
          ReadsVal (EngineRd self4) av avVal ∧
          ScopedBy σ.Below avVal ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
          (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a avVal) ∨
           (avVal = .unused ∧ PiAvoids W (.lamType D0 σL bL)))) ∨
        (∃ G3 rErr self4, s7 = .inr (rErr, self4) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
          ∃ err, rErr = .Err err ∧ FailureIn W G3 Δ self4 err) := by
      cases bu with
      | true =>
        simp only [↓reduceIte] at hs7
        cases Result.ok_injective hs7
        exact .inl ⟨G2, self2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
          .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
          by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
          .inr ⟨rfl, hbuT rfl⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs7
        obtain ⟨⟨r1, self4⟩, hevArg, hs7⟩ := bind_eq_ok hs7
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G3, hp3, hevArgOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
          (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevArg
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hs7
          exact .inr ⟨G3, .Err e1, self4, rfl, hp3, e1, rfl, hevArgOut⟩
        | Ok av =>
          cases Result.ok_injective hs7
          obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
          have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
              (evalOrigin W Δ G3.handles env1 a) := by
            rw [evalOrigin_mono_post (hp12.trans hp3) hrep]
            exact evalOrigin_subterm_usable hallow hhfA
          exact .inl ⟨G3, self4, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
            .inl (evidence_mono_origin huXOrig hevA)⟩
    obtain ⟨s8, hs8, hs6⟩ := bind_eq_ok hs6
    rcases hs7Spec with ⟨G3, self4, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
        ⟨G3, rErr, self4, rfl, hp3, err, rfl, hf3⟩
    swap
    · cases Result.ok_injective hs8
      cases Result.ok_injective hs6
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      exact ⟨G3, hp12.trans hp3, hf3⟩
    have hp13 := hp12.trans hp3
    have hp23 := hp2.trans hp3
    simp only [Aeneas.Std.uncurry_apply_pair] at hs8
    obtain ⟨⟨r1, self5⟩, hinst, hs8⟩ := bind_eq_ok hs8
    have hpU3 : (G3.handles.val p1).Allows Δ := by
      rw [hp23.ghost.valOrigin hpR]; exact hpU1
    obtain ⟨G4, hp4, hinstOut⟩ := hc.instantiate hp3.inv (hpR.mono hp23.ext) hPIsPi havR
      (hp23.sameD ▸ hPBel) (hp13.sameD ▸ hscAv en.d.val hσBel) hpU3 (huAv Δ hoA) hinst
    have hp14 := hp13.trans hp4
    cases r1 with
    | Err e5 =>
      cases Result.ok_injective hs8
      cases Result.ok_injective hs6
      cases Result.ok_injective hs4
      obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs5'
      cases Result.ok_injective hs3
      cases Result.ok_injective hcall
      exact ⟨G4, hp14, hinstOut⟩
    | Ok tyV =>
    cases Result.ok_injective hs8
    cases Result.ok_injective hs6
    cases Result.ok_injective hs4
    obtain ⟨s5', hs5', hs3⟩ := bind_eq_ok hs3
    simp only [Aeneas.Std.uncurry_apply_pair] at hs5'
    cases Result.ok_injective hs5'
    cases Result.ok_injective hs3
    simp only [Aeneas.Std.uncurry_apply_pair] at hcall
    obtain ⟨τN, hτNR, hscτN, huτN, hevInst⟩ := hinstOut
    have hjoinRef : ((G3.handles.val p1).join (G3.handles.val av)).Refines
        (evalOrigin W Δ G.handles env1 e) := by
      intro Δ' hΔ'
      have hp' : (G3.handles.val p1).Allows Δ' := by
        rw [hp23.ghost.valOrigin hpR]; exact huP Δ' hΔ'
      exact (LocalOrigin.join_allows_refines hp' (huAv Δ' hΔ')).1
    have hEnv4Eq : evalOrigin W Δ G4.handles env1 e = evalOrigin W Δ G.handles env1 e :=
      evalOrigin_mono_post hp14 hrep
    have hEnv4Allow : (G4.handles.env env1).Allows Δ := by
      rw [hp14.ghost.envOrigin hrep]; exact hallow
    have hrec := hc.infer_compound_loop1 hp4.inv (hrep.mono hp14.ext)
      (hp14.sameD ▸ hσBel) hEnv4Allow heNode (by rw [hidx1Val]; omega)
      (by rw [hidx1Val]; exact hchainNext) (by rw [hidx1Val]; exact hhfNext) (.val hτNR)
      (fun k hk => hscτN k ⟨hscP k (htcBel k hk), hscAv k hk⟩)
      (hEnv4Eq.symm ▸ (huτN.trans hjoinRef)) (huτN.trans hjoinRef Δ hoA) hcall
    have hinstEv4 : Evidence W G4.locals (evalOrigin W Δ G.handles env1 e)
        (.inst (.lamType D0 σL bL) avVal τN) := evidence_mono_origin hjoinRef hevInst
    cases out with
    | inl pp | inr pp =>
      rcases pp with ⟨rOut, enOut⟩
      dsimp only at hrec ⊢
      obtain ⟨G5, hp5, hrecOut⟩ := hrec
      refine ⟨G5, hp14.trans hp5, ?_⟩
      cases rOut with
      | Err _ => exact hrecOut
      | Ok outV =>
        obtain ⟨τ, T', houtR, hscτ, huτ, htyEv', himpNext⟩ := hrecOut
        rw [hEnv4Eq] at huτ htyEv' himpNext
        have hT' : T' = τN := htyEv'
        subst hT'
        have hinstEv := Evidence.mono_locals hp5.ghost.locals hinstEv4
        have hg15 : LocalTable.Grows G1.locals G5.locals :=
          (((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).trans
            hp5.ghost ((hp2.ext.trans hp3.ext).trans hp4.ext)).locals
        have hg35 : LocalTable.Grows G3.locals G5.locals :=
          (hp4.ghost.trans hp5.ghost hp4.ext).locals
        refine ⟨τ, T0, houtR, hscτ, huτ, htyEv0_o.mono_locals hg15, ?_⟩
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at himpNext ⊢
          intro Δ' hcur hΔ' hcurDer
          have hwh := Evidence.mono_locals hg15 hwh0_o Δ' hcur hΔ'
          have hinst := hinstEv Δ' hcur hΔ'
          have hnextDer : Derives W Δ' (.infer .io σ eNext T') := by
            rcases havKind with hevArg | ⟨rfl, havoids⟩
            · exact .appIOUses hndNext hcurDer hwh hPIsPi
                (Evidence.mono_locals hg35 hevArg Δ' hcur hΔ') hinst
            · exact .appIOAvoids hndNext hcurDer hwh hPIsPi havoids hinst
          exact himpNext Δ' hcur hΔ' hnextDer
        | true =>
          simp only [↓reduceIte] at himpNext ⊢
          obtain ⟨D, ta, hdomEv, htaEv, hconvEv⟩ := hchkEv rfl
          obtain ⟨info1, hsc1, himp1⟩ := himpNext
          have hg25 : GhostExtends G2 G5 (EngineRd self2) :=
            (hp3.ghost.trans hp4.ghost hp3.ext).trans hp5.ghost (hp3.ext.trans hp4.ext)
          obtain ⟨info2, hsc2, htaDer⟩ := scopedEv_mono_ghost hg25 htaEv
          have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans hsc1)
          subst hinfoEq
          refine ⟨info2, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' hcurDer => ?_⟩
          have hwh := Evidence.mono_locals hg15 hwh0_o Δ' hcur hΔ'
          have hdom := Evidence.mono_locals hg25.locals hdomEv Δ' hcur hΔ'
          have hta := htaDer Δ' hcur hp hsc hu hpa hΔ'
          have hconv := ConversionEvidence.mono_locals hg25.locals hconvEv Δ' hcur hΔ'
          have hinst := hinstEv Δ' hcur hΔ'
          have hnextDer : Derives W Δ' (.infer .full σ eNext T') := by
            rcases hconv with hcT | hcF
            · rcases havKind with hevArg | ⟨rfl, havoids⟩
              · exact .appFullUses (dir := true) hndNext hcurDer hwh hPIsPi hdom hta
                  (fun _ => hcT) (fun h => (nomatch h))
                  (Evidence.mono_locals hg35 hevArg Δ' hcur hΔ') hinst
              · exact .appFullAvoids (dir := true) hndNext hcurDer hwh hPIsPi hdom hta
                  (fun _ => hcT) (fun h => (nomatch h)) havoids hinst
            · rcases havKind with hevArg | ⟨rfl, havoids⟩
              · exact .appFullUses (dir := false) hndNext hcurDer hwh hPIsPi hdom hta
                  (fun h => (nomatch h)) (fun _ => hcF)
                  (Evidence.mono_locals hg35 hevArg Δ' hcur hΔ') hinst
              · exact .appFullAvoids (dir := false) hndNext hcurDer hwh hPIsPi hdom hta
                  (fun h => (nomatch h)) (fun _ => hcF) havoids hinst
          exact himp1 Δ' hcur hp hsc hu hpa hΔ' hnextDer

set_option maxHeartbeats 1600000 in
-- the application arm threads the single-argument check path and both loops
/-- Batch D step theorem for `nbe.Engine.infer_compound` on `Proof.Core`. -/
theorem infer_compound_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundSpec W (Proof.Core.infer_compound (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.eq_body]
  intro G Δ en en' check1 env1 e p σ r hinv hrep hσBel hallow hpk hcall
  core_opaque dsimp only [Proof.Core.infer_compound.body] at hcall
  obtain ⟨vw, hvw, hpp⟩ := hpk
  obtain ⟨nd, hndW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hpkEq : pk = p.kind := (Result.ok_injective hpkk).symm
  subst pk
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  cases hk : p.kind with
  | App =>
    simp only [hk] at hcall
    have hndE : W.node e = some (.App p.a p.b) := hA hk ▸ hndW
    obtain ⟨⟨f0, a0⟩, hbin, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.binary at hbin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin)
    simp only [Aeneas.Std.uncurry_apply_pair] at hcall
    obtain ⟨buf1, hbuf1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨vw1, hvw1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨⟨head, hp, args⟩, _⟩, hpeel, hcall⟩ := bind_eq_ok hcall
    obtain ⟨extra, hargsEq, hchainH, hpkH, -, -⟩ :=
      view_peel_apps_from_appChain hinv hvw1 rfl (by decide) hpeel
    have hbuf1Take : buf1.val.take 1 = [p.b] := array16_update_zero_take hbuf1
    have hchain0 : AppChain W head args.val.reverse e := by
      rw [hargsEq, show (1#usize : Usize).val = 1 from rfl, hbuf1Take, List.reverse_append]
      exact .snoc hchainH hndE
    have hpkHead : PackedAt en head hp := ⟨vw1, hvw1, hpkH⟩
    obtain ⟨hhfHead0, hhfArgs0⟩ := hchain0.hasFree
    have hhfArgs0' : ∀ a ∈ args.val, HasFree W a → HasFree W e := fun a ha =>
      hhfArgs0 a (List.mem_reverse.mpr ha)
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    simp only [lift, bind_ok] at hcall
    split at hcall
    · obtain ⟨⟨fd, self1⟩, hfd, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.of_fail_depth_limit hinv hfd, FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
    · obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
      have hsSpec :
          (∃ G1 e1 head1 hpn1 args1 head_env args_len1 σ_h eHead,
            s = .inl (e1, head1, hpn1, args1, head_env, args_len1) ∧
            EnginePost W G Δ en e1 G1 ∧
            EnvRep (EngineRd e1) head_env σ_h ∧
            PackedAt e1 head1 hpn1 ∧
            (∀ k, σ.Below k → σ_h.Below k) ∧
            UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env head_env) ∧
            args_len1.val = args1.val.length ∧
            AppChain W eHead (args1.val.take args_len1.val).reverse e ∧
            (HasFree W head1 → HasFree W e) ∧
            (∀ a ∈ args1.val.take args_len1.val, HasFree W a → HasFree W e) ∧
            (if check1 then head_env = env1 ∧ σ_h = σ ∧ eHead = head1
             else ∀ Δ' τ, LocalsExtends (G1.locals Δ'.context) Δ'.locals →
               (evalOrigin W Δ G.handles env1 e).Allows Δ' →
               Derives W Δ' (.infer .io σ_h head1 τ) → Derives W Δ' (.infer .io σ eHead τ))) ∨
          (∃ G1 rOut enOut, s = .inr (rOut, enOut) ∧
            EnginePost W G Δ en enOut G1 ∧
            match rOut with
            | .Err f => FailureIn W G1 Δ enOut f
            | .Ok t =>
              ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val t) ∧
                (if check1 then ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
                 else Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))) := by
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
          obtain ⟨s1, hloop0, hs⟩ := bind_eq_ok hs
          have htakeAll : args.val.take (Slice.len args).val = args.val :=
            List.take_of_length_le (by simp [Slice.len])
          have hrec0 := hc.infer_compound_loop0 hinv hrep hrep hσBel (fun _ h => h) hallow hEnvUs
            hpkHead (by simp [Slice.len]) (htakeAll.symm ▸ hchain0) hhfHead0 (htakeAll.symm ▸ hhfArgs0')
            (fun _ _ _ _ h => h) hloop0
          cases s1 with
          | inl p =>
            rcases p with ⟨rOut, enOut⟩
            cases Result.ok_injective hs
            obtain ⟨G1, hp1, hOut⟩ := hrec0.1 rOut enOut rfl
            exact .inr ⟨G1, rOut, enOut, rfl, hp1, hOut⟩
          | inr t =>
            rcases t with ⟨e1, head1, hpn1, args1, head_env, args_len1⟩
            cases Result.ok_injective hs
            obtain ⟨G1, σ_h, eHead, hp1, hrepH, hpkH1, hσHBel, hHUs, hlenH1, hch1, hhf1, hhfA1, hbr1⟩ :=
              hrec0.2 e1 head1 hpn1 args1 head_env args_len1 rfl
            exact .inl ⟨G1, e1, head1, hpn1, args1, head_env, args_len1, σ_h, eHead, rfl,
              hp1, hrepH, hpkH1, hσHBel, hHUs, hlenH1, hch1, hhf1, hhfA1, hbr1⟩
        | true =>
          simp only [↓reduceIte] at hs ⊢
          have htakeAllT : args.val.take (Slice.len args).val = args.val :=
            List.take_of_length_le (by simp [Slice.len])
          split at hs
          · rename_i hlen1
            obtain ⟨pk1, hpk1, hs⟩ := bind_eq_ok hs
            have hpk1Eq : pk1 = hp.kind := (Result.ok_injective hpk1).symm
            obtain ⟨bk, hbk, hs⟩ := bind_eq_ok hs
            cases bk with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              cases Result.ok_injective hs
              exact .inl ⟨G, en, head, hp, args, env1, Slice.len args, σ, head, rfl,
                EnginePost.refl hinv, hrep, hpkHead, fun _ h => h, hEnvUs, by simp [Slice.len],
                htakeAllT.symm ▸ hchain0, hhfHead0, htakeAllT.symm ▸ hhfArgs0', rfl, rfl, rfl⟩
            | true =>
              simp only [↓reduceIte] at hs
              have hkL : hp.kind = .Lam := by
                rw [← hpk1Eq]
                unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hbk
                have := Result.ok_injective hbk
                cases pk1 <;> first | rfl | exact absurd this (by decide)
              obtain ⟨n1, hn1W0, -, -, -, -, -, hL1, -⟩ := hinv.world.packed vw1 head hp hvw1 hpkH
              obtain ⟨⟨dom, body⟩, hbin1, hs⟩ := bind_eq_ok hs
              unfold scope_backend.PackedNode.binary at hbin1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin1)
              have hn1W : W.node head = some (.Lam hp.a hp.b) := hL1 hkL ▸ hn1W0
              simp only [Aeneas.Std.uncurry_apply_pair] at hs
              obtain ⟨⟨r1, self1⟩, hinfDom, hs⟩ := bind_eq_ok hs
              obtain ⟨G1, hp1, hinfDomOut⟩ := hc.infer hinv hrep hσBel hallow hinfDom
              cases r1 with
              | Err e1 =>
                cases Result.ok_injective hs
                exact .inr ⟨G1, .Err e1, self1, rfl, hp1, (by receipt)⟩
              | Ok domTyV =>
                obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
                have hhfDom : HasFree W hp.a → HasFree W e := fun hf => hhfHead0 (.lamD hn1W hf)
                have hhfBody : HasFree W hp.b → HasFree W e := fun hf => hhfHead0 (.lamB hn1W hf)
                have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 hp.a) :=
                  evalOrigin_subterm_usable hallow hhfDom
                have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
                  huDt.trans huDomOrig
                obtain ⟨⟨r2, self2⟩, hssl, hs⟩ := bind_eq_ok hs
                obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
                  (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA)
                  (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevDt) hssl
                have hp12 := hp1.trans hp2
                cases r2 with
                | Err e2 =>
                  cases Result.ok_injective hs
                  exact .inr ⟨G2, .Err e2, self2, rfl, hp12, (by receipt)⟩
                | Ok _ =>
                  obtain ⟨u1, _, hevWhDt⟩ := hsslOut
                  obtain ⟨⟨r3, self3⟩, hevDom, hs⟩ := bind_eq_ok hs
                  have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
                    rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
                  obtain ⟨G3, hp3, hevDomOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
                    (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevDom
                  have hp13 := hp12.trans hp3
                  cases r3 with
                  | Err e3 =>
                    cases Result.ok_injective hs
                    exact .inr ⟨G3, .Err e3, self3, rfl, hp13, (by receipt)⟩
                  | Ok val1 =>
                    obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
                    have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 hp.a) := by
                      rw [evalOrigin_mono_post hp13 hrep]; exact huDomOrig
                    have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val1) :=
                      huD.trans huDOrig
                    have hdomV : ValAt G3 Δ (EngineRd self3) self3.d val1 :=
                      ⟨D, hDR, by rw [hp13.sameD]; exact hscD en.d.val hσBel, huDO Δ hoA⟩
                    obtain ⟨⟨r4, self4⟩, hund, hs⟩ := bind_eq_ok hs
                    obtain ⟨Gu1, enu1, x, d1, ru0, enu2, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
                      under_spec hp3.inv hDR hund
                    have hp1u1 := hp13.trans hpu1
                    have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
                      rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
                    have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
                      rw [hGx]; exact huDO
                    have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
                    have hxBelu1 : (CVal.rigidVar self3.d.val D).Below d1.val :=
                      .neutral (.rigid (by rw [hd1Val]; omega)
                        (CVal.Below.mono (by rw [hd1Val, hp13.sameD]; omega) (hscD en.d.val hσBel)))
                        (fun _ hm => nomatch hm)
                    obtain ⟨Gu2, hpu2, hcuOut⟩ := hc.infer_compound_c hinvu1 (hrep.mono hp1u1.ext) hxR
                      hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) hcallu
                    obtain ⟨hp34, hRd4, hr4Eq⟩ := hcloseu Gu2 hpu2
                    have hp14 := hp13.trans hp34
                    cases ru0 with
                    | Err e4 =>
                      obtain ⟨e4', hr4Eq', hbf⟩ := hr4Eq
                      rw [hr4Eq'] at hs
                      obtain ⟨⟨f5, self5⟩, hsb, hs⟩ := bind_eq_ok hs
                      cases Result.ok_injective hs
                      have hdomVu : ValAt Gu2 Δ (EngineRd enu2) self3.d val1 := by
                        have h4 := ValAt.post hpu1 hdomV
                        rw [hpu1.sameD] at h4
                        exact ValAt.mono hpu2.ext hpu2.ghost h4
                      have hf4 : FailureIn W Gu2 Δ self4 () :=
                        binder_failure_failureIn (en := { enu2 with d := self3.d }) (u0 := ())
                          (FailureIn.of_rd_failure (en := enu2) (u := ()) (u' := ()) rfl rfl hcuOut) hdomVu hbf
                      exact .inr ⟨Gu2, .Err f5, self5, rfl,
                        hp14.trans (EnginePost.of_source_binder hp14.inv hsb),
                        source_binder_failureIn hf4 hsb⟩
                    | Ok val2 =>
                      rw [hr4Eq] at hs
                      obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hcuOut
                      have hbtR4 : ReadsVal (EngineRd self4) val2 bt := hRd4.symm ▸ hbtR
                      obtain ⟨a, haIdx, hs⟩ := bind_eq_ok hs
                      have hargsLen1 : args.val.length = 1 := by
                        have := congrArg UScalar.val hlen1
                        simpa [Slice.len] using this
                      have hargsList : args.val = [a] := by
                        have hg := slice_index_usize_eq_inf haIdx
                        cases hal : args.val with
                        | nil => simp [hal] at hargsLen1
                        | cons a1 as1 =>
                          cases as1 with
                          | nil =>
                            simp only [hal, UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, Option.some.injEq] at hg
                            subst hg; rfl
                          | cons _ _ => simp [hal] at hargsLen1
                      have hndApp : W.node e = some (.App head a) := by
                        rw [hargsList] at hchain0
                        obtain ⟨e1', hnd1', hnil'⟩ := hchain0.uncons
                        rw [hnil'.nil_eq] at hnd1'
                        exact hnd1'
                      have hhfA : HasFree W a → HasFree W e := fun hf => .appR hndApp hf
                      obtain ⟨vw4, _, hs⟩ := bind_eq_ok hs
                      obtain ⟨be, _, hs⟩ := bind_eq_ok hs
                      obtain ⟨⟨r6, self5⟩, hinfA, hs⟩ := bind_eq_ok hs
                      obtain ⟨⟨self6, r7⟩, hs6, hs⟩ := bind_eq_ok hs
                      have hpE4 := hp34.inv.withEager (self4.eager || be)
                      have hEnvUs4 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.env env1) := by
                        rw [hp14.ghost.envOrigin hrep]; exact hEnvUs
                      obtain ⟨G5, hp5, hinfAOut⟩ := hc.infer hpE4.inv (hrep.mono hp14.ext)
                        (hp14.sameD ▸ hσBel) (hEnvUs4 Δ hoA) hinfA
                      have hp45 := hpE4.trans hp5
                      have hp15 := hp14.trans hp45
                      have huAOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ Gu2.handles env1 a) := by
                        rw [evalOrigin_mono_post hp14 hrep]; exact evalOrigin_subterm_usable hallow hhfA
                      have hmid :
                          ∃ G6, EnginePost W Gu2 Δ self4 self6 G6 ∧
                            match r7 with
                            | .Err f => FailureIn W G6 Δ self6 f
                            | .Ok false => True
                            | .Ok true =>
                              ∃ ta, ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
                                ConversionEvidence W G6.locals (evalOrigin W Δ G.handles env1 e) D ta := by
                        cases r6 with
                        | Err e6 =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs6)
                          exact ⟨G5, hp45, (by receipt)⟩
                        | Ok atV =>
                          obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hinfAOut
                          obtain ⟨⟨r8, self7⟩, hconv, hs6⟩ := bind_eq_ok hs6
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs6)
                          have huD5 : UsableBy (evalOrigin W Δ G.handles env1 e) (G5.handles.val val1) := by
                            rw [(hp34.trans hp45).ghost.valOrigin hDR]; exact huDO
                          have huTaO : UsableBy (evalOrigin W Δ G.handles env1 e) (G5.handles.val atV) :=
                            huTa.trans huAOrig
                          obtain ⟨G6, hp6, hconvOut⟩ := hc.conv_types hp5.inv
                            (hDR.mono (hp34.ext.trans hp45.ext)) htaR
                            (hp15.sameD ▸ hscD en.d.val hσBel) (hp15.sameD ▸ hscTa en.d.val hσBel)
                            (huD5 Δ hoA) (huTaO Δ hoA) hconv
                          refine ⟨G6, hp45.trans hp6, ?_⟩
                          cases r8 with
                          | Err _ => receipt
                          | Ok eqB =>
                            cases eqB with
                            | false => trivial
                            | true =>
                              have hjoinRef : ((G5.handles.val val1).join (G5.handles.val atV)).Refines
                                  (evalOrigin W Δ G.handles env1 e) := by
                                intro Δ' hΔ'
                                exact (LocalOrigin.join_allows_refines (huD5 Δ' hΔ') (huTaO Δ' hΔ')).1
                              exact ⟨ta, scopedEvidence_mono_origin huAOrig (scopedEv_mono_ghost hp6.ghost hevTa),
                                convTypes_to_ev hjoinRef (hconvOut rfl)⟩
                      obtain ⟨G6, hp46, hr7Out⟩ := hmid
                      have hp16 := hp14.trans hp46
                      have hpRest := hp46.inv.withEager self4.eager
                      have hp16R := hp16.trans hpRest
                      cases r7 with
                      | Err e7 =>
                        cases Result.ok_injective hs
                        exact .inr ⟨G6, .Err e7, { self6 with eager := self4.eager }, rfl, hp16R, (by receipt)⟩
                      | Ok eqB =>
                        cases eqB with
                        | false =>
                          obtain ⟨⟨r8, self7⟩, hinfA2, hs⟩ := bind_eq_ok hs
                          have hEnvUs6 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
                            rw [hp16R.ghost.envOrigin hrep]; exact hEnvUs
                          obtain ⟨G7, hp7, hinfA2Out⟩ := hc.infer hpRest.inv (hrep.mono hp16R.ext)
                            (hp16R.sameD ▸ hσBel) (hEnvUs6 Δ hoA) hinfA2
                          have hp17 := hp16R.trans hp7
                          cases r8 with
                          | Err e8 =>
                            cases Result.ok_injective hs
                            exact .inr ⟨G7, .Err e8, self7, rfl, hp17, (by receipt)⟩
                          | Ok atV2 =>
                            obtain ⟨ta2, hta2R, hscTa2, huTa2, -⟩ := hinfA2Out
                            obtain ⟨⟨v2, self8⟩, hpush, hs⟩ := bind_eq_ok hs
                            obtain ⟨⟨f8, self9⟩, hdiag, hs⟩ := bind_eq_ok hs
                            cases Result.ok_injective hs
                            have hDR7 := hDR.mono ((hp34.ext.trans hp46.ext).trans hp7.ext)
                            have huD7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G7.handles.val val1) := by
                              rw [((hp34.trans hp46).trans (hpRest.trans hp7)).ghost.valOrigin hDR]; exact huDO
                            have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G7.handles.env env1) := by
                              rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
                            obtain ⟨G8, hp8, hv2R, hGv2⟩ := Inv.of_push_lamType hp7.inv hDR7 (hrep.mono hp17.ext)
                              hpush huD7 hEnvUs7 (evalOrigin_hasFree_dep hhfBody)
                              (hp7.inv.world.binder_avoids (.inl hn1W)).2
                            have hp18 := hp17.trans hp8
                            have hDB : D.Below en.d.val := hscD en.d.val hσBel
                            refine .inr ⟨G8, .Err f8, self9, rfl, hp18.trans (EnginePost.of_diagnostic hp18.inv hdiag),
                              diagnostic_failureOK ?_ hdiag⟩
                            simp only [KindAt, TyAt]
                            refine ⟨ValAt.post hp8 ⟨D, hDR7, by rw [hp17.sameD]; exact hDB, huD7 Δ hoA⟩,
                              ValAt.post hp8 ⟨ta2, hta2R, by rw [hp17.sameD]; exact hscTa2 en.d.val hσBel,
                                huTa2 Δ (evalOrigin_allows_of_env (hEnvUs6 Δ hoA))⟩,
                              ⟨_, hv2R, by rw [hp18.sameD]; exact .lamType hDB hσBel, by rw [hGv2]; exact hoA⟩,
                              EnvAt.post hp18 ⟨σ, hrep, hσBel, hallow⟩, by rw [hndW]; rfl⟩
                        | true =>
                          obtain ⟨ta, htaEv, hconvEv⟩ := hr7Out
                          obtain ⟨⟨b1, self7⟩, hcl, hs⟩ := bind_eq_ok hs
                          obtain ⟨hp7, _, hclTrue⟩ := Inv.of_closed hpRest.inv hcl
                          have hp17 := hp16R.trans hp7
                          cases b1 with
                          | true =>
                            cases Result.ok_injective hs
                            obtain ⟨bt', hbt'R, hbtCl⟩ := hclTrue rfl
                            have hbtEq : bt' = bt := Reads.functional hbt'R (hbtR4.mono hp46.ext)
                            subst bt'
                            have hbtR7 : ReadsVal (EngineRd self7) val2 bt := hbtR4.mono (hp46.ext.trans hp7.ext)
                            have huBt7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.val val2) := by
                              rw [(hp46.trans (hpRest.trans hp7)).ghost.valOrigin hbtR4]; exact huBt
                            have hg16 : GhostExtends G1 G6 (EngineRd self1) :=
                              (hp2.ghost.trans hp3.ghost hp2.ext).trans (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)
                            have hg26 : LocalTable.Grows G2.locals G6.locals :=
                              (hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).locals
                            have hg36 : LocalTable.Grows G3.locals G6.locals :=
                              (hp34.ghost.trans hp46.ghost hp34.ext).locals
                            have hdtEv6 := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg16 hevDt)
                            have hbtEv6 := scopedEv_mono_ghost hp46.ghost hevBt
                            obtain ⟨info1, hsc1, hdtDer⟩ := hdtEv6
                            obtain ⟨info2, hsc2, hbtDer⟩ := hbtEv6
                            obtain ⟨info3, hsc3, htaDer⟩ := htaEv
                            have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
                            have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
                            subst h12; subst h23
                            refine .inr ⟨G6, .Ok val2, self7, rfl, hp17, bt, hbtR7,
                              fun k _ => hbtCl k, huBt7,
                              info1, hsc1, fun Δ' hcur hpar hsc hu hpa hΔ' => ?_⟩
                            have hdtD := hdtDer Δ' hcur hpar hsc hu hpa hΔ'
                            have hwhDt := Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
                            have hDD := Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
                            have hbtD := hbtDer Δ' hcur hpar hsc hu hpa hΔ'
                            have htaD := htaDer Δ' hcur hpar hsc hu hpa hΔ'
                            have hcv := hconvEv Δ' hcur hΔ'
                            rcases hcv with hcT | hcF
                            · exact .appFullLamClosed (dir := true) hndApp hn1W hdtD hwhDt hDD
                                (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel) hbtD htaD
                                (fun _ => hcT) (fun h => (nomatch h)) (hbtCl 0)
                            · exact .appFullLamClosed (dir := false) hndApp hn1W hdtD hwhDt hDD
                                (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel) hbtD htaD
                                (fun h => (nomatch h)) (fun _ => hcF) (hbtCl 0)
                          | false =>
                            obtain ⟨vw7, hvw7, hs⟩ := bind_eq_ok hs
                            obtain ⟨mb, hmb, hs⟩ := bind_eq_ok hs
                            by_cases h0 : (mb &&& 1#u64) = 0#u64
                            · have hneF : ((mb &&& 1#u64) != 0#u64) = false := by simp [h0]
                              simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs
                              have havoid := view_mask_zero_avoids hp7.inv hvw7 hmb h0
                              obtain ⟨⟨inner, self8⟩, hext, hs⟩ := bind_eq_ok hs
                              obtain ⟨⟨r8, self9⟩, hinfB, hs⟩ := bind_eq_ok hs
                              cases Result.ok_injective hs
                              have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
                                rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
                              obtain ⟨G8, hp8, hinnerRep, hGinner⟩ := Inv.of_extend hp7.inv
                                (hrep.mono hp17.ext) (.unused hp7.inv.extra.unused0.1)
                                (hEnvUs7 Δ hoA) (by rw [hp7.inv.extra.unused0.2]; trivial) hext
                              have hp18 := hp17.trans hp8
                              have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.env inner) :=
                                hGinner.trans (fun Δ' hΔ' => by
                                  rw [hp7.inv.extra.unused0.2]
                                  exact (LocalOrigin.join_allows_refines (b := .independent) (hEnvUs7 Δ' hΔ') trivial).1)
                              obtain ⟨G9, hp9, hinfBOut⟩ := hc.infer hp8.inv hinnerRep
                                (hp18.sameD ▸ CEnv.Below.push hσBel .unused) (hinnerUs Δ hoA) hinfB
                              have hp19 := hp18.trans hp9
                              refine .inr ⟨G9, r8, self9, rfl, hp19, ?_⟩
                              cases r8 with
                              | Err _ => receipt
                              | Ok outV =>
                                obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
                                have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                                    (evalOrigin W Δ G8.handles inner hp.b) := by
                                  by_cases hf : HasFree W hp.b
                                  · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]
                                    exact LocalOrigin.Refines.refl _
                                  · rw [evalOrigin_no_free hf]; exact hinnerUs
                                have hg69 : GhostExtends G6 G9 (EngineRd self6) :=
                                  (hpRest.ghost.trans hp7.ghost hpRest.ext).trans
                                    (hp8.ghost.trans hp9.ghost hp8.ext) (hpRest.ext.trans hp7.ext)
                                have hg19 : GhostExtends G1 G9 (EngineRd self1) :=
                                  ((hp2.ghost.trans hp3.ghost hp2.ext).trans
                                    (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)).trans
                                    hg69 ((hp2.ext.trans hp3.ext).trans (hp34.ext.trans hp46.ext))
                                have hg29 : LocalTable.Grows G2.locals G9.locals :=
                                  ((hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).trans
                                    hg69 (hp3.ext.trans (hp34.ext.trans hp46.ext))).locals
                                have hg39 : LocalTable.Grows G3.locals G9.locals :=
                                  ((hp34.ghost.trans hp46.ghost hp34.ext).trans
                                    hg69 (hp34.ext.trans hp46.ext)).locals
                                have hdtEv9 := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg19 hevDt)
                                have hbtEv9 := scopedEv_mono_ghost (hp46.ghost.trans hg69 hp46.ext) hevBt
                                have htaEv9 := scopedEv_mono_ghost hg69 htaEv
                                obtain ⟨info1, hsc1, hdtDer⟩ := hdtEv9
                                obtain ⟨info2, hsc2, hbtDer⟩ := hbtEv9
                                obtain ⟨info3, hsc3, htaDer⟩ := htaEv9
                                have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
                                have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
                                subst h12; subst h23
                                refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk .unused),
                                  huτ.trans huBOrig, info1, hsc1, fun Δ' hcur hpar hsc hu hpa hΔ' => ?_⟩
                                have hdtD := hdtDer Δ' hcur hpar hsc hu hpa hΔ'
                                have hwhDt := Evidence.mono_locals hg29 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
                                have hDD := Evidence.mono_locals hg39 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
                                have hbtD := hbtDer Δ' hcur hpar hsc hu hpa hΔ'
                                have hlam : Derives W Δ' (.infer .full σ head (.lamType D σ hp.b)) :=
                                  .lamFull hn1W hdtD hwhDt hDD (hp13.sameD ▸ hσBel)
                                    (hp13.sameD ▸ hscD en.d.val hσBel) hbtD ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
                                have htaD := htaDer Δ' hcur hpar hsc hu hpa hΔ'
                                have hcv := ConversionEvidence.mono_locals hg69.locals hconvEv Δ' hcur hΔ'
                                have hinst : Derives W Δ' (.inst (.lamType D σ hp.b) .unused τ) :=
                                  .instLamType (hevτ Δ' hcur (huBOrig Δ' hΔ'))
                                rcases hcv with hcT | hcF
                                · exact .appFullAvoids (dir := true) hndApp hlam .whnfRefl trivial
                                    .domLamType htaD (fun _ => hcT) (fun h => (nomatch h)) havoid hinst
                                · exact .appFullAvoids (dir := false) hndApp hlam .whnfRefl trivial
                                    .domLamType htaD (fun h => (nomatch h)) (fun _ => hcF) havoid hinst
                            · have hneT : ((mb &&& 1#u64) != 0#u64) = true := by simp [h0]
                              simp only [hneT, ↓reduceIte] at hs
                              obtain ⟨⟨r8, self8⟩, hevA, hs⟩ := bind_eq_ok hs
                              have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
                                rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
                              obtain ⟨G8, hp8, hevAOut⟩ := hc.eval hp7.inv (hrep.mono hp17.ext)
                                (hp17.sameD ▸ hσBel) (hEnvUs7 Δ hoA) hevA
                              have hp18 := hp17.trans hp8
                              cases r8 with
                              | Err e8 =>
                                cases Result.ok_injective hs
                                exact .inr ⟨G8, .Err e8, self8, rfl, hp18, (by receipt)⟩
                              | Ok val4 =>
                                obtain ⟨A, hAR, hscA, huA, hevAEv⟩ := hevAOut
                                obtain ⟨⟨inner, self9⟩, hext, hs⟩ := bind_eq_ok hs
                                obtain ⟨⟨r9, self10⟩, hinfB, hs⟩ := bind_eq_ok hs
                                cases Result.ok_injective hs
                                have huAOrig8 : UsableBy (evalOrigin W Δ G.handles env1 e)
                                    (evalOrigin W Δ G8.handles env1 a) := by
                                  rw [evalOrigin_mono_post hp18 hrep]; exact evalOrigin_subterm_usable hallow hhfA
                                have huAO : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.val val4) :=
                                  huA.trans huAOrig8
                                have hEnvUs8 : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.env env1) := by
                                  rw [hp18.ghost.envOrigin hrep]; exact hEnvUs
                                obtain ⟨G9, hp9, hinnerRep, hGinner⟩ := Inv.of_extend hp8.inv
                                  (hrep.mono hp18.ext) hAR (hEnvUs8 Δ hoA) (huAO Δ hoA) hext
                                have hp19 := hp18.trans hp9
                                have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G9.handles.env inner) :=
                                  hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs8 Δ' hΔ') (huAO Δ' hΔ')).1)
                                obtain ⟨G10, hp10, hinfBOut⟩ := hc.infer hp9.inv hinnerRep
                                  (hp19.sameD ▸ CEnv.Below.push hσBel (hscA en.d.val hσBel))
                                  (hinnerUs Δ hoA) hinfB
                                have hp110 := hp19.trans hp10
                                refine .inr ⟨G10, r9, self10, rfl, hp110, ?_⟩
                                cases r9 with
                                | Err _ => receipt
                                | Ok outV =>
                                  obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
                                  have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                                      (evalOrigin W Δ G9.handles inner hp.b) := by
                                    by_cases hf : HasFree W hp.b
                                    · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]
                                      exact LocalOrigin.Refines.refl _
                                    · rw [evalOrigin_no_free hf]; exact hinnerUs
                                  have hg610 : GhostExtends G6 G10 (EngineRd self6) :=
                                    (hpRest.ghost.trans hp7.ghost hpRest.ext).trans
                                      ((hp8.ghost.trans hp9.ghost hp8.ext).trans hp10.ghost (hp8.ext.trans hp9.ext))
                                      (hpRest.ext.trans hp7.ext)
                                  have hg110 : GhostExtends G1 G10 (EngineRd self1) :=
                                    ((hp2.ghost.trans hp3.ghost hp2.ext).trans
                                      (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)).trans
                                      hg610 ((hp2.ext.trans hp3.ext).trans (hp34.ext.trans hp46.ext))
                                  have hg210 : LocalTable.Grows G2.locals G10.locals :=
                                    ((hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).trans
                                      hg610 (hp3.ext.trans (hp34.ext.trans hp46.ext))).locals
                                  have hg310 : LocalTable.Grows G3.locals G10.locals :=
                                    ((hp34.ghost.trans hp46.ghost hp34.ext).trans
                                      hg610 (hp34.ext.trans hp46.ext)).locals
                                  have hg810 : LocalTable.Grows G8.locals G10.locals :=
                                    (hp9.ghost.trans hp10.ghost hp9.ext).locals
                                  have hdtEv10 := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg110 hevDt)
                                  have hbtEv10 := scopedEv_mono_ghost (hp46.ghost.trans hg610 hp46.ext) hevBt
                                  have htaEv10 := scopedEv_mono_ghost hg610 htaEv
                                  obtain ⟨info1, hsc1, hdtDer⟩ := hdtEv10
                                  obtain ⟨info2, hsc2, hbtDer⟩ := hbtEv10
                                  obtain ⟨info3, hsc3, htaDer⟩ := htaEv10
                                  have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
                                  have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
                                  subst h12; subst h23
                                  refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscA k hk)),
                                    huτ.trans huBOrig, info1, hsc1, fun Δ' hcur hpar hsc hu hpa hΔ' => ?_⟩
                                  have hdtD := hdtDer Δ' hcur hpar hsc hu hpa hΔ'
                                  have hwhDt := Evidence.mono_locals hg210 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
                                  have hDD := Evidence.mono_locals hg310 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
                                  have hbtD := hbtDer Δ' hcur hpar hsc hu hpa hΔ'
                                  have hlam : Derives W Δ' (.infer .full σ head (.lamType D σ hp.b)) :=
                                    .lamFull hn1W hdtD hwhDt hDD (hp13.sameD ▸ hσBel)
                                      (hp13.sameD ▸ hscD en.d.val hσBel) hbtD ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
                                  have htaD := htaDer Δ' hcur hpar hsc hu hpa hΔ'
                                  have hcv := ConversionEvidence.mono_locals hg610.locals hconvEv Δ' hcur hΔ'
                                  have hAE := Evidence.mono_locals hg810 (evidence_mono_origin huAOrig8 hevAEv) Δ' hcur hΔ'
                                  have hinst : Derives W Δ' (.inst (.lamType D σ hp.b) A τ) :=
                                    .instLamType (hevτ Δ' hcur (huBOrig Δ' hΔ'))
                                  rcases hcv with hcT | hcF
                                  · exact .appFullUses (dir := true) hndApp hlam .whnfRefl trivial
                                      .domLamType htaD (fun _ => hcT) (fun h => (nomatch h)) hAE hinst
                                  · exact .appFullUses (dir := false) hndApp hlam .whnfRefl trivial
                                      .domLamType htaD (fun h => (nomatch h)) (fun _ => hcF) hAE hinst
          · cases Result.ok_injective hs
            exact .inl ⟨G, en, head, hp, args, env1, Slice.len args, σ, head, rfl,
              EnginePost.refl hinv, hrep, hpkHead, fun _ h => h, hEnvUs, by simp [Slice.len],
              htakeAllT.symm ▸ hchain0, hhfHead0, htakeAllT.symm ▸ hhfArgs0', rfl, rfl, rfl⟩
      rcases hsSpec with ⟨G1, e1, head1, hpn1, args1, head_env, args_len1, σ_h, eHead, rfl,
          hp1, hrepH, hpkH1, hσHBel, hHUs, hlenH1, hch1, hhf1, hhfA1, hbr1⟩ |
          ⟨G1, rOut, enOut, rfl, hp1, hOut⟩
      · obtain ⟨⟨r1, self1⟩, hinfH, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G2, hp2, hinfHOut⟩ := hc.infer hp1.inv hrepH (hp1.sameD ▸ hσHBel en.d.val hσBel)
          (hHUs Δ hoA) hinfH
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1' =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G2, hp12, (by receipt)⟩
        | Ok headTyV =>
          obtain ⟨T0, hT0R, hscT0, huT0, hevT0⟩ := hinfHOut
          obtain ⟨s1, hloop1, hcall⟩ := bind_eq_ok hcall
          have hsl : (Slice.len args1).val = args_len1.val := by simp [Slice.len, hlenH1]
          have hEnv2Eq : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
            evalOrigin_mono_post hp12 hrep
          have hEnv2Allow : (G2.handles.env env1).Allows Δ := by
            rw [hp12.ghost.envOrigin hrep]; exact hallow
          have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles head_env head1) := by
            by_cases hf : HasFree W head1
            · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhf1 hf)]; exact LocalOrigin.Refines.refl _
            · rw [evalOrigin_no_free hf]; exact hHUs
          have huT0O : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val headTyV) :=
            huT0.trans huHOrig
          have hrec1 := hc.infer_compound_loop1 hp2.inv (hrep.mono hp12.ext)
            (hp12.sameD ▸ hσBel) hEnv2Allow (by rw [hndE]; rfl) (by rw [hsl, hlenH1])
            (by rw [hsl]; exact hch1) (by rw [hsl]; exact hhfA1)
            (.val hT0R) (fun k hk => hscT0 k (hσHBel k hk))
            (by rw [tyOrigin, hEnv2Eq]; exact huT0O) (by rw [tyAllows]; exact huT0O Δ hoA) hloop1
          cases s1 with
          | inl p | inr p =>
            rcases p with ⟨rOut, enOut⟩
            obtain ⟨hrEq, henEq⟩ := Prod.mk.inj (Result.ok_injective hcall)
            subst rOut; subst enOut
            dsimp only at hrec1
            obtain ⟨G3, hp3, hrec1Out⟩ := hrec1
            have hp13 := hp12.trans hp3
            refine ⟨G3, hp13, ?_⟩
            cases r with
            | Err _ => receipt
            | Ok outV =>
              obtain ⟨τ, T0', houtR, hscτ, huτ, htyEv0, himp⟩ := hrec1Out
              change T0' = T0 at htyEv0
              subst T0'
              rw [hEnv2Eq] at huτ himp
              refine ⟨τ, houtR, hscτ, huτ, ?_⟩
              cases check1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hevT0 hbr1 himp ⊢
                intro Δ' hcur hΔ'
                have hExt13 : LocalsExtends (G1.locals Δ'.context) Δ'.locals := fun j l hl => by
                  rw [hcur j]; exact (hp2.ghost.trans hp3.ghost hp2.ext).locals Δ'.context j l hl
                have hhd := Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huHOrig hevT0) Δ' hcur hΔ'
                exact himp Δ' hcur hΔ' (hbr1 Δ' T0 hExt13 hΔ' hhd)
              | true =>
                simp only [↓reduceIte] at hevT0 hbr1 himp ⊢
                obtain ⟨rfl, rfl, rfl⟩ := hbr1
                obtain ⟨info1, hsc1, himp1⟩ := himp
                obtain ⟨info2, hsc2, hhdDer⟩ := scopedEvidence_mono_origin huHOrig (scopedEv_mono_ghost hp3.ghost hevT0)
                have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans hsc1)
                subst hinfoEq
                exact ⟨info2, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' =>
                  himp1 Δ' hcur hp hsc hu hpa hΔ' (hhdDer Δ' hcur hp hsc hu hpa hΔ')⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, hOut⟩
  | Lam =>
    simp only [hk] at hcall
    obtain ⟨⟨dom, body⟩, hbin, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.binary at hbin
    obtain ⟨hda, hdb⟩ := Prod.mk.inj (Result.ok_injective hbin)
    have hndW : W.node e = some (.Lam dom body) := by rw [← hda, ← hdb]; exact hL hk ▸ hndW
    simp only [Aeneas.Std.uncurry_apply_pair] at hcall
    have hhfDom : HasFree W dom → HasFree W e := fun hf => .lamD hndW hf
    have hhfBody : HasFree W body → HasFree W e := fun hf => .lamB hndW hf
    have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
      evalOrigin_subterm_usable hallow hhfDom
    obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
    have hsSpec :
        (∃ G1 self1, s = .inl (self1, dom, body) ∧ EnginePost W G Δ en self1 G1 ∧
          (check1 = true → ∃ dt u,
            ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ dom dt) ∧
            Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf dt (.sort u)))) ∨
        (∃ G1 rErr self1, s = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
          ∃ err, rErr = .Err err ∧ FailureIn W G1 Δ self1 err) := by
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        cases Result.ok_injective hs
        exact .inl ⟨G, en, rfl, EnginePost.refl hinv, fun hc0 => (nomatch hc0)⟩
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨⟨r0, self1⟩, hinfDom, hs⟩ := bind_eq_ok hs
        obtain ⟨G1, hp1, hinfDomOut⟩ := hc.infer hinv hrep hσBel hallow hinfDom
        cases r0 with
        | Err e0 =>
          cases Result.ok_injective hs
          exact .inr ⟨G1, .Err e0, self1, rfl, hp1, e0, rfl, by receipt⟩
        | Ok domTyV =>
          obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
          have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
            huDt.trans huDomOrig
          obtain ⟨⟨r1, self2⟩, hssl, hs⟩ := bind_eq_ok hs
          obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
            (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA)
            (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevDt) hssl
          have hp12 := hp1.trans hp2
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs
            exact .inr ⟨G2, .Err e1, self2, rfl, hp12, e1, rfl, by receipt⟩
          | Ok _ =>
            cases Result.ok_injective hs
            obtain ⟨u, _, hevWh⟩ := hsslOut
            exact .inl ⟨G2, self2, rfl, hp12, fun _ =>
              ⟨dt, u, scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hp2.ghost hevDt),
                evidence_mono_origin huDtO hevWh⟩⟩
    rcases hsSpec with ⟨G1, self1, rfl, hp1, hdomChk⟩ | ⟨G1, rErr, self1, rfl, hp1, err, rfl, hf_hp1⟩
    · obtain ⟨⟨r0, self2⟩, hevDom, hcall⟩ := bind_eq_ok hcall
      have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
        rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G2, hp2, hevDomOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
        (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevDom
      have hp12 := hp1.trans hp2
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok valD =>
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
        have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 dom) := by
          rw [evalOrigin_mono_post hp12 hrep]; exact huDomOrig
        have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val valD) := huD.trans huDOrig
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
          obtain ⟨⟨v1, self3⟩, hpush, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
            rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
          obtain ⟨G3, hp3, hv1R, hGv1⟩ := Inv.of_push_lamType hp2.inv hDR (hrep.mono hp12.ext)
            hpush huDO hEnvUs2 (evalOrigin_hasFree_dep hhfBody) (hp2.inv.world.binder_avoids (.inl hndW)).2
          refine ⟨G3, hp12.trans hp3, .lamType D σ body, hv1R,
            fun k hk => .lamType (hscD k hk) hk, by rw [hGv1]; exact LocalOrigin.Refines.refl _, ?_⟩
          intro Δ' hcur hΔ'
          exact .lamIO hndW (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
            ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
        | true =>
          simp only [↓reduceIte] at hcall ⊢
          obtain ⟨⟨r3, self3⟩, hund, hcall⟩ := bind_eq_ok hcall
          obtain ⟨bErr, hbErr, hcall⟩ := bind_eq_ok hcall
          have hdomV : ValAt G2 Δ (EngineRd self2) self2.d _ :=
            ⟨D, hDR, by rw [hp12.sameD]; exact hscD en.d.val hσBel, huDO Δ hoA⟩
          obtain ⟨Gu1, enu1, x, d1, ru0, enu2, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
            under_spec hp2.inv hDR hund
          have hp1u1 := hp12.trans hpu1
          have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
            rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
          have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
            rw [hGx]; exact huDO
          have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hσBel
          have hxBelu1 : (CVal.rigidVar self2.d.val D).Below d1.val :=
            .neutral (.rigid (by rw [hd1Val]; omega)
              (CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) (hscD en.d.val hσBel)))
              (fun _ hm => nomatch hm)
          obtain ⟨Gu2, hpu2, hcuOut⟩ := hc.infer_compound_c1 hinvu1 (hrep.mono hp1u1.ext) hxR
            hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) hcallu
          obtain ⟨hp23, _, hr3Eq⟩ := hcloseu Gu2 hpu2
          have hp13 := hp12.trans hp23
          cases ru0 with
          | Err _ =>
            obtain ⟨_, hr3Eq', hbf⟩ := hr3Eq
            rw [hr3Eq'] at hbErr
            unfold core.result.Result.is_err at hbErr
            cases Result.ok_injective hbErr
            simp only [↓reduceIte] at hcall
            obtain ⟨⟨f5, self5⟩, hsb, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            have hdomVu := by
              have h4 := ValAt.post hpu1 hdomV
              rw [hpu1.sameD] at h4
              exact ValAt.mono hpu2.ext hpu2.ghost h4
            have hf4 : FailureIn W Gu2 Δ self3 () :=
              binder_failure_failureIn (en := { enu2 with d := self2.d }) (u0 := ())
                (FailureIn.of_rd_failure (en := enu2) (u := ()) (u' := ()) rfl rfl hcuOut) hdomVu hbf
            exact ⟨Gu2, hp13.trans (EnginePost.of_source_binder hp13.inv hsb), source_binder_failureIn hf4 hsb⟩
          | Ok _ =>
            rw [hr3Eq] at hbErr
            unfold core.result.Result.is_err at hbErr
            cases Result.ok_injective hbErr
            simp only [Bool.false_eq_true, ↓reduceIte] at hcall
            obtain ⟨bt, _, _, _, hevBt⟩ := hcuOut
            obtain ⟨⟨v1, self4⟩, hpush, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            have huD3 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.val valD) := by
              rw [hp23.ghost.valOrigin hDR]; exact huDO
            have hEnvUs3 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.env env1) := by
              rw [hp13.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_push_lamType hp23.inv (hDR.mono hp23.ext)
              (hrep.mono hp13.ext) hpush huD3 hEnvUs3 (evalOrigin_hasFree_dep hhfBody)
              (hp23.inv.world.binder_avoids (.inl hndW)).2
            have hp14 := hp13.trans hp4
            obtain ⟨dt, u, hdtEv, hwhDt⟩ := hdomChk rfl
            have hg14 : GhostExtends G1 G4 (EngineRd self1) :=
              (hp2.ghost.trans hp23.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp23.ext)
            have hg24 : LocalTable.Grows G2.locals G4.locals :=
              (hp23.ghost.trans hp4.ghost hp23.ext).locals
            obtain ⟨info1, hsc1, hdtDer⟩ := scopedEv_mono_ghost hg14 hdtEv
            obtain ⟨info2, hsc2, hbtDer⟩ := scopedEv_mono_ghost hp4.ghost hevBt
            have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
            subst h12
            refine ⟨G4, hp14, .lamType D σ body, hv1R, fun k hk => .lamType (hscD k hk) hk,
              by rw [hGv1]; exact LocalOrigin.Refines.refl _,
              info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
            exact .lamFull hndW (hdtDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hwhDt Δ' hcur hΔ')
              (Evidence.mono_locals hg24 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
              (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val hσBel)
              (hbtDer Δ' hcur hp hsc hu hpa hΔ') ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, (by receipt)⟩
  | Pi =>
    simp only [hk] at hcall
    obtain ⟨⟨dom, body⟩, hbin, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.binary at hbin
    obtain ⟨hda, hdb⟩ := Prod.mk.inj (Result.ok_injective hbin)
    have hndW : W.node e = some (.Pi dom body) := by rw [← hda, ← hdb]; exact hP hk ▸ hndW
    simp only [Aeneas.Std.uncurry_apply_pair] at hcall
    have hhfDom : HasFree W dom → HasFree W e := fun hf => .piD hndW hf
    have hhfBody : HasFree W body → HasFree W e := fun hf => .piB hndW hf
    have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
      evalOrigin_subterm_usable hallow hhfDom
    obtain ⟨⟨r0, self1⟩, hinfDom, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hinfDomOut⟩ := hc.infer hinv hrep hσBel hallow hinfDom
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok domTyV =>
      obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
      have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
        huDt.trans huDomOrig
      obtain ⟨⟨r1, self2⟩, hssl, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
        (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA)
        (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevDt) hssl
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok l1 =>
        obtain ⟨u1, hl1R, hevWhDt⟩ := hsslOut
        obtain ⟨⟨r2, self3⟩, hevDom, hcall⟩ := bind_eq_ok hcall
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G3, hp3, hevDomOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
          (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevDom
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err e2 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G3, hp13, (by receipt)⟩
        | Ok val2 =>
          obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
          have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 dom) := by
            rw [evalOrigin_mono_post hp13 hrep]; exact huDomOrig
          have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val2) :=
            huD.trans huDOrig
          obtain ⟨⟨r3, self4⟩, hund, hcall⟩ := bind_eq_ok hcall
          have hdomV : ValAt G3 Δ (EngineRd self3) self3.d _ :=
            ⟨D, hDR, by rw [hp13.sameD]; exact hscD en.d.val hσBel, huDO Δ hoA⟩
          obtain ⟨Gu1, enu1, x, d1, ru0, enu2, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
            under_spec hp3.inv hDR hund
          have hp1u1 := hp13.trans hpu1
          have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
            rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
          have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
            rw [hGx]; exact huDO
          have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
          have hxBelu1 : (CVal.rigidVar self3.d.val D).Below d1.val :=
            .neutral (.rigid (by rw [hd1Val]; omega)
              (CVal.Below.mono (by rw [hd1Val, hp13.sameD]; omega) (hscD en.d.val hσBel)))
              (fun _ hm => nomatch hm)
          obtain ⟨Gu2, hpu2, hcuOut⟩ := hc.infer_compound_c2 hinvu1 (hrep.mono hp1u1.ext) hxR
            hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) hcallu
          obtain ⟨hp34, hRd4, hr3Eq⟩ := hcloseu Gu2 hpu2
          have hp14 := hp13.trans hp34
          cases ru0 with
          | Err _ =>
            obtain ⟨_, hr3Eq', hbf⟩ := hr3Eq
            rw [hr3Eq'] at hcall
            obtain ⟨⟨f5, self5⟩, hsb, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            have hdomVu := by
              have h4 := ValAt.post hpu1 hdomV
              rw [hpu1.sameD] at h4
              exact ValAt.mono hpu2.ext hpu2.ghost h4
            have hf4 : FailureIn W Gu2 Δ self4 () :=
              binder_failure_failureIn (en := { enu2 with d := self3.d }) (u0 := ())
                (FailureIn.of_rd_failure (en := enu2) (u := ()) (u' := ()) rfl rfl hcuOut) hdomVu hbf
            exact ⟨Gu2, hp14.trans (EnginePost.of_source_binder hp14.inv hsb), source_binder_failureIn hf4 hsb⟩
          | Ok l2 =>
            rw [hr3Eq] at hcall
            obtain ⟨u2, bt, hl2R, hevBt, hevWhBt⟩ := hcuOut
            have hl2R4 : (EngineRd self4).LvlReads l2 u2 := hRd4.symm ▸ hl2R
            have hl1R4 : (EngineRd self4).LvlReads l1 u1 := (hp3.ext.trans hp34.ext).lvl hl1R
            obtain ⟨⟨l3, u'⟩, himax, hcall⟩ := bind_eq_ok hcall
            obtain ⟨⟨v1, self5⟩, hsort, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            obtain ⟨hp5, hl3R⟩ := Inv.of_univ_imax hp34.inv hl1R4 hl2R4 himax
            obtain ⟨G6, hp6, hv1R, hGv1⟩ := Inv.of_sort hp5.inv hl3R hsort
            have hp46 := hp5.trans hp6
            have hp16 := hp14.trans hp46
            have hg16 : GhostExtends G1 G6 (EngineRd self1) :=
              (hp2.ghost.trans hp3.ghost hp2.ext).trans
                (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)
            have hg26 : LocalTable.Grows G2.locals G6.locals :=
              (hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).locals
            have hg36 : LocalTable.Grows G3.locals G6.locals :=
              (hp34.ghost.trans hp46.ghost hp34.ext).locals
            refine ⟨G6, hp16, .sort (u1.imax u2), hv1R, fun _ _ => .sort,
              by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
            cases check1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hevDt hevBt ⊢
              intro Δ' hcur hΔ'
              exact .inferPi hndW
                (Evidence.mono_locals hg16.locals (evidence_mono_origin huDomOrig hevDt) Δ' hcur hΔ')
                (Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ')
                (Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
                (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel)
                (Evidence.mono_locals hp46.ghost.locals hevBt Δ' hcur hΔ')
                (Evidence.mono_locals hp46.ghost.locals hevWhBt Δ' hcur hΔ')
            | true =>
              simp only [↓reduceIte] at hevDt hevBt ⊢
              obtain ⟨info1, hsc1, hdtDer⟩ := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg16 hevDt)
              obtain ⟨info2, hsc2, hbtDer⟩ := scopedEv_mono_ghost hp46.ghost hevBt
              have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
              subst h12
              exact ⟨info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' =>
                .inferPi hndW
                  (hdtDer Δ' hcur hp hsc hu hpa hΔ')
                  (Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ')
                  (Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
                  (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel)
                  (hbtDer Δ' hcur hp hsc hu hpa hΔ')
                  (Evidence.mono_locals hp46.ghost.locals hevWhBt Δ' hcur hΔ')⟩
  | Let =>
    simp only [hk] at hcall
    obtain ⟨v0, b0, hn0, hextra0⟩ := hLet hk
    obtain ⟨ty, hty, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.unary at hty
    obtain ⟨vwL, hvwL, hcall⟩ := bind_eq_ok hcall
    have hvwEq : vwL = vw := Result.ok_injective (hvwL.symm.trans hvw)
    subst vwL
    obtain ⟨ix, hix, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.extra_index at hix
    obtain ⟨arr, harr, hcall⟩ := bind_eq_ok hcall
    obtain ⟨value, hval, hcall⟩ := bind_eq_ok hcall
    obtain ⟨body, hbody, hcall⟩ := bind_eq_ok hcall
    have harr' : nbe.View.impl.extra vw p.b = ok arr := by
      rw [Result.ok_injective hix]; exact harr
    obtain ⟨hv0, hb0⟩ := hextra0 arr harr'
    have hvalEq : value = v0 := Option.some.inj ((array_index_usize_get_inf hval).symm.trans hv0)
    have hbodyEq : body = b0 := Option.some.inj ((array_index_usize_get_inf hbody).symm.trans hb0)
    subst hvalEq; subst hbodyEq
    have hndW : W.node e = some (.Let ty value body) := by
      rw [← Result.ok_injective hty]; rw [hndW, hn0]
    have hhfTy : HasFree W ty → HasFree W e := fun hf => .letT hndW hf
    have hhfVal : HasFree W value → HasFree W e := fun hf => .letV hndW hf
    have hhfBody : HasFree W body → HasFree W e := fun hf => .letB hndW hf
    have huTyOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 ty) :=
      evalOrigin_subterm_usable hallow hhfTy
    have huValOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 value) :=
      evalOrigin_subterm_usable hallow hhfVal
    obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
    have hsSpec :
        (∃ G1 self1, s = .inl (self1, value, body) ∧ EnginePost W G Δ en self1 G1 ∧
          (check1 = true → ∃ tt u vt tv,
            ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ ty tt) ∧
            Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf tt (.sort u)) ∧
            ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ value vt) ∧
            Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.eval σ ty tv) ∧
            ConversionEvidence W G1.locals (evalOrigin W Δ G.handles env1 e) tv vt)) ∨
        (∃ G1 rErr self1, s = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
          ∃ err, rErr = .Err err ∧ FailureIn W G1 Δ self1 err) := by
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        cases Result.ok_injective hs
        exact .inl ⟨G, en, rfl, EnginePost.refl hinv, fun hc0 => (nomatch hc0)⟩
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨⟨r0, self1⟩, hinfTy, hs⟩ := bind_eq_ok hs
        obtain ⟨G1, hp1, hinfTyOut⟩ := hc.infer hinv hrep hσBel hallow hinfTy
        cases r0 with
        | Err e0 =>
          cases Result.ok_injective hs
          exact .inr ⟨G1, .Err e0, self1, rfl, hp1, e0, rfl, by receipt⟩
        | Ok ttV =>
          obtain ⟨tt, httR, hscTt, huTt, hevTt⟩ := hinfTyOut
          have huTtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val ttV) :=
            huTt.trans huTyOrig
          obtain ⟨⟨r1, self2⟩, hssl, hs⟩ := bind_eq_ok hs
          obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv httR
            (hp1.sameD ▸ hscTt en.d.val hσBel) (huTtO Δ hoA)
            (EnvAt.post hp1 ⟨σ, hrep, hσBel, hallow⟩) (infer_out_node (evalOrigin_allows_of_env hallow) hevTt) hssl
          have hp12 := hp1.trans hp2
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs
            exact .inr ⟨G2, .Err e1, self2, rfl, hp12, e1, rfl, by receipt⟩
          | Ok _ =>
            obtain ⟨u, _, hevWhTt⟩ := hsslOut
            obtain ⟨⟨r2, self3⟩, hinfVal, hs⟩ := bind_eq_ok hs
            have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
              rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G3, hp3, hinfValOut⟩ := hc.infer hp2.inv (hrep.mono hp12.ext)
              (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hinfVal
            have hp13 := hp12.trans hp3
            cases r2 with
            | Err e2 =>
              cases Result.ok_injective hs
              exact .inr ⟨G3, .Err e2, self3, rfl, hp13, e2, rfl, by receipt⟩
            | Ok vtV =>
              obtain ⟨vt, hvtR, hscVt, huVt, hevVt⟩ := hinfValOut
              have huValOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 value) := by
                rw [evalOrigin_mono_post hp12 hrep]; exact huValOrig
              have huVtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val vtV) :=
                huVt.trans huValOrig2
              obtain ⟨⟨r3, self4⟩, hevTy, hs⟩ := bind_eq_ok hs
              have hEnvUs3 : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env env1) := by
                rw [hp13.ghost.envOrigin hrep]; exact hEnvUs
              obtain ⟨G4, hp4, hevTyOut⟩ := hc.eval hp3.inv (hrep.mono hp13.ext)
                (hp13.sameD ▸ hσBel) (hEnvUs3 Δ hoA) hevTy
              have hp14 := hp13.trans hp4
              cases r3 with
              | Err e3 =>
                cases Result.ok_injective hs
                exact .inr ⟨G4, .Err e3, self4, rfl, hp14, e3, rfl, by receipt⟩
              | Ok tvV =>
                obtain ⟨tv, htvR, hscTv, huTv, hevTv⟩ := hevTyOut
                have huTyOrig4 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G4.handles env1 ty) := by
                  rw [evalOrigin_mono_post hp14 hrep]; exact huTyOrig
                have huTvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G4.handles.val tvV) :=
                  huTv.trans huTyOrig4
                have huVt4 : UsableBy (evalOrigin W Δ G.handles env1 e) (G4.handles.val vtV) := by
                  rw [hp4.ghost.valOrigin hvtR]; exact huVtO
                obtain ⟨⟨r4, self5⟩, hconv, hs⟩ := bind_eq_ok hs
                obtain ⟨G5, hp5, hconvOut⟩ := hc.conv_types hp4.inv htvR (hvtR.mono hp4.ext)
                  (hp14.sameD ▸ hscTv en.d.val hσBel) (hp14.sameD ▸ hscVt en.d.val hσBel)
                  (huTvO Δ hoA) (huVt4 Δ hoA) hconv
                have hp15 := hp14.trans hp5
                cases r4 with
                | Err e4 =>
                  cases Result.ok_injective hs
                  exact .inr ⟨G5, .Err e4, self5, rfl, hp15, e4, rfl, by receipt⟩
                | Ok eqB =>
                  cases eqB with
                  | false =>
                    obtain ⟨⟨f5, self6⟩, hdiag, hs⟩ := bind_eq_ok hs
                    cases Result.ok_injective hs
                    refine .inr ⟨G5, .Err f5, self6, rfl, hp15.trans (EnginePost.of_diagnostic hp15.inv hdiag),
                      f5, rfl, diagnostic_failureOK ?_ hdiag⟩
                    simp only [KindAt]
                    exact ⟨ValAt.post hp5 ⟨_, hvtR.mono hp4.ext, hp14.sameD ▸ hscVt en.d.val hσBel, huVt4 Δ hoA⟩,
                      ValAt.post hp5 ⟨_, htvR, hp14.sameD ▸ hscTv en.d.val hσBel, huTvO Δ hoA⟩⟩
                  | true =>
                    cases Result.ok_injective hs
                    have hg15 : GhostExtends G1 G5 (EngineRd self1) :=
                      ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).trans
                        hp5.ghost ((hp2.ext.trans hp3.ext).trans hp4.ext)
                    have hg25 : LocalTable.Grows G2.locals G5.locals :=
                      ((hp3.ghost.trans hp4.ghost hp3.ext).trans hp5.ghost (hp3.ext.trans hp4.ext)).locals
                    have hg35 : GhostExtends G3 G5 (EngineRd self3) :=
                      hp4.ghost.trans hp5.ghost hp4.ext
                    have hjoinRef : ((G4.handles.val tvV).join (G4.handles.val vtV)).Refines
                        (evalOrigin W Δ G.handles env1 e) := by
                      intro Δ' hΔ'
                      exact (LocalOrigin.join_allows_refines (huTvO Δ' hΔ') (huVt4 Δ' hΔ')).1
                    exact .inl ⟨G5, self5, rfl, hp15, fun _ =>
                      ⟨tt, u, vt, tv,
                        scopedEvidence_mono_origin huTyOrig (scopedEv_mono_ghost hg15 hevTt),
                        Evidence.mono_locals hg25 (evidence_mono_origin huTtO hevWhTt),
                        scopedEvidence_mono_origin huValOrig2 (scopedEv_mono_ghost hg35 hevVt),
                        Evidence.mono_locals hp5.ghost.locals (evidence_mono_origin huTyOrig4 hevTv),
                        convTypes_to_ev hjoinRef (hconvOut rfl)⟩⟩
    rcases hsSpec with ⟨G1, self1, rfl, hp1, hletChk⟩ | ⟨G1, rErr, self1, rfl, hp1, err, rfl, hf_hp1⟩
    · obtain ⟨⟨r0, self2⟩, hevVal, hcall⟩ := bind_eq_ok hcall
      have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
        rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G2, hp2, hevValOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
        (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevVal
      have hp12 := hp1.trans hp2
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok valV =>
        obtain ⟨xv, hxvR, hscXv, huXv, hevXv⟩ := hevValOut
        have huValOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 value) := by
          rw [evalOrigin_mono_post hp12 hrep]; exact huValOrig
        have huXvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val valV) :=
          huXv.trans huValOrig2
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨⟨inner, self3⟩, hext, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G3, hp3, hinnerRep, hGinner⟩ := Inv.of_extend hp2.inv (hrep.mono hp12.ext) hxvR
          (hEnvUs2 Δ hoA) (huXvO Δ hoA) hext
        have hp13 := hp12.trans hp3
        have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env inner) :=
          hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs2 Δ' hΔ') (huXvO Δ' hΔ')).1)
        obtain ⟨G4, hp4, hinfBOut⟩ := hc.infer hp3.inv hinnerRep
          (hp13.sameD ▸ CEnv.Below.push hσBel (hscXv en.d.val hσBel)) (hinnerUs Δ hoA) hcall
        have hp14 := hp13.trans hp4
        refine ⟨G4, hp14, ?_⟩
        cases r with
        | Err _ => receipt
        | Ok outV =>
          obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
          have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles inner body) := by
            by_cases hf : HasFree W body
            · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]; exact LocalOrigin.Refines.refl _
            · rw [evalOrigin_no_free hf]; exact hinnerUs
          have hg24 : LocalTable.Grows G2.locals G4.locals :=
            (hp3.ghost.trans hp4.ghost hp3.ext).locals
          refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscXv k hk)), huτ.trans huBOrig, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hevτ ⊢
            intro Δ' hcur hΔ'
            exact .letIO hndW
              (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
              (hevτ Δ' hcur (huBOrig Δ' hΔ'))
          | true =>
            simp only [↓reduceIte] at hevτ ⊢
            obtain ⟨tt, u, vt, tv, httEv, hwhTt, hvtEv, hevTv, hconvEv⟩ := hletChk rfl
            have hg14 : GhostExtends G1 G4 (EngineRd self1) :=
              (hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)
            obtain ⟨info1, hsc1, httDer⟩ := scopedEv_mono_ghost hg14 httEv
            obtain ⟨info2, hsc2, hvtDer⟩ := scopedEv_mono_ghost hg14 hvtEv
            obtain ⟨info3, hsc3, hbdDer⟩ := scopedEvidence_mono_origin huBOrig hevτ
            have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
            have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
            subst h12; subst h23
            refine ⟨info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
            have hcv := ConversionEvidence.mono_locals hg14.locals hconvEv Δ' hcur hΔ'
            rcases hcv with hcT | hcF
            · exact .letFull (dir := true) hndW
                (httDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg14.locals hwhTt Δ' hcur hΔ')
                (hvtDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg14.locals hevTv Δ' hcur hΔ')
                (fun _ => hcT) (fun h => (nomatch h))
                (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
                (hbdDer Δ' hcur hp hsc hu hpa hΔ')
            · exact .letFull (dir := false) hndW
                (httDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg14.locals hwhTt Δ' hcur hΔ')
                (hvtDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg14.locals hevTv Δ' hcur hΔ')
                (fun h => (nomatch h)) (fun _ => hcF)
                (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
                (hbdDer Δ' hcur hp hsc hu hpa hΔ')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, (by receipt)⟩
  | Proj =>
    simp only [hk] at hcall
    obtain ⟨tn0, idx0, hn0, hextra0⟩ := hPr hk
    obtain ⟨sTerm, hsT, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.unary at hsT
    obtain ⟨vwL, hvwL, hcall⟩ := bind_eq_ok hcall
    have hvwEq : vwL = vw := Result.ok_injective (hvwL.symm.trans hvw)
    subst vwL
    obtain ⟨ix, hix, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.extra_index at hix
    obtain ⟨arr, harr, hcall⟩ := bind_eq_ok hcall
    obtain ⟨n1, hn1i, hcall⟩ := bind_eq_ok hcall
    obtain ⟨idx, hidxi, hcall⟩ := bind_eq_ok hcall
    have harr' : nbe.View.impl.extra vw p.b = ok arr := by
      rw [Result.ok_injective hix]; exact harr
    obtain ⟨htn0, hidx0⟩ := hextra0 arr harr'
    have hn1Eq : n1 = tn0 := Option.some.inj ((array_index_usize_get_inf hn1i).symm.trans htn0)
    have hidxEq : idx = idx0 := Option.some.inj ((array_index_usize_get_inf hidxi).symm.trans hidx0)
    subst hn1Eq; subst hidxEq
    have hndW : W.node e = some (.Proj n1 idx sTerm) := by
      rw [← Result.ok_injective hsT]; rw [hndW, hn0]
    have hhfS : HasFree W sTerm → HasFree W e := fun hf => .proj hndW hf
    have huSOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 sTerm) :=
      evalOrigin_subterm_usable hallow hhfS
    obtain ⟨⟨r0, self1⟩, hinfS, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hinfSOut⟩ := hc.infer hinv hrep hσBel hallow hinfS
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok stV =>
      obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hinfSOut
      have huStO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val stV) :=
        huSt.trans huSOrig
      obtain ⟨⟨r1, self2⟩, hevS, hcall⟩ := bind_eq_ok hcall
      have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
        rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G2, hp2, hevSOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
        (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevS
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok svV =>
        obtain ⟨sv, hsvR, hscSv, huSv, hevSv⟩ := hevSOut
        have huSOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 sTerm) := by
          rw [evalOrigin_mono_post hp12 hrep]; exact huSOrig
        have huSvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val svV) :=
          huSv.trans huSOrig2
        have huSt2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val stV) := by
          rw [hp2.ghost.valOrigin hstR]; exact huStO
        obtain ⟨⟨r2, self3⟩, hproj, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G3, hp3, hprojOut⟩ := hc.projection_type hp2.inv hsvR (hstR.mono hp2.ext)
          (hp12.sameD ▸ hscSv en.d.val hσBel) (hp12.sameD ▸ hscSt en.d.val hσBel)
          (huSvO Δ hoA) (huSt2 Δ hoA) hproj
        have hp13 := hp12.trans hp3
        cases r2 with
        | Ok outV =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          obtain ⟨τ, houtR, hscτ, huτ, hevProj⟩ := hprojOut
          have hjoinRef : ((G2.handles.val svV).join (G2.handles.val stV)).Refines
              (evalOrigin W Δ G.handles env1 e) := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines (huSvO Δ' hΔ') (huSt2 Δ' hΔ')).1
          have hg13 : GhostExtends G1 G3 (EngineRd self1) := hp2.ghost.trans hp3.ghost hp2.ext
          refine ⟨G3, hp13, τ, houtR, fun k hk => hscτ k ⟨hscSv k hk, hscSt k hk⟩,
            huτ.trans hjoinRef, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hevSt hevProj ⊢
            intro Δ' hcur hΔ'
            exact .inferProj hndW
              (Evidence.mono_locals hg13.locals (evidence_mono_origin huSOrig hevSt) Δ' hcur hΔ')
              (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huSOrig2 hevSv) Δ' hcur hΔ')
              (hevProj Δ' hcur (hjoinRef Δ' hΔ'))
          | true =>
            simp only [↓reduceIte] at hevSt hevProj ⊢
            obtain ⟨info1, hsc1, hstDer⟩ := scopedEvidence_mono_origin huSOrig (scopedEv_mono_ghost hg13 hevSt)
            obtain ⟨info2, hsc2, hptDer⟩ := hevProj
            have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans hsc1)
            subst hinfoEq
            exact ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' =>
              .inferProj hndW
                (hstDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huSOrig2 hevSv) Δ' hcur hΔ')
                (hptDer Δ' hcur hp hsc hu hpa (hjoinRef Δ' hΔ'))⟩
        | Err f =>
          obtain ⟨self4, hrip, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G3, hp13.trans (EnginePost.of_replace_invalid_proj hp13.inv hrip),
            replace_invalid_proj_failureIn hprojOut (EnvAt.post hp13 ⟨σ, hrep, hσBel, hallow⟩)
              (by rw [hndW]; rfl) hrip⟩
  | Bound | Free | «Sort» | Const | Nat | Str =>
    simp only [hk] at hcall
    exact (fail_panic_ne_ok hcall).elim

/-! ### 4. `infer` Closures and `infer` -/

/-- Batch D step theorem for `nbe.Engine.infer.closure` on `Proof.Core`. -/
theorem infer_c_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferClosureSpec W
      (Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow hpk h
  obtain ⟨ei, i, pn⟩ := c
  core_opaque dsimp only [Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.body] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  exact hc.infer_compound hinv hrep hbel hallow hpk h

/-- Batch D step theorem for `nbe.Engine.infer.closure_1` on `Proof.Core`. -/
theorem infer_c1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundClosureFnSpec W
      (Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow hpk h
  obtain ⟨b, ei, i, pn⟩ := c
  core_opaque dsimp only [Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.body] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  exact hc.infer_compound hinv hrep hbel hallow hpk h

/-- Batch D step theorem for `nbe.Engine.infer.closure_2` on `Proof.Core`. -/
theorem infer_c2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundClosureFnSpec W
      (Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow hpk h
  obtain ⟨b, ei, i, pn⟩ := c
  core_opaque dsimp only [Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.body] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  exact hc.infer_compound hinv hrep hbel hallow hpk h

private theorem universe_args_toList_empty {us : expr_ast.universe_args.UniverseArgs}
    {s : Slice U32}
    (hderef : expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us = ok s)
    (hemp : core.slice.Slice.is_empty s = ok true) :
    Leap.EndStatement.UniverseArgs.toList us = [] := by
  have hs : s.val = [] := of_decide_eq_true (slice_is_empty_iff hemp).symm
  unfold expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref
    expr_ast.universe_args.UniverseArgs.as_slice at hderef
  cases us with
  | none => rfl
  | some v =>
    simp only [alloc.vec.Vec.as_slice, lift, bind_ok] at hderef
    cases Result.ok_injective hderef
    cases v with
    | mk sl =>
      simp only [alloc.sync.Arc.deref] at hs
      exact hs

private theorem not_hasFree_of_leaf {W : World} {e : U32} {nd : expr_ast.Node}
    (hnd : W.node e = some nd)
    (hleaf : match nd with
      | .Bound _ | .«Sort» _ | .Const _ _ | .Nat _ | .Str _ => True
      | _ => False) :
    ¬ HasFree W e := by
  intro hf
  cases hf with
  | free h => rw [hnd] at h; cases h; cases hleaf
  | appL h _ | appR h _ | lamD h _ | lamB h _ | piD h _ | piB h _
  | letT h _ | letV h _ | letB h _ | proj h _ =>
    rw [hnd] at h; cases h; cases hleaf

set_option maxHeartbeats 800000 in
-- `infer` has many refusal exits, and each receipt is found by a search over the context.
/-- Batch D step theorem for `nbe.Engine.infer` on `Proof.Core`. -/
theorem infer_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferSpec W (Proof.Core.infer (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.eq_body]
  intro G Δ en en' check1 env1 e σ r hinv hrep hσBel hallow hcall
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨p, hpp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd0, hndW0, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ :=
    hinv.world.packed vw e p hvw hpp
  obtain ⟨pk, hpkk, hcall⟩ := bind_eq_ok hcall
  have hpkEq : pk = p.kind := (Result.ok_injective hpkk).symm
  subst pk
  cases hk : p.kind with
  | Bound =>
    simp only [hk] at hcall
    obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.unary at hi
    have hndW : W.node e = some (.Bound i) := Result.ok_injective hi ▸ hB hk ▸ hndW0
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨⟨r0, self1⟩, hr0, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hpL, hrL⟩ := engine_lookup_inf hinv hrep hr0
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, hpL, FailureIn.of_plain (engine_lookup_err hr0)⟩
    | Ok val =>
      obtain ⟨hself1, hcell, a, hcellA, hreadA⟩ := hrL val rfl
      subst self1
      simp only [Aeneas.Std.uncurry_apply_pair, hvw, bind_ok] at hcall
      have huVal : UsableBy (G.handles.env env1) (G.handles.val val) :=
        hinv.envOrigin env1 σ i.val val hrep hcell
      have haBel : ScopedBy σ.Below a := fun k hσB => CEnv.Below.cell hσB hcellA
      have handleCheckedType : ∀ {r' en''}, Proof.Core.checked_type fs en val = ok (r', en'') →
          ∃ G', EnginePost W G Δ en en'' G' ∧
            match r' with
            | .Err f => FailureIn W G' Δ en'' f
            | .Ok t =>
              ∃ τ, ReadsVal (EngineRd en'') t τ ∧ ScopedBy σ.Below τ ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val t) ∧
                ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ) := by
        intro r' en'' hct
        obtain ⟨G1, hp1, hctOut⟩ := hc.checked_type hinv hreadA (haBel en.d.val hσBel) (huVal Δ hallow) hct
        refine ⟨G1, hp1, ?_⟩
        cases r' with
        | Err _ => receipt
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, info, hscInfo, hder⟩ := hctOut
          rw [evalOrigin_no_free hnf]
          refine ⟨τ, htR, fun k hk => hscτ k (haBel k hk), huτ.trans huVal,
            info, hscInfo, fun Δ' hcur hp hsc hu hpa hΔ' =>
              .inferBound hndW hcellA (.vtypeIOOfFull (hder Δ' hcur hp hsc hu hpa (huVal Δ' hΔ')))⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
        obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv hreadA (haBel en.d.val hσBel) (huVal Δ hallow) hcall
        refine ⟨G1, hp1, ?_⟩
        cases r with
        | Err _ => receipt
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
          rw [evalOrigin_no_free hnf]
          exact ⟨τ, htR, fun k hk => hscτ k (haBel k hk), huτ.trans huVal,
            fun Δ' hcur hΔ' => .inferBound hndW hcellA (hevτ Δ' hcur (huVal Δ' hΔ'))⟩
      | true =>
        simp only [↓reduceIte] at hcall ⊢
        obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
        cases v1 with
        | Neutral hd sp =>
          cases hd with
          | Var lvl ty =>
            by_cases hsp0 : sp = 0#u32
            · subst hsp0
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              cases hreadA with
              | neutral hsv' hh hsp =>
                rw [hsv] at hsv'; cases hsv'
                cases hh with
                | rigid htyR =>
                  rename_i spArgs τ
                  have hspArgsNil : spArgs = [] := by
                    cases hsp with
                    | spine hndS hvsS hlenS _ _ =>
                      simp only [UScalar.ofNatCore_val_eq] at hndS
                      rw [hinv.cache.spines0] at hndS; cases hndS
                      exact List.eq_nil_of_length_eq_zero (by simpa [UScalar.ofNatCore_val_eq] using hlenS.symm.trans hvsS)
                  subst hspArgsNil
                  have hspH : SpineHandles (EngineRd en) 0#u32 [] :=
                    ⟨{ start := 0#u32, len := 0#u32 }, hinv.cache.spines0, rfl, fun _ hk => nomatch hk⟩
                  have hvalOrig := (hinv.neuOrigin val (.Var lvl ty) 0#u32 [] hsv hspH).1
                  have htyOrig : G.handles.val val = G.handles.val ty := by
                    cases hty : G.handles.val ty <;>
                      simpa [headOrigin, LocalOrigin.joinList, LocalOrigin.join, hty] using hvalOrig
                  have hτBel : ScopedBy σ.Below τ := fun k hσB => by
                    cases haBel k hσB with
                    | neutral hhb _ => cases hhb with | rigid _ htb => exact htb
                  rw [evalOrigin_no_free hnf]
                  refine ⟨G, EnginePost.refl hinv, τ, htyR, hτBel, htyOrig ▸ huVal,
                    ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry, fun _ _ _ _ _ _ _ =>
                      .inferBound hndW hcellA (.vNeutral .headRigid .spineNil)⟩
              | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
                rw [hsv] at hsv'; cases hsv'
            · dsimp only at hcall
              split at hcall
              · exact absurd rfl hsp0
              · exact handleCheckedType hcall
          | _ => exact handleCheckedType hcall
        | _ => exact handleCheckedType hcall
  | Free =>
    simp only [hk] at hcall
    obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.unary at hi
    have hndW : W.node e = some (.Free i) := Result.ok_injective hi ▸ hF hk ▸ hndW0
    have hhf : HasFree W e := .free hndW
    obtain ⟨⟨r0, self1⟩, hloc, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hlocOut⟩ := hc.local_ hinv hloc
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨lid, l, hGl, hidx, hvalR, hclL, hGval⟩ := hlocOut
      obtain ⟨G2, hp2, hvtOut⟩ := hc.value_type hp1.inv hvalR (hclL self1.d.val)
        (by rw [hGval]; rfl) hcall
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
        have hτEq : τ = l.ty :=
          vtype_loc_inv_inf (hevτ { Δ with locals := G2.locals Δ.context } (fun _ => rfl) (by rw [hGval]; rfl))
        subst hτEq
        rw [evalOrigin_has_free hhf]
        refine ⟨l.ty, htR, fun k _ => hscτ k (hclL k), by rw [← hGval]; exact huτ, ?_⟩
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro Δ' hcur hΔ'
          exact .inferFree hndW (by rw [hcur, hΔ']; exact hp2.ghost.locals Δ.context lid l hGl) hidx
        | true =>
          simp only [↓reduceIte]
          exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp12.inv.frame.scopeEntry,
            fun Δ' hcur _ _ _ _ hΔ' =>
              .inferFree hndW (by rw [hcur, hΔ']; exact hp2.ghost.locals Δ.context lid l hGl) hidx⟩
  | «Sort» =>
    simp only [hk] at hcall
    obtain ⟨l, hl, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.unary at hl
    have hndW : W.node e = some (.«Sort» l) := Result.ok_injective hl ▸ hS hk ▸ hndW0
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨⟨l1, self1⟩, himp, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨l2, self2⟩, hsubL, hcall⟩ := bind_eq_ok hcall
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hinv.world.levelDefined e l hndW)
    obtain ⟨hp1, hl1, hsrc1⟩ := hinv.of_import_level_src hu himp
    obtain ⟨hp2, hl2⟩ := hp1.inv.of_subst_level (hrep.mono hp1.ext) hl1 hsubL
    have hp12 := hp1.trans hp2
    have hsrc2 : σ.noSubst = true → LvlMatchesSrc W self2.s.u.levels l2 l := by
      intro hns
      obtain ⟨hl2Eq, hself2Eq⟩ := subst_level_noSubst (hrep.mono hp1.ext) hns hsubL
      subst hl2Eq; subst hself2Eq; exact hsrc1
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
      obtain ⟨⟨l3, u'⟩, hsucc, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨v1, self3⟩, hsort, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨hp3, hl3⟩ := Inv.of_univ_succ hp2.inv hl2 hsucc
      obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_sort hp3.inv hl3 hsort
      refine ⟨G4, (hp12.trans hp3).trans hp4, .sort (u.under σ).succ, hv1R, fun _ _ => .sort,
        by rw [hGv1]; exact LocalOrigin.Refines.independent _,
        fun _ _ _ => .inferSort hndW hu (fun hc0 => nomatch hc0)⟩
    | true =>
      simp only [↓reduceIte] at hcall ⊢
      obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨f, self3⟩, hfl, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, hp12.trans (EnginePost.of_fail hp12.inv hfl), FailureIn.of_plain (fail_from_diag_plain hfl)⟩
      | true =>
        simp only [↓reduceIte] at hcall
        obtain ⟨hAllowU, hSrcU⟩ := Inv.of_level_allowed hp2.inv hl2 hb
        obtain ⟨⟨l3, u'⟩, hsucc, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨v1, self3⟩, hsort, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        obtain ⟨hp3, hl3⟩ := Inv.of_univ_succ hp2.inv hl2 hsucc
        obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_sort hp3.inv hl3 hsort
        have hp14 := (hp12.trans hp3).trans hp4
        refine ⟨G4, hp14, .sort (u.under σ).succ, hv1R, fun _ _ => .sort,
          by rw [hGv1]; exact LocalOrigin.Refines.independent _,
          ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp14.inv.frame.scopeEntry,
          fun Δ' _ hps _ _ _ _ => .inferSort hndW hu (fun _ =>
            ⟨by simpa [Ctx.Allows, hps] using hAllowU,
             fun hns => by rw [hps]; exact hSrcU l (hsrc2 hns)⟩)⟩
  | Const =>
    simp only [hk] at hcall
    obtain ⟨us, hnus, hbz, -⟩ := hC hk
    obtain ⟨n1, hn1, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.unary at hn1
    have hndW : W.node e = some (.Const n1 us) := Result.ok_injective hn1 ▸ hnus ▸ hndW0
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨mono, hmonoB, hcall⟩ := bind_eq_ok hcall
    unfold scope_backend.PackedNode.const_empty_levels at hmonoB
    obtain ⟨⟨s1, env2, subKey⟩, hkeySetup, hcall⟩ := bind_eq_ok hcall
    obtain ⟨key, hkey, hcall⟩ := bind_eq_ok hcall
    obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
    have hsetup :
        s1 = en.s ∧ env2 = env1 ∧
        ∃ (fKey : Assign → Assign) (ls : List Lvl),
          W.args us = some ls ∧
          (EngineRd en).SubstReads subKey fKey ∧
          ls.map (fun u φ => u (fKey φ)) = ls.map (·.under σ) ∧
          (mono = true → subKey = nbe.NONE ∧ ls = [] ∧ Leap.EndStatement.UniverseArgs.toList us = []) ∧
          (mono = false → fKey = σ.subst ∧ (σ.noSubst = true ↔ subKey = nbe.NONE)) := by
      cases mono with
      | true =>
        simp only [↓reduceIte] at hkeySetup
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hkeySetup)
        have hb0 : p.b = 0#u32 := of_decide_eq_true (Result.ok_injective hmonoB)
        have htl := hbz hb0
        have hargs : W.args us = some [] := by simp [World.args, htl]
        exact ⟨rfl, rfl, id, [], hargs, .inl ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl, htl⟩, fun h => (nomatch h)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hkeySetup
        obtain ⟨envNd, henvNd, hkeySetup⟩ := bind_eq_ok hkeySetup
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hkeySetup)
        have hgetE : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode envNd) := by
          have hg := vec_index_usize_eq henvNd
          rw [cast_u32_usize_val] at hg; simp [Rd.envAt, hg]
        obtain ⟨ls, hargs⟩ := Option.isSome_iff_exists.mp (hinv.world.argsDefined e n1 us hndW)
        exact ⟨rfl, rfl, σ.subst, ls, hargs, envRep_subst_reads hrep hgetE, rfl,
          fun h => (nomatch h), fun _ => ⟨rfl, envRep_noSubst_iff_none hrep hgetE⟩⟩
    obtain ⟨hs1Eq, henv2Eq, fKey, ls, hargs, hsubKey, hmapEq, hmonoTrue, hmonoFalse⟩ := hsetup
    subst s1; subst env2
    cases o with
    | none =>
      obtain ⟨⟨self1, levels⟩, hlvlsStep, hcall⟩ := bind_eq_ok hcall
      have hlvlsRes :
          EnginePost W G Δ en self1 G ∧
          (EngineRd self1).LvlsReads levels (ls.map (·.under σ)) ∧
          (subKey = nbe.NONE → LvlsMatchesSrc W (EngineRd self1) levels (Leap.EndStatement.UniverseArgs.toList us)) := by
        cases mono with
        | true =>
          simp only [↓reduceIte] at hlvlsStep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsStep)
          obtain ⟨_, rfl, htl⟩ := hmonoTrue rfl
          have hl0 : (EngineRd en).LvlsReads 0#u32 [] :=
            ⟨emptyU32Slice, hinv.cache.lists0, by
              have hem : emptyU32Slice.val = [] := by decide
              rw [hem]; exact .nil⟩
          have hsrc0 : LvlsMatchesSrc W (EngineRd en) 0#u32 [] :=
            ⟨emptyU32Slice, hinv.cache.lists0, by
              have hem : emptyU32Slice.val = [] := by decide
              rw [hem]; exact .nil⟩
          exact ⟨EnginePost.refl hinv, hl0, fun _ => htl ▸ hsrc0⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hlvlsStep
          obtain ⟨⟨levels1, self2⟩, hclv, hlvlsStep⟩ := bind_eq_ok hlvlsStep
          obtain ⟨⟨levels2, self3⟩, hslv, hlvlsStep⟩ := bind_eq_ok hlvlsStep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsStep)
          obtain ⟨hp1, hlv1, hsrc1⟩ := hinv.of_const_levels_src hndW hargs hclv
          obtain ⟨hp2, hlv2⟩ := hp1.inv.of_subst_list (hrep.mono hp1.ext) hlv1 hslv
          refine ⟨hp1.trans hp2, hlv2, fun hsubNone => ?_⟩
          have hns : σ.noSubst = true := (hmonoFalse rfl).2.mpr hsubNone
          obtain ⟨hl2Eq, hself3Eq⟩ := subst_list_noSubst (hrep.mono hp1.ext) hns hslv
          subst hl2Eq; subst hself3Eq
          exact hsrc1
      obtain ⟨hp1, hlvls1, hsrc1⟩ := hlvlsRes
      obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
      have hs2Spec :
          (s2 = .inl self1 ∧
            (check1 = true → ∃ d, W.decl n1 = some d ∧ d.params.length = ls.length ∧
              (Δ.unsafe_ = false → d.Safe) ∧
              (∀ u ∈ ls.map (·.under σ), Δ.Allows u) ∧
              (subKey = nbe.NONE → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params))) ∨
          (∃ err self2, s2 = .inr (.Err err, self2) ∧ EnginePost W G Δ self1 self2 G ∧
            FailureIn W G Δ self2 err) := by
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          cases Result.ok_injective hs2
          exact .inl ⟨rfl, fun hc0 => (nomatch hc0)⟩
        | true =>
          simp only [↓reduceIte] at hs2
          obtain ⟨⟨r0, self2⟩, hchk, hs2⟩ := bind_eq_ok hs2
          obtain ⟨hpC, hself2, hchkOk⟩ := Inv.of_check_constant hp1.inv hlvls1 hchk
          cases r0 with
          | Err e1 =>
            cases Result.ok_injective hs2
            exact .inr ⟨e1, self2, rfl, hpC, by receipt⟩
          | Ok u0 =>
            cases u0
            have := hself2 rfl
            subst self2
            cases Result.ok_injective hs2
            obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkOk rfl
            rw [List.length_map] at hlen
            exact .inl ⟨rfl, fun _ => ⟨d, hd, hlen, hsafe, hall,
              fun hsubNone => hsrcU _ (hsrc1 hsubNone)⟩⟩
      rcases hs2Spec with ⟨rfl, hchkInfo⟩ | ⟨err, self2, rfl, hpC, hfC⟩
      · obtain ⟨⟨r0, self3⟩, hct, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G3, hp3, hctOut⟩ := hc.const_type hp1.inv hlvls1 hct
        have hp13 := hp1.trans hp3
        cases r0 with
        | Err e0 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G3, hp13, (by receipt)⟩
        | Ok val =>
          obtain ⟨τ, hvalR, hclτ, hGval, hevCT⟩ := hctOut
          have hdeclEx : ∃ d, W.decl n1 = some d ∧ d.params.length = ls.length := by
            obtain ⟨d, hd, hlen⟩ := Derives.constType_decl_inf (hevCT { Δ with locals := G3.locals Δ.context } (fun _ => rfl) trivial)
            rw [List.length_map] at hlen
            exact ⟨d, hd, hlen⟩
          have hfinResult : ∀ (enOut : nbe.Engine) (hpTail : EnginePost W G3 Δ self3 enOut G3),
              ∃ G', EnginePost W G Δ en enOut G' ∧
                ∃ τ', ReadsVal (EngineRd enOut) val τ' ∧ ScopedBy σ.Below τ' ∧
                  UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val val) ∧
                  (if check1 then ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ')
                   else Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ')) := by
            intro enOut hpTail
            have hpAll := hp13.trans hpTail
            refine ⟨G3, hpAll, τ, hvalR.mono hpTail.ext, fun k _ => hclτ k,
              by rw [hGval]; exact LocalOrigin.Refines.independent _, ?_⟩
            cases check1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨d, hd, hlen⟩ := hdeclEx
              exact fun Δ' hcur _ => .inferConst hndW hargs hd hlen (fun hc0 => nomatch hc0)
                (hevCT Δ' hcur trivial)
            | true =>
              simp only [↓reduceIte]
              obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkInfo rfl
              refine ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hpAll.inv.frame.scopeEntry,
                fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd hlen (fun _ =>
                  ⟨fun hu0 => hsafe (hu.symm.trans hu0),
                   fun u' hu' => by simpa [Ctx.Allows, hps] using hall u' hu',
                   fun hns => by
                     rw [hps]
                     cases mono with
                     | true =>
                       obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                       rw [htl]; intro j hj; cases hj
                     | false =>
                       exact hsrcU ((hmonoFalse rfl).2.mp hns)⟩)
                  (hevCT Δ' hcur trivial)⟩
          simp only [lift, bind_ok] at hcall
          obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
          split at hcall
          · cases check1 with
            | true =>
              simp only [↓reduceIte] at hcall
              obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkInfo rfl
              have hp4 := Inv.setConstInfer hp3.inv ht' (pack_val hkey) hndW hargs
                (hp13.ext.subst hsubKey) (hmapEq.symm ▸ hp3.ext.lvls hlvls1)
                (fun hsubNone => (hsrc1 hsubNone).mono hp3.ext) hd hlen hvalR hclτ hGval
                (hmapEq.symm ▸ hevCT) (fun _ => ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩,
                  hp3.inv.frame.scope ▸ hp3.inv.frame.scopeEntry, hsafe,
                  fun u' hu' => by rw [hmapEq] at hu'; exact hall u' hu', hsrcU⟩)
              exact hfinResult _ hp4
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hcall
              obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              obtain ⟨d, hd, hlen⟩ := hdeclEx
              have hp4 := Inv.setConstInfer hp3.inv ht' (pack_val hkey) hndW hargs
                (hp13.ext.subst hsubKey) (hmapEq.symm ▸ hp3.ext.lvls hlvls1)
                (fun hsubNone => (hsrc1 hsubNone).mono hp3.ext) hd hlen hvalR hclτ hGval
                (hmapEq.symm ▸ hevCT) (fun hne => absurd rfl hne)
              exact hfinResult _ hp4
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact hfinResult _ (EnginePost.refl hp3.inv)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, hp1.trans hpC, hfC⟩
    | some entry =>
      rcases entry with ⟨t1, levels, checked⟩
      obtain ⟨sub0, e0, n0, us0, ls0, f0, d0, τ0, hkEq, hnd0, ha0, hsub0, hlvls0, hsrc0,
        hd0, hlen0, hτ0, hcl0, ho0, hev0, hchk0⟩ :=
        hinv.extra.constInfer key (t1, levels, checked) (table_get_has' ho)
      obtain ⟨hsubEq, heEq⟩ := pack_inj_u32_inf (hkEq.symm.trans (pack_val hkey))
      subst sub0; subst e0
      rw [hndW] at hnd0; cases hnd0
      rw [hargs] at ha0; cases ha0
      have hfEq : f0 = fKey := substReads_functional_inf hsub0 hsubKey
      subst f0
      rw [hmapEq] at hlvls0 hev0 hchk0
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        refine ⟨G, EnginePost.refl hinv, τ0, hτ0, fun k _ => hcl0 k,
          by rw [ho0]; exact LocalOrigin.Refines.independent _,
          fun Δ' hcur _ => .inferConst hndW hargs hd0 hlen0 (fun hc0 => nomatch hc0)
            (hev0 Δ' hcur trivial)⟩
      | true =>
        simp only [↓reduceIte] at hcall ⊢
        change (if (checked != en.scope) = true then _ else _) = ok (r, en') at hcall
        by_cases hne : (checked != en.scope) = true
        · simp only [hne, ↓reduceIte] at hcall
          obtain ⟨⟨r0, self1⟩, hchk, hcall⟩ := bind_eq_ok hcall
          obtain ⟨hpC, hself1, hchkOk⟩ := Inv.of_check_constant hinv hlvls0 hchk
          cases r0 with
          | Err e1 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G, hpC, (by receipt)⟩
          | Ok u0 =>
            cases u0
            have := hself1 rfl
            subst self1
            obtain ⟨t2, ht2, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            obtain ⟨d1, hd1, hlen1, hsafe1, hall1, hsrcU1⟩ := hchkOk rfl
            rw [hd0] at hd1; cases hd1
            rw [List.length_map] at hlen1
            have hp1 := Inv.setConstInfer hinv ht2 (pack_val hkey) hndW hargs
              hsubKey (hmapEq.symm ▸ hlvls0) hsrc0 hd0 hlen0 hτ0 hcl0 ho0
              (hmapEq.symm ▸ hev0) (fun _ => ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩,
                hinv.frame.scope ▸ hinv.frame.scopeEntry, hsafe1,
                fun u' hu' => by rw [hmapEq] at hu'; exact hall1 u' hu',
                fun hsubNone => hsrcU1 _ (hsrc0 hsubNone)⟩)
            refine ⟨G, hp1, τ0, hτ0.mono hp1.ext, fun k _ => hcl0 k,
              by rw [ho0]; exact LocalOrigin.Refines.independent _,
              ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
              fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd0 hlen0 (fun _ =>
                ⟨fun hu0 => hsafe1 (hu.symm.trans hu0),
                 fun u' hu' => by simpa [Ctx.Allows, hps] using hall1 u' hu',
                 fun hns => by
                   rw [hps]
                   cases mono with
                   | true =>
                     obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                     rw [htl]; intro j hj; cases hj
                   | false =>
                     exact hsrcU1 _ (hsrc0 ((hmonoFalse rfl).2.mp hns))⟩)
                (hev0 Δ' hcur trivial)⟩
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hchkEq : checked = en.scope := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
          subst checked
          have hchkNe0 : en.scope ≠ 0#u32 := hinv.frame.scopeNeZero
          obtain ⟨info, hscInfo, hsafe, hall, hsrcU⟩ := hchk0 hchkNe0
          rw [hinv.frame.scope] at hscInfo
          have hinfoEq : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ :=
            Option.some.inj (hscInfo.symm.trans hinv.frame.scopeEntry)
          subst hinfoEq
          refine ⟨G, EnginePost.refl hinv, τ0, hτ0, fun k _ => hcl0 k,
            by rw [ho0]; exact LocalOrigin.Refines.independent _,
            ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry,
            fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd0 hlen0 (fun _ =>
              ⟨fun hu0 => hsafe (hu.symm.trans hu0),
               fun u' hu' => by simpa [Ctx.Allows, hps] using hall u' hu',
               fun hns => by
                 rw [hps]
                 cases mono with
                 | true =>
                   obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                   rw [htl]; intro j hj; cases hj
                 | false =>
                   exact hsrcU ((hmonoFalse rfl).2.mp hns)⟩)
              (hev0 Δ' hcur trivial)⟩
  | Nat =>
    simp only [hk] at hcall
    obtain ⟨k, hnk, -⟩ := hN hk
    have hndW : W.node e = some (.Nat k) := hnk ▸ hndW0
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨⟨r0, selfK⟩, hkn, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hpK, hselfK⟩ := Inv.of_known hinv hkn
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, hpK, FailureIn.of_plain (engine_known_err hkn)⟩
    | Ok natName =>
      have hselfEq := hselfK natName rfl
      subst selfK
      simp only [lift, bind_ok] at hcall
      obtain ⟨⟨v1, self1⟩, hnam, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hres : W.ReservedSafe W.known.nat natName :=
        hinv.world.known ▸ hinv.world.knownReserved en.known.nat (toStr "Nat") natName en (.inl ⟨rfl, rfl⟩) hkn
      obtain ⟨G1, c, hp1, hfit, hv1R, hGv1⟩ := Inv.of_named_empty hinv (by rfl) hnam
      refine ⟨G1, hp1, .neutral (.const natName [] c) [], hv1R,
        fun _ _ => .neutral .const (fun _ hm => nomatch hm),
        by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun _ _ _ => .inferNat hndW hres ⟨c, hfit, rfl⟩
      | true =>
        simp only [↓reduceIte]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun _ _ _ _ _ _ _ => .inferNat hndW hres ⟨c, hfit, rfl⟩⟩
  | Str =>
    simp only [hk] at hcall
    obtain ⟨sx, hsx, -⟩ := hStr hk
    have hndW : W.node e = some (.Str sx) := hsx ▸ hndW0
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨G', frame, result⟩ := string_type_step hinv hcall
    refine ⟨G', frame, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok t =>
      obtain ⟨n, τ, known, named, read, closed, origin, schema⟩ := result
      refine ⟨τ, read, fun k _ => closed k, by rw [origin]; exact LocalOrigin.Refines.independent _, ?_⟩
      cases check1 with
      | false => exact fun _ _ _ => .inferStr hndW (.stringIO known named (schema _ _ hndW))
      | true => exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, frame.inv.frame.scopeEntry,
          fun _ _ _ _ _ _ _ => .inferStr hndW (.stringFullSchema known named (schema _ _ hndW))⟩
  | App | Lam | Pi | Let | Proj =>
    simp only [hk] at hcall
    obtain ⟨m, hm, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨r0, self1⟩, hhb, hcall⟩ := bind_eq_ok hcall
    have hp1 : EnginePost W G Δ en self1 G := Inv.of_heartbeat hinv hhb
    have hpk1 : PackedAt self1 e p := packedAt_post_inf ⟨vw, hvw, hpp⟩ hp1.sameT hp1.samePacked
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, hp1, (by receipt)⟩
    | Ok u0 =>
      cases u0
      obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
      obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
      obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
      have hsSpec :
          s = .inl self1 ∨
          (∃ G2 rOut enOut, s = .inr (rOut, enOut) ∧
            EnginePost W G Δ self1 enOut G2 ∧
            match rOut with
            | .Err f => FailureIn W G2 Δ enOut f
            | .Ok t =>
              ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val t) ∧
                (if check1 then ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
                 else Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))) := by
        cases b with
        | false =>
          simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at hs
          exact .inl (Result.ok_injective hs).symm
        | true =>
          simp only [not_true_eq_false, ↓reduceIte] at hs
          have hhf : HasFree W e :=
            hinv.world.packedHasFreeTrue vw e p hvw hpp (packed_meta_has_free_iff_inf hm hb)
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs
            exact .inl (Result.ok_injective hs).symm
          | true =>
            simp only [↓reduceIte] at hs ⊢
            by_cases hi0 : i = 0#u16
            · simp only [hi0, ↓reduceIte] at hs
              have havoid : ∀ j, Avoids W e j :=
                hinv.world.packedShortBoundZero vw e p hvw hpp (packed_meta_short_bound_iff_inf hm (hi0 ▸ hi))
              obtain ⟨v1, hv1, hs⟩ := bind_eq_ok hs
              obtain ⟨root, hroot, hs⟩ := bind_eq_ok hs
              obtain ⟨key, hkey, hs⟩ := bind_eq_ok hs
              obtain ⟨o, ho, hs⟩ := bind_eq_ok hs
              obtain ⟨hrootRep, hrootOrig, hRestr⟩ := view_root_of_spec_restrict hp1.inv hv1 (hrep.mono hp1.ext) hroot
              have hAgree : Agree W e (.mk σ.substOpt []) σ :=
                ⟨rfl, fun j hna => absurd (havoid j) hna⟩
              cases o with
              | some t0 =>
                cases Result.ok_injective hs
                obtain ⟨root0, e0, σ0, τ0, hkEq, hr0, ht0R, hsc0, hu0, info0, hscInfo0, hder0⟩ :=
                  hp1.inv.extra.localInfer key t0 (table_get_has' ho)
                obtain ⟨hrEq, heEq⟩ := pack_inj_u32_inf (hkEq.symm.trans (pack_val hkey))
                subst hrEq; subst heEq
                have hσEq : σ0 = .mk σ.substOpt [] := Reads.functional hr0 hrootRep
                subst hσEq
                rw [evalOrigin_has_free hhf]
                exact .inr ⟨G, .Ok t0, self1, rfl, EnginePost.refl hp1.inv,
                  τ0, ht0R, fun k _ => hsc0 k CEnv.Below.root, hu0,
                  info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                    .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩
              | none =>
                obtain ⟨⟨r1, self2⟩, hguard, hs⟩ := bind_eq_ok hs
                have hrootAllow : (G.handles.env root).Allows Δ := by rw [hrootOrig]; trivial
                have hguardRes :
                    ∃ G2, EnginePost W G Δ self1 self2 G2 ∧
                      match r1 with
                      | .Err f => FailureIn W G2 Δ self2 f
                      | .Ok val =>
                        ∃ τ, ReadsVal (EngineRd self2) val τ ∧ ScopedBy (CEnv.mk σ.substOpt []).Below τ ∧
                          UsableBy (.dependent Δ.context) (G2.handles.val val) ∧
                          ScopedEvidence W G2 (.dependent Δ.context) Δ.scope (.infer .full (.mk σ.substOpt []) e τ) := by
                  rcases guarded_spec hp1.inv hguard with ⟨rfl, hpG, hfG⟩ | ⟨d1, d2, en2, hcallG, rfl, hinv1⟩
                  · exact ⟨G, hpG, hfG⟩
                  · have hpD1 : EnginePost W G Δ self1 { self1 with depth := d1 } G :=
                      hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
                    obtain ⟨G2, hp2, hres⟩ := hc.infer_c hinv1 hrootRep CEnv.Below.root hrootAllow
                      (packedAt_post_inf hpk1 rfl rfl) hcallG
                    have hpD2 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
                      hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
                    refine ⟨G2, (hpD1.trans hp2).trans hpD2, ?_⟩
                    cases r1 with
                    | Err _ => receipt
                    | Ok val =>
                      obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres
                      rw [evalOrigin_has_free hhf] at huτ hevτ
                      exact ⟨τ, hvalR, hscτ, huτ, hevτ⟩
                obtain ⟨G2, hp2, hres1⟩ := hguardRes
                cases r1 with
                | Err e1 =>
                  cases Result.ok_injective hs
                  exact .inr ⟨G2, .Err e1, self2, rfl, hp2, (by receipt)⟩
                | Ok val =>
                  obtain ⟨t', ht', hs⟩ := bind_eq_ok hs
                  cases Result.ok_injective hs
                  obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres1
                  have hp3 := hp2.inv.setLocalInfer ht' (pack_val hkey) (hrootRep.mono hp2.ext)
                    hvalR hscτ huτ hevτ
                  obtain ⟨info0, hscInfo0, hder0⟩ := hevτ
                  rw [evalOrigin_has_free hhf]
                  exact .inr ⟨G2, .Ok val, { self2 with local_infer := t' }, rfl, hp2.trans hp3,
                    τ, hvalR.mono hp3.ext, fun k _ => hscτ k CEnv.Below.root, huτ,
                    info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                      .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩
            · simp only [hi0, ↓reduceIte] at hs
              exact .inl (Result.ok_injective hs).symm
      rcases hsSpec with rfl | ⟨G2, rOut, enOut, rfl, hp2, hOut⟩
      · obtain ⟨scopeV, hscope, hcall⟩ := bind_eq_ok hcall
        have hscopeSpec :
            (check1 = false → scopeV = 0#u32) ∧
            (check1 = true →
              (scopeV = nbe.ANY_SCOPE ∧ Δ.unsafe_ = false ∧ (¬ HasFree W e → TermMonomorphic W e)) ∨
              (scopeV = self1.scope ∧ scopeV.val = Δ.scope ∧ scopeV.val ≠ 0 ∧ scopeV.val ≠ anyScope)) := by
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hscope
            exact ⟨fun _ => (Result.ok_injective hscope).symm, fun h => (nomatch h)⟩
          | true =>
            simp only [↓reduceIte] at hscope
            refine ⟨fun h => (nomatch h), fun _ => ?_⟩
            have hselfScope : self1.scope = self1.scope ∧ self1.scope.val = Δ.scope ∧
                self1.scope.val ≠ 0 ∧ self1.scope.val ≠ anyScope :=
              ⟨rfl, hp1.inv.frame.scope,
               fun h0 => hp1.inv.frame.scopeNeZero (UScalar.eq_of_val_eq h0),
               fun ha => hp1.inv.frame.scopeNeAny (UScalar.eq_of_val_eq ha)⟩
            cases hu1 : self1.unsafe_ with
            | true =>
              simp only [hu1, ↓reduceIte] at hscope
              cases Result.ok_injective hscope; exact .inr hselfScope
            | false =>
              simp only [hu1, Bool.false_eq_true, ↓reduceIte] at hscope
              by_cases hi0 : i = 0#u16
              · simp only [hi0, ↓reduceIte] at hscope
                obtain ⟨b1, hb1, hscope⟩ := bind_eq_ok hscope
                cases b1 with
                | true =>
                  simp only [↓reduceIte] at hscope
                  cases Result.ok_injective hscope; exact .inr hselfScope
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hscope
                  cases Result.ok_injective hscope
                  exact .inl ⟨rfl, hp1.inv.frame.unsafe_.symm.trans hu1,
                    hinv.world.packedPolymorphic vw e p hvw hpp (packed_meta_polymorphic_iff_inf hm hb1)⟩
              · simp only [hi0, ↓reduceIte] at hscope
                cases Result.ok_injective hscope; exact .inr hselfScope
        cases b with
        | true =>
          simp only [not_true_eq_false, ↓reduceIte] at hcall
          rcases guarded_spec hp1.inv hcall with ⟨rfl, hpG, hfG⟩ | ⟨d1, d2, en2, hcallG, rfl, hinv1⟩
          · exact ⟨G, hp1.trans hpG, hfG⟩
          · have hpD1 : EnginePost W G Δ self1 { self1 with depth := d1 } G :=
              hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
            obtain ⟨G2, hp2, hres⟩ := hc.infer_c1 hinv1 (hrep.mono hp1.ext) (hp1.sameD ▸ hσBel) hallow
              (packedAt_post_inf hpk1 rfl rfl) hcallG
            have hpD2 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
              hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
            refine ⟨G2, (hp1.trans hpD1).trans (hp2.trans hpD2), ?_⟩
            cases r with
            | Err _ => receipt
            | Ok v => exact hres
        | false =>
          simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at hcall
          obtain ⟨⟨r1, self2⟩, hfk, hcall⟩ := bind_eq_ok hcall
          have hnf : ¬ HasFree W e :=
            hinv.world.packedHasFreeFalse vw e p hvw hpp (packed_meta_has_free_iff_inf hm hb)
          obtain ⟨G2, hp2, hfkOut⟩ := fast_key_env_inline_spec hp1.inv (hrep.mono hp1.ext) hallow hpk1 hm hfk
          have hp12 := hp1.trans hp2
          have hpk2 : PackedAt self2 e p := packedAt_post_inf hpk1 hp2.sameT hp2.samePacked
          cases r1 with
          | Err e1 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G2, hp12, (by receipt)⟩
          | Ok keyEnv =>
            obtain ⟨σ', hkeyRep, hAgree, hRestr, hBelow, hKeyUsable⟩ := hfkOut
            have hKeyAllow : (G2.handles.env keyEnv).Allows Δ := hKeyUsable Δ hallow
            obtain ⟨k1, hk1, hcall⟩ := bind_eq_ok hcall
            obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
            obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
            have hs1Spec :
                s1 = .inl () ∨
                (∃ t, s1 = .inr (.Ok t, self2) ∧
                  ∃ τ, ReadsVal (EngineRd self2) t τ ∧ ScopedBy σ.Below τ ∧
                    UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val t) ∧
                    (if check1 then ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
                     else Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))) := by
              cases o with
              | none => exact .inl (Result.ok_injective hs1).symm
              | some pr =>
                rcases pr with ⟨t0, sc0⟩
                simp only [Aeneas.Std.uncurry_apply_pair] at hs1
                obtain ⟨r0, e0, σ0, τ0, hkEq, hr0, ht0R, hsc0, hu0, hinfEv0⟩ :=
                  hp2.inv.cache.infer k1 (t0, sc0) (table_get_has' ho)
                obtain ⟨hrEq, heEq⟩ := pack_inj_u32_inf (hkEq.symm.trans (pack_val hk1))
                subst hrEq; subst heEq
                have hσEq : σ0 = σ' := Reads.functional hr0 hkeyRep
                subst hσEq
                cases check1 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
                  cases Result.ok_injective hs1
                  rw [evalOrigin_no_free hnf]
                  refine .inr ⟨t0, rfl, τ0, ht0R, fun k hk => hsc0 k (hBelow k hk),
                    hu0.trans hKeyUsable, fun Δ' hcur hΔ' =>
                      .inferAgree hAgree hRestr (inferEvidence_to_io hinfEv0 Δ' hcur (hKeyUsable Δ' hΔ'))⟩
                | true =>
                  simp only [↓reduceIte] at hs1 ⊢
                  by_cases hscEq : sc0 = scopeV
                  · simp only [hscEq, ↓reduceIte] at hs1
                    cases Result.ok_injective hs1
                    subst hscEq
                    rw [evalOrigin_no_free hnf]
                    refine .inr ⟨t0, rfl, τ0, ht0R, fun k hk => hsc0 k (hBelow k hk),
                      hu0.trans hKeyUsable, ?_⟩
                    rcases hscopeSpec.2 rfl with ⟨rfl, _, _⟩ | ⟨_, hscVal, hne0, hneAny⟩
                    · have hevAny := hinfEv0.2.1 rfl
                      exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp2.inv.frame.scopeEntry,
                        fun Δ' hcur _ _ _ _ hΔ' =>
                          .inferAgree hAgree hRestr (hevAny Δ' hcur (hKeyUsable Δ' hΔ'))⟩
                    · obtain ⟨info0, hscInfo0, hder0⟩ := hinfEv0.2.2 hne0 hneAny
                      rw [hscVal] at hscInfo0 hder0
                      exact ⟨info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                        .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa (hKeyUsable Δ' hΔ'))⟩
                  · simp only [hscEq, ↓reduceIte] at hs1
                    exact .inl (Result.ok_injective hs1).symm
            rcases hs1Spec with rfl | ⟨t0, rfl, τ0, ht0R, hsc0, hu0, hev0⟩
            · obtain ⟨⟨r2, self3⟩, hguard, hcall⟩ := bind_eq_ok hcall
              have hguardRes :
                  ∃ G3, EnginePost W G2 Δ self2 self3 G3 ∧
                    match r2 with
                    | .Err f => FailureIn W G3 Δ self3 f
                    | .Ok val1 =>
                      ∃ τ, ReadsVal (EngineRd self3) val1 τ ∧ ScopedBy σ'.Below τ ∧
                        UsableBy (G2.handles.env keyEnv) (G3.handles.val val1) ∧
                        (if check1 then ScopedEvidence W G3 (G2.handles.env keyEnv) Δ.scope (.infer .full σ' e τ)
                         else Evidence W G3.locals (G2.handles.env keyEnv) (.infer .io σ' e τ)) := by
                rcases guarded_spec hp2.inv hguard with ⟨rfl, hpG, hfG⟩ | ⟨d1, d2, en2, hcallG, rfl, hinv1⟩
                · exact ⟨G2, hpG, hfG⟩
                · have hpD1 : EnginePost W G2 Δ self2 { self2 with depth := d1 } G2 :=
                    hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
                  obtain ⟨G3, hp3, hres⟩ := hc.infer_c2 hinv1 hkeyRep (hp12.sameD ▸ hBelow _ hσBel) hKeyAllow
                    (packedAt_post_inf hpk2 rfl rfl) hcallG
                  have hpD2 : EnginePost W G3 Δ en2 { en2 with depth := d2 } G3 :=
                    hp3.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp3.inv.trialEvals
                  refine ⟨G3, (hpD1.trans hp3).trans hpD2, ?_⟩
                  cases r2 with
                  | Err _ => receipt
                  | Ok val1 =>
                    obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres
                    rw [evalOrigin_no_free hnf] at huτ hevτ
                    exact ⟨τ, hvalR, hscτ, huτ, hevτ⟩
              obtain ⟨G3, hp3, hres2⟩ := hguardRes
              have hp13 := hp12.trans hp3
              cases r2 with
              | Err e2 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G3, hp13, (by receipt)⟩
              | Ok val1 =>
                simp only [hk1, bind_ok] at hcall
                obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres2
                have hKeyOrig3 : G3.handles.env keyEnv = G2.handles.env keyEnv := hp3.ghost.envOrigin hkeyRep
                have hinfEv : InferEvidence W G3 (G3.handles.env keyEnv) scopeV.val σ' e τ := by
                  rw [hKeyOrig3]
                  cases check1 with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hevτ
                    have hsc0 : scopeV = 0#u32 := hscopeSpec.1 rfl
                    subst hsc0
                    exact ⟨fun _ => hevτ, fun ha => absurd ha (by unfold anyScope nbe.ANY_SCOPE; decide),
                      fun h0 _ => absurd rfl h0⟩
                  | true =>
                    simp only [↓reduceIte] at hevτ
                    rcases hscopeSpec.2 rfl with ⟨rfl, hunsafe, hmono⟩ | ⟨_, hscVal, hne0, hneAny⟩
                    · exact ⟨fun h0 => absurd h0 (by unfold nbe.ANY_SCOPE; decide),
                        fun _ => scopedEvidence_to_anyScope hp3.inv hunsafe (hmono hnf) hevτ,
                        fun _ ha => absurd rfl ha⟩
                    · exact ⟨fun h0 => absurd h0 hne0, fun ha => absurd ha hneAny,
                        fun _ _ => hscVal.symm ▸ hevτ⟩
                have hp4 := hp3.inv.setInfer ht' (pack_val hk1) (hkeyRep.mono hp3.ext) hvalR hscτ
                  (hKeyOrig3.symm ▸ huτ) hinfEv
                rw [evalOrigin_no_free hnf]
                refine ⟨G3, hp13.trans hp4, τ, hvalR.mono hp4.ext, fun k hk => hscτ k (hBelow k hk),
                  huτ.trans hKeyUsable, ?_⟩
                cases check1 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hevτ ⊢
                  exact fun Δ' hcur hΔ' => .inferAgree hAgree hRestr (hevτ Δ' hcur (hKeyUsable Δ' hΔ'))
                | true =>
                  simp only [↓reduceIte] at hevτ ⊢
                  obtain ⟨info0, hscInfo0, hder0⟩ := hevτ
                  exact ⟨info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                    .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa (hKeyUsable Δ' hΔ'))⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G2, hp12, τ0, ht0R, hsc0, hu0, hev0⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp1.trans hp2, hOut⟩

end Layered.Nbe.Physical
