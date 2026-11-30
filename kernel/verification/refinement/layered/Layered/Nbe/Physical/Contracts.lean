import Layered.Nbe.Physical.CoreBodies
import Layered.Nbe.Physical.Checkpoint

/-!
# Route L Physical-Half Contracts on the 178-Component `Proof.Core` Block

Defines:
- `FastKeyEnvSpec W`: explicit contract for `nbe.Engine.fast_key_env` (outside `Proof.Core`),
- Small non-mutual helper specs (`guarded`, `charge_probe`, `projection_error`, `View.*`, etc.),
- Uniform component contracts on `Proof.Core.Functions` (`EnginePost` holds on BOTH `Ok` and `Err`),
- `CoreContract W fs` and its admissibility theorem `CoreContract_admissible` for `Proof.Core.induct`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Non-Mutual Helper Specifications -/

theorem guarded_spec {T T2 : Type}
    {inst : core.ops.function.FnOnce T2 nbe.Engine ((core.result.Result T nbe.Failure) × nbe.Engine)}
    {W G Δ} {en en' : nbe.Engine} {f : T2} {r : core.result.Result T nbe.Failure}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.guarded inst en f = ok (r, en')) :
    (∃ e, r = .Err e ∧ EnginePost W G Δ en en' G) ∨
    (∃ d1 d2 en2,
      inst.call_once f { en with depth := d1 } = ok (r, en2) ∧
      en' = { en2 with depth := d2 } ∧
      Inv W G Δ { en with depth := d1 }) := by
  unfold nbe.Engine.guarded at h
  obtain ⟨d1, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    left
    refine ⟨_, rfl, hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals⟩
  · obtain ⟨⟨r1, en2⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨d2, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    right
    exact ⟨d1, d2, en2, hcall, rfl,
      (hinv.of_control (en' := { en with depth := d1 }) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals).inv⟩

theorem charge_probe_spec {W G Δ} {en en' : nbe.Engine}
    {r : core.result.Result Unit nbe.Failure}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.charge_probe en = ok (r, en')) :
    EnginePost W G Δ en en' G := by
  unfold nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, self1⟩, hhb, h⟩ := bind_eq_ok h
  have hp1 : EnginePost W G Δ en self1 G := by
    unfold nbe.Engine.heartbeat at hhb
    obtain ⟨⟨r0, b0⟩, _, hhb⟩ := bind_eq_ok hhb
    obtain ⟨_, _, hhb⟩ := bind_eq_ok hhb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hhb)
    exact hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
  cases r1 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hp1
  | Ok u =>
    change (match self1.probe with | none => _ | some left => _) = ok (r, en') at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hp1
    · split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hp1.trans (hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals)
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hp1.trans (hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals)

theorem projection_error_spec {en en' : nbe.Engine} {s : nbe.V} {n i : U32} {msg : Str}
    {f : nbe.Failure} (h : nbe.Engine.projection_error en s n i msg = ok (f, en')) :
    en' = en := by
  unfold nbe.Engine.projection_error at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

theorem vec_index_usize_eq {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  have hlt : i.val < v.val.length := by
    unfold alloc.vec.Vec.index_usize at h
    cases hg : v.val[i.val]? with
    | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  have hsp := alloc.vec.Vec.index_usize_spec v i hlt
  rw [h, WP.spec_ok] at hsp
  rw [List.getElem?_eq_getElem hlt, ← hsp]

theorem view_val_spec {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {xv : nbe.Val}
    (hvw : nbe.Engine.view en = ok vw) (hval : nbe.View.val vw v = ok xv) :
    ∃ slot, en.s.vals.val[v.val]? = some slot ∧ slot.val = xv ∧
      (EngineRd en).slotVal v = some xv := by
  obtain ⟨_, hs, _, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.val at hval
  simp only [lift, bind_ok] at hval
  obtain ⟨sl, hsl, hval⟩ := bind_eq_ok hval
  cases Result.ok_injective hval
  have hget := vec_index_usize_eq hsl
  rw [hs, cast_u32_usize_val] at hget
  exact ⟨sl, hget, rfl, by simp [Rd.slotVal, hget]⟩

theorem view_spine_len_spec {en : nbe.Engine} {vw : nbe.View} {sp len : U32}
    {vs : List nbe.V}
    (hvw : nbe.Engine.view en = ok vw)
    (hsp : SpineHandles (EngineRd en) sp vs)
    (hlen : nbe.View.spine_len vw sp = ok len) :
    len.val = vs.length := by
  obtain ⟨_, hs, _, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.spine_len at hlen
  simp only [lift, bind_ok] at hlen
  obtain ⟨nd, hnd, hlen⟩ := bind_eq_ok hlen
  cases Result.ok_injective hlen
  have hget := vec_index_usize_eq hnd
  rw [hs, cast_u32_usize_val] at hget
  obtain ⟨nd0, hnd0, hl0, _⟩ := hsp
  rw [hnd0] at hget; cases hget
  exact hl0.symm

theorem view_args_spec {en : nbe.Engine} {vw : nbe.View} {sp : U32}
    {vs : List nbe.V} {sl : Slice nbe.V}
    (hvw : nbe.Engine.view en = ok vw)
    (hsp : SpineHandles (EngineRd en) sp vs)
    (hargs : nbe.View.args vw sp = ok sl) :
    sl.val = vs := by
  obtain ⟨_, hs, _, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.args at hargs
  simp only [lift, bind_ok] at hargs
  obtain ⟨nd, hnd, hargs⟩ := bind_eq_ok hargs
  obtain ⟨i2, hi2, hargs⟩ := bind_eq_ok hargs
  have hget := vec_index_usize_eq hnd
  rw [hs, cast_u32_usize_val] at hget
  obtain ⟨nd0, hnd0, hl0, ha0⟩ := hsp
  rw [hnd0] at hget; cases hget
  obtain ⟨_, _, hslVal⟩ := vec_index_range_spec hargs
  have hstart : (UScalar.cast .Usize nd.start).val = nd.start.val := cast_u32_usize_val nd.start
  have hend : (UScalar.cast .Usize i2).val = nd.start.val + nd.len.val := by
    rw [cast_u32_usize_val]
    have hadd : UScalar.add nd.start nd.len = ok i2 := hi2
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
    split at hadd
    · rename_i hlt
      cases Result.ok_injective hadd
      rfl
    · exact absurd hadd (by simp)
  rw [hslVal, hs, hstart, hend, Nat.add_sub_cancel_left]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < vs.length
  · have hk' : k < nd.len.val := by omega
    rw [List.getElem?_take_of_lt hk', List.getElem?_drop, ha0 k hk, List.getElem?_eq_getElem hk]
  · have hlenSl : ((en.s.spine_args.val.drop nd.start.val).take nd.len.val).length ≤ k := by
      simp only [List.length_take, List.length_drop]; omega
    rw [List.getElem?_eq_none hlenSl, List.getElem?_eq_none (by omega)]

theorem view_nat_value_spec {en : nbe.Engine} {vw : nbe.View} {v : nbe.V}
    {a : CVal} {bu : num_bigint.biguint.BigUint}
    (hvw : nbe.Engine.view en = ok vw)
    (hread : ReadsVal (EngineRd en) v a)
    (hnat : nbe.View.nat_value vw v = ok (some bu)) :
    a = .nat bu.val := by
  obtain ⟨_, hs, _, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.nat_value at hnat
  obtain ⟨v1, hv1, hnat⟩ := bind_eq_ok hnat
  obtain ⟨sl, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Nat idx =>
    simp only [lift, bind_ok] at hnat
    obtain ⟨arc, harc, hnat⟩ := bind_eq_ok hnat
    cases Option.some.inj (Result.ok_injective hnat)
    have hget := vec_index_usize_eq harc
    rw [hs, cast_u32_usize_val] at hget
    cases hread with
    | nat hv hnatAt =>
      rw [hsv] at hv; cases hv
      obtain ⟨b, hb, hbv⟩ := hnatAt
      rw [hget] at hb; cases hb
      subst hbv; rfl
    | sort hv | str hv | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Str _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    simp at hnat

theorem envRep_substOpt_reads {R : Rd} {env1 : nbe.EnvId} {node : Rd.EnvCore} {σ : CEnv}
    (hrep : EnvRep R env1 σ) (hget : R.envAt env1 = some node) :
    R.SubstOptReads node.subst σ.substOpt := by
  cases hrep with
  | root he _ _ hs => rw [hget] at he; cases he; exact hs
  | cons he _ _ hs _ _ => rw [hget] at he; cases he; exact hs
  | dense he _ _ _ hs => rw [hget] at he; cases he; exact hs
  | frame he _ _ _ _ hs => rw [hget] at he; cases he; exact hs
  | chain he _ _ _ _ hs _ => rw [hget] at he; cases he; exact hs

theorem envRep_subst_reads {R : Rd} {env1 : nbe.EnvId} {node : Rd.EnvCore} {σ : CEnv}
    (hrep : EnvRep R env1 σ) (hget : R.envAt env1 = some node) :
    R.SubstReads node.subst σ.subst :=
  (envRep_substOpt_reads hrep hget).toSubstReads

theorem envRep_root_id {R : Rd} (h : SubstRootsOK R) : EnvRep R nbe.ROOT CEnv.empty := by
  obtain ⟨⟨rn, hrn, hfs, hlen, hsub⟩, _⟩ := h
  exact .root hrn hfs hlen (.inl ⟨hsub, rfl⟩)

theorem nbe_none_val : nbe.NONE = 4294967295#u32 := by
  unfold nbe.NONE; decide

theorem view_root_of_spec {W G Δ} {en : nbe.Engine} {vw : nbe.View}
    {env1 root : nbe.EnvId} {σ : CEnv}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hroot : nbe.View.root_of vw env1 = ok root) :
    EnvRep (EngineRd en) root (.mk σ.substOpt []) ∧ G.handles.env root = .independent := by
  obtain ⟨_, hs, _, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.root_of at hroot
  simp only [lift, bind_ok] at hroot
  obtain ⟨nd, hnd, hroot⟩ := bind_eq_ok hroot
  have hget : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode nd) := by
    have hg := vec_index_usize_eq hnd
    rw [hs, cast_u32_usize_val] at hg
    simp [Rd.envAt, hg]
  have hsub := envRep_substOpt_reads hrep hget
  simp only [Rd.EnvCore.ofNode] at hsub
  rcases hsub with ⟨hnone, hfid⟩ | ⟨hne, sb, us, hgetS, hlvls, hoptEq⟩
  · have hnone' : nd.subst = 4294967295#u32 := hnone.trans nbe_none_val
    rw [hnone'] at hroot
    cases Result.ok_injective hroot
    rw [hfid]
    exact ⟨envRep_root_id hinv.cache.substRoots, hinv.cache.substRootsOrigin.1⟩
  · have hneVal : nd.subst ≠ 4294967295#u32 := nbe_none_val ▸ hne
    split at hroot
    · rename_i heq; exact absurd heq hneVal
    · obtain ⟨sb', hsb', hroot⟩ := bind_eq_ok hroot
      cases Result.ok_injective hroot
      have hgetS' := vec_index_usize_eq hsb'
      rw [hs, cast_u32_usize_val] at hgetS'
      change en.s.substs.val[nd.subst.val]? = some sb at hgetS
      rw [hgetS] at hgetS'; cases hgetS'
      obtain ⟨rn, hrn, hfs, hlen, hsubEq⟩ := hinv.cache.substRoots.2 nd.subst.val sb hgetS
      have hsubEq' : rn.subst = nd.subst := UScalar.eq_of_val_eq hsubEq
      have hsr : (EngineRd en).SubstOptReads rn.subst (CEnv.mk σ.substOpt []).substOpt :=
        .inr ⟨hsubEq'.symm ▸ hne, sb, us, hsubEq'.symm ▸ hgetS, hlvls, hoptEq⟩
      exact ⟨.root hrn hfs hlen hsr, hinv.cache.substRootsOrigin.2 nd.subst.val sb hgetS⟩

theorem world_level_zero {W : World} {en : nbe.Engine} (hw : WorldMatches W en) :
    W.level 0#u32 = some Lvl.zero := hw.levelZero

theorem world_args_empty {W : World} {us : expr_ast.universe_args.UniverseArgs}
    {s : Slice U32}
    (hderef : expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us = ok s)
    (hemp : core.slice.Slice.is_empty s = ok true) :
    W.args us = some [] := by
  have hs : s.val = [] := by
    unfold core.slice.Slice.is_empty at hemp
    have hlen : s.val.length = 0 := by
      have := Result.ok_injective hemp
      simpa using this
    exact List.eq_nil_of_length_eq_zero hlen
  have htoList : Leap.EndStatement.UniverseArgs.toList us = [] := by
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
  simp [World.args, htoList]

/-! ### 2. `FastKeyEnvSpec` Hypothesis (Outside `Proof.Core`) -/

/-- Specification for `nbe.Engine.fast_key_env` (sparse-environment pruning outside `Proof.Core`). -/
def FastKeyEnvSpec (W : World) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.EnvId nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → ¬ HasFree W e →
    (G.handles.env env1).Allows Δ →
    nbe.Engine.fast_key_env en env1 e = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok keyEnv =>
        ∃ σ', EnvRep (EngineRd en') keyEnv σ' ∧
          Agree W e σ' σ ∧ σ'.Restricts σ ∧
          (∀ k, σ.Below k → σ'.Below k) ∧
          UsableBy (G.handles.env env1) (G'.handles.env keyEnv)

/-! ### 3. Component Contracts on `Proof.Core.Functions` (Uniform `Ok`/`Err` `EnginePost`) -/

def EvalResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (env1 : nbe.EnvId) (e : U32) (σ : CEnv)
    (r : core.result.Result nbe.V nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok v =>
      ∃ a, ReadsVal (EngineRd en') v a ∧ ScopedBy σ.Below a ∧
        UsableBy (evalOrigin W Δ G'.handles env1 e) (G'.handles.val v) ∧
        Evidence W G'.locals (evalOrigin W Δ G'.handles env1 e) (.eval σ e a)

def EvalFnSpec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → (G.handles.env env1).Allows Δ →
    fn en env1 e = ok (r, en') →
    EvalResult W G Δ en en' env1 e σ r

def EvalClosureSpec (W : World)
    (fn : (nbe.EnvId × U32) → nbe.Engine → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {c : nbe.EnvId × U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) c.1 σ → (G.handles.env c.1).Allows Δ →
    fn c en = ok (r, en') →
    EvalResult W G Δ en en' c.1 c.2 σ r

def LocalSpec (W : World)
    (fn : nbe.Engine → U32 → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {i : U32} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en →
    fn en i = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok v =>
        ∃ l, G'.locals Δ.context i.val = some l ∧ ReadsVal (EngineRd en') v (l.code i.val) ∧
          Closed (l.code i.val) ∧ G'.handles.val v = .dependent Δ.context

def ApplySpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {f a : nbe.V} {vf va : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) f vf → ReadsVal (EngineRd en) a va →
    (G.handles.val f).Allows Δ → (G.handles.val a).Allows Δ →
    fn en f a = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ vr, ReadsVal (EngineRd en') out vr ∧
          ScopedBy (fun k => vf.Below k ∧ va.Below k) vr ∧
          UsableBy ((G.handles.val f).join (G.handles.val a)) (G'.handles.val out) ∧
          Evidence W G'.locals ((G.handles.val f).join (G.handles.val a)) (.apply vf va vr)

def ApplySpineSpec (W : World)
    (fn : nbe.Engine → nbe.V → U32 → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {f : nbe.V} {sp : U32} {vf : CVal}
    {args : List CVal} {vs : List nbe.V} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) f vf →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (G.handles.val f).Allows Δ → (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en f sp = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ vr, ReadsVal (EngineRd en') out vr ∧
          ScopedBy (fun k => vf.Below k ∧ ∀ a ∈ args, a.Below k) vr ∧
          UsableBy ((G.handles.val f).join (LocalOrigin.joinList (vs.map G.handles.val))) (G'.handles.val out) ∧
          Evidence W G'.locals ((G.handles.val f).join (LocalOrigin.joinList (vs.map G.handles.val)))
            (.applySpine vf args vr)

def ProjectSpec (W : World)
    (fn : nbe.Engine → nbe.V → U32 → U32 → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {s : nbe.V} {n i : U32} {vs : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) s vs → (G.handles.val s).Allows Δ →
    fn en s n i = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ vr, ReadsVal (EngineRd en') out vr ∧ ScopedBy vs.Below vr ∧
          UsableBy (G.handles.val s) (G'.handles.val out) ∧
          Evidence W G'.locals (G.handles.val s) (.project vs n i.val vr)

def StringCtorSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {s : nbe.V} {e : U32}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) s (.str e) →
    fn en s = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => W.StringUnsupported
      | .Ok (some c) =>
        ∃ vc, ReadsVal (EngineRd en') c vc ∧ Closed vc ∧ G'.handles.val c = .independent ∧
          Evidence W G'.locals .independent (.strCtor (.str e) vc)

def CheckedTypeSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ)

def ProjTypeSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → U32 → U32 → Bool →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {s st : nbe.V} {n i : U32} {check : Bool}
    {a A : CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) s a → ReadsVal (EngineRd en) st A →
    (G.handles.val s).Allows Δ → (G.handles.val st).Allows Δ →
    fn en s st n i check = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧
          ScopedBy (fun k => a.Below k ∧ A.Below k) τ ∧
          UsableBy ((G.handles.val s).join (G.handles.val st)) (G'.handles.val t) ∧
          Evidence W G'.locals ((G.handles.val s).join (G.handles.val st))
            (.projType (if check then .full else .io) a A n i.val τ)

def StepResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (v : nbe.V) (a : CVal) (r : core.result.Result (Option nbe.V) nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok none => True
    | .Ok (some out) =>
      ∃ b, ReadsVal (EngineRd en') out b ∧ ScopedBy a.Below b ∧
        UsableBy (G.handles.val v) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val v) (.step a b)

def StepSpec (W : World)
    (fn : nbe.Engine → nbe.V → Bool → Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {whnfFlag : Bool} {a : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a → (G.handles.val v).Allows Δ →
    fn en v whnfFlag = ok (r, en') →
    StepResult W G Δ en en' v a r

def StepClosureSpec (W : World)
    (fn : (nbe.Head × U32 × nbe.V × Bool) → nbe.Engine →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {hd : nbe.Head} {sp : U32} {v : nbe.V} {whnfFlag : Bool}
    {a : CVal} {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).slotVal v = some (.Neutral hd sp) →
    ReadsVal (EngineRd en) v a → (G.handles.val v).Allows Δ →
    fn (hd, sp, v, whnfFlag) en = ok (r, en') →
    StepResult W G Δ en en' v a r

def UnfoldSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → U32 → Bool →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32} {whnfFlag : Bool}
    {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads lvls us →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    W.ClassIs n .Definition → (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en n lvls sp whnfFlag = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some out) =>
        ∃ b, ReadsVal (EngineRd en') out b ∧
          ScopedBy (CVal.neutral (.const n us .Definition) args).Below b ∧
          UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G'.handles.val out) ∧
          Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
            (.step (.neutral (.const n us .Definition) args) b)

def IotaSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → U32 →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32}
    {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads lvls us →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    W.ClassIs n .Recursor → (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en n lvls sp = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some out) =>
        ∃ b, ReadsVal (EngineRd en') out b ∧
          ScopedBy (CVal.neutral (.const n us .Recursor) args).Below b ∧
          UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G'.handles.val out) ∧
          Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
            (.step (.neutral (.const n us .Recursor) args) b)

def QuotSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → U32 →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32}
    {c : nbe.Class} {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads lvls us →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (c = .QuotLift ∨ c = .QuotInd) → W.ClassIs n c →
    (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en n lvls sp = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some out) =>
        ∃ b, ReadsVal (EngineRd en') out b ∧
          ScopedBy (CVal.neutral (.const n us c) args).Below b ∧
          UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G'.handles.val out) ∧
          Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
            (.step (.neutral (.const n us c) args) b)

def WhnfResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (v : nbe.V) (a : CVal) (r : core.result.Result nbe.V nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok out =>
      ∃ b, ReadsVal (EngineRd en') out b ∧ ScopedBy a.Below b ∧
        UsableBy (G.handles.val v) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val v) (.whnf a b)

def WhnfSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    WhnfResult W G Δ en en' v a r

def NeutralWhnfSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {slot : nbe.Slot} {hd : nbe.Head} {sp : U32}
    {a : CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → en.s.vals.val[v.val]? = some slot → slot.val = .Neutral hd sp →
    ReadsVal (EngineRd en) v a → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    WhnfResult W G Δ en en' v a r

def ObserveWhnfSpec (W : World)
    (fn : nbe.Engine → nbe.V → U32 → Usize →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {nm : U32} {start : Usize}
    {slot : nbe.Slot} {hd : nbe.Head} {sp : U32}
    {a : CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → en.s.vals.val[v.val]? = some slot → slot.val = .Neutral hd sp →
    ReadsVal (EngineRd en) v a → (G.handles.val v).Allows Δ →
    fn en v nm start = ok (r, en') →
    WhnfResult W G Δ en en' v a r

def TrailOK (W : World) (G : Ghost) (en : nbe.Engine) (cur : nbe.V) (aCur : CVal)
    (trail : List nbe.V) : Prop :=
  ∀ node ∈ trail,
    ∃ sl h0 sp0 a0, en.s.vals.val[node.val]? = some sl ∧ sl.val = .Neutral h0 sp0 ∧
      ReadsVal (EngineRd en) node a0 ∧ ScopedBy a0.Below aCur ∧
      UsableBy (G.handles.val node) (G.handles.val cur) ∧
      Evidence W G.locals (G.handles.val node) (.whnf a0 aCur)

def WhnfWalkLoop0Spec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → smallvec.SmallVec (Array nbe.V 8#usize) nbe.V →
      env.Environment → synthetic.Context →
      Result (_root_.Sum (nbe.Engine × nbe.V × smallvec.SmallVec (Array nbe.V 8#usize) nbe.V × U32)
        ((core.result.Result nbe.V nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {en : nbe.Engine} {v0 cur : nbe.V}
    {trail : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {slot : nbe.Slot} {hd : nbe.Head} {sp : U32} {aCur : CVal}
    {out : _root_.Sum (nbe.Engine × nbe.V × smallvec.SmallVec (Array nbe.V 8#usize) nbe.V × U32)
      ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)},
    Inv W G Δ en → en.s.vals.val[cur.val]? = some slot → slot.val = .Neutral hd sp →
    ReadsVal (EngineRd en) cur aCur → (G.handles.val cur).Allows Δ →
    TrailOK W G en cur aCur trail.data.val →
    fn en v0 cur trail e1 c1 = ok out →
    (∀ res en', out = _root_.Sum.inr (res, en') →
      ∃ G' err, res = core.result.Result.Err err ∧ EnginePost W G Δ en en' G') ∧
    (∀ en' res trail' u, out = _root_.Sum.inl (en', res, trail', u) →
      ∃ G' b, EnginePost W G Δ en en' G' ∧
        ReadsVal (EngineRd en') res b ∧ ScopedBy aCur.Below b ∧
        UsableBy (G.handles.val cur) (G'.handles.val res) ∧
        Evidence W G'.locals (G.handles.val cur) (.whnf aCur b) ∧
        TrailOK W G' en' res b trail'.data.val)

/-! ### 4. Simultaneous `CoreContract` and Admissibility on `Proof.Core` -/

/-- Combined contract for the 6 physical-gate functions (14 `Proof.Core` components) plus
their direct in-block callees. Every component satisfies uniform `EnginePost` on both
`Ok` and `Err` exits. -/
def CoreContract (W : World) (fs : Proof.Core.Functions) : Prop :=
  EvalFnSpec W (Proof.Core.eval fs) ∧
  EvalFnSpec W (Proof.Core.eval_leaf fs) ∧
  EvalFnSpec W (Proof.Core.eval_memo fs) ∧
  EvalClosureSpec W (Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs) ∧
  EvalClosureSpec W (Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs) ∧
  EvalClosureSpec W (Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs) ∧
  EvalFnSpec W (Proof.Core.eval_compound fs) ∧
  EvalFnSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval fs) ∧
  LocalSpec W (Proof.Core.local fs) ∧
  ApplySpec W (Proof.Core.apply fs) ∧
  ApplySpineSpec W (Proof.Core.apply_spine fs) ∧
  ProjectSpec W (Proof.Core.project fs) ∧
  StringCtorSpec W (Proof.Core.string_constructor fs) ∧
  CheckedTypeSpec W (Proof.Core.checked_type fs) ∧
  ProjTypeSpec W (Proof.Core.projection_type fs) ∧
  StepSpec W (Proof.Core.step fs) ∧
  StepClosureSpec W (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once fs) ∧
  UnfoldSpec W (Proof.Core.unfold fs) ∧
  IotaSpec W (Proof.Core.iota fs) ∧
  QuotSpec W (Proof.Core.quot fs) ∧
  WhnfSpec W (Proof.Core.whnf fs) ∧
  ObserveWhnfSpec W (Proof.Core.observe_whnf fs) ∧
  NeutralWhnfSpec W (Proof.Core.whnf_walk fs) ∧
  WhnfWalkLoop0Spec W (Proof.Core.whnf_walk_loop0 fs) ∧
  NeutralWhnfSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf fs)

theorem CoreContract_admissible (W : World) :
    Lean.Order.admissible (CoreContract W) := by
  unfold CoreContract
  repeat' apply Lean.Order.admissible_and
  · exact Proof.Core.eval.admissible (EvalFnSpec W) (by unfold EvalFnSpec; admissible_call_eq_ok)
  · exact Proof.Core.eval_leaf.admissible (EvalFnSpec W) (by unfold EvalFnSpec; admissible_call_eq_ok)
  · exact Proof.Core.eval_memo.admissible (EvalFnSpec W) (by unfold EvalFnSpec; admissible_call_eq_ok)
  · exact Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible
      (EvalClosureSpec W) (by unfold EvalClosureSpec; admissible_call_eq_ok)
  · exact Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible
      (EvalClosureSpec W) (by unfold EvalClosureSpec; admissible_call_eq_ok)
  · exact Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible
      (EvalClosureSpec W) (by unfold EvalClosureSpec; admissible_call_eq_ok)
  · exact Proof.Core.eval_compound.admissible (EvalFnSpec W) (by unfold EvalFnSpec; admissible_call_eq_ok)
  · exact Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.admissible (EvalFnSpec W)
      (by unfold EvalFnSpec; admissible_call_eq_ok)
  · exact Proof.Core.local.admissible (LocalSpec W) (by unfold LocalSpec; admissible_call_eq_ok)
  · exact Proof.Core.apply.admissible (ApplySpec W) (by unfold ApplySpec; admissible_call_eq_ok)
  · exact Proof.Core.apply_spine.admissible (ApplySpineSpec W) (by unfold ApplySpineSpec; admissible_call_eq_ok)
  · exact Proof.Core.project.admissible (ProjectSpec W) (by unfold ProjectSpec; admissible_call_eq_ok)
  · exact Proof.Core.string_constructor.admissible (StringCtorSpec W) (by unfold StringCtorSpec; admissible_call_eq_ok)
  · exact Proof.Core.checked_type.admissible (CheckedTypeSpec W) (by unfold CheckedTypeSpec; admissible_call_eq_ok)
  · exact Proof.Core.projection_type.admissible (ProjTypeSpec W) (by unfold ProjTypeSpec; admissible_call_eq_ok)
  · exact Proof.Core.step.admissible (StepSpec W) (by unfold StepSpec; admissible_call_eq_ok)
  · exact Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once.admissible
      (StepClosureSpec W) (by unfold StepClosureSpec; admissible_call_eq_ok)
  · exact Proof.Core.unfold.admissible (UnfoldSpec W) (by unfold UnfoldSpec; admissible_call_eq_ok)
  · exact Proof.Core.iota.admissible (IotaSpec W) (by unfold IotaSpec; admissible_call_eq_ok)
  · exact Proof.Core.quot.admissible (QuotSpec W) (by unfold QuotSpec; admissible_call_eq_ok)
  · exact Proof.Core.whnf.admissible (WhnfSpec W) (by unfold WhnfSpec; admissible_call_eq_ok)
  · exact Proof.Core.observe_whnf.admissible (ObserveWhnfSpec W) (by unfold ObserveWhnfSpec; admissible_call_eq_ok)
  · exact Proof.Core.whnf_walk.admissible (NeutralWhnfSpec W) (by unfold NeutralWhnfSpec; admissible_call_eq_ok)
  · exact Proof.Core.whnf_walk_loop0.admissible (WhnfWalkLoop0Spec W) (by unfold WhnfWalkLoop0Spec; admissible_call_eq_ok)
  · exact Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf.admissible (NeutralWhnfSpec W)
      (by unfold NeutralWhnfSpec; admissible_call_eq_ok)

end Layered.Nbe.Physical
