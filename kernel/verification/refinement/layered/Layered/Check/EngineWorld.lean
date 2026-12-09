import Layered.Check.ArcLaw
import Layered.Check.VerdictProvenance
import Layered.Check.Instantiate
import Layered.Check.InputPrefix

/-!
# The World of an Engine

`engineWorld en` reads every component of the physical world off the engine: nodes and source
levels from its term arena, levels by evaluation, declarations and names from its environment, and
native authorization from the displayed operation name and its verifier receipt. The fields of `WorldMatches` that depend only
on the engine and its term store hold for it outright.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The view an engine exposes (`nbe.rs:1140`). -/
def engineView (en : nbe.Engine) : nbe.View :=
  ⟨en.t, en.s, en.packed, en.extra, en.decl_meta, en.env, en.known⟩

theorem view_eq {en : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view en = Result.ok vw) :
    vw = engineView en := by
  unfold nbe.Engine.view at h
  exact (Result.ok_injective h).symm

def SameFork {α : Type} (a a' : verified_arena.Arena α) : Prop :=
  a.«private» = true → a'.«private» = true ∧ a'.base = a.base

/-- `t'` keeps the packing of `t`'s arena bases and, under the `Arc::get_mut` law, of its level map's base. -/
structure PackingKeep (t t' : term.Terms) : Prop where
  packed : t'.scope.packed.base.flat = t.scope.packed.base.flat
  extra : t'.scope.extra.base.flat = t.scope.extra.base.flat
  level_args : t'.scope.level_args.base.flat = t.scope.level_args.base.flat
  wide_masks : t'.scope.wide_masks.base.flat = t.scope.wide_masks.base.flat
  nats : t'.scope.nats.base.flat = t.scope.nats.base.flat
  strs : t'.scope.strs.base.flat = t.scope.strs.base.flat
  free_bounds : t'.scope.free_bounds.base.flat = t.scope.free_bounds.base.flat
  levels : t'.u.levels.base.flat = t.u.levels.base.flat
  map : ArcGetMutLaw → t'.u.map.base.flat = t.u.map.base.flat

theorem PackingKeep.refl (t : term.Terms) : PackingKeep t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem PackingKeep.trans {a b c : term.Terms} (h : PackingKeep a b) (h' : PackingKeep b c) : PackingKeep a c :=
  ⟨h'.packed.trans h.packed, h'.extra.trans h.extra, h'.level_args.trans h.level_args,
    h'.wide_masks.trans h.wide_masks, h'.nats.trans h.nats, h'.strs.trans h.strs,
    h'.free_bounds.trans h.free_bounds, h'.levels.trans h.levels,
    fun hArc => (h'.map hArc).trans (h.map hArc)⟩

/-- Every term arena of `t'` keeps the fork of `t`'s. -/
structure TermsSameFork (t t' : term.Terms) : Prop where
  packed : SameFork t.scope.packed t'.scope.packed
  extra : SameFork t.scope.extra t'.scope.extra
  level_args : SameFork t.scope.level_args t'.scope.level_args
  wide_masks : SameFork t.scope.wide_masks t'.scope.wide_masks
  nats : SameFork t.scope.nats t'.scope.nats
  strs : SameFork t.scope.strs t'.scope.strs
  free_bounds : SameFork t.scope.free_bounds t'.scope.free_bounds
  levels : SameFork t.u.levels t'.u.levels

/-- The structural obligation for a returning native authorization, including a private fork. -/
def VerifierFrame : Prop :=
  ∀ (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl)
      (kn : nbe.Known) (vs : NativeVerdicts) (n : U32) (b : Bool) (t' : term.Terms) (vs' : NativeVerdicts),
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → EnvOK t ev ctx rows →
    nbe.Known.new ev ctx = Result.ok kn → KnownResolutions ev ctx kn → DeclsClosed t ev → VerdictsOK t ev ctx vs →
    native.authorized t ev ctx vs n = Result.ok (b, t', vs') →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    TermArenasEq t'.scope t.scope ∧ arenaVals t'.u.levels = arenaVals t.u.levels ∧
    TermsSameFork t t' ∧ PackingKeep t t'

/-- The world read off an engine. -/
noncomputable def engineWorld (en : nbe.Engine) : World := by
  classical exact
  { node := fun e => termCell en.t.scope e.val
    srcLevel := fun l => arenaCell en.t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell en.t.u.levels) l u then some h.choose else none
    decl := fun n => if h : ∃ d, nbe.View.decl (engineView en) n = Result.ok (some d) then some (declInfo h.choose)
      else none
    known := en.known
    natOp := fun n => if h : ∃ op s, nbe.View.name (engineView en) n = Result.ok s ∧ native.Op.of s = Result.ok (some op)
      then some h.choose else none
    authorized := fun n => (∃ op s, nbe.View.name (engineView en) n = Result.ok s ∧ native.Op.of s = Result.ok (some op)) ∧
      NativeMatch en.t en.env en.context n }

/-- An owner can pass every recognized positive entry to the evaluator. -/
theorem VerdictsOK.nativeOK_for {en : nbe.Engine} {s : nbe.Store} {ev : env.Environment}
    (hv : VerdictsOK en.t en.env en.context s.native) : NativeOK (engineWorld en) ⟨s, ev⟩ := by
  intro n yes hmem hy op hop
  subst yes
  refine ⟨?_, hv n hmem⟩
  simp only [engineWorld] at hop
  split at hop
  · assumption
  · cases hop

theorem VerdictsOK.nativeOK {en : nbe.Engine}
    (hv : VerdictsOK en.t en.env en.context en.s.native) : NativeOK (engineWorld en) (EngineRd en) :=
  hv.nativeOK_for

variable {en : nbe.Engine}

theorem engineWorld_level {l : U32} {u : Lvl} :
    (engineWorld en).level l = some u ↔ LvlEval (arenaCell en.t.u.levels) l u := by
  classical
  simp only [engineWorld]
  split
  · rename_i h
    constructor
    · intro he; cases he; exact h.choose_spec
    · intro hu; rw [LvlEval.functional h.choose_spec hu]
  · rename_i h
    exact ⟨fun he => (by cases he), fun hu => absurd ⟨u, hu⟩ h⟩

theorem engineWorld_srcLevels (hw : InMemoryArenaWF en.t.u.levels) :
    SourceLevelsMatch (engineWorld en) en.t :=
  ⟨hw, fun _ _ => engineWorld_level.mpr, fun _ _ _ => engineWorld_level.mp⟩

/-- The engine's frozen packed and extra overlays agree with its term arenas. -/
def NodeOverlayOK (en : nbe.Engine) : Prop :=
  PackedOverlayOK en ∧ ∀ k x, en.extra.val[k]? = some x → arenaCell en.t.scope.extra k = some x

theorem mapM_option_forall₂ {α β : Type} (g : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM g = some ys → List.Forall₂ (fun x y => g x = some y) xs ys
  | [], ys, h => by simp at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    exact .cons hy (mapM_option_forall₂ g xs ys' hys')

theorem forall₂_getElem' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]
  | _, _, .nil, _, h1, _ => absurd h1 (by simp)
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ hrest, i + 1, h1, h2 =>
    forall₂_getElem' hrest i (by simpa using h1) (by simpa using h2)

theorem vec_push_val {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = Result.ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
  · exact absurd h fail_not_ok

theorem universeArgsOfList_toList {ls : List U32} {us : expr_ast.universe_args.UniverseArgs}
    (h : universeArgsOfList ls = some us) : UniverseArgs.toList us = ls := by
  unfold universeArgsOfList at h
  split at h
  · cases h; rename_i hl; subst hl; rfl
  · split at h
    · cases h; simp [UniverseArgs.toList, alloc.vec.Vec.val, Slice.from_val]
    · cases h

theorem smallvec_push_val {v w : smallvec.SmallVec (Array U32 4#usize) U32} {x : U32}
    (h : smallvec.SmallVec.push (ArrayT4.Insts.SmallvecArray U32) v x = Result.ok w) :
    w.data.val = v.data.val ++ [x] := by
  unfold smallvec.SmallVec.push at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact vec_push_val hd

theorem smallvec_with_capacity_val {n : Usize} {v : smallvec.SmallVec (Array U32 4#usize) U32}
    (h : smallvec.SmallVec.with_capacity (ArrayT4.Insts.SmallvecArray U32) n = Result.ok v) : v.data.val = [] := by
  unfold smallvec.SmallVec.with_capacity at h
  obtain ⟨sz, -, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

theorem level_args_loop_spec {s : scope_backend.Storage} {off len : Usize} {ls : List U32}
    (hw : InMemoryArenaWF s.level_args) (hlb : arenaLen s.level_args < 2 ^ 31)
    (hlen : ls.length = len.val)
    (hcell : ∀ j (hj : j < ls.length), arenaCell s.level_args (off.val + 1 + j) = some ls[j]) :
    ∀ (k : Nat) (out res : smallvec.SmallVec (Array U32 4#usize) U32) (i : Usize),
      len.val - i.val = k → i.val ≤ len.val →
      scope_backend.Storage.level_args_at_loop s off len out i = Result.ok res →
      res.data.val = out.data.val ++ ls.drop i.val
  | 0, out, res, i, hk, hi, h => by
    unfold scope_backend.Storage.level_args_at_loop at h
    have hn : ¬ i < len := fun hlt => by have : i.val < len.val := hlt; omega
    rw [if_neg hn] at h
    cases Result.ok_injective h
    have : ls.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | k + 1, out, res, i, hk, hi, h => by
    unfold scope_backend.Storage.level_args_at_loop at h
    have hlt : i < len := by show i.val < len.val; omega
    rw [if_pos hlt] at h
    simp only [lift, bind_ok] at h
    obtain ⟨x, hx, hB⟩ := bind_eq_ok h
    obtain ⟨out1, hout1, hC⟩ := bind_eq_ok hB
    have hiL : i.val < ls.length := by omega
    have hc := hcell i.val hiL
    have hlt2 : off.val + 1 + i.val < arenaLen s.level_args := arenaCell_some_lt hw hc
    have hu := u32_max_le_usize_max
    have hU : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    have h1v : (1#usize : Usize).val = 1 := rfl
    have h1 : (Usize.wrapping_add off 1#usize).val = off.val + 1 :=
      Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
    have h2 : (Usize.wrapping_add (Usize.wrapping_add off 1#usize) i).val = off.val + 1 + i.val := by
      rw [Leap.Refinement.Models.usize_wrapping_add_val _ _ (by rw [h1]; omega), h1]
    have hx' := arenaCell_of_index (a := s.level_args) hx
    rw [h2, hc] at hx'
    cases hx'
    have hi4 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
    have ih := level_args_loop_spec hw hlb hlen hcell k _ _ _ (by rw [hi4]; omega) (by rw [hi4]; omega) hC
    rw [ih, hi4, smallvec_push_val hout1, List.drop_eq_getElem_cons hiL]
    simp

theorem const_universe_args_spec {s : scope_backend.Storage} {p : scope_backend.PackedNode}
    {ls : List U32} {sv : smallvec.SmallVec (Array U32 4#usize) U32}
    (hw : InMemoryArenaWF s.level_args) (hlb : arenaLen s.level_args < 2 ^ 31)
    (hcl : constLevels s p = some ls)
    (h : scope_backend.Storage.const_universe_args_from_packed s p = Result.ok sv) : sv.data.val = ls := by
  unfold scope_backend.Storage.const_universe_args_from_packed at h
  obtain ⟨clt, hclt, h⟩ := bind_eq_ok h
  cases clt with
  | Empty =>
    have h0 := dcl_empty hclt
    unfold smallvec.SmallVec.new at h
    cases Result.ok_injective h
    simp only [constLevels, h0, ↓reduceIte, Option.some.injEq] at hcl
    subst hcl; rfl
  | Single l =>
    obtain ⟨h0, hwd, hl⟩ := dcl_single hclt
    obtain ⟨out, hout, h⟩ := bind_eq_ok h
    unfold smallvec.SmallVec.new at hout
    cases Result.ok_injective hout
    rw [smallvec_push_val h]
    simp only [constLevels, h0, hwd, ↓reduceIte, ne_eq, not_false_eq_true, Option.some.injEq] at hcl
    subst hcl; subst hl; rfl
  | Pooled off =>
    obtain ⟨h0, hz, hoff⟩ := dcl_pooled hclt
    unfold scope_backend.Storage.level_args_at at h
    obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨out, hout, h⟩ := bind_eq_ok h
    have hc0 := arenaCell_of_index (a := s.level_args) hn0
    simp only [constLevels, h0, hz, ↓reduceIte, ne_eq, not_true_eq_false, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hcl
    obtain ⟨len, hlenc, hmap⟩ := hcl
    rw [← hoff, hc0] at hlenc
    cases hlenc
    have hf := mapM_option_forall₂ _ _ _ hmap
    have hlen : ls.length = (UScalar.cast .Usize n0 : Usize).val := by
      rw [← hf.length_eq, List.length_range, cast_usize_val]
    have hcell : ∀ j (hj : j < ls.length), arenaCell s.level_args (off.val + 1 + j) = some ls[j] := by
      intro j hj
      have := forall₂_getElem' hf j (by rw [List.length_range]; rw [hlen, cast_usize_val] at hj; exact hj) hj
      simpa [hoff] using this
    have hres := level_args_loop_spec hw hlb hlen hcell _ out sv 0#usize rfl (by simp) h
    rw [hres, smallvec_with_capacity_val hout]
    simp

private theorem slice_get_eq_ew {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = Result.ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

theorem view_extra_arena (hnb : NodeOverlayOK en) {i : U32} {arr : Array U32 2#usize}
    (h : nbe.View.impl.extra (engineView en) i = Result.ok arr) : arenaCell en.t.scope.extra i.val = some arr := by
  unfold nbe.View.impl.extra at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some pr =>
    cases Result.ok_injective h
    have hg := slice_get_eq_ew ho
    rw [cast_usize_val] at hg
    exact hnb.2 _ _ hg.symm
  | none =>
    unfold scope_backend.Storage.extra_pair at h
    simp only [lift, bind_ok] at h
    have hc := arenaCell_of_index (a := en.t.scope.extra) h
    rwa [cast_usize_val] at hc

theorem terms_deref_eq {t : term.Terms} {st : scope_backend.Storage}
    (h : term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok st) : st = t.scope := by
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  exact (Result.ok_injective h).symm

/-- A packed read through the engine's view decodes, field by field, to the world's node. -/
theorem engineWorld_packed (hok : TermStoreOK en.t.u.levels en.t.scope) (hnb : NodeOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
    nbe.Engine.view en = Result.ok vw → nbe.View.impl.packed vw e = Result.ok p →
    ∃ n, (engineWorld en).node e = some n ∧
      (p.kind = .Bound → n = .Bound p.a) ∧
      (p.kind = .Free → n = .Free p.a) ∧
      (p.kind = .Sort → n = .«Sort» p.a) ∧
      (p.kind = .Const → ∃ us, n = .Const p.a us ∧
        (p.b = 0#u32 → Leap.EndStatement.UniverseArgs.toList us = []) ∧
        ∀ ls, nbe.View.universe_args vw e = Result.ok ls → ls.data.val = Leap.EndStatement.UniverseArgs.toList us) ∧
      (p.kind = .App → n = .App p.a p.b) ∧
      (p.kind = .Lam → n = .Lam p.a p.b) ∧
      (p.kind = .Pi → n = .Pi p.a p.b) ∧
      (p.kind = .Let → ∃ v b, n = .Let p.a v b ∧
        ∀ arr, nbe.View.impl.extra vw p.b = Result.ok arr → arr.val[0]? = some v ∧ arr.val[1]? = some b) ∧
      (p.kind = .Proj → ∃ tn idx, n = .Proj tn idx p.a ∧
        ∀ arr, nbe.View.impl.extra vw p.b = Result.ok arr → arr.val[0]? = some tn ∧ arr.val[1]? = some idx) ∧
      (p.kind = .Nat → ∃ bv, n = .Nat bv ∧
        ∀ st bv', term.Terms.Insts.CoreOpsDerefDerefStorage.deref en.t = Result.ok st →
          scope_backend.Storage.nat_literal_at st p.a = Result.ok bv' → bv' = bv) ∧
      (p.kind = .Str → ∃ s, n = .Str s ∧
        ∀ s', nbe.View.str_literal vw e = Result.ok s' →
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (alloc.sync.Arc.deref s) = Result.ok s') := by
  intro vw e p hvw hp
  have hvwE := view_eq hvw
  subst hvwE
  obtain ⟨hc, raw, hr⟩ := view_packed_cell hok hnb.1 hvw hp
  obtain ⟨n, hn⟩ : ∃ n, termCell en.t.scope e.val = some n := by cases hr <;> exact ⟨_, ‹_›⟩
  have hpt : packedTerm en.t.scope p = some n := by
    rw [termCell_eq, hc, Option.bind_some] at hn; exact hn
  refine ⟨n, hn, ?_⟩
  unfold packedTerm at hpt
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_,
    fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · simp only [hk, Option.some.injEq] at hpt; exact hpt.symm
  · simp only [hk, Option.some.injEq] at hpt; exact hpt.symm
  · simp only [hk, Option.some.injEq] at hpt; exact hpt.symm
  · simp only [hk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hpt
    obtain ⟨ls, hls, us, hus, rfl⟩ := hpt
    have htl := universeArgsOfList_toList hus
    refine ⟨us, rfl, fun hb0 => ?_, fun ls' hua => ?_⟩
    · simp only [constLevels, hb0, ↓reduceIte, Option.some.injEq] at hls
      rw [htl, ← hls]
    · unfold nbe.View.universe_args at hua
      obtain ⟨st, hst, hua⟩ := bind_eq_ok hua
      obtain ⟨pn, hpn, hua⟩ := bind_eq_ok hua
      cases terms_deref_eq hst
      cases Result.ok_injective (hp.symm.trans hpn)
      rw [htl]
      exact const_universe_args_spec hok.store.level_args hok.store.levelArgsBound hls hua
  · simp only [hk, Option.some.injEq] at hpt; exact hpt.symm
  · simp only [hk, Option.some.injEq] at hpt; exact hpt.symm
  · simp only [hk, Option.some.injEq] at hpt; exact hpt.symm
  · simp only [hk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hpt
    obtain ⟨x, hx, v, hv, b, hb, rfl⟩ := hpt
    refine ⟨v, b, rfl, fun arr harr => ?_⟩
    have ha := view_extra_arena hnb harr
    rw [hx] at ha
    cases ha
    exact ⟨hv, hb⟩
  · simp only [hk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hpt
    obtain ⟨x, hx, tn, htn, idx, hidx, rfl⟩ := hpt
    refine ⟨tn, idx, rfl, fun arr harr => ?_⟩
    have ha := view_extra_arena hnb harr
    rw [hx] at ha
    cases ha
    exact ⟨htn, hidx⟩
  · simp only [hk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hpt
    obtain ⟨bv, hbv, rfl⟩ := hpt
    refine ⟨bv, rfl, fun st bv' hst hnat => ?_⟩
    cases terms_deref_eq hst
    unfold scope_backend.Storage.nat_literal_at at hnat
    simp only [lift, bind_ok] at hnat
    obtain ⟨a, ha, hnat⟩ := bind_eq_ok hnat
    have hca := arenaCell_of_index (a := en.t.scope.nats) ha
    rw [cast_usize_val, hbv] at hca
    cases hca
    exact (Result.ok_injective hnat).symm
  · simp only [hk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hpt
    obtain ⟨sv, hsv, rfl⟩ := hpt
    refine ⟨sv, rfl, fun s' hstr => ?_⟩
    unfold nbe.View.str_literal at hstr
    obtain ⟨st, hst, hstr⟩ := bind_eq_ok hstr
    obtain ⟨pn, hpn, hstr⟩ := bind_eq_ok hstr
    cases terms_deref_eq hst
    cases Result.ok_injective (hp.symm.trans hpn)
    unfold scope_backend.PackedNode.unary scope_backend.Storage.str_literal_at at hstr
    simp only [lift, bind_ok] at hstr
    obtain ⟨a, ha, hstr⟩ := bind_eq_ok hstr
    have hca := arenaCell_of_index (a := en.t.scope.strs) ha
    rw [cast_usize_val, hsv] at hca
    cases hca
    exact hstr

/-- The universe arguments the view reads at a constant are the world node's. -/
theorem engineWorld_universeArgs (hok : TermStoreOK en.t.u.levels en.t.scope) (hnb : NodeOverlayOK en) :
    ∀ (vw : nbe.View) (e n : U32) (tus : expr_ast.universe_args.UniverseArgs) us,
    nbe.Engine.view en = Result.ok vw → (engineWorld en).node e = some (.Const n tus) →
    nbe.View.universe_args vw e = Result.ok us →
    us.data.val = Leap.EndStatement.UniverseArgs.toList tus := by
  intro vw e n tus us hvw hnode hua
  have hua0 := hua
  unfold nbe.View.universe_args at hua0
  obtain ⟨st, hst, hua1⟩ := bind_eq_ok hua0
  obtain ⟨pn, hpn, -⟩ := bind_eq_ok hua1
  have hvwE := view_eq hvw
  subst hvwE
  have hc := (view_packed_cell hok hnb.1 hvw hpn).1
  have hk : pn.kind = .Const := by
    have hpt : packedTerm en.t.scope pn = some (.Const n tus) := by
      have h0 : termCell en.t.scope e.val = some (.Const n tus) := hnode
      rw [termCell_eq, hc, Option.bind_some] at h0; exact h0
    unfold packedTerm at hpt
    cases hk : pn.kind <;> simp [hk, Option.bind_eq_some_iff] at hpt
    rfl
  obtain ⟨n', hn', -, -, -, hconst, -⟩ := engineWorld_packed hok hnb _ e pn hvw hpn
  obtain ⟨us', heq, -, hall⟩ := hconst hk
  rw [hnode, heq] at hn'
  cases hn'
  exact hall us hua

theorem engineWorld_decl :
    ∀ (vw : nbe.View) (n : U32) (d : env.Decl),
      nbe.Engine.view en = Result.ok vw → nbe.View.decl vw n = Result.ok (some d) →
      ∃ di, (engineWorld en).decl n = some di ∧ di.params = d.params.val ∧ di.ty = d.ty ∧
        di.kind = d.kind ∧ di.unsafe_ = d.unsafe_ ∧ di.partial_ = d.«partial» := by
  classical
  intro vw n d hvw hd
  rw [view_eq hvw] at hd
  have hex : ∃ d, nbe.View.decl (engineView en) n = Result.ok (some d) := ⟨d, hd⟩
  have hch : hex.choose = d := by
    have h2 := hex.choose_spec.symm.trans hd
    have := Result.ok_injective h2
    cases this
    rfl
  refine ⟨declInfo d, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [engineWorld, hex, ↓reduceDIte, hch]

theorem engineWorld_levelZero (hw : LevelArenaWF en.t.u.levels) :
    (engineWorld en).level 0#u32 = some Lvl.zero :=
  engineWorld_level.mpr (.zero hw.zeroAt0)

theorem engineWorld_levelDefined (hok : StoreOK en.t.u.levels en.t.scope)
    (hw : LevelArenaWF en.t.u.levels) :
    ∀ (e l : U32), (engineWorld en).node e = some (.«Sort» l) → ((engineWorld en).level l).isSome := by
  intro e l hn
  have hin := hok.terms.levelsIn e.val _ hn
  obtain ⟨u, hu⟩ := lvlEval_exists hw _ l rfl hin
  rw [engineWorld_level.mpr hu]; rfl

theorem engineWorld_argsDefined (hok : StoreOK en.t.u.levels en.t.scope)
    (hw : LevelArenaWF en.t.u.levels) :
    ∀ (e n : U32) (us : expr_ast.universe_args.UniverseArgs),
      (engineWorld en).node e = some (.Const n us) → ((engineWorld en).args us).isSome := by
  intro e n us hn
  have hin := hok.terms.levelsIn e.val _ hn
  unfold World.args
  have key : ∀ (xs : List U32), (∀ l ∈ xs, l.val < arenaLen en.t.u.levels) →
      (xs.mapM (engineWorld en).level).isSome := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      obtain ⟨u, hu⟩ := lvlEval_exists hw _ x rfl (hx x (.head _))
      obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (ih (fun l hl => hx l (.tail _ hl)))
      simp [List.mapM_cons, engineWorld_level.mpr hu, hls]
  exact key _ hin

theorem engineWorld_natOp :
    ∀ (vw : nbe.View) (n : U32) (s : Str) (op : native.Op),
      nbe.Engine.view en = Result.ok vw → nbe.View.name vw n = Result.ok s → native.Op.of s = Result.ok (some op) →
      (engineWorld en).natOp n = some op := by
  classical
  intro vw n s op hvw hs hop
  rw [view_eq hvw] at hs
  have hex : ∃ op s, nbe.View.name (engineView en) n = Result.ok s ∧ native.Op.of s = Result.ok (some op) :=
    ⟨op, s, hs, hop⟩
  simp only [engineWorld, hex, ↓reduceDIte]
  obtain ⟨s', hs', hop'⟩ := hex.choose_spec
  have hsEq := Result.ok_injective (hs'.symm.trans hs)
  subst hsEq
  have := Result.ok_injective (hop'.symm.trans hop)
  simpa using this

/-- Static world determined solely by `(t, ev, ctx, kn)`, equal to `engineWorld en` for every
engine constructed over those four static components. -/
noncomputable def staticWorld (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (kn : nbe.Known) : World := by
  classical exact
  { node := fun e => termCell t.scope e.val
    srcLevel := fun l => arenaCell t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell t.u.levels) l u then some h.choose else none
    decl := fun n =>
      if h : ∃ d : env.Decl, env.Environment.get_opt ev n = Result.ok (some d)
      then some (declInfo h.choose) else none
    known := kn
    natOp := fun n =>
      if h : ∃ op s, (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ native.Op.of s = Result.ok (some op)
      then some h.choose else none
    authorized := fun n =>
      (∃ op s, (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ native.Op.of s = Result.ok (some op)) ∧
      NativeMatch t ev ctx n }

theorem engineWorld_eq_staticWorld {en : nbe.Engine} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (ht : en.t = t) (henv : en.env = ev) (hctx : en.context = ctx) (hkn : en.known = kn) :
    engineWorld en = staticWorld t ev ctx kn := by
  subst ht henv hctx hkn
  unfold engineWorld staticWorld nbe.View.decl nbe.View.name engineView
  rfl

/-- Use the transported receipts of the selected map at the checking context. -/
theorem VerdictsOK.nativeOK_static {t ev ctx kn} {s : nbe.Store} {reader : env.Environment}
    (receipts : VerdictsOK t ev ctx s.native) : NativeOK (staticWorld t ev ctx kn) ⟨s, reader⟩ := by
  intro n yes hm hy op hop
  subst yes
  refine ⟨?_, receipts n hm⟩
  simp only [staticWorld] at hop
  split at hop
  · assumption
  · cases hop

end Layered.Check
