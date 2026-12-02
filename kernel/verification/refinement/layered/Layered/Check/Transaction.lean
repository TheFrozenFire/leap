import Layered.Check.EnvTransaction
import Layered.Check.EntryPointsSoundness

/-!
# Input Transactions (`parse/transaction.rs`)

`Terms::rewind` (`term.rs:174-177`) to the mark of an earlier `Terms` whose arenas are prefixes of
the current ones gives back exactly those arenas, with the free-name cache restricted to them and
the other caches emptied, so the term-store invariants of the earlier `Terms` hold again.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

private theorem usize_sub_ok' {x y z : Usize} (h : x - y = Result.ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have hs := UScalar.sub_equiv x y
  rw [h] at hs
  simp only [Result.match.ok] at hs
  exact ⟨hs.1, by omega⟩

/-- A successful `Arena::drain_from` keeps the first `n` cells of an in-memory arena. -/
theorem arena_drain_from_vals {α : Type} (hArc : ArcGetMutLaw) {a a' : verified_arena.Arena α} {n : Usize}
    {rem : alloc.vec.Vec α} (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.drain_from a n = Result.ok (some rem, a')) :
    InMemoryArenaWF a' ∧ arenaVals a' = (arenaVals a).take n.val := by
  have hb := hwf.baseLen
  have hbd := hwf.bounded
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len] at h
  split at h
  · rename_i hge
    have hge' : a.base.len.val ≤ n.val := by simpa [GE.ge, UScalar.le_equiv] using hge
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hsub := usize_sub_ok' hi2
    obtain ⟨⟨v, v1⟩, hsp, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold alloc.vec.Vec.split_off at hsp
    split at hsp
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
      refine ⟨⟨hwf.unpacked, hb, ?_⟩, ?_⟩
      · simp only [arenaLen, alloc.vec.Vec.from_val, List.length_take] at hbd ⊢
        omega
      · simp only [arenaVals, alloc.vec.Vec.from_val]
        rw [List.take_append, List.take_of_length_le (l := a.base.values.val) (i := n.val) (by omega), hsub.2, hb]
    · simp at hsp
  · rename_i hlt
    have hlt' : n.val < a.base.len.val := by simpa [GE.ge, UScalar.le_equiv] using hlt
    split at h
    · cases Result.ok_injective h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      simp only [alloc.vec.Vec.is_empty] at hb1
      cases Result.ok_injective hb1
      split at h
      · rename_i hemp
        have htail : a.tail.val = [] := List.isEmpty_iff.mp hemp
        split at h
        · cases Result.ok_injective h
        · obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          simp only [storage.Base.can_rewind, hwf.unpacked] at hb2
          cases Result.ok_injective hb2
          simp only [↓reduceIte] at h
          obtain ⟨⟨v, base1⟩, hsp, h⟩ := bind_eq_ok h
          simp only [storage.Base.split_off, hwf.unpacked] at hsp
          obtain ⟨⟨r, v'⟩, hvs, hsp⟩ := bind_eq_ok hsp
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
          unfold alloc.vec.Vec.split_off at hvs
          split at hvs
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hvs)
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            rw [hback]
            refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
            · simp only [alloc.vec.Vec.from_val, List.length_take]
              omega
            · simp only [arenaLen, htail] at hbd ⊢
              omega
            · simp only [arenaVals, alloc.vec.Vec.from_val, htail, List.append_nil]
          · simp at hvs
      · cases Result.ok_injective h

/-- `Storage::rewind_loop` only pops term hints. -/
theorem rewind_loop_frame : ∀ (rem : alloc.vec.Vec expr_ast.Node) (st st' : scope_backend.Storage) (len : Usize),
    scope_backend.Storage.rewind_loop rem st len = Result.ok (Sum.inl st') →
    st'.nodes = st.nodes ∧ st'.«meta» = st.«meta» ∧ st'.free_names = st.free_names ∧
      st'.subst_cache = st.subst_cache ∧ st'.abstract_cache = st.abstract_cache ∧
      st'.block_cache = st.block_cache ∧ st'.values = st.values := by
  intro rem st st' len hrl
  induction rem using WellFounded.induction (r := fun a b : alloc.vec.Vec expr_ast.Node => a.val.length < b.val.length)
    (InvImage.wf (fun x : alloc.vec.Vec expr_ast.Node => x.val.length) Nat.lt_wfRel.wf) generalizing st with
  | h rem ih =>
    unfold scope_backend.Storage.rewind_loop at hrl
    obtain ⟨⟨o, rem1⟩, hpop, hrl⟩ := bind_eq_ok hrl
    cases o with
    | none =>
      have := Sum.inl.inj (Result.ok_injective hrl)
      subst this
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some nd =>
      have hlt : rem1.val.length < rem.val.length := by
        rw [(vec_pop_last hpop).1, List.length_dropLast]
        have := (vec_pop_last hpop).2
        cases hr : rem.val with
        | nil => rw [hr] at this; cases this
        | cons _ _ => simp
      obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
      obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
      simp only [lift, bind_ok] at hrl
      obtain ⟨⟨b0, th0⟩, _, hrl⟩ := bind_eq_ok hrl
      cases b0 with
      | true => exact ih rem1 hlt { st with hints := th0 } hrl
      | false => cases Result.ok_injective hrl

/-- `Storage::rewind` to `n` keeps the first `n` node and metadata cells, restricts the free-name
cache to them and empties the other caches. -/
theorem storage_rewind_vals (hArc : ArcGetMutLaw) {s s' : scope_backend.Storage} {n : Usize}
    (hwn : InMemoryArenaWF s.nodes) (hwm : InMemoryArenaWF s.«meta»)
    (h : scope_backend.Storage.rewind s n = Result.ok (true, s')) :
    InMemoryArenaWF s'.nodes ∧ arenaVals s'.nodes = (arenaVals s.nodes).take n.val ∧
      InMemoryArenaWF s'.«meta» ∧ arenaVals s'.«meta» = (arenaVals s.«meta»).take n.val ∧
      s'.subst_cache.data.contents.entries = [] ∧ s'.abstract_cache.data.contents.entries = [] ∧
      s'.block_cache.data.contents.entries = [] ∧ s'.values.val = [] ∧
      verified_cache.Cache.retain_below s.free_names n = Result.ok s'.free_names := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨c0, hc0, h⟩ := bind_eq_ok h
  obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
  obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
  obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
  have hv0E : v0.val = [] := by unfold alloc.vec.Vec.clear at hv0; cases Result.ok_injective hv0; rfl
  have hc0E := cache_release_empty hc0
  have hc1E := cache_release_empty hc1
  have hc2E := cache_release_empty hc2
  obtain ⟨sum0, hsum0, h⟩ := bind_eq_ok h
  cases sum0 with
  | inr p =>
    cases Result.ok_injective h
    split at hsum0
    · split at hsum0
      · obtain ⟨⟨bn, an⟩, htn, hsum0⟩ := bind_eq_ok hsum0
        cases bn with
        | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))).1
        | true =>
          obtain ⟨⟨bm, am⟩, htm, hsum0⟩ := bind_eq_ok hsum0
          cases bm with
          | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))).1
          | true =>
            obtain ⟨_, _, hsum0⟩ := bind_eq_ok hsum0
            obtain ⟨_, _, hsum0⟩ := bind_eq_ok hsum0
            obtain ⟨c3, hc3, hsum0⟩ := bind_eq_ok hsum0
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))
            obtain ⟨hwn', hvn⟩ := arena_truncate_vals hArc hwn htn
            obtain ⟨hwm', hvm⟩ := arena_truncate_vals hArc hwm htm
            exact ⟨hwn', hvn, hwm', hvm, hc0E, hc1E, hc2E, hv0E, hc3⟩
      · cases Result.ok_injective hsum0
    · cases Result.ok_injective hsum0
  | inl _ =>
    obtain ⟨⟨on, an⟩, hdn, h⟩ := bind_eq_ok h
    cases on with
    | none => cases (Prod.mk.inj (Result.ok_injective h)).1
    | some remN =>
      obtain ⟨⟨bm, am⟩, htm, h⟩ := bind_eq_ok h
      cases bm with
      | false => cases (Prod.mk.inj (Result.ok_injective h)).1
      | true =>
        obtain ⟨c3, hc3, h⟩ := bind_eq_ok h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases s1 with
        | inr _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | inl s2 =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv⟩ := rewind_loop_frame remN _ s2 n hs1
          obtain ⟨hwn', hvn⟩ := arena_drain_from_vals hArc hwn hdn
          obtain ⟨hwm', hvm⟩ := arena_truncate_vals hArc hwm htm
          rw [hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv]
          exact ⟨hwn', hvn, hwm', hvm, hc0E, hc1E, hc2E, hv0E, hc3⟩

/-- `Terms::rewind` to the mark of a `Terms` whose arenas are prefixes of the current ones restores
its arenas and its term-store invariants, with emptied instantiation memos. -/
theorem terms_rewind_restores (hArc : ArcGetMutLaw) {t0 t t' : term.Terms} {mark : Usize × Usize}
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (hpN : arenaVals t0.scope.nodes <+: arenaVals t.scope.nodes)
    (hpM : arenaVals t0.scope.«meta» <+: arenaVals t.scope.«meta»)
    (hpL : arenaVals t0.u.levels <+: arenaVals t.u.levels)
    (hmN : mark.1.val = arenaLen t0.scope.nodes) (hmL : mark.2.val = arenaLen t0.u.levels)
    (h : term.Terms.rewind t mark = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      arenaVals t'.scope.nodes = arenaVals t0.scope.nodes ∧
      arenaVals t'.scope.«meta» = arenaVals t0.scope.«meta» ∧
      arenaVals t'.u.levels = arenaVals t0.u.levels := by
  obtain ⟨n1, n2⟩ := mark
  unfold term.Terms.rewind at h
  obtain ⟨hm', hhm', h⟩ := bind_eq_ok h
  obtain ⟨vp', hvp', h⟩ := bind_eq_ok h
  obtain ⟨vl', hvl', h⟩ := bind_eq_ok h
  obtain ⟨⟨bs, s'⟩, hsr, h⟩ := bind_eq_ok h
  obtain ⟨_, hmbs, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hmbs] at hsr
  obtain ⟨u', hur, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hhmE : hm'.contents.entries = [] := by
    unfold std.collections.hash.map.HashMap.clear at hhm'
    cases Result.ok_injective hhm'
    rfl
  have hvlE : vl'.val = [] := by
    unfold alloc.vec.Vec.clear at hvl'
    cases Result.ok_injective hvl'
    rfl
  unfold term.Universes.rewind at hur
  obtain ⟨⟨bu, al', im'⟩, hvr, hur⟩ := bind_eq_ok hur
  obtain ⟨_, hmbu, hur⟩ := bind_eq_ok hur
  rw [Layered.Terms.massert_ok hmbu] at hvr
  cases Result.ok_injective hur
  unfold verified_level_store.rewind at hvr
  obtain ⟨⟨orem, al1⟩, hdrL, hvr⟩ := bind_eq_ok hvr
  cases orem with
  | none => cases (Prod.mk.inj (Result.ok_injective hvr)).1
  | some remL =>
    obtain ⟨_, _, hvr⟩ := bind_eq_ok hvr
    have hinjL := Result.ok_injective hvr
    simp only [Prod.mk.injEq] at hinjL
    obtain ⟨_, rfl, _⟩ := hinjL
    obtain ⟨hwl', hvl⟩ := arena_drain_from_vals hArc hlw.mem hdrL
    obtain ⟨hwn', hvn, hwm', hvm, hScE, hAcE, hBcE, hValE, hRet⟩ :=
      storage_rewind_vals hArc hok.terms.nodesWF hok.terms.metasWF hsr
    have hlenN : n1.val = (arenaVals t0.scope.nodes).length := by
      rw [hmN, arenaVals_length hok0.terms.nodesWF]
    have hlenM : n1.val = (arenaVals t0.scope.«meta»).length := by
      rw [hmN, ← hok0.terms.len, arenaVals_length hok0.terms.metasWF]
    have hlenL : n2.val = (arenaVals t0.u.levels).length := by
      rw [hmL, arenaVals_length hlw0.mem]
    have hvN : arenaVals s'.nodes = arenaVals t0.scope.nodes := by
      rw [hvn, hlenN]
      exact (List.prefix_iff_eq_take.mp hpN).symm
    have hvM : arenaVals s'.«meta» = arenaVals t0.scope.«meta» := by
      rw [hvm, hlenM]
      exact (List.prefix_iff_eq_take.mp hpM).symm
    have hvL : arenaVals al1 = arenaVals t0.u.levels := by
      rw [hvl, hlenL]
      exact (List.prefix_iff_eq_take.mp hpL).symm
    have hcn' : ∀ k, arenaCell s'.nodes k = arenaCell t0.scope.nodes k := fun k => by
      rw [arenaCell_eq_vals hwn', arenaCell_eq_vals hok0.terms.nodesWF, hvN]
    have hcm' : ∀ k, arenaCell s'.«meta» k = arenaCell t0.scope.«meta» k := fun k => by
      rw [arenaCell_eq_vals hwm', arenaCell_eq_vals hok0.terms.metasWF, hvM]
    have hcl' : ∀ k, arenaCell al1 k = arenaCell t0.u.levels k := fun k => by
      rw [arenaCell_eq_vals hwl', arenaCell_eq_vals hlw0.mem, hvL]
    have hln' : arenaLen s'.nodes = arenaLen t0.scope.nodes := by
      rw [← arenaVals_length hwn', ← arenaVals_length hok0.terms.nodesWF, hvN]
    have hlm' : arenaLen s'.«meta» = arenaLen t0.scope.«meta» := by
      rw [← arenaVals_length hwm', ← arenaVals_length hok0.terms.metasWF, hvM]
    have hll' : arenaLen al1 = arenaLen t0.u.levels := by
      rw [← arenaVals_length hwl', ← arenaVals_length hlw0.mem, hvL]
    have hSameBelow : ∀ k, k < n1.val → arenaCell t.scope.nodes k = arenaCell t0.scope.nodes k := by
      intro k hk
      rw [arenaCell_eq_vals hok.terms.nodesWF, arenaCell_eq_vals hok0.terms.nodesWF,
        List.prefix_iff_eq_take.mp hpN, List.getElem?_take_of_lt (by omega)]
    have hFreeNames' : FreeNamesOK s' := by
      obtain ⟨outC, houtEq, houtLu⟩ := Leap.Refinement.Models.cache_retain_below_order_indep t.scope.free_names n1
      rw [hRet] at houtEq
      cases Result.ok_injective houtEq
      constructor
      · intro v idx ⟨k, hk, hl⟩
        rw [houtLu k] at hl
        cases h0 : t.scope.free_names.data.contents.lookup k with
        | none => simp only [h0] at hl; cases hl
        | some v0 =>
          simp only [h0] at hl
          split at hl
          · rename_i hlt
            cases Option.some.inj hl
            have hnd := hok.freeNames.sound v idx ⟨k, hk, h0⟩
            rw [hSameBelow idx.val hlt] at hnd
            rw [hcn']
            exact hnd
          · cases hl
      · intro e v hce
        rw [hcn'] at hce
        have hlt : e.val < n1.val := by
          rw [hmN]
          exact arenaCell_some_lt hok0.terms.nodesWF hce
        have hceVal : arenaCell t.scope.nodes e.val = some (.Free v) := by
          rw [hSameBelow e.val hlt]
          exact hce
        obtain ⟨k, hk, hl⟩ := hok.freeNames.complete e v hceVal
        refine ⟨k, hk, ?_⟩
        rw [houtLu k, hl]
        simp [hlt]
    have hok' : StoreOK al1 s' :=
      { terms := arenasOK_of_cells_eq hok0.terms hwl' hwn' hwm' hll' hln' hlm' hcl' hcn' hcm'
        freeNames := hFreeNames'
        abstracts := fun _ _ _ _ hch => (cache_has_of_empty hAcE hch).elim
        substs := fun _ _ _ _ hch => (cache_has_of_empty hScE hch).elim
        blocks := fun _ _ _ hch => (cache_has_of_empty hBcE hch).elim
        values := fun _ hmem => by rw [hValE] at hmem; cases hmem }
    refine ⟨hok', levelArenaWF_of_cells_eq hlw0 hwl' hcl', ⟨[], by simp [hvlE], fun e r hl => ?_⟩, hvN, hvM, hvL⟩
    simp [KernelModel.FiniteMap.lookup, hhmE] at hl

#print axioms terms_rewind_restores

theorem arenaVals_eq_of_cells {α : Type} {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hc : ∀ k, arenaCell b k = arenaCell a k) : arenaVals b = arenaVals a :=
  List.ext_getElem? fun k => by rw [← arenaCell_eq_vals hwb, ← arenaCell_eq_vals hwa, hc]

/-- `Result::map_err` on an `Ok` verdict returns it and leaves the closure's terms untouched. -/
def MapErrOkLaw : Prop :=
  ∀ t, core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok ()) t =
    Result.ok (.Ok (), t)

theorem settle_batch_loop_empty (batch : Option parse.PendingBatch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (t : term.Terms) (b : Bool)
      (v : alloc.vec.Vec nbe.Store) (seen : alloc.vec.Vec Bool)
      (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic))) out,
      parse.Input.settle_batch_loop iter t b v batch seen earliest panic1 = Result.ok out → iter.val = [] →
        out = (t, b, v, seen, earliest, panic1) := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter t b v seen earliest panic1 out h hemp
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next hnext with ⟨rfl, -⟩ | ⟨d, -, hcons⟩
  · simp only at h
    exact (Result.ok_injective h).symm
  · rw [hemp] at hcons
    cases hcons

/-- `Input::finish` with no batch in flight keeps the terms and the environment. -/
theorem finish_idle (hMapErr : MapErrOkLaw) {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (h : parse.Input.finish inp = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r1, self1⟩, hset, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, hpb, Aeneas.Std.uncurry_apply_pair,
    core.option.Option.as_ref, core.option.Option.map_or, bind_ok] at hset
  obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, htake, hset⟩ := bind_eq_ok hset
  have hv : v = inp.pending := by
    unfold core.mem.take at htake
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
    exact (Prod.mk.inj (Result.ok_injective htake)).1.symm
  subst hv
  obtain ⟨iter, hit, hset⟩ := bind_eq_ok hset
  unfold alloc.vec.IntoIteratorVec.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, hset⟩ := bind_eq_ok hset
  cases settle_batch_loop_empty none _ _ _ _ _ _ _ _ hloop hp
  · obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
    simp only at hmatch
    obtain ⟨it2, hit2, hmatch⟩ := bind_eq_ok hmatch
    unfold core.slice.Slice.iter at hit2
    cases Result.ok_injective hit2
    obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
    cases ball with
    | false => simp [massert] at hmatch
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
      have hmInj := Result.ok_injective hmatch
      simp only [Prod.mk.injEq] at hmInj
      obtain ⟨rfl, rfl, rfl⟩ := hmInj
      simp only [Aeneas.Std.uncurry_apply_pair] at hset
      rw [hMapErr inp.t] at hset
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at hset
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact ⟨rfl, rfl⟩

/-- `Input::rollback` (`parse/transaction.rs:561-597`) with no batch in flight, to a checkpoint
whose terms `t0` and environment `e0` the current ones extend, restores `t0`'s arenas and term-store
invariants and an environment that agrees with `e0`, closing the checkpoint. -/
theorem input_rollback_restores (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw) {inp inp' : parse.Input}
    {cp : parse.transaction.Checkpoint} {t0 : term.Terms} {e0 : env.Environment}
    {snaps : List env.Environment}
    (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (hpN : arenaVals t0.scope.nodes <+: arenaVals inp.t.scope.nodes)
    (hpM : arenaVals t0.scope.«meta» <+: arenaVals inp.t.scope.«meta»)
    (hpL : arenaVals t0.u.levels <+: arenaVals inp.t.u.levels)
    (hmN : cp.terms.1.val = arenaLen t0.scope.nodes) (hmL : cp.terms.2.val = arenaLen t0.u.levels)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hwfN : InMemoryArenaWF inp.env.names)
    (hwfK : InMemoryArenaWF inp.env.name_keys) (hn : cp.names.val = (arenaVals e0.names).length)
    (hnk : cp.names.val = (arenaVals e0.name_keys).length)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      arenaVals inp'.t.scope.nodes = arenaVals t0.scope.nodes ∧
      arenaVals inp'.t.scope.«meta» = arenaVals t0.scope.«meta» ∧
      arenaVals inp'.t.u.levels = arenaVals t0.u.levels ∧
      EnvJournaled inp'.env snaps ∧ EnvAgrees inp'.env e0 ∧ InMemoryArenaWF inp'.env.names ∧
      InMemoryArenaWF inp'.env.name_keys ∧ inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
  unfold parse.transaction.Input.rollback at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    simp only at h
    obtain ⟨⟨_, self1⟩, hfin, h⟩ := bind_eq_ok h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨self2, hcl, h⟩ := bind_eq_ok h
    obtain ⟨t, hfr, h⟩ := bind_eq_ok h
    obtain ⟨t1, hrw, h⟩ := bind_eq_ok h
    obtain ⟨self3, hff, h⟩ := bind_eq_ok h
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    obtain ⟨im, -, h⟩ := bind_eq_ok h
    obtain ⟨im1, -, h⟩ := bind_eq_ok h
    obtain ⟨im2, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨iter, v1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨v2, -, h⟩ := bind_eq_ok h
    obtain ⟨v3, -, h⟩ := bind_eq_ok h
    obtain ⟨v4, -, h⟩ := bind_eq_ok h
    obtain ⟨v5, -, h⟩ := bind_eq_ok h
    obtain ⟨mv, -, h⟩ := bind_eq_ok h
    obtain ⟨-, hev⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨ht1, he1⟩ := finish_idle hMapErr hp hpb hfin
    unfold parse.transaction.Input.clear_checking_stores at hcl
    obtain ⟨_, -, hcl⟩ := bind_eq_ok hcl
    obtain ⟨_, -, hcl⟩ := bind_eq_ok hcl
    cases Result.ok_injective hcl
    unfold declaration.identical.Input.forget_fingerprints at hff
    obtain ⟨_, -, hff⟩ := bind_eq_ok hff
    cases Result.ok_injective hff
    rw [ht1] at hfr
    rw [he1] at he
    obtain ⟨hokF, hlwF, -, hcnF, hcmF, hclF, -⟩ :=
      terms_freeze_ok hok hlw hinst (fun x o back hg => hArc x o back hg) hfr
    have hvN := arenaVals_eq_of_cells hok.terms.nodesWF hokF.terms.nodesWF hcnF
    have hvM := arenaVals_eq_of_cells hok.terms.metasWF hokF.terms.metasWF hcmF
    have hvL := arenaVals_eq_of_cells hlw.mem hlwF.mem hclF
    obtain ⟨hok', hlw', hinst', hN, hM, hL⟩ := terms_rewind_restores hArc hok0 hlw0 hokF hlwF
      (hvN ▸ hpN) (hvM ▸ hpM) (hvL ▸ hpL) hmN hmL hrw
    obtain ⟨hj', hag, hwN', hwK', hC⟩ := env_rollback_journaled hArc hj hwfN hwfK hn hnk he
    subst hev
    exact ⟨hok', hlw', hinst', hN, hM, hL, hj', hag, hwN', hwK', hC, rfl, rfl⟩

#print axioms input_rollback_restores

theorem EnvAgrees.refl (ev : env.Environment) : EnvAgrees ev ev :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EnvAgrees.symm {ev e : env.Environment} (h : EnvAgrees ev e) : EnvAgrees e ev :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm⟩

theorem EnvAgrees.trans {a b c : env.Environment} (h : EnvAgrees a b) (h' : EnvAgrees b c) : EnvAgrees a c :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  let ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h'
  ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6, h7.trans g7, h8.trans g8⟩

theorem terms_checkpoint_spec {t : term.Terms} {mark : Usize × Usize}
    (h : term.Terms.checkpoint t = Result.ok mark) :
    mark.1.val = arenaLen t.scope.nodes ∧ mark.2.val = arenaLen t.u.levels := by
  unfold term.Terms.checkpoint term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  simp only [bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨arena_len_spec hi1, arena_len_spec hi2⟩

/-- `Input::checkpoint` (`parse/transaction.rs:495-521`) flushes, freezes the terms, begins the
environment's transaction and records the terms' mark, the name-arena length and the enclosing
transaction. -/
theorem input_checkpoint_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp, inp')) :
    ∃ inp1, parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      term.Terms.freeze inp1.t = Result.ok inp'.t ∧
      env.Environment.begin_transaction inp1.env = Result.ok (.Ok cp.names, inp'.env) ∧
      term.Terms.checkpoint inp'.t = Result.ok cp.terms ∧
      cp.parent = inp1.transaction ∧ inp'.transaction = some cp.owner ∧
      inp'.pending = inp1.pending ∧ inp'.pending_batch = inp1.pending_batch ∧
      inp'.transaction_failed = inp1.transaction_failed := by
  unfold parse.transaction.Input.checkpoint at h
  obtain ⟨⟨r, self1⟩, hfl, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    simp only at h
    obtain ⟨a, -, h⟩ := bind_eq_ok h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      simp only at h
      obtain ⟨e1, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      simp only at h
      obtain ⟨t, hfr, h⟩ := bind_eq_ok h
      obtain ⟨⟨r2, e⟩, hbg, h⟩ := bind_eq_ok h
      cases r2 with
      | Err e1 =>
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨im, -, h⟩ := bind_eq_ok h
        obtain ⟨im1, -, h⟩ := bind_eq_ok h
        obtain ⟨im2, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨views, mv⟩, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨parent, o1⟩, hrep, h⟩ := bind_eq_ok h
        obtain ⟨p, hp, h⟩ := bind_eq_ok h
        obtain ⟨hcp, hinp⟩ := Prod.mk.inj (Result.ok_injective h)
        simp only [core.option.Option.replace] at hrep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrep)
        cases hcp
        subst hinp
        exact ⟨self1, hfl, hfr, hbg, hp, rfl, rfl, rfl, rfl, rfl⟩

/-- `Input::commit_checkpoint` (`parse/transaction.rs:529-558`) flushes, restores the partial
definitions when it closes a module, commits the environment's transaction and reopens the
enclosing transaction. -/
theorem input_commit_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Ok (), inp')) :
    ∃ (inp1 inp2 : parse.Input) (closes : Bool), parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      (closes = true → inp1.views.current.isSome = true ∧
        parse.views.Input.restore_partial_definitions inp1 = Result.ok inp2) ∧
      (closes = false → inp2 = inp1) ∧
      env.Environment.commit_transaction inp2.env = Result.ok inp'.env ∧ inp'.t = inp2.t ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
  unfold parse.transaction.Input.commit_checkpoint at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    simp only at h
    obtain ⟨⟨r1, self1⟩, hfl, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u1 =>
      cases u1
      obtain ⟨cm, hcm, h⟩ := bind_eq_ok h
      obtain ⟨self2, hs2, h⟩ := bind_eq_ok h
      obtain ⟨e, he, h⟩ := bind_eq_ok h
      obtain ⟨im, -, h⟩ := bind_eq_ok h
      obtain ⟨im1, -, h⟩ := bind_eq_ok h
      obtain ⟨im2, -, h⟩ := bind_eq_ok h
      obtain ⟨mv, -, h⟩ := bind_eq_ok h
      obtain ⟨self3, hs3, h⟩ := bind_eq_ok h
      have h3 : self3.t = self2.t ∧ self3.env = e := by
        split at hs3
        · unfold parse.Input.clear_dependencies at hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3
          exact ⟨rfl, rfl⟩
        · cases Result.ok_injective hs3
          exact ⟨rfl, rfl⟩
      have hfin : inp'.t = self3.t ∧ inp'.env = self3.env ∧ inp'.transaction = cp.parent ∧
          inp'.transaction_failed = false := by
        by_cases hc : core.option.Option.is_none cp.parent = true
        · simp only [hc, ↓reduceIte] at h
          obtain ⟨v, -, h⟩ := bind_eq_ok h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨rfl, rfl, rfl, rfl⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨self1, self2, cm, hfl, fun hc => ?_, fun hc => ?_, ?_, hfin.1.trans h3.1,
        hfin.2.2.1, hfin.2.2.2⟩
      · subst hc
        refine ⟨?_, by simpa using hs2⟩
        by_cases hc : core.option.Option.is_none cp.views.current = true
        · simp only [hc, ↓reduceIte, parse.views.Input.in_module] at hcm
          exact Result.ok_injective hcm
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcm
          cases Result.ok_injective hcm
      · subst hc
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        exact (Result.ok_injective hs2).symm
      · rw [hfin.2.1, h3.2]
        exact he

#print axioms input_checkpoint_frame
#print axioms input_commit_frame

/-! ### Agreeing inputs read the same world -/

theorem arena_index_agree {α : Type} {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hv : arenaVals b = arenaVals a) (i : Usize) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index b i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i := by
  have ha := arena_try_get_eq_append i hwa
  have hb := arena_try_get_eq_append i hwb
  unfold verified_arena.Arena.try_get at ha hb
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at ha hb
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [alloc.sync.Arc.deref, lift, bind_ok]
  rw [ha, hb]
  simp only [arenaVals] at hv
  rw [hv]

theorem arenaCell_agree {α : Type} {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hv : arenaVals b = arenaVals a) : arenaCell b = arenaCell a :=
  funext fun k => by rw [arenaCell_eq_vals hwb, arenaCell_eq_vals hwa, hv]

theorem arenaLen_agree {α : Type} {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hv : arenaVals b = arenaVals a) : arenaLen b = arenaLen a := by
  rw [← arenaVals_length hwb, ← arenaVals_length hwa, hv]

theorem lookupDeclInMap_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (n : U32) :
    lookupDeclInMap ev'.decls n = lookupDeclInMap ev.decls n :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
    (congrArg Prod.fst hE.1) hE.2.1 n

theorem nameGet_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (q : Str) :
    nameGet ev' q = nameGet ev q :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.BorrowArc Str) (fun _ => rfl) lawfulEq_str
    (congrArg Prod.fst hE.2.2.1) hE.2.2.2.1 q

theorem internGet_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (k : env.NameKey) :
    internGet ev' k = internGet ev k :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket env.NameKey) (fun _ => rfl) lawfulEq_nameKey
    (congrArg Prod.fst hE.2.2.2.2.1) hE.2.2.2.2.2.1 k

theorem resolve_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (ctx : synthetic.Context) (text : Str) :
    synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  have := nameGet_agree hE text
  unfold nameGet at this
  unfold synthetic.resolve
  simp only [env.Environment.impl.name_map, bind_ok]
  rw [this]

/-- Agreeing environments without a checking cache have the same rows. -/
theorem EnvRows.agree {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows)
    (hE : EnvAgrees ev' ev) (hc : ev'.checking_cache = none) : EnvRows ev' rows where
  map n := by rw [lookupDeclInMap_agree hE]; exact h.map n
  names := h.names
  dense c _ e := by rw [hc] at e; cases e
  metaAbsent c _ e := by rw [hc] at e; cases e
  metaClass c _ e := by rw [hc] at e; cases e
  metaNonrec c _ e := by rw [hc] at e; cases e
  metaPresent c _ e := by rw [hc] at e; cases e

/-- The environment invariant holds again over agreeing terms and an agreeing environment without a
checking cache. -/
theorem EnvOK.agree {t t' : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows)
    (hcN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes) (hlL : arenaLen t'.u.levels = arenaLen t.u.levels)
    (hE : EnvAgrees ev' ev) (hc : ev'.checking_cache = none) (hwN' : InMemoryArenaWF ev'.names) :
    EnvOK t' ev' ctx rows where
  table := h.table.agree hE hc
  tyClosed n d hd := by unfold TermClosed; rw [hcN]; exact h.tyClosed n d hd
  valueClosed n d v hs hd hk := by unfold TermClosed; rw [hcN]; exact h.valueClosed n d v hs hd hk
  rhsClosed n d np ni nm nmin rules k ind r hd hk hr := by
    unfold TermClosed; rw [hcN]; exact h.rhsClosed n d np ni nm nmin rules k ind r hd hk hr
  resLevel n d np ni ctors rec refl nst all res idx hd hk := by
    rw [hlL]; exact h.resLevel n d np ni ctors rec refl nst all res idx hd hk
  ctorFields := h.ctorFields
  reservedSafe n d text hd hn ht := by
    rw [arenaCell_agree h.namesWF hwN' hE.2.2.2.2.2.2.1] at hn
    exact h.reservedSafe n d text hd hn ht
  reservedNamed text n ht hr := by
    rw [arenaCell_agree h.namesWF hwN' hE.2.2.2.2.2.2.1]
    exact h.reservedNamed text n ht (by rw [← resolve_agree hE]; exact hr)
  rowsNamed n d hd := by
    rw [arenaLen_agree h.namesWF hwN' hE.2.2.2.2.2.2.1]
    exact h.rowsNamed n d hd
  namesWF := hwN'
  quotKind := h.quotKind

theorem keyDisplay_agree {ev ev' : env.Environment} (hw : InMemoryArenaWF ev.names)
    (hw' : InMemoryArenaWF ev'.names) (hv : arenaVals ev'.names = arenaVals ev.names) (k : env.NameKey) :
    keyDisplay ev' k = keyDisplay ev k := by
  have hidx := arena_index_agree hw hw' hv
  cases k with
  | Root => rfl
  | Str pre part => simp only [keyDisplay, joinDisplay, hidx]
  | Num pre i => simp only [keyDisplay, joinDisplay, hidx]

/-- The name tables stay consistent in an agreeing environment. -/
theorem NameTablesOK.agree {ev ev' : env.Environment} (h : NameTablesOK ev) (hE : EnvAgrees ev' ev)
    (hwN' : InMemoryArenaWF ev'.names) (hwK' : InMemoryArenaWF ev'.name_keys) : NameTablesOK ev' := by
  obtain ⟨hwN, hwK, hlen, hk0, hn0, hname, hintern, hkeys, hdisp⟩ := h
  have hcN := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  refine ⟨hwN', hwK', ?_, ?_, ?_, fun q n hq => ?_, fun k n hk => ?_, fun i k hk => ?_, fun i k hi hk => ?_⟩
  · rw [arenaLen_agree hwN hwN' hE.2.2.2.2.2.2.1, arenaLen_agree hwK hwK' hE.2.2.2.2.2.2.2, hlen]
  · rw [hcK]; exact hk0
  · rw [hcN]; exact hn0
  · rw [nameGet_agree hE] at hq; rw [hcN]; exact hname q n hq
  · rw [internGet_agree hE] at hk; rw [hcK]; exact hintern k n hk
  · rw [hcK] at hk
    obtain ⟨n, hn, hg⟩ := hkeys i k hk
    exact ⟨n, hn, by rw [internGet_agree hE]; exact hg⟩
  · rw [hcK] at hk
    obtain ⟨d, hd, hc⟩ := hdisp i k hi hk
    exact ⟨d, by rw [keyDisplay_agree hwN hwN' hE.2.2.2.2.2.2.1]; exact hd, by rw [hcN]; exact hc⟩

/-- `native.authorized` gives the same answers over terms with the same cells and an agreeing
environment without a checking cache. -/
def AuthorizedAgrees : Prop :=
  ∀ (t t' : term.Terms) (ev ev' : env.Environment) (ctx : synthetic.Context) (n : U32),
    arenaCell t'.scope.nodes = arenaCell t.scope.nodes → arenaCell t'.scope.«meta» = arenaCell t.scope.«meta» →
    arenaCell t'.u.levels = arenaCell t.u.levels → EnvAgrees ev' ev →
    ev'.checking_cache = none → ev.checking_cache = none →
    InMemoryArenaWF ev.names → InMemoryArenaWF ev'.names →
    InMemoryArenaWF ev.name_keys → InMemoryArenaWF ev'.name_keys →
    native.authorized t' ev' ctx n = native.authorized t ev ctx n

theorem declRead_iff (x : Result (core.result.Result env.Decl (error_ast.Error error.Diagnostic))) (d : env.Decl) :
    (do
      let r ← x
      match r with
      | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
      | core.result.Result.Err e => do
        let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
        Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (core.result.Result.Ok d) ↔
      x = Result.ok (.Ok d) := by
  constructor
  · intro h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | Ok v =>
      cases Result.ok_injective h
      exact hr
    | Err e =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
  · intro h
    rw [h]
    simp only [bind_ok]

theorem bind_ok_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {y : β}
    (hx : x = Result.ok a) (hf : f a = Result.ok y) : (do let a ← x; f a) = Result.ok y := by
  subst hx
  simpa using hf

open Classical in
theorem dite_exists_congr {α β : Type} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) (f : α → β) :
    (if h : ∃ a, P a then some (f h.choose) else none) = (if h : ∃ a, Q a then some (f h.choose) else none) := by
  have : P = Q := funext fun a => propext (h a)
  subst this
  rfl

/-- Terms with the same node and level cells and an agreeing environment without a checking cache
read the same world, given that `native.authorized` agrees. -/
theorem staticWorld_agree (hAA : AuthorizedAgrees) {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hcN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes)
    (hcM : arenaCell t'.scope.«meta» = arenaCell t.scope.«meta»)
    (hcL : arenaCell t'.u.levels = arenaCell t.u.levels) (hE : EnvAgrees ev' ev)
    (hc' : ev'.checking_cache = none) (hc : ev.checking_cache = none) (hrows : EnvRows ev rows)
    (hwN : InMemoryArenaWF ev.names) (hwN' : InMemoryArenaWF ev'.names)
    (hwK : InMemoryArenaWF ev.name_keys) (hwK' : InMemoryArenaWF ev'.name_keys) :
    staticWorld t' ev' ctx kn = staticWorld t ev ctx kn := by
  have hidx := arena_index_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hauth : ∀ n, native.authorized t' ev' ctx n = native.authorized t ev ctx n :=
    fun n => hAA t t' ev ev' ctx n hcN hcM hcL hE hc' hc hwN hwN' hwK hwK'
  have hrows' := hrows.agree hE hc'
  have hdecl : ∀ n d, env.Environment.get ev' n = Result.ok (.Ok d) ↔
      env.Environment.get ev n = Result.ok (.Ok d) := fun n d => by
    rw [env_get_rows hrows', env_get_rows hrows]
  classical
  unfold staticWorld
  rw [hcN, hcL]
  congr 1
  case e_decl =>
    funext n
    refine dite_exists_congr (fun d => ⟨fun h => ?_, fun h => ?_⟩) declInfo
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Ok v =>
        cases Result.ok_injective h
        exact bind_ok_of ((hdecl n d).mp hr) rfl
      | Err e =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Ok v =>
        cases Result.ok_injective h
        exact bind_ok_of ((hdecl n d).mpr hr) rfl
      | Err e =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
  case e_natOp =>
    funext n
    refine dite_exists_congr (f := id) (fun op => exists_congr fun s => and_congr_left' ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨a, ha, h1⟩ := bind_eq_ok h
      obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
      obtain ⟨a1, ha1, h3⟩ := bind_eq_ok h2
      unfold env.Environment.impl.names at ha
      rw [← Result.ok_injective ha, hidx] at ha1
      exact bind_ok_of rfl (bind_ok_of hi (bind_ok_of ha1 h3))
    · obtain ⟨a, ha, h1⟩ := bind_eq_ok h
      obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
      obtain ⟨a1, ha1, h3⟩ := bind_eq_ok h2
      unfold env.Environment.impl.names at ha
      rw [← Result.ok_injective ha, ← hidx] at ha1
      exact bind_ok_of rfl (bind_ok_of hi (bind_ok_of ha1 h3))
  case e_authorized =>
    funext n
    refine propext (and_congr (exists_congr fun op => exists_congr fun s => and_congr_left'
      ⟨fun h => ?_, fun h => ?_⟩) (by rw [hauth n]))
    · obtain ⟨a, ha, h1⟩ := bind_eq_ok h
      obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
      obtain ⟨a1, ha1, h3⟩ := bind_eq_ok h2
      unfold env.Environment.impl.names at ha
      rw [← Result.ok_injective ha, hidx] at ha1
      exact bind_ok_of rfl (bind_ok_of hi (bind_ok_of ha1 h3))
    · obtain ⟨a, ha, h1⟩ := bind_eq_ok h
      obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
      obtain ⟨a1, ha1, h3⟩ := bind_eq_ok h2
      unfold env.Environment.impl.names at ha
      rw [← Result.ok_injective ha, ← hidx] at ha1
      exact bind_ok_of rfl (bind_ok_of hi (bind_ok_of ha1 h3))

#print axioms staticWorld_agree
#print axioms EnvOK.agree
#print axioms NameTablesOK.agree

/-- `Input::rollback` with no batch in flight, to the checkpoint taken at `inpC`, gives back `inpC`'s
static world, environment invariant, name tables and term-store invariants, with the checkpoint closed
(`parse/transaction.rs:561-597`). The checkpoint's journal entry `e0` agrees with `inpC`'s environment,
as `env_begin_journaled` gives. -/
theorem input_rollback_world (hAA : AuthorizedAgrees) (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    {inp inpC inp' : parse.Input} {cp : parse.transaction.Checkpoint} {e0 : env.Environment}
    {snaps : List env.Environment} {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (hokC : StoreOK inpC.t.u.levels inpC.t.scope) (hlwC : LevelArenaWF inpC.t.u.levels)
    (hEC : EnvOK inpC.t inpC.env ctx rows) (hNC : NameTablesOK inpC.env)
    (hCC : inpC.env.checking_cache = none)
    (hpN : arenaVals inpC.t.scope.nodes <+: arenaVals inp.t.scope.nodes)
    (hpM : arenaVals inpC.t.scope.«meta» <+: arenaVals inp.t.scope.«meta»)
    (hpL : arenaVals inpC.t.u.levels <+: arenaVals inp.t.u.levels)
    (hcp : term.Terms.checkpoint inpC.t = Result.ok cp.terms)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hag0 : EnvAgrees inpC.env e0)
    (hn : cp.names.val = arenaLen inpC.env.names)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    staticWorld inp'.t inp'.env ctx kn = staticWorld inpC.t inpC.env ctx kn ∧
      EnvOK inp'.t inp'.env ctx rows ∧ NameTablesOK inp'.env ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      EnvJournaled inp'.env snaps ∧ inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
  have hwNC := hNC.1
  have hwKC := hNC.2.1
  have hlenC := hNC.2.2.1
  obtain ⟨hmN, hmL⟩ := terms_checkpoint_spec hcp
  have hn0 : cp.names.val = (arenaVals e0.names).length := by
    rw [hn, ← arenaVals_length hwNC, hag0.2.2.2.2.2.2.1]
  have hnk0 : cp.names.val = (arenaVals e0.name_keys).length := by
    rw [hn, hlenC, ← arenaVals_length hwKC, hag0.2.2.2.2.2.2.2]
  obtain ⟨hok', hlw', hinst', hN, hM, hL, hj', hag', hwN', hwK', hC', htr, hfl⟩ :=
    input_rollback_restores hArc hMapErr hp hpb hok hlw hinst hokC hlwC hpN hpM hpL hmN hmL hj hwfN hwfK
      hn0 hnk0 h
  have hagC : EnvAgrees inp'.env inpC.env := hag'.trans hag0.symm
  have hcN := arenaCell_agree hokC.terms.nodesWF hok'.terms.nodesWF hN
  have hcM := arenaCell_agree hokC.terms.metasWF hok'.terms.metasWF hM
  have hcL := arenaCell_agree hlwC.mem hlw'.mem hL
  have hlL := arenaLen_agree hlwC.mem hlw'.mem hL
  refine ⟨staticWorld_agree hAA hcN hcM hcL hagC hC' hCC hEC.table hwNC hwN' hwKC hwK',
    hEC.agree hcN hlL hagC hC' hwN', ?_, hok', hlw', hinst', hj', hC', htr, hfl⟩
  exact NameTablesOK.agree hNC hagC hwN' hwK'

#print axioms input_rollback_world

end Layered.Check
