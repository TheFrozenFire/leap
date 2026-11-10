import Proof.Nbe.Phases
import Proof.Nbe.RootEnv
import Proof.Nbe.LevelPrimitives

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem initialized_caches {s s' : nbe.Store} {names environment}
    (he : CachesEmpty ⟨names, s, environment⟩)
    (hv : s.vals.val = []) (hn : s.envs.val = []) (hl : s.lists.val = [])
    (h : nbe.Store.init s = ok s') : CachesEmpty ⟨names, s', environment⟩ := by
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨vals, hvals, h⟩ := bind_eq_ok h
  obtain ⟨nodes, hnodes, h⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h⟩ := bind_eq_ok h
  obtain ⟨empty, hemt, h⟩ := bind_eq_ok h
  obtain ⟨lists, hlists, h⟩ := bind_eq_ok h
  obtain ⟨empty', hemt', h⟩ := bind_eq_ok h
  obtain ⟨⟨old, ids⟩, hids, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hvals := vec_push hvals
  have henvs := vec_push henvs
  have hlists := vec_push hlists
  simp only [hv, hn, hl, List.nil_append] at hvals henvs hlists
  have same : empty' = empty := Result.ok_injective (hemt'.symm.trans hemt)
  have hids := Terms.map_insert_contents levelList_eq_spec hids
  refine { he with memos := ?_, pruned := ?_, listIds := ?_ }
  · intro v slot hs
    simp only [hvals, List.getElem?_singleton] at hs
    split at hs
    · cases Option.some.inj hs
      exact ⟨rfl, rfl, rfl⟩
    · cases hs
  · intro e node hs
    simp only [henvs, List.getElem?_singleton] at hs
    split at hs
    · cases Option.some.inj hs
      rfl
    · cases hs
  · intro b l hid
    rw [hids] at hid
    by_cases hb : b = empty'
    · subst b
      rw [Kernel.Model.FiniteMap.lookup_put_same] at hid
      cases Option.some.inj hid
      simp [hlists, same]
    · rw [Kernel.Model.FiniteMap.lookup_put_other _ _ _ _ hb] at hid
      have hx := he.listIds _ _ hid
      simp [hl] at hx

private theorem initialized_handles {s s' : nbe.Store} {names environment} (W : World)
    (hv : s.vals.val = []) (hn : s.envs.val = []) (hp : s.spines.val = []) (hsubsts : s.substs.val = [])
    (h : nbe.Store.init s = ok s') :
    HandlesOK W ⟨fun _ => .independent, fun _ => .independent, fun _ => .independent⟩
      ⟨names, s', environment⟩ := by
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨vals, hvals, h⟩ := bind_eq_ok h
  obtain ⟨nodes, hnodes, h⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h⟩ := bind_eq_ok h
  obtain ⟨empty, -, h⟩ := bind_eq_ok h
  obtain ⟨lists, -, h⟩ := bind_eq_ok h
  obtain ⟨empty', -, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, ids⟩, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hvals := vec_push hvals
  have henvs := vec_push henvs
  have hnodes := vec_push hnodes
  simp only [hv, hn, hp, List.nil_append] at hvals henvs hnodes
  constructor
  · intro v slot hs
    simp only [hvals, List.getElem?_singleton] at hs
    split at hs
    · cases Option.some.inj hs
      trivial
    · cases hs
  · intro e node hs
    simp only [henvs, List.getElem?_singleton] at hs
    split at hs
    · cases Option.some.inj hs
      exact ⟨fun _ h => (h rfl).elim, fun h => (h rfl).elim⟩
    · cases hs
  · intro sp node hn hs
    have hz : sp.val ≠ 0 := by
      intro hz
      exact hn (UScalar.eq_of_val_eq hz)
    simp [hnodes, hz] at hs
  · rfl
  · rfl
  · intro v i sp read
    by_cases hz : v.val = 0 <;>
      simp [Rd.slotVal, hvals, hz] at read
  · exact ⟨by simp [Rd.slotVal, nbe.UNUSED, hvals], rfl⟩
  · intro i sb hs
    simp [hsubsts] at hs

private theorem initialized_fields {s s' : nbe.Store} (h : nbe.Store.init s = ok s') :
    s'.native = s.native ∧ s'.signatures = s.signatures ∧ s'.context = s.context ∧
      s'.extended = s.extended := by
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, bind_ok] at h
  iterate 7 obtain ⟨x, hx, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem initialized_reset {s s' : nbe.Store} {names environment} (W : World)
    (he : CachesEmpty ⟨names, s, environment⟩)
    (hv : s.vals.val = []) (hn : s.envs.val = []) (hp : s.spines.val = []) (hl : s.lists.val = []) (hsubsts : s.substs.val = [])
    (h : nbe.Store.init s = ok s') :
    CachesEmpty ⟨names, s', environment⟩ ∧ s'.native = s.native ∧ s'.signatures = s.signatures ∧
      s'.context = s.context ∧
      HandlesOK W ⟨fun _ => .independent, fun _ => .independent, fun _ => .independent⟩
        ⟨names, s', environment⟩ ∧ ExtendedOK ⟨names, s', environment⟩ := by
  have fields := initialized_fields h
  refine ⟨initialized_caches he hv hn hl h, fields.1, fields.2.1, fields.2.2.1,
    initialized_handles W hv hn hp hsubsts h, ?_⟩
  intro k e hk
  exact (he.extended k e (by simpa only [fields.2.2.2] using hk)).elim

/-- The generated default store satisfies the reset specification. -/
theorem defaultStore_spec : DefaultStoreSpec := by
  intro s h names environment W
  unfold nbe.Store.Insts.CoreDefaultDefault.default at h
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
    table.Table.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.new,
    nbe.EnvId.Insts.CoreDefaultDefault.default, nbe.V.Insts.CoreDefaultDefault.default,
    nbe.List.Insts.CoreDefaultDefault.default,
    Pair.Insts.CoreDefaultDefault.default, TupleVUT.Insts.CoreDefaultDefault.default,
    Tuple.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
    bind_ok, bind_tc_ok] at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  have hr := initialized_reset (names := names) (environment := environment) W
    (s := _) (by
      constructor <;> simp [TableHas, Model.FiniteMap.lookup, Model.FiniteMap.empty, Array.repeat]
      intro i hi k
      have cases : i = 0 ∨ i = 1 := by omega
      rcases cases with rfl | rfl <;> simp) rfl rfl rfl rfl rfl h
  exact ⟨hr.1, by simp [hr.2.1, Model.FiniteMap.lookup, Model.FiniteMap.empty],
    by simp [hr.2.2.1, Model.FiniteMap.lookup, Model.FiniteMap.empty],
    hr.2.2.2.1, hr.2.2.2.2⟩

/-- The generated store clear satisfies the reset contract for consistent source tables. -/
theorem storeClear_spec : StoreClearSpec := by
  intro s s' ready h names environment W
  unfold nbe.Store.clear at h
  simp only [std.collections.hash.map.HashMap.clear, alloc.vec.Vec.clear, bind_ok] at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  obtain ⟨frameIds, hframeIds, h⟩ := bind_eq_ok h
  have eframeIds := table_clear_empty ready.frameIds hframeIds
  obtain ⟨apps, happs, h⟩ := bind_eq_ok h
  have eapps := table_clear_empty ready.apps happs
  obtain ⟨heads, hheads, h⟩ := bind_eq_ok h
  have eheads := table_clear_empty ready.heads hheads
  obtain ⟨vars, hvars, h⟩ := bind_eq_ok h
  have evars := table_clear_empty ready.vars hvars
  obtain ⟨extended, hextended, h⟩ := bind_eq_ok h
  have eextended := table_clear_empty ready.extended hextended
  obtain ⟨eval, heval, h⟩ := bind_eq_ok h
  have eeval := table_clear_empty ready.eval heval
  obtain ⟨consts, hconsts, h⟩ := bind_eq_ok h
  have econsts := table_clear_empty ready.consts hconsts
  obtain ⟨constInfer, hconstInfer, h⟩ := bind_eq_ok h
  have econstInfer := table_clear_empty ready.constInfer hconstInfer
  obtain ⟨infer, hinfer, h⟩ := bind_eq_ok h
  have einfer := table_clear_empty ready.infer hinfer
  obtain ⟨checked, hchecked, h⟩ := bind_eq_ok h
  have echecked := table_clear_empty ready.checked hchecked
  obtain ⟨⟨eq0, eqBack0⟩, heqIndex0, h⟩ := bind_eq_ok h
  have eqIndex0 := Array.index_mut_usize_spec s.equal 0#usize (by scalar_tac)
  rw [heqIndex0, WP.spec_ok] at eqIndex0
  obtain ⟨rfl, rfl⟩ := eqIndex0
  obtain ⟨eqClear0, heqClear0, h⟩ := bind_eq_ok h
  have eEq0 := table_clear_empty (by simpa using ready.equal 0 (by decide)) heqClear0
  obtain ⟨⟨eq1, eqBack1⟩, heqIndex1, h⟩ := bind_eq_ok h
  have eqIndex1 := Array.index_mut_usize_spec (Std.Array.set s.equal 0#usize eqClear0) 1#usize (by scalar_tac)
  rw [heqIndex1, WP.spec_ok] at eqIndex1
  obtain ⟨rfl, rfl⟩ := eqIndex1
  obtain ⟨eqClear1, heqClear1, h⟩ := bind_eq_ok h
  have eEq1 := table_clear_empty (by simpa using ready.equal 1 (by decide)) heqClear1
  obtain ⟨⟨ne0, neBack0⟩, hneIndex0, h⟩ := bind_eq_ok h
  have neIndex0 := Array.index_mut_usize_spec s.unequal 0#usize (by scalar_tac)
  rw [hneIndex0, WP.spec_ok] at neIndex0
  obtain ⟨rfl, rfl⟩ := neIndex0
  obtain ⟨neClear0, hneClear0, h⟩ := bind_eq_ok h
  obtain ⟨⟨ne1, neBack1⟩, hneIndex1, h⟩ := bind_eq_ok h
  have neIndex1 := Array.index_mut_usize_spec (Std.Array.set s.unequal 0#usize neClear0) 1#usize (by scalar_tac)
  rw [hneIndex1, WP.spec_ok] at neIndex1
  obtain ⟨rfl, rfl⟩ := neIndex1
  obtain ⟨neClear1, hneClear1, h⟩ := bind_eq_ok h
  obtain ⟨⟨inc0, incBack0⟩, hincIndex0, h⟩ := bind_eq_ok h
  have incIndex0 := Array.index_mut_usize_spec s.incongruent 0#usize (by scalar_tac)
  rw [hincIndex0, WP.spec_ok] at incIndex0
  obtain ⟨rfl, rfl⟩ := incIndex0
  obtain ⟨incClear0, hincClear0, h⟩ := bind_eq_ok h
  obtain ⟨⟨inc1, incBack1⟩, hincIndex1, h⟩ := bind_eq_ok h
  have incIndex1 := Array.index_mut_usize_spec (Std.Array.set s.incongruent 0#usize incClear0) 1#usize (by scalar_tac)
  rw [hincIndex1, WP.spec_ok] at incIndex1
  obtain ⟨rfl, rfl⟩ := incIndex1
  obtain ⟨incClear1, hincClear1, h⟩ := bind_eq_ok h
  have reset := initialized_reset (names := names) (environment := environment) W
    (s := _) (by
      constructor <;> try assumption
      all_goals simp [TableHas, Model.FiniteMap.lookup, Model.FiniteMap.empty]
      intro i hi k
      have cases : i = 0 ∨ i = 1 := by omega
      rcases cases with rfl | rfl
      · simpa [TableHas] using eEq0 k ()
      · simpa [TableHas] using eEq1 k ()) rfl rfl rfl rfl rfl h
  exact reset

/-- A default store establishes the physical reset invariant. -/
theorem defaultStore_clearable {s : nbe.Store} (names : verified_arena.Arena env.NameKey)
    (environment : env.Environment) (W : World)
    (call : nbe.Store.Insts.CoreDefaultDefault.default = ok s) : StoreClearable s :=
  (defaultStore_spec s call names environment W).1.clearable

/-- Clearing a physically consistent store re-establishes that consistency. -/
theorem storeClear_clearable {s s' : nbe.Store} (names : verified_arena.Arena env.NameKey)
    (environment : env.Environment) (W : World) (ready : StoreClearable s)
    (call : nbe.Store.clear s = ok s') : StoreClearable s' :=
  (storeClear_spec s s' ready call names environment W).1.clearable

/-- Clearing an invariant evaluator store needs only the installer's surviving-certificate theorem. -/
theorem clear_then_rewind_of_inv {W W' G Δ names} {self : nbe.Engine} {s'}
    (inv : Inv W G Δ names self) (call : nbe.Store.clear self.s = ok s')
    (carry : ClearCarries W W') : CacheOK W' G ⟨names, s', self.env⟩ := by
  exact clear_then_rewind storeClear_spec inv.clearable call
    ⟨inv.cache.native, inv.cache.signatures⟩ carry

end Kernel.Proof.Nbe
