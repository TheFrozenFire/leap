import Layered.Nbe.Physical.InvBatchB

/-!
# Batch C1 Store, String, Native-Arithmetic, and Increment-Chain Helpers (`InvBatchC1`)

Proves preservation of `Inv` / `EnginePost` and pure model specifications for all outside-`Core`
primitives called by Batch C1 (`Locals`, `StringsNats`, `DeltaArith`):
- Cache updates: `Inv.setUnfolded`, `Inv.setStringTypes`, `Inv.setNative`, `Inv.setLocalValues`,
  `Inv.setClosed`
- Pure/control primitives: `Inv.of_closed`, `Inv.of_charge_probe`, `Inv.of_string_expansion_supported`,
  `Inv.of_string_parts`, `Inv.of_list`, `Inv.of_named`
- `HashMap` helpers: `hashmap_contains_key_mem_u32_u32`, `hashmap_get_mem_u32`, `hashmap_insert_mem_u32`
- `Rev Chars` UTF-8 reverse iteration: `rev_chars_init`, `rev_chars_next`
- `Derives` / `Evidence` WHNF + `asNat` composition helpers
- `nbe.native_count` and `verified_shift.shift_right` arithmetic soundness
- `PendingChain` invariant and `finish_increment_pending_spec`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. HashMap Lookup/Contains/Insert Helpers -/

private theorem eq_spec_u32_c1 : KernelModel.EqSpec core.cmp.EqU32 := fun k q => by
  by_cases h : k = q <;> simp [liftFun2, core.cmp.impls.PartialEqU32.eq, h]

private theorem eq_spec_pair_u32_u32_c1 :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := fun k q => by
  rcases k with ⟨k1, k2⟩; rcases q with ⟨q1, q2⟩
  by_cases h1 : k1 = q1 <;> by_cases h2 : k2 = q2 <;>
    simp [Pair.Insts.CoreCmpPartialEqPair.eq, liftFun2, core.cmp.impls.PartialEqU32.eq, h1, h2]

theorem hashmap_contains_key_mem_u32_u32 {V : Type}
    {m : std.collections.hash.map.HashMap (U32 × U32) V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32 × U32}
    (h : std.collections.hash.map.HashMap.contains_key
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) m k = ok true) :
    ∃ v, (k, v) ∈ m.contents.entries := by
  have hsp := KernelModel.map_contains_spec
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
    (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket (U32 × U32))
    (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
    id ⟨fun _ => rfl, eq_spec_pair_u32_u32_c1⟩ m k
  rw [h, WP.spec_ok] at hsp
  simp only [id_eq] at hsp
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsp.symm
  have hmem : p ∈ m.contents.entries := List.mem_of_find?_eq_some hp
  have hdec := List.find?_some hp
  have hp1 : p.1 = k := by simpa using hdec
  exact ⟨p.2, by rcases p with ⟨pk, pv⟩; simp only at hp1; subst hp1; exact hmem⟩

theorem hashmap_get_mem_u32 {V : Type}
    {m : std.collections.hash.map.HashMap U32 V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : V}
    (h : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m k = ok (some v)) :
    (k, v) ∈ m.contents.entries := by
  obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_u32_c1⟩ h
  exact hk0 ▸ hmem

theorem hashmap_insert_mem_u32 {V : Type}
    {m m' : std.collections.hash.map.HashMap U32 V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries → (k' = k ∧ v' = v) ∨ (k', v') ∈ m.contents.entries :=
  hashmap_insert_entries_mem eq_spec_u32_c1 h

/-! ### 2. Batch C1 Cache and Store Update Lemmas -/

theorem Inv.setUnfolded {W G Δ} {en : nbe.Engine}
    {m' : std.collections.hash.map.HashMap (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : U32} {l : nbe.List} {v : nbe.V} {us : List Lvl} {d : DeclInfo} {val : U32}
    {hints : Kernel.env.Hints} {a : CVal} {σ₀ : CEnv}
    (hinv : Inv W G Δ en)
    (hins : ∀ k' v', (k', v') ∈ m'.contents.entries →
      (k' = (n, l) ∧ v' = v) ∨ (k', v') ∈ en.s.unfolded.contents.entries)
    (hl : (EngineRd en).LvlsReads l us) (hd : W.decl n = some d)
    (hkind : d.kind = .Definition val hints) (hsafe : d.Safe) (hlen : d.params.length = us.length)
    (ha : ReadsVal (EngineRd en) v a) (hcl : Closed a) (ho : G.handles.val v = .independent)
    (hroot : σ₀.IsRoot d.params us)
    (hev : Evidence W G.locals .independent (.eval σ₀ val a)) :
    EnginePost W G Δ en { en with s := { en.s with unfolded := m' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with unfolded := m' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setUnfolded hins hl hd hkind hsafe hlen ha hcl ho hroot hev
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setStringTypes {W G Δ} {en : nbe.Engine}
    {m' : std.collections.hash.map.HashMap (U32 × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {e sc : U32} {t : nbe.V} {n : U32} {τ : CVal}
    (hinv : Inv W G Δ en)
    (hins : ∀ k' v', (k', v') ∈ m'.contents.entries →
      (k' = (e, sc) ∧ v' = t) ∨ (k', v') ∈ en.s.string_types.contents.entries)
    (hkn : W.Known W.known.string n) (hτEq : τ = .neutral (.const n [] (W.cls n)) [])
    (ht : ReadsVal (EngineRd en) t τ) (hcl : Closed τ) (ho : G.handles.val t = .independent)
    (hev : ScopedEvidence W G .independent sc.val (.stringType .full (.str e) τ)) :
    EnginePost W G Δ en { en with s := { en.s with string_types := m' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with string_types := m' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setStringTypes hins hkn hτEq ht hcl ho hev
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setNative {W G Δ} {en : nbe.Engine}
    {m' : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : U32} {yes : Bool}
    (hinv : Inv W G Δ en)
    (hins : ∀ k' v', (k', v') ∈ m'.contents.entries →
      (k' = n ∧ v' = yes) ∨ (k', v') ∈ en.s.native.contents.entries)
    (hauth : yes = true → W.authorized n) :
    EnginePost W G Δ en { en with s := { en.s with native := m' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with native := m' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hCache : CacheOK W G (EngineRd { en with s := { en.s with native := m' } }) :=
    hinv.cache.of_growth hx (.refl _ _) rfl
      (same_vals_whnf hinv.cache hx (.refl _ _) rfl)
      (same_vals_dom hinv.cache hx (.refl _ _) rfl)
      (same_vals_red hinv.cache hx (.refl _ _) rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ h => h)⟩
      hinv.cache.envChain (hinv.cache.substRoots_mono hx (.refl _ _) rfl) rfl
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl)
      rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hCache
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra :=
        { localIds := fun ctx idx ty val v hmem => by
            obtain ⟨lid, info, T, hinf, h1, h2, h3, hsv, hT, hcl, hgl, hGv⟩ :=
              hinv.extra.localIds ctx idx ty val v hmem
            exact ⟨lid, info, T, hx.locals _ _ hinf, h1, h2, h3, hx.vals v _ hsv, hT.mono hx, hcl, hgl, hGv⟩
          localsBacked := fun c i l hgl => by
            obtain ⟨lid, info, hlid, hinf, hidx, hty, hval, hsv, hhd⟩ :=
              hinv.extra.localsBacked c i l hgl
            exact ⟨lid, info, hlid, hx.locals _ _ hinf, hidx, hty.mono hx, hval, hx.vals info.head _ hsv, hhd⟩
          localValues := fun i v hget => by
            obtain ⟨l, hgl, hr, hcl, hGv⟩ := hinv.extra.localValues i v hget
            exact ⟨l, hgl, hr.mono hx, hcl, hGv⟩
          noOpenLocals := hinv.extra.noOpenLocals
          native := fun n' y' hmem hy => by
            rcases hins n' y' hmem with ⟨rfl, rfl⟩ | hold
            · exact hauth hy
            · exact hinv.extra.native n' y' hold hy
          rules := fun n0 rhs l v hmem => by
            obtain ⟨d, us, σ₀, a, hd, hl, hlen, hroot, ha, hcl, hGv, hev⟩ :=
              hinv.extra.rules n0 rhs l v hmem
            exact ⟨d, us, σ₀, a, hd, hx.lvls hl, hlen, hroot, ha.mono hx, hcl, hGv, hev⟩
          strSupported := hinv.extra.strSupported
          valsStr := hinv.extra.valsStr } }

theorem Inv.setClosed {W G Δ} {en : nbe.Engine} {c' : alloc.vec.Vec (Option Bool)}
    (hinv : Inv W G Δ en) :
    EnginePost W G Δ en { en with s := { en.s with closed := c' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with closed := c' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hCache : CacheOK W G (EngineRd { en with s := { en.s with closed := c' } }) :=
    hinv.cache.of_growth hx (.refl _ _) rfl
      (same_vals_whnf hinv.cache hx (.refl _ _) rfl)
      (same_vals_dom hinv.cache hx (.refl _ _) rfl)
      (same_vals_red hinv.cache hx (.refl _ _) rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ h => h)⟩
      hinv.cache.envChain (hinv.cache.substRoots_mono hx (.refl _ _) rfl) rfl
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl)
      rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hCache
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setLocalValues {W G Δ} {en : nbe.Engine} {lv' : alloc.vec.Vec (Option nbe.V)}
    (hinv : Inv W G Δ en)
    (hlv : LocalValuesOK G Δ { en with local_values := lv' }) :
    EnginePost W G Δ en { en with local_values := lv' } G := by
  refine ⟨?_, .refl _, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
      extra := { hinv.extra with localValues := hlv } }

/-! ### 3. `closed`, `charge_probe`, `string_expansion_supported`, `string_parts`, `list`, `named` -/

private theorem closed_loop_loop_store_eq {self : nbe.Engine} :
    ∀ {todo : alloc.vec.Vec (nbe.V × Bool)} {t : term.Terms}
      {e : env.Environment} {c : synthetic.Context} {s : nbe.Store}
      {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec (U32 × Option U32)}
      {v2 : alloc.vec.Vec (U32 × U32)} {t1 t2 : table.Table nbe.V}
      {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known}
      {o : Option Bool} {b1 : Bool} {i1 i2 i3 : U32} {b2 : limits.Budget}
      {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
      {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {o1 : Option U32} {b4 : Bool}
      {root : nbe.V} {res : Bool} {s' : nbe.Store},
      nbe.Engine.closed_loop_loop self todo t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2
        a b3 i4 v4 o1 b4 root = ok (res, s') →
      ∃ cl', s' = { s with closed := cl' } := by
  partial_induct nbe.Engine.closed_loop_loop
  intro loop ih todo t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4 v4 o1 b4 root res s' h
  dsimp only at h
  obtain ⟨⟨o2, todo1⟩, _, h⟩ := bind_eq_ok h
  cases o2 with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨s.closed, rfl⟩
  | some p =>
    obtain ⟨v5, done1⟩ := p
    simp only [lift, bind_ok] at h
    obtain ⟨o3, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1Shape : (∃ cl1 todo2, s1 = .inl (cl1, todo2)) ∨
        (∃ cl1 todo2 t' e' c' v' v1' v2' t1' t2' v3' i' b' k' o' b1' i1' i2' i3' b2' a' b3' i4' v4' o1' b4' root',
          s1 = .inr (.inl (t', e', c', { s with closed := cl1 }, v', v1', v2', t1', t2', v3',
            i', b', k', o', b1', i1', i2', i3', b2', a', b3', i4', v4', o1', b4', root', todo2))) ∨
        (∃ res' cl1, s1 = .inr (.inr (res', { s with closed := cl1 }))) := by
      cases o3 with
      | none =>
        cases done1 with
        | true =>
          simp only [↓reduceIte] at hs1
          obtain ⟨⟨_, back⟩, _, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          exact .inl ⟨back (some true), todo1, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          obtain ⟨v6, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨v7, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
          have hs2Shape : (∃ todo2 env1, s2 = .inl (todo2, env1)) ∨
              (∃ cl1 todo2, s2 = .inr (.inl (cl1, todo2))) ∨
              (∃ res' cl1, s2 = .inr (.inr (res', { s with closed := cl1 }))) := by
            cases v7 with
            | Neutral hd sp =>
              obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
              cases hd with
              | Var _ _ =>
                obtain ⟨⟨_, bA⟩, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨⟨_, bB⟩, _, hs4⟩ := bind_eq_ok hs4
                cases Result.ok_injective hs4
                cases Result.ok_injective hs2
                exact .inr (.inr ⟨false, bB (some false), rfl⟩)
              | _ =>
                cases Result.ok_injective hs4
                obtain ⟨todo3, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨todo4, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨todo5, _, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact .inr (.inl ⟨s.closed, todo5, rfl⟩)
            | Lam _ env1 _ => cases Result.ok_injective hs2; exact .inl ⟨todo1, env1, rfl⟩
            | Pi _ env1 _ => cases Result.ok_injective hs2; exact .inl ⟨todo1, env1, rfl⟩
            | LamType _ env1 _ => cases Result.ok_injective hs2; exact .inl ⟨todo1, env1, rfl⟩
            | _ =>
              obtain ⟨⟨_, back⟩, _, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2
              exact .inr (.inl ⟨back (some true), todo1, rfl⟩)
          have hs3Shape : (∃ cl1 todo2, s3 = .inl (cl1, todo2)) ∨
              (∃ res' cl1, s3 = .inr (res', { s with closed := cl1 })) := by
            rcases hs2Shape with ⟨todo2, env1, rfl⟩ | ⟨cl1, todo2, rfl⟩ | ⟨res', cl1, rfl⟩
            · obtain ⟨todo3, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨todo4, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨v8, _, hs3⟩ := bind_eq_ok hs3
              cases v8 with
              | LamType _ _ _ =>
                obtain ⟨todo5, _, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                exact .inl ⟨s.closed, todo5, rfl⟩
              | _ => cases Result.ok_injective hs3; exact .inl ⟨s.closed, todo4, rfl⟩
            · cases Result.ok_injective hs3; exact .inl ⟨cl1, todo2, rfl⟩
            · cases Result.ok_injective hs3; exact .inr ⟨res', cl1, rfl⟩
          rcases hs3Shape with ⟨cl1, todo2, rfl⟩ | ⟨res', cl1, rfl⟩
          · cases Result.ok_injective hs1
            exact .inr (.inl ⟨cl1, todo2, t, e, c, v, v1, v2, t1, t2, v3, i, b, k, o, b1,
              i1, i2, i3, b2, a, b3, i4, v4, o1, b4, root, rfl⟩)
          · cases Result.ok_injective hs1
            exact .inr (.inr ⟨res', cl1, rfl⟩)
      | some closed =>
        cases closed with
        | true =>
          simp only [↓reduceIte] at hs1
          cases Result.ok_injective hs1; exact .inl ⟨s.closed, todo1, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          obtain ⟨⟨_, back⟩, _, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          exact .inr (.inr ⟨false, back (some false), rfl⟩)
    rcases hs1Shape with ⟨cl1, todo2, rfl⟩ |
        ⟨cl1, todo2, t', e', c', v', v1', v2', t1', t2', v3', i', b', k', o', b1', i1', i2',
          i3', b2', a', b3', i4', v4', o1', b4', root', rfl⟩ |
        ⟨res', cl1, rfl⟩
    · obtain ⟨cl', hcl'⟩ := ih h
      exact ⟨cl', by rw [hcl']⟩
    · obtain ⟨cl', hcl'⟩ := ih h
      exact ⟨cl', by rw [hcl']⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨cl1, rfl⟩

theorem Inv.of_closed {W G Δ} {en en' : nbe.Engine} {root : nbe.V} {b : Bool}
    (hinv : Inv W G Δ en) (h : nbe.Engine.closed en root = ok (b, en')) :
    EnginePost W G Δ en en' G ∧ (∃ cl', en' = { en with s := { en.s with closed := cl' } }) := by
  unfold nbe.Engine.closed at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  have hloop : ∀ v0, nbe.Engine.closed_loop { en with s := { en.s with closed := v0 } } root = ok (b, en') →
      EnginePost W G Δ en en' G ∧ (∃ cl', en' = { en with s := { en.s with closed := cl' } }) := by
    intro v0 hl
    unfold nbe.Engine.closed_loop at hl
    simp only [lift, bind_ok] at hl
    obtain ⟨⟨b0, s'⟩, hll, hl⟩ := bind_eq_ok hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
    obtain ⟨cl', hs'⟩ := closed_loop_loop_store_eq hll
    have hEq : ({ en with s := s' } : nbe.Engine) = { en with s := { en.s with closed := cl' } } := by
      rw [hs']
    exact ⟨hEq ▸ Inv.setClosed hinv, cl', hEq⟩
  cases o with
  | none =>
    obtain ⟨v0, _, h⟩ := bind_eq_ok h
    exact hloop v0 h
  | some o1 =>
    cases o1 with
    | none =>
      obtain ⟨v0, _, h⟩ := bind_eq_ok h
      exact hloop v0 h
    | some cl =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨EnginePost.refl hinv, en.s.closed, rfl⟩

theorem Inv.of_charge_probe {W G Δ} {en en' : nbe.Engine} {r : core.result.Result Unit nbe.Failure}
    (hinv : Inv W G Δ en) (h : nbe.Engine.charge_probe en = ok (r, en')) :
    EnginePost W G Δ en en' G := by
  unfold nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, self1⟩, hhb, h⟩ := bind_eq_ok h
  have h1 : EnginePost W G Δ en self1 G := by
    unfold nbe.Engine.heartbeat at hhb
    obtain ⟨⟨r0, b0⟩, _, hhb⟩ := bind_eq_ok hhb
    obtain ⟨r1', _, hhb⟩ := bind_eq_ok hhb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hhb)
    exact hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
  cases r1 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact h1
  | Ok u =>
    change (match self1.probe with | none => _ | some left => _) = ok (r, en') at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact h1
    · split at h
      · obtain ⟨d, _, h⟩ := bind_eq_ok h
        obtain ⟨f, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact h1.trans (h1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h1.inv.trialEvals)
      · obtain ⟨i, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact h1.trans (h1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h1.inv.trialEvals)

theorem Inv.of_string_expansion_supported {W G Δ} {en en' : nbe.Engine} {b : Bool}
    (hinv : Inv W G Δ en) (h : nbe.Engine.impl.string_expansion_supported en = ok (b, en')) :
    EnginePost W G Δ en en' G ∧
      (b = true →
        (∀ e s, W.node e = some (.Str s) → W.StringTypeSchema e) ∧
        (∀ ol, W.known.string_of_list = some ol → W.StringWrapper ol)) := by
  unfold nbe.Engine.impl.string_expansion_supported at h
  cases hcur : en.string_expansion_supported with
  | some sup =>
    rw [hcur] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.refl hinv, fun hb => hinv.extra.strSupported (hb ▸ hcur)⟩
  | none =>
    rw [hcur] at h
    obtain ⟨sup, hsup, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hImp : sup = true →
        (∀ e s, W.node e = some (.Str s) → W.StringTypeSchema e) ∧
        (∀ ol, W.known.string_of_list = some ol → W.StringWrapper ol) := fun hb =>
      hinv.world.stringSchemaSupported (hb ▸ hsup)
    refine ⟨⟨?_, .refl _, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hImp⟩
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
        extra := { hinv.extra with strSupported := fun hs => hImp (Option.some.inj hs) } }

theorem Inv.of_string_parts {W G Δ} {en en' : nbe.Engine}
    {r : core.result.Result (U32 × U32 × U32 × U32 × U32) nbe.Failure}
    (hinv : Inv W G Δ en) (h : nbe.Engine.string_parts en = ok (r, en')) :
    en' = en ∧
      match r with
      | .Err _ => True
      | .Ok (ch, ni, co, cn, ol) =>
        W.Known W.known.char_ ch ∧ W.Known W.known.list_nil ni ∧
        W.Known W.known.list_cons co ∧ W.Known W.known.char_of_nat cn ∧
        W.Known W.known.string_of_list ol := by
  unfold nbe.Engine.string_parts at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, trivial⟩
  | Ok ch =>
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, trivial⟩
    | Ok ni =>
      obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      cases r2 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, trivial⟩
      | Ok co =>
        obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
        cases r3 with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨rfl, trivial⟩
        | Ok cn =>
          obtain ⟨r4, hr4, h⟩ := bind_eq_ok h
          cases r4 with
          | Err e =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨rfl, trivial⟩
          | Ok ol =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hkn := hinv.world.known
            refine ⟨rfl,
              hkn ▸ hinv.world.knownDecl v en.known.char_ _ ch hv (by simp) hr0,
              hkn ▸ hinv.world.knownDecl v1 en.known.list_nil _ ni hv1 (by simp) hr1,
              hkn ▸ hinv.world.knownDecl v1 en.known.list_cons _ co hv1 (by simp) hr2,
              hkn ▸ hinv.world.knownDecl v1 en.known.char_of_nat _ cn hv1 (by simp) hr3,
              hkn ▸ hinv.world.knownDecl v1 en.known.string_of_list _ ol hv1 (by simp) hr4⟩

private theorem list_engine_eq {en en' : nbe.Engine} {levels : Slice U32} {l : nbe.List}
    (h : nbe.Engine.list en levels = ok (l, en')) :
    en' = { en with s := { en.s with
      lists := en'.s.lists, list1 := en'.s.list1, list2 := en'.s.list2, list_ids := en'.s.list_ids } } := by
  unfold nbe.Engine.list at h
  dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  · split at h
    · obtain ⟨a, _, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨o, _, h⟩ := bind_eq_ok h
      cases o with
      | some _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
      | none =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    · split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨o, _, h⟩ := bind_eq_ok h
        cases o with
        | some _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
        | none =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
      · obtain ⟨o, _, h⟩ := bind_eq_ok h
        cases o with
        | some _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
        | none =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl

theorem Inv.of_list {W G Δ} {en en' : nbe.Engine} {levels : Slice U32} {l : nbe.List} {us : List Lvl}
    (hinv : Inv W G Δ en)
    (hr : List.Forall₂ (EngineRd en).LvlReads levels.val us)
    (h : nbe.Engine.list en levels = ok (l, en')) :
    EnginePost W G Δ en en' G ∧ (EngineRd en').LvlsReads l us := by
  obtain ⟨⟨sl, hsl, hslVal⟩, hx, hcl', hlt', _, _, _, _⟩ :=
    list_spec hinv.clearable hinv.cache.listTables h
  have heq := list_engine_eq h
  have hc' : CacheOK W G (EngineRd en') :=
    hinv.cache.of_growth hx (.refl _ _) (by rw [heq])
      (same_vals_whnf hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_dom hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_red hinv.cache hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      hlt'
      (hinv.cache.imported.mono hx (by rw [heq]))
      (hinv.cache.constLists.mono hx (by rw [heq]))
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.substLevels.mono hx (by rw [heq]))
      (hinv.cache.substLists.mono hx (by rw [heq]))
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx (.refl _ _)
        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
      (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  refine ⟨⟨?_, hx, .refl _ _, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩,
    ⟨sl, hsl, hslVal ▸ hr.imp fun _ _ h0 => hx.lvl h0⟩⟩
  exact
    { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        (by rw [heq]) (by rw [heq]) (by rw [heq])
      levels := by rw [heq]; exact hinv.levels
      clearable := hcl'
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx (by rw [heq])
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) (by rw [heq])
      valsClass := by rw [heq]; exact hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) (by rw [heq])
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (by rw [heq])
      localHead := localHead_mono hinv.localHead hx (.refl _ _) (by rw [heq])
      frame := frame_mono hinv.frame (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx (.refl _ _) (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _)
        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inl (by rw [heq])) }

theorem Inv.of_named {W G Δ} {en en' : nbe.Engine} {n : U32} {s : Slice U32} {v : nbe.V}
    {us : List Lvl}
    (hinv : Inv W G Δ en) (hr : List.Forall₂ (EngineRd en).LvlReads s.val us)
    (h : nbe.Engine.named en n s = ok (v, en')) :
    ∃ G' c, EnginePost W G Δ en en' G' ∧
      W.ClassFits n c ∧
      ReadsVal (EngineRd en') v (.neutral (.const n us c) []) ∧
      G'.handles.val v = .independent := by
  unfold nbe.Engine.named at h
  obtain ⟨⟨l, e1⟩, hl, h⟩ := bind_eq_ok h
  obtain ⟨hp1, hlvls⟩ := Inv.of_list hinv hr hl
  obtain ⟨G', c, hp2, hfits, hread, hGv⟩ := Inv.of_constant hp1.inv hlvls h
  exact ⟨G', c, hp1.trans hp2, hfits, hread, hGv⟩

theorem Inv.of_named_one_zero {W G Δ} {en en' : nbe.Engine} {n : U32} {s : Slice U32} {v : nbe.V}
    (hinv : Inv W G Δ en) (hs : s.val = [0#u32])
    (h : nbe.Engine.named en n s = ok (v, en')) :
    ∃ G' c, EnginePost W G Δ en en' G' ∧
      W.ClassFits n c ∧
      ReadsVal (EngineRd en') v (.neutral (.const n [Lvl.zero] c) []) ∧
      G'.handles.val v = .independent := by
  have h0 : (EngineRd en).LvlReads 0#u32 Lvl.zero := LvlEval.zero_of_wf hinv.levels
  exact Inv.of_named hinv (hs ▸ List.Forall₂.cons h0 .nil) h

/-! ### 4. `Rev Chars` UTF-8 Reverse Iteration Helpers -/

/-- Canonical UTF-8 byte sequence (as Aeneas `U8` values) for a `List Char`. -/
def charsBytes (cs : List Char) : List U8 :=
  (String.ofList cs).toByteArray.toList.map
    (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))

/-- `iter` is a `Rev Chars` iterator whose remaining unconsumed prefix is `rem`. -/
def RevCharsRem (iter : core.iter.adapters.rev.Rev core.str.iter.Chars) (rem : List Char) : Prop :=
  iter.iter.iter.i = 0 ∧ iter.iter.iter.slice.val = charsBytes rem

theorem rev_chars_init {text : String} {s7 : Str}
    {c : core.str.iter.Chars} {iter : core.iter.adapters.rev.Rev core.str.iter.Chars}
    (hs7 : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok s7)
    (hc : core.str.Str.chars s7 = ok c)
    (hi : core.iter.traits.iterator.Iterator.rev.trait_default
      core.iter.traits.iterator.IteratorChars
      core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar c = ok iter) :
    RevCharsRem iter text.toList := by
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref StdModel.strOfString at hs7
  dsimp only at hs7
  split at hs7
  · cases Result.ok_injective hs7
    unfold core.str.Str.chars at hc
    cases Result.ok_injective hc
    unfold core.iter.traits.iterator.Iterator.rev.trait_default at hi
    cases Result.ok_injective hi
    refine ⟨rfl, ?_⟩
    simp only [charsBytes, Slice.from_val, String.ofList_toList]
  · simp at hs7

private theorem map_uint8_ofNat_u8_ofNatCore (bs : List UInt8) :
    (bs.map (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))).map
      (fun b => UInt8.ofNat b.val) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, ih]
    congr 1
    apply UInt8.eq_of_toBitVec_eq
    simp [UInt8.ofNat]

private theorem byteArray_toList_loop_eq_c1 (b : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  by_cases hi : i < b.size
  · simp only [hi, ↓reduceIte]
    have ih := byteArray_toList_loop_eq_c1 b (i + 1) (b.get! i :: acc)
    rw [ih]
    have hlt : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i] := by
      change b.data[i]! = b.data.toList[i]
      rw [getElem!_pos b.data i hi, Array.getElem_toList]
    rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.cons_getElem_drop_succ (h := hlt)]
  · simp only [hi, ↓reduceIte]
    have hge : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hi
    simp only [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by b.size - i

private theorem byteArray_toList_eq_data_toList_c1 (b : ByteArray) :
    b.toList = b.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq_c1 b 0 []

private theorem byteArray_toList_append (a b : ByteArray) :
    (a ++ b).toList = a.toList ++ b.toList := by
  rw [byteArray_toList_eq_data_toList_c1, byteArray_toList_eq_data_toList_c1,
    byteArray_toList_eq_data_toList_c1]
  rw [ByteArray.data_append, Array.toList_append]

private theorem charsBytes_append (xs ys : List Char) :
    charsBytes (xs ++ ys) = charsBytes xs ++ charsBytes ys := by
  simp only [charsBytes, ← List.map_append]
  congr 1
  have hstr : String.ofList (xs ++ ys) = String.ofList xs ++ String.ofList ys := by
    simp [String.ofList_append]
  rw [hstr, String.toByteArray_append, byteArray_toList_append]

private theorem charsBytes_singleton_length (c : Char) :
    (charsBytes [c]).length = c.utf8Size := by
  simp only [charsBytes, List.length_map, ByteArray.length_toList, String.size_toByteArray]
  have hsing : String.ofList [c] = "".push c := rfl
  rw [hsing, String.utf8ByteSize_push, String.utf8ByteSize_empty, Nat.zero_add]

theorem rev_chars_next_spec {iter iter1 : core.iter.adapters.rev.Rev core.str.iter.Chars}
    {rem : List Char} {o : Option Char}
    (hrem : RevCharsRem iter rem)
    (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar iter = ok (o, iter1)) :
    match o with
    | none => rem = []
    | some c => ∃ init, rem = init ++ [c] ∧ RevCharsRem iter1 init := by
  rcases iter with ⟨⟨⟨sl, i0⟩⟩⟩
  obtain ⟨hi0, hslice⟩ := hrem
  simp only at hi0 hslice
  subst hi0
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at h
  unfold core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar at h
  dsimp only at h
  obtain ⟨⟨o0, c1⟩, hnb, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar.next_back at hnb
  dsimp only at hnb
  cases hrev : rem.reverse with
  | nil =>
    have hnil : rem = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil
    have hlen0 : ¬ (0 < sl.val.length) := by rw [hslice]; simp [charsBytes]
    rw [ite_eq_right hlen0] at hnb
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hnb)
    rfl
  | cons c initRev =>
    have hremEq : rem = initRev.reverse ++ [c] := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_cons] using this
    have hslEq : sl.val = charsBytes initRev.reverse ++ charsBytes [c] := by
      rw [hslice, hremEq, charsBytes_append]
    have hcPos : 0 < c.utf8Size := Char.utf8Size_pos c
    have hlenPos : 0 < sl.val.length := by
      rw [hslEq, List.length_append, charsBytes_singleton_length]; omega
    rw [ite_eq_left hlenPos] at hnb
    obtain ⟨text, htext, hnb⟩ := bind_eq_ok hnb
    have htextEq : text = String.ofList (initRev.reverse ++ [c]) := by
      unfold StdModel.stringOfStr at htext
      have hdrop : sl.val.drop 0 = charsBytes (initRev.reverse ++ [c]) := by
        rw [List.drop_zero, hslEq, ← charsBytes_append]
      have hba : ByteArray.mk ((List.map (fun b => UInt8.ofNat b.val)
          (charsBytes (initRev.reverse ++ [c]))).toArray) =
          (String.ofList (initRev.reverse ++ [c])).toByteArray := by
        unfold charsBytes
        rw [map_uint8_ofNat_u8_ofNatCore, byteArray_toList_eq_data_toList_c1, Array.toArray_toList]
      have hutf8 : String.fromUTF8? (String.ofList (initRev.reverse ++ [c])).toByteArray =
          some (String.ofList (initRev.reverse ++ [c])) := by
        rw [String.fromUTF8?, dite_eq_left_of_eq_true (eq_true (String.ofList (initRev.reverse ++ [c])).isValidUTF8)]
        rfl
      simp only [Slice.from_val, hdrop, hba, hutf8] at htext
      exact (Result.ok_injective htext).symm
    rw [htextEq, String.toList_ofList, List.getLast?_concat] at hnb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    refine ⟨initRev.reverse, hremEq, rfl, ?_⟩
    simp only [Slice.from_val, hslEq, List.length_append,
      charsBytes_singleton_length, Nat.add_sub_cancel, List.take_left]

theorem cast_fromChar_u32_val (c : Char) :
    (UScalar.cast_fromChar .U32 c).val = c.toNat := by
  unfold UScalar.cast_fromChar
  change (BitVec.ofNat 32 c.toNat).toNat = c.toNat
  rw [BitVec.toNat_ofNat]
  have hlt : c.toNat < 2 ^ 32 := by have := c.val.toBitVec.isLt; exact this
  exact Nat.mod_eq_of_lt hlt

/-! ### 5. `Derives` / `Evidence` WHNF + `asNat` Composition Helpers -/

theorem Derives.whnf_trans {W Δ v1 v2 v3}
    (h1 : Derives W Δ (.whnf v1 v2)) (h2 : Derives W Δ (.whnf v2 v3)) :
    Derives W Δ (.whnf v1 v3) := by
  generalize hj : Form.whnf v1 v2 = j at h1
  induction h1 generalizing v1 v2 with
  | whnfRefl => cases hj; exact h2
  | whnfStep hstep _ _ ih2 => cases hj; exact .whnfStep hstep (ih2 h2 rfl)
  | _ => cases hj

theorem Derives.asNat_of_whnf {W Δ v1 v2 k}
    (h1 : Derives W Δ (.whnf v1 v2)) (h2 : Derives W Δ (.asNat v2 k)) :
    Derives W Δ (.asNat v1 k) := by
  cases h2 with
  | asNatLit hw => exact .asNatLit (Derives.whnf_trans h1 hw)
  | asNatZero hw hr => exact .asNatZero (Derives.whnf_trans h1 hw) hr
  | asNatSucc hw hr ha => exact .asNatSucc (Derives.whnf_trans h1 hw) hr ha

theorem Evidence.whnf_trans {W L o v1 v2 v3}
    (h1 : Evidence W L o (.whnf v1 v2)) (h2 : Evidence W L o (.whnf v2 v3)) :
    Evidence W L o (.whnf v1 v3) := fun Δ hL hO =>
  Derives.whnf_trans (h1 Δ hL hO) (h2 Δ hL hO)

theorem Evidence.asNat_of_whnf {W L o v1 v2 k}
    (h1 : Evidence W L o (.whnf v1 v2)) (h2 : Evidence W L o (.asNat v2 k)) :
    Evidence W L o (.asNat v1 k) := fun Δ hL hO =>
  Derives.asNat_of_whnf (h1 Δ hL hO) (h2 Δ hL hO)

/-! ### 6. `native_count` and `verified_shift.shift_right` Arithmetic Soundness -/

theorem native_count_spec {n : num_bigint.biguint.BigUint} {op : Str} {u : U32}
    (h : nbe.native_count n op = ok (.Ok u)) : u.val = n.val := by
  unfold nbe.native_count at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  unfold core.option.Option.ok_or_else at h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some u0 =>
    cases Result.ok_injective h
    exact num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u32_value n u ho

private theorem digitsValue_set_tail (ds : List U32) (i : Nat) (x : U32) (hlt : i < ds.length) :
    num_bigint.biguint.BigUint.digitsValue ((ds.set i x).drop i) =
      x.val + 4294967296 * num_bigint.biguint.BigUint.digitsValue (ds.drop (i + 1)) := by
  induction ds generalizing i with
  | nil => simp at hlt
  | cons d ds ih =>
    cases i with
    | zero => simp [num_bigint.biguint.BigUint.digitsValue_cons]
    | succ i =>
      simp only [List.set_cons_succ, List.drop_succ_cons]
      exact ih i (by simpa using hlt)

private theorem digitsValue_drop_eq (ds : List U32) (i : Nat) (hlt : i < ds.length) :
    num_bigint.biguint.BigUint.digitsValue (ds.drop i) =
      (ds[i]'hlt).val + 4294967296 * num_bigint.biguint.BigUint.digitsValue (ds.drop (i + 1)) := by
  have hcons : ds.drop i = (ds[i]'hlt) :: ds.drop (i + 1) := List.drop_eq_getElem_cons hlt
  rw [hcons, num_bigint.biguint.BigUint.digitsValue_cons]

private theorem shift_one_loop_spec :
    ∀ {digits : Slice U32} {index : Usize} {digits' : Slice U32},
      verified_shift.shift_one_loop digits index = ok digits' →
      digits'.val.length = digits.val.length ∧
      digits'.val.take index.val = digits.val.take index.val ∧
      num_bigint.biguint.BigUint.digitsValue (digits'.val.drop index.val) =
        num_bigint.biguint.BigUint.digitsValue (digits.val.drop index.val) / 2 := by
  partial_induct verified_shift.shift_one_loop
  intro loop ih digits index digits' h
  dsimp only at h
  split at h
  · rename_i hltU
    have hlt : index.val < digits.val.length := by simpa [Slice.len, UScalar.lt_equiv] using hltU
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨low, hlow, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨carry, hcarry, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hi1Eq : i1 = digits.val[index.val]'hlt := by
      have hsp := Slice.index_usize_spec digits index hlt
      rw [hi1, WP.spec_ok] at hsp; exact hsp
    have hlowVal : low.val = i1.val / 2 := by
      obtain ⟨z, hz, hzv⟩ := UScalar.div_spec (x := i1) (y := 2#u32) (by decide)
      rw [hlow] at hz; cases Result.ok_injective hz; exact hzv
    have hi2Val : i2.val = index.val + 1 := by
      have hadd : UScalar.add index 1#usize = ok i2 := hi2
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · cases Result.ok_injective hadd; rfl
      · simp at hadd
    have hcarryVal : carry.val = 2147483648 * (num_bigint.biguint.BigUint.digitsValue (digits.val.drop (index.val + 1)) % 2) := by
      split at hcarry
      · rename_i hlt2U
        have hlt2 : index.val + 1 < digits.val.length := by
          simpa [Slice.len, UScalar.lt_equiv, hi2Val] using hlt2U
        obtain ⟨d2, hd2, hcarry⟩ := bind_eq_ok hcarry
        obtain ⟨rem, hrem, hcarry⟩ := bind_eq_ok hcarry
        have hd2Eq : d2 = digits.val[index.val + 1]'hlt2 := by
          have hsp := Slice.index_usize_spec digits i2 (by rw [hi2Val]; exact hlt2)
          rw [hd2, WP.spec_ok] at hsp
          simpa [hi2Val] using hsp
        have hremVal : rem.val = d2.val % 2 := by
          have hsp := UScalar.rem_spec (x := d2) (y := 2#u32) (by decide)
          rw [hrem, WP.spec_ok] at hsp; exact hsp
        have hmod : num_bigint.biguint.BigUint.digitsValue (digits.val.drop (index.val + 1)) % 2 = d2.val % 2 := by
          rw [digitsValue_drop_eq digits.val (index.val + 1) hlt2, ← hd2Eq]
          omega
        rw [hmod]
        split at hcarry
        · rename_i hrem1
          cases Result.ok_injective hcarry
          have : d2.val % 2 = 1 := by rw [← hremVal, hrem1]; rfl
          rw [this]; rfl
        · rename_i hrem0
          cases Result.ok_injective hcarry
          have : rem.val ≠ 1 := fun hv => hrem0 (UScalar.eq_of_val_eq hv)
          have : d2.val % 2 = 0 := by omega
          rw [this]; rfl
      · rename_i hge2U
        cases Result.ok_injective hcarry
        have hge2 : digits.val.length ≤ index.val + 1 := by
          simp only [Slice.len, UScalar.lt_equiv, hi2Val, not_lt] at hge2U; exact hge2U
        rw [List.drop_eq_nil_of_le hge2]
        rfl
    have hi4Val : i4.val = low.val + carry.val := by
      have hadd : UScalar.add low carry = ok i4 := hi4
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · cases Result.ok_injective hadd; rfl
      · simp at hadd
    have hsVal : s.val = digits.val.set index.val i4 := by
      have hsp := Slice.update_spec digits index i4 hlt
      rw [hs, WP.spec_ok] at hsp
      simpa [Slice.set_val_eq] using congrArg Slice.val hsp
    obtain ⟨hlen', htake', hdrop'⟩ := ih h
    have hdropS : s.val.drop (index.val + 1) = digits.val.drop (index.val + 1) := by
      rw [hsVal, List.drop_set_of_lt (by omega)]
    have hidx' : digits'.val[index.val]? = some i4 := by
      have htake1 := congrArg (fun l => l[index.val]?) htake'
      rw [hi2Val] at htake1
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at htake1
      rw [hsVal, List.getElem?_set_self hlt] at htake1
      exact htake1
    refine ⟨by rw [hlen', hsVal, List.length_set], ?_, ?_⟩
    · have htake2 := congrArg (List.take index.val) htake'
      rw [hi2Val, List.take_take, List.take_take, Nat.min_eq_left (by omega), hsVal,
        List.take_set_of_le (le_refl _)] at htake2
      exact htake2
    · have hlt' : index.val < digits'.val.length := by rw [hlen', hsVal, List.length_set]; exact hlt
      have hget' : digits'.val[index.val]'hlt' = i4 := by
        have h1 := List.getElem?_eq_getElem hlt'
        rw [hidx'] at h1; exact Option.some.inj h1.symm
      rw [digitsValue_drop_eq digits'.val index.val hlt', hget', ← hi2Val, hdrop', hi2Val, hdropS,
        digitsValue_drop_eq digits.val index.val hlt, ← hi1Eq, hi4Val, hlowVal, hcarryVal]
      have hlt1 : i1.val < 4294967296 := by simpa [UScalarTy.numBits] using i1.hBounds
      omega
  · rename_i hgeU
    cases Result.ok_injective h
    have hge : digits.val.length ≤ index.val := by
      simp only [Slice.len, UScalar.lt_equiv, not_lt] at hgeU; exact hgeU
    rw [List.drop_eq_nil_of_le hge]
    exact ⟨rfl, rfl, rfl⟩

private theorem shift_bits_loop_spec {bits : U32} :
    ∀ {digits : Slice U32} {count : U32} {digits' : Slice U32},
      count.val ≤ bits.val →
      verified_shift.shift_bits_loop digits bits count = ok digits' →
      num_bigint.biguint.BigUint.digitsValue digits'.val =
        num_bigint.biguint.BigUint.digitsValue digits.val / 2 ^ (bits.val - count.val) := by
  partial_induct verified_shift.shift_bits_loop
  intro loop ih digits count digits' hle h
  dsimp only at h
  split at h
  · rename_i hltU
    have hlt : count.val < bits.val := by simpa [UScalar.lt_equiv] using hltU
    obtain ⟨digits1, hd1, h⟩ := bind_eq_ok h
    obtain ⟨count1, hc1, h⟩ := bind_eq_ok h
    have hc1Val : count1.val = count.val + 1 := by
      have hadd : UScalar.add count 1#u32 = ok count1 := hc1
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · cases Result.ok_injective hadd; rfl
      · simp at hadd
    have hd1Val : num_bigint.biguint.BigUint.digitsValue digits1.val =
        num_bigint.biguint.BigUint.digitsValue digits.val / 2 := by
      have h0 := (shift_one_loop_spec hd1).2.2
      simpa using h0
    have hrec := ih (by omega) h
    rw [hrec, hd1Val, hc1Val, Nat.div_div_eq_div_mul]
    have hpow : 2 * 2 ^ (bits.val - (count.val + 1)) = 2 ^ (bits.val - count.val) := by
      have hsub : bits.val - count.val = (bits.val - (count.val + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
  · rename_i hgeU
    cases Result.ok_injective h
    have hge : bits.val ≤ count.val := by simpa [UScalar.lt_equiv] using hgeU
    have : bits.val - count.val = 0 := by omega
    rw [this, Nat.pow_zero, Nat.div_one]

private theorem digitsValue_drop_words (ds : List U32) (w : Nat) :
    num_bigint.biguint.BigUint.digitsValue (ds.drop w) =
      num_bigint.biguint.BigUint.digitsValue ds / 4294967296 ^ w := by
  induction ds generalizing w with
  | nil => simp
  | cons d ds ih =>
    cases w with
    | zero => simp
    | succ w =>
      simp only [List.drop_succ_cons, num_bigint.biguint.BigUint.digitsValue_cons]
      rw [ih w, Nat.pow_succ, Nat.mul_comm (4294967296 ^ w) 4294967296, ← Nat.div_div_eq_div_mul]
      have hdlt : d.val < 4294967296 := by simpa [UScalarTy.numBits] using d.hBounds
      have hdiv : (d.val + 4294967296 * num_bigint.biguint.BigUint.digitsValue ds) / 4294967296 =
          num_bigint.biguint.BigUint.digitsValue ds := by omega
      rw [hdiv]

private theorem digits_length_bound (n : Nat) : n < 4294967296 ^ (num_bigint.biguint.BigUint.digits n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [num_bigint.biguint.BigUint.digits]
    split
    · rename_i h0; subst h0; simp
    · rename_i hne
      simp only [List.length_cons, Nat.pow_succ]
      have hrec := ih (n / 4294967296) (Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide))
      omega

theorem verified_shift_right_spec {a b r : num_bigint.biguint.BigUint}
    (h : verified_shift.shift_right a b = ok r) : r.val = a.val >>> b.val := by
  rw [Nat.shiftRight_eq_div_pow]
  unfold verified_shift.shift_right at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨bz, hbz, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    have hb0 : b.val = 0 := by
      cases o with
      | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hbz; simp [hbz] at *
      | some u =>
        simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2,
          core.cmp.impls.PartialEqU64.eq, Result.ok.injEq] at hbz
        have hu0 : u = 0#u64 := by simpa [← hbz] using (by assumption : bz = true)
        have hv := num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64_value b u ho
        rw [← hv, hu0]; rfl
    rw [hb0, Nat.pow_zero, Nat.div_one]
  · obtain ⟨q1, hq1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨bits, hbits, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨q3, hq3, h⟩ := bind_eq_ok h
    obtain ⟨digits, hdigits, h⟩ := bind_eq_ok h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨hq1Digits, hq1Val⟩ := num_bigint.biguint.BigUint.to_u32_digits_value b q1 hq1
    obtain ⟨hdDigits, hdVal⟩ := num_bigint.biguint.BigUint.to_u32_digits_value a digits hdigits
    have hbitsVal : bits.val = b.val % 32 := by
      unfold alloc.vec.Vec.is_empty at hb1
      cases Result.ok_injective hb1
      split at hbits
      · rename_i hemp
        cases Result.ok_injective hbits
        have hnil : q1.val = [] := List.isEmpty_iff.mp hemp
        rw [← hq1Val, hnil]; rfl
      · rename_i hne
        obtain ⟨d0, hd0, hbits⟩ := bind_eq_ok hbits
        have hpos : 0 < q1.val.length := by
          cases hqv : q1.val with
          | nil => simp [hqv] at hne
          | cons _ _ => simp
        have hd0Eq : d0 = q1.val[0]'hpos := by
          rw [alloc.vec.Vec.index_slice_index] at hd0
          have hsp := alloc.vec.Vec.index_usize_spec q1 0#usize hpos
          rw [hd0, WP.spec_ok] at hsp; exact hsp
        have hrem : bits.val = d0.val % 32 := by
          have hsp := UScalar.rem_spec (x := d0) (y := 32#u32) (by decide)
          rw [hbits, WP.spec_ok] at hsp; exact hsp
        have hdrop0 := digitsValue_drop_eq q1.val 0 hpos
        simp only [List.drop_zero] at hdrop0
        rw [hrem, ← hq1Val, hdrop0, ← hd0Eq]; omega
    have hq3Val : q3.val = b.val / 32 := by
      have hs1Val := shift_bits_loop_spec (by decide : (0#u32).val ≤ (5#u32).val) hs1
      change num_bigint.biguint.BigUint.digitsValue s1.val =
        num_bigint.biguint.BigUint.digitsValue q1.val / 2 ^ (5 - 0) at hs1Val
      simp only [num_bigint.biguint.BigUint.new_spec, Result.ok.injEq] at hq3
      subst hq3
      change num_bigint.biguint.BigUint.digitsValue s1.val = b.val / 32
      rw [hs1Val, hq1Val]; rfl
    have hdecomp : 2 ^ b.val = 4294967296 ^ q3.val * 2 ^ bits.val := by
      have h4 : (4294967296 : Nat) = 2 ^ 32 := by decide
      rw [h4, ← Nat.pow_mul, ← Nat.pow_add, hq3Val, hbitsVal]
      congr 1; omega
    have hcastMax : (UScalar.cast .U64 core.num.Usize.MAX).val = Usize.max := by
      simp only [core.num.Usize.MAX, Usize.max, UScalar.cast, UScalar.val, Usize.numBits,
        UScalarTy.numBits, BitVec.toNat_setWidth]
      cases System.Platform.numBits_eq <;> rename_i hb <;> simp [hb]
    cases o1 with
    | none =>
      simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero_spec,
        Result.ok.injEq] at h
      subst h
      -- `as_usize q3 = none` implies `q3.val > Usize.max ≥ digits.val.length`!
      have hqGt : digits.val.length ≤ q3.val := by
        unfold verified_shift.as_usize at ho1
        obtain ⟨o2, ho2, ho1⟩ := bind_eq_ok ho1
        have hlenLe : digits.val.length ≤ Usize.max := digits.property
        cases o2 with
        | none =>
          have hbig := (num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64_none_iff q3).mp ho2
          have huMax : Usize.max ≤ 18446744073709551615 := by
            simp only [Usize.max, Usize.numBits, UScalarTy.numBits]
            cases System.Platform.numBits_eq <;> rename_i hb <;> rw [hb] <;> decide
          omega
        | some u64 =>
          simp only [lift, bind_ok] at ho1
          split at ho1
          · rename_i hgt
            have huVal := num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64_value q3 u64 ho2
            have hgtN : Usize.max < u64.val := by simpa [UScalar.lt_equiv, hcastMax] using hgt
            omega
          · simp at ho1
      have haLt : a.val < 4294967296 ^ q3.val :=
        Nat.lt_of_lt_of_le (hdDigits ▸ digits_length_bound a.val) (Nat.pow_le_pow_right (by decide) hqGt)
      have haLt2 : a.val < 2 ^ b.val := by
        rw [hdecomp]
        have hpos : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
        exact Nat.lt_of_lt_of_le haLt (Nat.le_mul_of_pos_right _ hpos)
      exact (Nat.div_eq_of_lt haLt2).symm
    | some words =>
      have hwVal : words.val = q3.val := by
        unfold verified_shift.as_usize at ho1
        obtain ⟨o2, ho2, ho1⟩ := bind_eq_ok ho1
        cases o2 with
        | none => cases Result.ok_injective ho1
        | some u64 =>
          simp only [lift, bind_ok] at ho1
          split at ho1
          · cases Result.ok_injective ho1
          · rename_i hle
            cases Option.some.inj (Result.ok_injective ho1)
            have huVal := num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64_value q3 u64 ho2
            have hleN : u64.val ≤ Usize.max := by
              simpa [UScalar.lt_equiv, hcastMax, not_lt] using hle
            have hltPow : u64.val < 2 ^ System.Platform.numBits := by
              simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at hleN
              have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
              omega
            change (BitVec.setWidth System.Platform.numBits u64.bv).toNat = q3.val
            rw [BitVec.toNat_setWidth]
            change u64.val % 2 ^ System.Platform.numBits = q3.val
            rw [Nat.mod_eq_of_lt hltPow]
            exact huVal
      dsimp only at h
      split at h
      · rename_i hgeU
        simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero_spec,
          Result.ok.injEq] at h
        subst h
        have hge : digits.val.length ≤ q3.val := by
          simpa [alloc.vec.Vec.len, UScalar.le_equiv, hwVal] using hgeU
        have haLt : a.val < 4294967296 ^ q3.val :=
          Nat.lt_of_lt_of_le (hdDigits ▸ digits_length_bound a.val) (Nat.pow_le_pow_right (by decide) hge)
        have haLt2 : a.val < 2 ^ b.val := by
          rw [hdecomp]
          exact Nat.lt_of_lt_of_le haLt (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
        exact (Nat.div_eq_of_lt haLt2).symm
      · rename_i hltU
        obtain ⟨⟨suffix, _⟩, hsp, h⟩ := bind_eq_ok h
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        simp only [num_bigint.biguint.BigUint.new_spec, Result.ok.injEq] at h
        subst h
        have hsufVal : suffix.val = digits.val.drop words.val := by
          unfold alloc.vec.Vec.split_off at hsp
          have hleW : words.val ≤ digits.val.length := by
            have h1 : ¬ (digits.val.length ≤ words.val) := by
              change ¬ (digits.len ≤ words) at hltU
              rw [UScalar.le_equiv] at hltU
              exact hltU
            omega
          rw [ite_eq_left hleW] at hsp
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hsp)
          exact alloc.vec.Vec.from_val _ _
        have hs3Val := shift_bits_loop_spec (Nat.zero_le _) hs3
        change num_bigint.biguint.BigUint.digitsValue s3.val =
          num_bigint.biguint.BigUint.digitsValue suffix.val / 2 ^ (bits.val - 0) at hs3Val
        rw [Nat.sub_zero] at hs3Val
        change num_bigint.biguint.BigUint.digitsValue s3.val = a.val / 2 ^ b.val
        rw [hs3Val, hdecomp, ← Nat.div_div_eq_div_mul]
        rw [hsufVal, digitsValue_drop_words, hdVal, hwVal]

/-! ### 7. `PendingChain` Invariant and `finish_increment_pending_spec` -/

/-- Stack of pending `(operand, application)` frames collected by `increment_operand_loop`,
indexed in pop order (`revPending = pending.val.reverse`). -/
inductive PendingChain (W : World) (G : Ghost) (en : nbe.Engine) (add : U32) (one : nbe.V)
    (vOne : CVal) (origRoot : nbe.V) (aOrig : CVal) :
    nbe.V → CVal → List (nbe.V × nbe.V) → Prop where
  | nil :
      PendingChain W G en add one vOne origRoot aOrig origRoot aOrig []
  | cons {curRoot aCur operand aOp application ls sp us rest} :
      (∃ sl hdOp spOp, en.s.vals.val[operand.val]? = some sl ∧ sl.val = .Neutral hdOp spOp) →
      ReadsVal (EngineRd en) operand aOp →
      (∃ slApp, en.s.vals.val[application.val]? = some slApp ∧
        slApp.val = .Neutral (.Const add ls .Definition) sp) →
      (EngineRd en).LvlsReads ls us →
      SpineHandles (EngineRd en) sp [curRoot, one] →
      ReadsVal (EngineRd en) application (.neutral (.const add us .Definition) [aCur, vOne]) →
      UsableBy (G.handles.val operand) (G.handles.val application) →
      ScopedBy aOp.Below (.neutral (.const add us .Definition) [aCur, vOne]) →
      Evidence W G.locals (G.handles.val operand)
        (.whnf aOp (.neutral (.const add us .Definition) [aCur, vOne])) →
      PendingChain W G en add one vOne origRoot aOrig operand aOp rest →
      PendingChain W G en add one vOne origRoot aOrig curRoot aCur ((operand, application) :: rest)

theorem PendingChain.mono {W G G' en en' add one vOne origRoot aOrig curRoot aCur revP}
    (h : PendingChain W G en add one vOne origRoot aOrig curRoot aCur revP)
    (hx : StoreExtends (EngineRd en) (EngineRd en'))
    (hg : GhostExtends G G' (EngineRd en)) :
    PendingChain W G' en' add one vOne origRoot aOrig curRoot aCur revP := by
  induction h with
  | nil => exact .nil
  | @cons cR aC op aOp app ls sp us rest hOpNeu hOpR hAppNeu hls hsp hAppR hu hsc hev _ ih =>
    obtain ⟨sl, hdOp, spOp, hgetOp, hslOp⟩ := hOpNeu
    have hsvOp : (EngineRd en).slotVal op = some (.Neutral hdOp spOp) := by
      simp [Rd.slotVal, hgetOp, hslOp]
    have hsvOp' := hx.vals op _ hsvOp
    have hOpNeu' : ∃ sl' hd' sp', en'.s.vals.val[op.val]? = some sl' ∧ sl'.val = .Neutral hd' sp' := by
      unfold Rd.slotVal at hsvOp'
      cases hg' : en'.s.vals.val[op.val]? with
      | none => simp [hg'] at hsvOp'
      | some sl' => simp [hg'] at hsvOp'; exact ⟨sl', hdOp, spOp, rfl, hsvOp'⟩
    obtain ⟨slApp, hgetApp, hslApp⟩ := hAppNeu
    have hsvApp : (EngineRd en).slotVal app = some (.Neutral (.Const add ls .Definition) sp) := by
      simp [Rd.slotVal, hgetApp, hslApp]
    have hsvApp' := hx.vals app _ hsvApp
    have hAppNeu' : ∃ slApp', en'.s.vals.val[app.val]? = some slApp' ∧
        slApp'.val = .Neutral (.Const add ls .Definition) sp := by
      unfold Rd.slotVal at hsvApp'
      cases hg' : en'.s.vals.val[app.val]? with
      | none => simp [hg'] at hsvApp'
      | some sl' => simp [hg'] at hsvApp'; exact ⟨sl', rfl, hsvApp'⟩
    exact .cons hOpNeu' (hOpR.mono hx) hAppNeu' (hx.lvls hls) (hsp.mono hx) (hAppR.mono hx)
      (by rw [hg.valOrigin hOpR, hg.valOrigin hAppR]; exact hu) hsc
      (by rw [hg.valOrigin hOpR]; exact Evidence.mono_locals hg.locals hev) ih

theorem vec_index_mut_u32_ok {α : Type} {v : alloc.vec.Vec α} {u : U32} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v (UScalar.cast .Usize u) = ok (x, back)) :
    v.val[u.val]? = some x ∧ back = v.set (UScalar.cast .Usize u) := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.vec.Vec.index_usize at hz
  rw [cast_u32_usize_val] at hz
  cases hg : v[u.val]? with
  | none => rw [hg] at hz; simp at hz
  | some y =>
    rw [hg] at hz
    cases Result.ok_injective hz
    exact ⟨rfl, rfl⟩

private theorem PendingChain.origRoot_reads {W G en add one vOne origRoot aOrig curRoot aCur revP}
    (h : PendingChain W G en add one vOne origRoot aOrig curRoot aCur revP)
    (hCur : ReadsVal (EngineRd en) curRoot aCur) :
    ReadsVal (EngineRd en) origRoot aOrig := by
  induction h with
  | nil => exact hCur
  | cons _ hOpR _ _ _ _ _ _ _ _ ih => exact ih hOpR

theorem finish_increment_pending_loop_spec {W Δ add one vOne origRoot aOrig}
    (hcls : W.ClassIs add .Definition) (hop : W.natOp add = some .Add) (hauth : W.authorized add) :
    ∀ {pending : alloc.vec.Vec (nbe.V × nbe.V)} {en : nbe.Engine}
      {number : num_bigint.biguint.BigUint} {number' : num_bigint.biguint.BigUint}
      {en' : nbe.Engine} {pending' : alloc.vec.Vec (nbe.V × nbe.V)}
      {G : Ghost} {curRoot : nbe.V} {aCur : CVal},
      Inv W G Δ en →
      ReadsVal (EngineRd en) one vOne →
      Evidence W G.locals (G.handles.val one) (.asNat vOne 1) →
      ReadsVal (EngineRd en) curRoot aCur →
      Evidence W G.locals (G.handles.val curRoot) (.asNat aCur number.val) →
      PendingChain W G en add one vOne origRoot aOrig curRoot aCur pending.val.reverse →
      nbe.Engine.finish_increment_pending_loop pending en number = ok (number', en', pending') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        Evidence W G'.locals (G.handles.val origRoot) (.asNat aOrig number'.val) := by
  partial_induct nbe.Engine.finish_increment_pending_loop
  intro loop ih pending en number number' en' pending' G curRoot aCur hinv hone hOneNat hCur hCurNat hchain h
  dsimp only at h
  obtain ⟨⟨o, pending1⟩, hpop, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.pop at hpop
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
  cases hrev : pending.val.reverse with
  | nil =>
    have hnil : pending.val = [] := List.reverse_eq_nil_iff.mp hrev
    simp only [hnil, List.getLast?_nil] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [hrev] at hchain
    cases hchain with
    | nil => exact ⟨G, EnginePost.refl hinv, hCurNat⟩
  | cons p rest =>
    have hpVal : pending.val = rest.reverse ++ [p] := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_cons] using this
    have hlast : pending.val.getLast? = some p := by rw [hpVal, List.getLast?_concat]
    have hp1Rev : (alloc.vec.Vec.from (pending.val.take (pending.val.length - 1))
        (by have := pending.property; simp; omega)).val.reverse = rest := by
      simp [hpVal]
    rw [hlast] at h
    rcases p with ⟨operand, application⟩
    rw [hrev] at hchain
    cases hchain with
    | @cons _ _ _ aOp _ ls sp us _ hOpNeu hOpR hAppNeu hls hsp hAppR huOpApp hscOpApp hevOpApp hrest =>
      obtain ⟨number1, hnum1, h⟩ := bind_eq_ok h
      obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
      obtain ⟨⟨result, self1⟩, hnat, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨⟨sApp, backApp⟩, hidxApp, h⟩ := bind_eq_ok h
      obtain ⟨⟨sOp, backOp⟩, hidxOp, h⟩ := bind_eq_ok h
      have hnum1Val : number1.val = number.val + 1 := by
        unfold num_bigint.biguint.BigUint.Insts.CoreOpsArithAddAssignU32.add_assign at hnum1
        cases Result.ok_injective hnum1; rfl
      have hbuEq : bu = number1 := by
        simpa using (Result.ok_injective hbu).symm
      subst hbuEq
      obtain ⟨G1, hp1, hresR, hGres⟩ := Inv.of_nat hinv hnat
      obtain ⟨hgetApp1, rfl⟩ := vec_index_mut_u32_ok hidxApp
      obtain ⟨slApp, hgetApp0, hslApp0⟩ := hAppNeu
      have hsvApp0 : (EngineRd en).slotVal application = some (.Neutral (.Const add ls .Definition) sp) := by
        simp [Rd.slotVal, hgetApp0, hslApp0]
      have huAppCur : UsableBy (G.handles.val application) (G.handles.val curRoot) :=
        (hinv.neuOrigin application (.Const add ls .Definition) sp [curRoot, one] hsvApp0 hsp).2 curRoot (by simp)
      have huAppOne : UsableBy (G.handles.val application) (G.handles.val one) :=
        (hinv.neuOrigin application (.Const add ls .Definition) sp [curRoot, one] hsvApp0 hsp).2 one (by simp)
      have hstepApp : Evidence W G1.locals (G1.handles.val application)
          (.step (.neutral (.const add us .Definition) [aCur, vOne]) (.nat bu.val)) := by
        rw [hp1.ghost.valOrigin hAppR]
        have hCur1 : Evidence W G1.locals (G.handles.val application) (.asNat aCur number.val) :=
          fun Δ0 hL hO => Evidence.mono_locals hp1.ghost.locals hCurNat Δ0 hL (huAppCur Δ0 hO)
        have hOne1 : Evidence W G1.locals (G.handles.val application) (.asNat vOne 1) :=
          fun Δ0 hL hO => Evidence.mono_locals hp1.ghost.locals hOneNat Δ0 hL (huAppOne Δ0 hO)
        intro Δ0 hL hO
        exact .stepNative hcls hop hauth (hCur1 Δ0 hL hO) (hOne1 Δ0 hL hO)
          (by simp [NativeResult, hnum1Val])
      let en2 : nbe.Engine := { self1 with s := { self1.s with
        vals := self1.s.vals.set (UScalar.cast .Usize application) { sApp with red := result } } }
      have hp2 : EnginePost W G1 Δ self1 en2 G1 :=
        Inv.setRed hp1.inv hgetApp1 (fun _ _ =>
          ⟨.neutral (.const add us .Definition) [aCur, vOne], .nat bu.val,
            hAppR.mono hp1.ext, hresR, fun _ _ => .nat,
            by rw [hGres]; exact fun _ _ => trivial, hstepApp⟩)
      have hp12 : EnginePost W G Δ en en2 G1 := hp1.trans hp2
      obtain ⟨hgetOp2, rfl⟩ := vec_index_mut_u32_ok hidxOp
      obtain ⟨slOp, hdOp, spOp, hgetOp0, hslOp0⟩ := hOpNeu
      have hsvOp0 : (EngineRd en).slotVal operand = some (.Neutral hdOp spOp) := by
        simp [Rd.slotVal, hgetOp0, hslOp0]
      have hslOp2 : sOp.val = .Neutral hdOp spOp := by
        have h1 := hp12.ext.vals operand _ hsvOp0
        simp only [Rd.slotVal, en2, hgetOp2, Option.map_some, Option.some.injEq] at h1
        exact h1
      have hwhnfOp : Evidence W G1.locals (G1.handles.val operand) (.whnf aOp (.nat bu.val)) := by
        have hOp1 : Evidence W G1.locals (G1.handles.val operand)
            (.whnf aOp (.neutral (.const add us .Definition) [aCur, vOne])) := by
          rw [hp12.ghost.valOrigin hOpR]
          exact Evidence.mono_locals hp12.ghost.locals hevOpApp
        have hStepOp : Evidence W G1.locals (G1.handles.val operand)
            (.step (.neutral (.const add us .Definition) [aCur, vOne]) (.nat bu.val)) := by
          intro Δ0 hL hO
          apply hstepApp Δ0 hL
          rw [hp1.ghost.valOrigin hAppR]
          exact huOpApp Δ0 (by rw [← hp12.ghost.valOrigin hOpR]; exact hO)
        exact hOp1.whnf_trans (fun Δ0 hL hO => .whnfStep (hStepOp Δ0 hL hO) .whnfRefl)
      let en3 : nbe.Engine := { en2 with s := { en2.s with
        vals := en2.s.vals.set (UScalar.cast .Usize operand) { sOp with whnf_or_domain := result } } }
      have hp3 : EnginePost W G1 Δ en2 en3 G1 :=
        Inv.setWhnf hp2.inv hgetOp2 hslOp2 (hOpR.mono hp12.ext) (hresR.mono hp2.ext)
          (fun _ _ => .nat)
          (by rw [hGres]; exact fun _ _ => trivial) hwhnfOp
      have hp13 := hp12.trans hp3
      have hOpNat : Evidence W G1.locals (G1.handles.val operand) (.asNat aOp bu.val) :=
        fun Δ0 hL hO => .asNatLit (hwhnfOp Δ0 hL hO)
      have hrest1 := hrest.mono hp13.ext hp13.ghost
      obtain ⟨G2, hpRec, hOut⟩ := ih hp3.inv (hone.mono hp13.ext)
        (by rw [hp13.ghost.valOrigin hone]; exact Evidence.mono_locals hp13.ghost.locals hOneNat)
        (hOpR.mono hp13.ext) hOpNat (hp1Rev ▸ hrest1) h
      have hOrigEq : G1.handles.val origRoot = G.handles.val origRoot :=
        hp13.ghost.valOrigin (hrest.origRoot_reads hOpR)
      exact ⟨G2, hp13.trans hpRec, hOrigEq ▸ hOut⟩

theorem finish_increment_pending_spec {W G Δ add one vOne origRoot aOrig curRoot aCur}
    {pending pending' : alloc.vec.Vec (nbe.V × nbe.V)} {en en' : nbe.Engine}
    {number number' : num_bigint.biguint.BigUint}
    (hcls : W.ClassIs add .Definition) (hop : W.natOp add = some .Add) (hauth : W.authorized add)
    (hinv : Inv W G Δ en)
    (hone : ReadsVal (EngineRd en) one vOne)
    (hOneNat : Evidence W G.locals (G.handles.val one) (.asNat vOne 1))
    (hCur : ReadsVal (EngineRd en) curRoot aCur)
    (hCurNat : Evidence W G.locals (G.handles.val curRoot) (.asNat aCur number.val))
    (hchain : PendingChain W G en add one vOne origRoot aOrig curRoot aCur pending.val.reverse)
    (h : nbe.Engine.finish_increment_pending en number pending = ok (number', en', pending')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      Evidence W G'.locals (G.handles.val origRoot) (.asNat aOrig number'.val) :=
  finish_increment_pending_loop_spec hcls hop hauth hinv hone hOneNat hCur hCurNat hchain h

end Layered.Nbe.Physical
