import Layered.Nbe.Physical.RegionIntern

/-! # Interning evidence for the active region

The two indexes share one physical arena and one ghost assignment.
Every hit carries both its structural evidence and its origin, including
an exact origin for environments that may coalesce during evacuation.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

def BindingOrigin (G : Ghost) (R : Rd) (id : nbe.EnvId) : Prop :=
  ∃ node, R.envAt id = some node ∧ (R.envAt node.parent).isSome ∧ (R.slotVal node.value).isSome ∧
    G.handles.env id = (G.handles.env node.parent).join (G.handles.val node.value)

theorem BindingOrigin.mono {G G' R R' id} (h : BindingOrigin G R id)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : BindingOrigin G' R' id := by
  obtain ⟨node, read, hp, hv, eq⟩ := h
  obtain ⟨p, parent⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨v, value⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨node, hx.envs _ _ read, by simp [hx.envs _ _ parent], by simp [hx.vals _ _ value],
    by rw [hg.envs _ _ read, hg.envs _ _ parent, hg.vals _ _ value, eq]⟩

def LiteralEntry (W : World) (R : Rd) (id : U32) (v : nbe.V) : Prop :=
  (∃ k, W.node id = some (.Nat k) ∧ ReadsVal R v (.nat k.val)) ∨
  (∃ s, W.node id = some (.Str s) ∧ ReadsVal R v (.str id))

/-- A side stamp can only name a neutral in the protected prefix.
The target can be anywhere in the current value arena. -/
def ProtectedWhnf (W : World) (G : Ghost) (R : Rd) (mark : Usize) (key : U64) (w : nbe.V) : Prop :=
  ∃ (v : nbe.V), ∃ h sp a b, key.val = v.val ∧ v.val < mark.val ∧
    R.slotVal v = some (.Neutral h sp) ∧ ReadsVal R v a ∧ ReadsVal R w b ∧
    ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val w) ∧
    Evidence W G.locals (G.handles.val v) (.whnf a b)

theorem ProtectedWhnf.mono {W G G' R R' mark key w}
    (h : ProtectedWhnf W G R mark key w) (hx : StoreExtends R R') (hg : GhostExtends G G' R) :
    ProtectedWhnf W G' R' mark key w := by
  obtain ⟨v, hd, sp, a, b, eq, lt, slot, va, wb, bound, usable, evidence⟩ := h
  refine ⟨v, hd, sp, a, b, eq, lt, hx.vals _ _ slot, va.mono hx, wb.mono hx, bound, ?_⟩
  rw [hg.valOrigin va, hg.valOrigin wb]
  exact ⟨usable, evidence.mono_locals hg.locals⟩

structure InternOK (W : World) (G : Ghost) (R : Rd) (mark : Usize) (t : nbe.region.ScratchTables) : Prop where
  whnf : ∀ k v, TableHas t.whnf k v → ProtectedWhnf W G R mark k v
  redo : ∀ p ∈ t.expensive_whnf.val, (R.slotVal p.2).isSome
  neus : IdIndexReady t.neus
  extReady : IdIndexReady t.extended
  extended : ∀ id, EnvIndexHas t.extended id →
    ∃ node, R.envAt id = some node ∧
      ∀ R' : Rd, StoreExtends R R' →
        ∀ σ a, EnvRep R' node.parent σ → ReadsVal R' node.value a → EnvRep R' id (σ.push a)
  extOrigin : ∀ id, EnvIndexHas t.extended id → BindingOrigin G R id
  sorts : ∀ k v, TableHas t.sorts k v →
    (∃ l : U32, k.val = l.val ∧ R.slotVal v = some (.Sort l)) ∧ G.handles.val v = .independent
  nats : ∀ b v, (b, v) ∈ t.nat_ids.contents.entries →
    (∃ i, R.slotVal v = some (.Nat i) ∧ R.NatAt i b.val) ∧ G.handles.val v = .independent
  heads : ∀ k v, TableHas t.heads k v →
    (R.slotVal v).isSome ∧ G.handles.val v = .independent ∧
    ∀ n ls, table.pack n ls = ok k →
      ∃ c, R.slotVal v = some (.Neutral (.Const n ls c) 0#u32) ∧
        (∀ vw, vw.env = R.environment → vw.decl_meta.val = [] → nbe.View.class vw n = ok c) ∧
        env.Environment.contains_decl R.environment n = ok true
  vars : ∀ k v, TableHas t.vars k v →
    ∃ (l : U32) (ty : nbe.V), k.val = l.val * 2 ^ 32 + ty.val ∧
      R.slotVal v = some (.Neutral (.Var l ty) 0#u32) ∧ (R.slotVal ty).isSome ∧
      UsableBy (G.handles.val ty) (G.handles.val v)
  literals : ∀ k v, (k, v) ∈ t.literals.contents.entries →
    LiteralEntry W R k v ∧ G.handles.val v = .independent

theorem InternOK.mono {W G G' R R' mark t} (ok : InternOK W G R mark t)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) (env : R'.environment = R.environment) :
    InternOK W G' R' mark t where
  whnf k v mem := (ok.whnf k v mem).mono hx hg
  redo p mem := by
    obtain ⟨_, read⟩ := Option.isSome_iff_exists.mp (ok.redo p mem)
    exact Option.isSome_iff_exists.mpr ⟨_, hx.vals _ _ read⟩
  neus := ok.neus
  extReady := ok.extReady
  extended id mem := by
    obtain ⟨n, read, extend⟩ := ok.extended id mem
    exact ⟨n, hx.envs _ _ read, fun S h => extend S (hx.trans h)⟩
  extOrigin id mem := (ok.extOrigin id mem).mono hx hg
  sorts k v mem := by
    obtain ⟨⟨l, key, read⟩, origin⟩ := ok.sorts k v mem
    exact ⟨⟨l, key, hx.vals _ _ read⟩, (hg.vals _ _ read).trans origin⟩
  nats b v mem := by
    obtain ⟨⟨i, read, bn, nat, val⟩, origin⟩ := ok.nats b v mem
    exact ⟨⟨i, hx.vals _ _ read, bn, hx.nats _ _ nat, val⟩, (hg.vals _ _ read).trans origin⟩
  heads k v mem := by
    obtain ⟨live, origin, entry⟩ := ok.heads k v mem
    obtain ⟨u, read⟩ := Option.isSome_iff_exists.mp live
    refine ⟨by simp [hx.vals _ _ read], (hg.vals _ _ read).trans origin, ?_⟩
    intro n ls key
    obtain ⟨c, slot, kind, declared⟩ := entry n ls key
    exact ⟨c, hx.vals _ _ slot, fun vw h => kind vw (h.trans env), by rw [env]; exact declared⟩
  vars k v mem := by
    obtain ⟨l, ty, key, slot, present, valid⟩ := ok.vars k v mem
    obtain ⟨_, read⟩ := Option.isSome_iff_exists.mp present
    exact ⟨l, ty, key, hx.vals _ _ slot, by simp [hx.vals _ _ read],
      by rw [hg.vals _ _ slot, hg.vals _ _ read]; exact valid⟩
  literals k v mem := by
    obtain ⟨entry, origin⟩ := ok.literals k v mem
    rcases entry with ⟨n, key, read⟩ | ⟨s, key, read⟩
    · exact ⟨.inl ⟨n, key, read.mono hx⟩, (hg.valOrigin read).trans origin⟩
    · exact ⟨.inr ⟨s, key, read.mono hx⟩, (hg.valOrigin read).trans origin⟩

def InternState (W : World) (G : Ghost) (e : nbe.Engine) : Prop :=
  ∀ f, e.region = some f → InternOK W G (EngineRd e) f.vals_mark f.scratch

namespace InternState

variable {W : World} {G G' : Ghost} {e e' : nbe.Engine}

theorem update {change} (before : InternState W G e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (edit : ScratchEdit e.region e'.region change)
    (step : ∀ t u, change t u → ∀ mark,
      InternOK W G' (EngineRd e') mark t → InternOK W G' (EngineRd e') mark u) :
    InternState W G' e' := by
  intro f active
  cases mode : e.region with
  | none => rw [mode] at edit; cases (show e'.region = none from edit).symm.trans active
  | some g =>
    rw [mode] at edit
    obtain ⟨t, after, applied⟩ := edit
    rw [after] at active
    cases active
    exact step g.scratch t applied g.vals_mark ((before g mode).mono hx hg env)

theorem same (before : InternState W G e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (frame : e'.region = e.region) : InternState W G' e' :=
  fun f active => (before f (frame.symm.trans active)).mono hx hg env

theorem sorts (h : InternState W G e) : ScratchOK e SortTableOK :=
  fun f hf k v mem => ((h f hf).sorts k v mem).1

theorem nats (h : InternState W G e) : ScratchOK e NatIdsOK :=
  fun f hf b v mem => ((h f hf).nats b v mem).1

theorem heads (h : InternState W G e) : ScratchOK e HeadsTableOK :=
  fun f hf k v n l key mem => ((h f hf).heads k v mem).2.2 n l key

theorem vars (h : InternState W G e) : ScratchOK e VarsTableOK := by
  intro f hf k v l ty key mem
  obtain ⟨l', ty', eq, slot, _⟩ := (h f hf).vars k v mem
  obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val key).symm.trans eq)
  exact slot

theorem extended (h : InternState W G e) (base : ExtendedOK (EngineRd e)) : ExtOK e := by
  intro id mem
  rcases mem with mem | ⟨f, active, mem⟩
  · exact base id mem
  · exact (h f active).extended id mem

theorem origin (h : InternState W G e) (base : CacheOK W G (EngineRd e))
    (id : nbe.EnvId) (mem : ExtHas e id) : BindingOrigin G (EngineRd e) id := by
  rcases mem with mem | ⟨f, active, mem⟩
  · exact base.extendedOrigin id mem
  · exact (h f active).extOrigin id mem

theorem neutral (before : InternState W G e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (edit : NeusUpdate e e') : InternState W G' e' := by
  obtain ⟨index, valid, _, frame⟩ := edit
  change e'.region = e.region.map (fun f =>
    { f with scratch := { f.scratch with neus := index } }) at frame
  intro f active
  rw [frame] at active
  obtain ⟨g, present, rfl⟩ := Option.map_eq_some_iff.mp active
  exact { (before g present).mono hx hg env with neus := valid }

theorem binding (before : InternState W G e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (edit : ExtUpdate e e') (valid : ExtOK e')
    (origins : ∀ x, ExtHas e' x → BindingOrigin G' (EngineRd e') x) : InternState W G' e' := by
  obtain ⟨index, ready, _, frame⟩ := edit
  change e'.region = e.region.map (fun f =>
    { f with scratch := { f.scratch with extended := index } }) at frame
  intro f active
  obtain ⟨g, present, rfl⟩ := Option.map_eq_some_iff.mp (frame.symm.trans active)
  exact { (before g present).mono hx hg env with
    extReady := ready
    extended := fun x mem => valid x (.inr ⟨_, active, mem⟩)
    extOrigin := fun x mem => origins x (.inr ⟨_, active, mem⟩) }

theorem addSort {v : nbe.V} {l : U32} (before : InternState W G e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (slot : (EngineRd e').slotVal v = some (.Sort l))
    (origin : G'.handles.val v = .independent)
    (edit : ScratchEdit e.region e'.region (fun t u =>
      e'.s.sorts = e.s.sorts ∧ u = { t with sorts := u.sorts } ∧
      ∀ k w, TableHas u.sorts k w → (k.val = l.val ∧ w = v) ∨ TableHas t.sorts k w)) :
    InternState W G' e' := by
  apply before.update hx hg env edit
  rintro t u ⟨_, eq, mem⟩ mark old
  rw [eq]
  refine { old with sorts := ?_ }
  intro k w hit
  rcases mem k w hit with ⟨key, rfl⟩ | keep
  · exact ⟨⟨l, key, slot⟩, origin⟩
  · exact old.sorts k w keep

theorem addNat {v : nbe.V} {i : U32} {n : num_bigint.biguint.BigUint}
    (before : InternState W G e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (slot : (EngineRd e').slotVal v = some (.Nat i))
    (value : (EngineRd e').NatAt i n.val) (origin : G'.handles.val v = .independent)
    (edit : ScratchEdit e.region e'.region (fun t u =>
      e'.s.nat_ids = e.s.nat_ids ∧ u = { t with nat_ids := u.nat_ids } ∧
      ∀ b w, (b, w) ∈ u.nat_ids.contents.entries →
        (b = alloc.sync.Arc.new n ∧ w = v) ∨ (b, w) ∈ t.nat_ids.contents.entries)) :
    InternState W G' e' := by
  apply before.update hx hg env edit
  rintro t u ⟨_, eq, mem⟩ mark old
  rw [eq]
  refine { old with nats := ?_ }
  intro b w hit
  rcases mem b w hit with ⟨rfl, rfl⟩ | keep
  · exact ⟨⟨i, slot, value⟩, origin⟩
  · exact old.nats b w keep

theorem addHead {v : nbe.V} {n : U32} {ls : nbe.List} {c}
    (before : InternState W G e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (slot : (EngineRd e').slotVal v = some (.Neutral (.Const n ls c) 0#u32))
    (cls : ∀ vw, vw.env = e.env → vw.decl_meta.val = [] → nbe.View.class vw n = ok c)
    (origin : G'.handles.val v = .independent)
    (edit : ScratchEdit e.region e'.region (fun t u =>
      e'.s.heads = e.s.heads ∧ u = { t with heads := u.heads } ∧
      ∀ k w, TableHas u.heads k w →
        (table.pack n ls = ok k ∧ w = v ∧ Kernel.env.Environment.contains_decl e.env n = ok true) ∨
        TableHas t.heads k w)) :
    InternState W G' e' := by
  apply before.update hx hg env edit
  rintro t u ⟨_, eq, mem⟩ mark old
  rw [eq]
  refine { old with heads := ?_ }
  intro k w hit
  rcases mem k w hit with ⟨key, rfl, declared⟩ | keep
  · refine ⟨by simp [slot], origin, ?_⟩
    intro m ls' packed
    obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val packed).symm.trans (pack_val key))
    exact ⟨c, slot, fun vw h => cls vw (h.trans env), by change Kernel.env.Environment.contains_decl e'.env m = ok true; rw [env]; exact declared⟩
  · exact old.heads k w keep

theorem addLiteral {id : U32} {v : nbe.V} (before : InternState W G e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (entry : LiteralEntry W (EngineRd e') id v)
    (origin : G'.handles.val v = .independent)
    (edit : ScratchEdit e.region e'.region (fun t u =>
      e'.s.literals = e.s.literals ∧ u = { t with literals := u.literals } ∧
      ∀ k w, (k, w) ∈ u.literals.contents.entries →
        (k = id ∧ w = v) ∨ (k, w) ∈ t.literals.contents.entries)) :
    InternState W G' e' := by
  apply before.update hx hg env edit
  rintro t u ⟨_, eq, mem⟩ mark old
  rw [eq]
  refine { old with literals := ?_ }
  intro k w hit
  rcases mem k w hit with ⟨rfl, rfl⟩ | keep
  · exact ⟨entry, origin⟩
  · exact old.literals k w keep

end InternState
end Layered.Nbe.Physical
