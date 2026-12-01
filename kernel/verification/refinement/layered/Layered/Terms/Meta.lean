import Layered.Terms.Builders

/-!
# Term Metadata (`scope_backend.rs`: `Meta::free`)

Every term cell carries metadata computed by `Storage::meta_of` when the cell is created. Its
`free` field is one more than the largest free variable of the term the cell decodes to (`0` for a
closed one); `abstract_range`, `abstract_free` and `has_free` short-circuit on it. `ArenasOK`
states that every cell decodes and that its `free` field is exact; `Terms::node` keeps it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- One more than the largest free variable of a raw term, `0` if it has none. -/
def _root_.Leap.Refinement.Terms.RawTerm.freeBound : RawTerm → Nat
  | .free fv => fv.val + 1
  | .app f a | .lam f a | .pi f a => max f.freeBound a.freeBound
  | .letE t v b => max t.freeBound (max v.freeBound b.freeBound)
  | .proj _ _ s => s.freeBound
  | _ => 0

/-- The node and metadata arenas: in memory and in step, every node cell decodes, and its
metadata's `free` field is exact. -/
structure ArenasOK (nodes : verified_arena.Arena expr_ast.Node)
    (metas : verified_arena.Arena scope_backend.Meta) : Prop where
  nodesWF : InMemoryArenaWF nodes
  metasWF : InMemoryArenaWF metas
  len : arenaLen metas = arenaLen nodes
  decodes : ∀ e : U32, e.val < arenaLen nodes → ∃ raw, RawTermDenotes (arenaCell nodes) e raw
  free : ∀ (e : U32) (m : scope_backend.Meta) (raw : RawTerm), arenaCell metas e.val = some m →
    RawTermDenotes (arenaCell nodes) e raw → m.free.val = raw.freeBound

/-- `ArenasOK` for a term storage. -/
def TermStoreOK (s : scope_backend.Storage) : Prop := ArenasOK s.nodes s.«meta»

theorem TermStoreOK.wf {s : scope_backend.Storage} (h : TermStoreOK s) : StorageWF s :=
  ⟨h.nodesWF, h.metasWF, h.len⟩

/-! ### Metadata constructors keep `free` -/

theorem meta_new_free {l mk : U64} {f : U32} {p : Bool} {m : scope_backend.Meta}
    (h : scope_backend.Meta.new l mk f p = ok m) : m.free = f := by
  unfold scope_backend.Meta.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl

theorem meta_combine_free {a b : scope_backend.Meta} {binder : Bool} {f : U32}
    {m : scope_backend.Meta} (h : scope_backend.Meta.combine a b binder f = ok m) : m.free = f := by
  unfold scope_backend.Meta.combine at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inl _ =>
    cases binder <;>
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact meta_new_free h
  | inr m' =>
    cases Result.ok_injective h
    split at hs
    · split at hs
      · split at hs
        · iterate 6 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs; rfl
        · iterate 5 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs; rfl
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs

theorem meta_default_free {m : scope_backend.Meta}
    (h : scope_backend.Meta.Insts.CoreDefaultDefault.default = ok m) : m.free.val = 0 := by
  unfold scope_backend.Meta.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h; rfl

private theorem max_free_val {a b c : U32} (h : verified_metadata.max_free a b = ok c) :
    c.val = max a.val b.val := by
  unfold verified_metadata.max_free at h
  split at h
  · rename_i hab
    cases Result.ok_injective h
    have : b.val ≤ a.val := hab
    exact (Nat.max_eq_left this).symm
  · rename_i hab
    cases Result.ok_injective h
    have : ¬ b.val ≤ a.val := hab
    exact (Nat.max_eq_right (by omega)).symm

private theorem meta_child {s : scope_backend.Storage} {a : U32} {m : scope_backend.Meta}
    (hok : TermStoreOK s)
    (h : scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call s a =
      ok m) : arenaCell s.«meta» a.val = some m := by
  unfold scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call at h
  simp only [lift, bind_ok] at h
  have := arena_index_cell hok.metasWF h
  rwa [cast_usize_val] at this

/-- `Storage::meta_of` (`scope_backend.rs:368-402`): the `free` field of a new cell's metadata is
the free bound of the term the node decodes to over the existing cells. -/
theorem meta_of_free {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {m : scope_backend.Meta} {raw : RawTerm} (hok : TermStoreOK s)
    (h : scope_backend.Storage.meta_of s node leaf = ok (some m))
    (hr : RawOfNode (arenaCell s.nodes) node raw) : m.free.val = raw.freeBound := by
  unfold scope_backend.Storage.meta_of at h
  cases node <;> simp only [RawOfNode] at hr
  case Bound i =>
    subst hr
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rw [meta_new_free hm']; rfl
    · obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rw [meta_new_free hm']; rfl
  case Free i =>
    subst hr
    simp only [lift, bind_ok] at h
    split at h
    · rename_i val hval
      obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have := U32.checked_add_bv_spec i 1#u32
      rw [hval] at this
      obtain ⟨_, hv, _⟩ := this
      exact hv
    · cases Result.ok_injective h
  case App a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_combine_free hm', max_free_val hi, hok.free _ _ _ (meta_child hok ha1) ha,
      hok.free _ _ _ (meta_child hok hb1) hb]
    rfl
  case Lam a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_combine_free hm', max_free_val hi, hok.free _ _ _ (meta_child hok ha1) ha,
      hok.free _ _ _ (meta_child hok hb1) hb]
    rfl
  case Pi a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_combine_free hm', max_free_val hi, hok.free _ _ _ (meta_child hok ha1) ha,
      hok.free _ _ _ (meta_child hok hb1) hb]
    rfl
  case Let a v b =>
    obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    iterate 10 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨i10, hi10, h⟩ := bind_eq_ok h
    obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
    have hfree : i11.val = (RawTerm.letE ra rv rb).freeBound := by
      rw [max_free_val hi11, max_free_val hi10, hok.free _ _ _ (meta_child hok ha1) ha,
        hok.free _ _ _ (meta_child hok hv1) hv, hok.free _ _ _ (meta_child hok hb1) hb]
      rfl
    rw [← hfree]
    split at h
    · obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rw [meta_new_free hm']
    · split at h
      · obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h; rw [meta_new_free hm']
      · obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h; rw [meta_new_free hm']
  case Proj n i a =>
    obtain ⟨ra, rfl, ha⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [hok.free _ _ _ (meta_child hok ha1) ha]
    rfl
  case Nat k =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_default_free hm']; rfl
  case Str t =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_default_free hm']; rfl
  case «Sort» l =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have := meta_default_free hm'
    exact this
  case Const n us =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have := meta_default_free hm'
    exact this

/-! ### `ArenasOK` is kept by `Terms::node` -/

theorem rawOfNode_exists {nodes : Nat → Option expr_ast.Node} {node : expr_ast.Node} {len : Nat}
    (hcb : NodeChildrenBefore node len)
    (hdec : ∀ e : U32, e.val < len → ∃ raw, RawTermDenotes nodes e raw) :
    ∃ raw, RawOfNode nodes node raw := by
  cases node <;> simp only [NodeChildrenBefore] at hcb <;> simp only [RawOfNode]
  all_goals first
    | exact ⟨_, rfl⟩
    | (obtain ⟨ra, ha⟩ := hdec _ hcb.1
       obtain ⟨rb, hb⟩ := hdec _ hcb.2
       exact ⟨_, ra, rb, rfl, ha, hb⟩)
    | (obtain ⟨ra, ha⟩ := hdec _ hcb.1
       obtain ⟨rv, hv⟩ := hdec _ hcb.2.1
       obtain ⟨rb, hb⟩ := hdec _ hcb.2.2
       exact ⟨_, ra, rv, rb, rfl, ha, hv, hb⟩)
    | (obtain ⟨ra, ha⟩ := hdec _ hcb
       exact ⟨_, ra, rfl, ha⟩)

theorem rawOfNode_back {a b : verified_arena.Arena expr_ast.Node} {node : expr_ast.Node}
    {len : Nat} {raw : RawTerm} (hx : ArenaExtends a b) (hcb : NodeChildrenBefore node len)
    (hdec : ∀ e : U32, e.val < len → ∃ raw, RawTermDenotes (arenaCell a) e raw)
    (h : RawOfNode (arenaCell b) node raw) : RawOfNode (arenaCell a) node raw := by
  have back : ∀ (e : U32) (r : RawTerm), e.val < len → RawTermDenotes (arenaCell b) e r →
      RawTermDenotes (arenaCell a) e r := fun e r he hr => by
    obtain ⟨r0, h0⟩ := hdec e he
    rw [hr.functional (h0.mono hx)]; exact h0
  cases node <;> simp only [NodeChildrenBefore] at hcb <;> simp only [RawOfNode] at h ⊢
  all_goals first
    | exact h
    | (obtain ⟨ra, rb, rfl, ha, hb⟩ := h
       exact ⟨ra, rb, rfl, back _ _ hcb.1 ha, back _ _ hcb.2 hb⟩)
    | (obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := h
       exact ⟨ra, rv, rb, rfl, back _ _ hcb.1 ha, back _ _ hcb.2.1 hv, back _ _ hcb.2.2 hb⟩)
    | (obtain ⟨ra, rfl, ha⟩ := h
       exact ⟨ra, rfl, back _ _ hcb ha⟩)

/-- Pushing a node whose children precede it, with metadata exact for its decoding, keeps
`ArenasOK`. -/
theorem push_ok {nodes nodes' : verified_arena.Arena expr_ast.Node}
    {metas metas' : verified_arena.Arena scope_backend.Meta} {node : expr_ast.Node}
    {m : scope_backend.Meta} {len : Usize} (hok : ArenasOK nodes metas)
    (hlen : verified_arena.Arena.len nodes = ok len)
    (hcb : NodeChildrenBefore node len.val)
    (hm : ∀ raw, RawOfNode (arenaCell nodes) node raw → m.free.val = raw.freeBound)
    (hn : verified_arena.Arena.push nodes node = ok nodes')
    (hmeta : verified_arena.Arena.push metas m = ok metas') :
    ArenasOK nodes' metas' ∧ ArenaExtends nodes nodes' ∧ arenaCell nodes' len.val = some node := by
  have hl := arena_len_spec hlen
  have hb : arenaLen nodes + 1 ≤ Usize.max + 1 := by
    have := len.hBounds
    simp only [UScalarTy.numBits] at this
    have hm' : Usize.max + 1 = 2 ^ System.Platform.numBits := by
      simp [Usize.max, Usize.numBits]
    omega
  obtain ⟨hw, hx, hl', hc, hother⟩ := arena_push_spec hok.nodesWF hb hn
  obtain ⟨hw1, _, hl1', hc1, hother1⟩ := arena_push_spec hok.metasWF (by rw [hok.len]; exact hb) hmeta
  rw [← hl] at hc hother
  rw [hok.len, ← hl] at hc1 hother1
  have hdec0 : ∀ e : U32, e.val < len.val → ∃ raw, RawTermDenotes (arenaCell nodes) e raw :=
    fun e he => hok.decodes e (by rw [← hl]; exact he)
  have hcell : arenaCell nodes' len.val = some node := hc
  refine ⟨⟨hw, hw1, by rw [hl1', hl', hok.len], ?_, ?_⟩, hx, hcell⟩
  · intro e he
    by_cases heq : e.val = len.val
    · obtain ⟨raw, hraw⟩ := rawOfNode_exists hcb hdec0
      refine ⟨raw, ?_⟩
      have := found_raw (nodes := nodes') (i := e) ⟨node, heq ▸ hcell, NodeSame.refl _⟩
        (RawOfNode.mono hx hraw)
      exact this
    · obtain ⟨raw, hraw⟩ := hok.decodes e (by rw [hl'] at he; omega)
      exact ⟨raw, hraw.mono hx⟩
  · intro e mt raw hmt hraw
    by_cases heq : e.val = len.val
    · rw [heq, hc1] at hmt
      cases hmt
      have hr := raw_inv (heq ▸ hcell) hraw
      exact hm raw (rawOfNode_back hx hcb hdec0 hr)
    · rw [hother1 _ heq] at hmt
      have hlt : e.val < len.val := by
        have := arenaCell_some_lt hok.metasWF hmt
        rw [hok.len, ← hl] at this; exact this
      obtain ⟨raw0, h0⟩ := hdec0 e hlt
      rw [hraw.functional (h0.mono hx)]
      exact hok.free e mt raw0 hmt h0

#print axioms meta_of_free
#print axioms push_ok

theorem free_variable_ok {s s' : scope_backend.Storage} {var i : U32} (hok : TermStoreOK s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    TermStoreOK s' ∧ ArenaExtends s.nodes s'.nodes := by
  obtain ⟨_, hx, _⟩ := free_variable_spec hok.wf h
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  cases sm with
  | inr p =>
    have hp : p.2 = s := by
      cases o with
      | none => cases Result.ok_injective hsm
      | some idx =>
        simp only [lift, bind_ok] at hsm
        obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
        obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
        split at hs1
        · cases Result.ok_injective hs1; cases Result.ok_injective hsm
        · obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          split at hs2
          · split at hs2
            · cases Result.ok_injective hs2; cases Result.ok_injective hs1
              cases Result.ok_injective hsm; rfl
            · cases Result.ok_injective hs2; cases Result.ok_injective hs1
              cases Result.ok_injective hsm
          · cases Result.ok_injective hs2; cases Result.ok_injective hs1
            cases Result.ok_injective hsm
    have hs' : s' = p.2 := by cases Result.ok_injective h; rfl
    rw [hs', hp]
    exact ⟨hok, ArenaExtends.refl _⟩
  | inl _ =>
    simp only [lift, bind_ok] at h
    split at h
    · rename_i val hval
      obtain ⟨len, hlen, h⟩ := bind_eq_ok h
      obtain ⟨o2, _, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases Result.ok_injective h
      | some val1 =>
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨m, hm, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨c, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hfree : ∀ raw, RawOfNode (arenaCell s.nodes) (.Free var) raw →
            ({ m with free := val } : scope_backend.Meta).free.val = raw.freeBound := by
          intro raw hr
          simp only [RawOfNode] at hr
          subst hr
          have := U32.checked_add_bv_spec var 1#u32
          rw [hval] at this
          obtain ⟨_, hv, _⟩ := this
          exact hv
        obtain ⟨hok', _, _⟩ := push_ok (node := .Free var) hok hlen trivial hfree ha ha1
        exact ⟨hok', hx⟩
    · cases Result.ok_injective h

theorem storage_node_ok {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf uh : Bool}
    {i : U32} (hok : TermStoreOK s)
    (h : scope_backend.Storage.node s node leaf uh = ok (some i, s')) :
    TermStoreOK s' ∧ ArenaExtends s.nodes s'.nodes := by
  obtain ⟨_, hx, _⟩ := storage_node_spec hok.wf h
  unfold scope_backend.Storage.node at h
  split at h
  · exact free_variable_ok hok h
  · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · rename_i hbt
      subst hbt
      have hcb := children_before_spec hb
      obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      cases sm with
      | inr p =>
        have hp : p.2 = s := by
          split at hsm
          · obtain ⟨ib, _, hsm⟩ := bind_eq_ok hsm
            obtain ⟨o, _, hsm⟩ := bind_eq_ok hsm
            cases o with
            | none => cases Result.ok_injective hsm
            | some _ => cases Result.ok_injective hsm; rfl
          · cases Result.ok_injective hsm
        have hs' : s' = p.2 := by cases Result.ok_injective h; rfl
        rw [hs', hp]
        exact ⟨hok, ArenaExtends.refl _⟩
      | inl _ =>
        obtain ⟨o, _, h⟩ := bind_eq_ok h
        cases o with
        | none => cases Result.ok_injective h
        | some val =>
          obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
          cases o1 with
          | none => cases Result.ok_injective h
          | some m =>
            obtain ⟨a, ha, h⟩ := bind_eq_ok h
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨hok', _, _⟩ := push_ok hok hlen hcb (fun raw hr => meta_of_free hok ho1 hr) ha ha1
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨hok', hx⟩
            · cases Result.ok_injective h
              exact ⟨hok', hx⟩
    · cases Result.ok_injective h

/-- `Terms::node` keeps `TermStoreOK`, and the new handle decodes to the expected raw term. -/
theorem terms_node_ok {t t' : term.Terms} {node : expr_ast.Node} {i : U32} {r : RawTerm}
    (hok : TermStoreOK t.scope) (hr : RawOfNode (arenaCell t.scope.nodes) node r)
    (h : term.Terms.node t node = ok (i, t')) :
    TermStoreOK t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i r := by
  obtain ⟨_, hx, hu, hraw⟩ := node_raw hok.wf hr h
  refine ⟨?_, hx, hu, hraw⟩
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.construct at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    obtain ⟨b, _, hc⟩ := bind_eq_ok hc
    split at hc
    · obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
      exact (storage_node_ok hok hc).1
    · cases Result.ok_injective hc

#print axioms terms_node_ok

end Layered.Terms
