import LeapRefinement.Terms.Store
import LeapRefinement.Terms.NodeEq
import Layered.Check.Unwind

/-!
# Writing a node into the packed term store (`scope_backend::Storage::node`)

`Storage::node` either returns a handle whose packed cell already reads a structurally equal
node, or packs the node into a fresh cell at the end of the packed arena, writing its `Let`/`Proj`
payload, pooled universe arguments, literal or wide mask into the side arenas first. Either way
the handle reads, through `termCell`, a node `NodeSame` to the requested one, every arena only
grows, and `TermStoreWF` is kept.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

theorem NodeSame.refl (n : expr_ast.Node) : NodeSame n n := by
  cases n <;> simp [NodeSame]

theorem cast_usize_val (a : U32) : (UScalar.cast .Usize a).val = a.val := by
  simp

theorem u32_max_le_usize_max : U32.max ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [U32.max, Usize.max, U32.numBits, Usize.numBits, UScalarTy.numBits, h]

/-- A handle reads a node structurally equal to `node`. -/
def Found (sc : scope_backend.Storage) (node : expr_ast.Node) (id : U32) : Prop :=
  ∃ old, termCell sc id.val = some old ∧ NodeSame old node

/-- The node a packed cell decodes to, reading its payload from the side arenas of `sc`. -/
noncomputable def packedTerm (sc : scope_backend.Storage) (p : scope_backend.PackedNode) :
    Option expr_ast.Node :=
  match p.kind with
  | .Bound => some (.Bound p.a) | .Free => some (.Free p.a) | .«Sort» => some (.«Sort» p.a)
  | .Const => do let ls ← constLevels sc p; let us ← universeArgsOfList ls; some (.Const p.a us)
  | .App => some (.App p.a p.b) | .Lam => some (.Lam p.a p.b) | .Pi => some (.Pi p.a p.b)
  | .Let => do let x ← arenaCell sc.extra p.b.val; let v ← x.val[0]?; let b ← x.val[1]?; some (.Let p.a v b)
  | .Proj => do let x ← arenaCell sc.extra p.b.val; let n ← x.val[0]?; let k ← x.val[1]?; some (.Proj n k p.a)
  | .Nat => do let n ← arenaCell sc.nats p.a.val; some (.Nat n)
  | .Str => do let str ← arenaCell sc.strs p.a.val; some (.Str str)

theorem termCell_eq (sc : scope_backend.Storage) (i : Nat) :
    termCell sc i = (arenaCell sc.packed i).bind (packedTerm sc) := rfl

theorem next_index_some {len : Usize} {v : U32}
    (h : scope_backend.next_index len = ok (some v)) :
    v.val = len.val ∧ len.val < Usize.max ∧ len.val < U32.max := by
  unfold scope_backend.next_index at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec len
  rw [hr, WP.spec_ok] at hsp
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    unfold core.result.Result.ok at ho
    cases Result.ok_injective ho
    unfold core.option.Option.filter at h
    cases Result.ok_injective h
  | Ok x =>
    unfold core.result.Result.ok at ho
    cases Result.ok_injective ho
    unfold core.option.Option.filter at h
    obtain ⟨keep, hk, h⟩ := bind_eq_ok h
    simp only [scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once] at hk
    cases Result.ok_injective hk
    split at h
    · rename_i hne
      cases Result.ok_injective h
      by_cases hle : len.val ≤ U32.max
      · obtain ⟨x', hx', hval⟩ := hsp.1 hle
        cases hx'
        have hmax : core.num.U32.MAX.val = U32.max := by
          simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
        have hv : v.val ≠ U32.max := by
          intro heq
          have he : v = core.num.U32.MAX := UScalar.eq_of_val_eq (heq.trans hmax.symm)
          simp [he] at hne
        have hcast : (UScalar.cast .Usize core.num.U32.MAX).val ≤ Usize.max := by scalar_tac
        rw [U32.cast_Usize_val_eq, hmax] at hcast
        exact ⟨hval, by omega, by omega⟩
      · cases hsp.2 (by omega)
    · cases Result.ok_injective h

theorem try_from_ok {n : Usize} {x : U32}
    (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok x)) :
    x.val = n.val ∧ n.val ≤ U32.max := by
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n
  rw [h, WP.spec_ok] at hsp
  by_cases hle : n.val ≤ U32.max
  · obtain ⟨x', hx', hval⟩ := hsp.1 hle
    cases hx'
    exact ⟨hval, hle⟩
  · cases hsp.2 (by omega)

theorem as_slice_val {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (h : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl) : sl.val = UniverseArgs.toList us := by
  unfold expr_ast.universe_args.UniverseArgs.as_slice at h
  cases us with
  | none => cases Result.ok_injective h; rfl
  | some v =>
    simp only [lift, alloc.sync.Arc.deref, bind_ok, alloc.vec.Vec.as_slice] at h
    cases Result.ok_injective h
    rfl

theorem wide_bit_eq : scope_backend.WIDE_BIT = ok 2147483648#u32 := by
  unfold scope_backend.WIDE_BIT; rfl

/-- The pooled-argument loop appends the remaining universe arguments to `level_args`. -/
theorem pack_and_push_loop_spec {mt : scope_backend.Meta} {index : U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pnat : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {pstr : Option (alloc.sync.Arc String)}
    {rng : U16} {u : U32} {pw : Option U64} {us : expr_ast.universe_args.UniverseArgs}
    {sl : Slice U32} {i1 : U16} :
    ∀ (k : Nat) (s s' : scope_backend.Storage) (i : Usize),
      sl.val.length - i.val = k → i.val ≤ sl.val.length →
      InMemoryArenaWF s.level_args → arenaLen s.level_args + k < Usize.max →
      scope_backend.Storage.pack_and_push_loop s mt index kind a b pe pnat pstr rng u pw us sl i i1 =
        ok s' →
      InMemoryArenaWF s'.level_args ∧ ArenaExtends s.level_args s'.level_args ∧
        arenaLen s'.level_args = arenaLen s.level_args + k ∧
        ∀ j (hj : j < k), arenaCell s'.level_args (arenaLen s.level_args + j) = sl.val[i.val + j]?
  | 0, s, s', i, hk, hi, hwf, _, h => by
    unfold scope_backend.Storage.pack_and_push_loop at h
    have hn : ¬ i < Slice.len sl := by simp [Slice.len]; scalar_tac
    simp only [hn, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨hwf, .refl _, by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, s, s', i, hk, hi, hwf, hroom, h => by
    unfold scope_backend.Storage.pack_and_push_loop at h
    have hlt : i < Slice.len sl := by simp [Slice.len]; scalar_tac
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    have hxv : sl.val[i.val]? = some x := by
      unfold Slice.index_usize at hx
      split at hx
      · exact (vis_not_ok hx).elim
      · rename_i y hy
        cases Result.ok_injective hx
        simpa using hy
    obtain ⟨hw1, hx1, hl1, hc1, _⟩ := arena_push_spec hwf (by omega) ha1
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have : i.val + 1 ≤ Usize.max := by have := u32_max_le_usize_max; scalar_tac
      exact usize_wrapping_add_val i 1#usize (by simpa using this)
    obtain ⟨hw2, hx2, hl2, hc2⟩ := pack_and_push_loop_spec k { s with level_args := a1 } s' _
      (by rw [hi1]; omega) (by rw [hi1]; omega) hw1 (by simp only [hl1]; omega) h
    refine ⟨hw2, hx1.trans hx2, by simp only at hl2; rw [hl2, hl1]; omega, fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      rw [hx2 _ _ hc1, hxv]
    | succ j =>
      have := hc2 j (by omega)
      simp only [hl1, hi1] at this
      rw [show arenaLen s.level_args + (j + 1) = arenaLen s.level_args + 1 + j by omega, this,
        show i.val + 1 + j = i.val + (j + 1) by omega]

/-- `record_free_bound` writes only the free-bound tail, not the seven term arenas. -/
theorem record_free_bound_arenas {s s' : scope_backend.Storage} {index free : U32}
    (h : scope_backend.Storage.record_free_bound s index free = ok s') :
    s'.packed = s.packed ∧ s'.extra = s.extra ∧ s'.level_args = s.level_args ∧
      s'.wide_masks = s.wide_masks ∧ s'.nats = s.nats ∧ s'.strs = s.strs ∧
      s'.free_bounds = s.free_bounds := by
  unfold scope_backend.Storage.record_free_bound at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (unfold scope_backend.Storage.record_free_bound_grow at h
       unwind h
       all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-- A side arena that a write either left alone or pushed one value onto. -/
structure SideStep {α : Type} [ArenaRecord α] (x y : verified_arena.Arena α) : Prop where
  wf : InMemoryArenaWF y
  ext : ArenaExtends x y
  len : arenaLen y ≤ arenaLen x + 1

theorem SideStep.same {α : Type} [ArenaRecord α] {x : verified_arena.Arena α} (hwf : InMemoryArenaWF x) :
    SideStep x x := ⟨hwf, .refl _, by omega⟩

theorem SideStep.push {α : Type} [ArenaRecord α] {x y : verified_arena.Arena α} {v : α}
    (hwf : InMemoryArenaWF x) (hb : arenaLen x < Usize.max)
    (h : verified_arena.Arena.push x v = ok y) :
    SideStep x y ∧ arenaCell y (arenaLen x) = some v ∧ arenaLen y = arenaLen x + 1 := by
  obtain ⟨hw, hx, hl, hc, _⟩ := arena_push_spec hwf hb h
  exact ⟨⟨hw, hx, by omega⟩, hc, hl⟩

/-- Committing a packed cell at the end of the packed arena, after side arenas grew by at most
one cell (or, for pooled universe arguments, within `WIDE_BIT`), writes a cell decoding to a node
`NodeSame` to `node`, keeps `TermStoreWF`, and only extends the arenas. -/
theorem commit_packed {sc S : scope_backend.Storage} {pn : scope_backend.PackedNode}
    {node : expr_ast.Node} {val : U32}
    (hwf : TermStoreWF sc) (hval : val.val = arenaLen sc.packed) (hroom : arenaLen sc.packed < U32.max)
    (hpush : verified_arena.Arena.push sc.packed pn = ok S.packed)
    (hextra : SideStep sc.extra S.extra) (hnats : SideStep sc.nats S.nats)
    (hstrs : SideStep sc.strs S.strs)
    (hlevels : InMemoryArenaWF S.level_args ∧ ArenaExtends sc.level_args S.level_args ∧
      arenaLen S.level_args < 2 ^ 31)
    (hwide : InMemoryArenaWF S.wide_masks ∧ ArenaExtends sc.wide_masks S.wide_masks ∧
      arenaLen S.wide_masks < 2 ^ 31)
    (hfree : S.free_bounds = sc.free_bounds)
    (hdec : ∃ old, packedTerm S pn = some old ∧ NodeSame old node) :
    TermStoreWF S ∧ TermArenasExtend sc S ∧ Found S node val ∧ termLen S = termLen sc + 1 := by
  have hb : arenaLen sc.packed < Usize.max := Nat.lt_of_lt_of_le hroom u32_max_le_usize_max
  obtain ⟨hw, hx, hl, hc, _⟩ := arena_push_spec hwf.packed hb hpush
  have := hwf.extraLe; have := hwf.natsLe; have := hwf.strsLe
  have := hextra.len; have := hnats.len; have := hstrs.len
  refine ⟨⟨hw, hextra.wf, hlevels.1, hwide.1, hnats.wf, hstrs.wf, hfree ▸ hwf.free_bounds,
      by omega, by omega, by omega, by omega, hlevels.2.2, hwide.2.2⟩,
    ⟨hx, hextra.ext, hlevels.2.1, hwide.2.1, hnats.ext, hstrs.ext, hfree ▸ .refl _⟩, ?_,
    by simp only [termLen]; omega⟩
  obtain ⟨old, hold, hsame⟩ := hdec
  refine ⟨old, ?_, hsame⟩
  rw [termCell_eq, hval, hc]
  exact hold


private theorem testBit_two_pow_31 (i : Nat) : Nat.testBit (2 ^ 31) i = decide (i = 31) := by
  rw [Nat.testBit_two_pow]
  by_cases h : i = 31 <;> simp [h, eq_comm]

/-- A word below `WIDE_BIT` has the wide bit clear. -/
theorem and_wide_zero {b : U32} (h : b.val < 2 ^ 31) : (b &&& 0x80000000#u32) = 0#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  change b.val &&& 2 ^ 31 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_two_pow_31, Nat.zero_testBit]
  by_cases hi : i = 31
  · subst hi; simp [Nat.testBit_eq_false_of_lt h]
  · simp [hi]

/-- `WIDE_BIT | l` for `l` below `WIDE_BIT` has the wide bit set and keeps `l` in the low bits. -/
theorem wide_or_low {l : U32} (h : l.val < 2 ^ 31) :
    ((0x80000000#u32 ||| l) &&& 0x80000000#u32) ≠ 0#u32 ∧
      ((0x80000000#u32 ||| l) &&& 0x7fffffff#u32) = l := by
  constructor
  · intro hz
    have := congrArg UScalar.val hz
    rw [UScalar.val_and, UScalar.val_or] at this
    change ((2 ^ 31 ||| l.val) &&& 2 ^ 31) = 0 at this
    have hb := congrArg (fun n => Nat.testBit n 31) this
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hb
    have h31 : Nat.testBit 2147483648 31 = true := by decide
    simp [h31] at hb
  · apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, UScalar.val_or]
    change (2 ^ 31 ||| l.val) &&& (2 ^ 31 - 1) = l.val
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_or, testBit_two_pow_31, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 31
    · simp [hi, show i ≠ 31 by omega]
    · have : l.val.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, this]

/-- A pooled `Const` cell reads its universe arguments from the length-prefixed run at
`level_args[b - 1]`. -/
theorem constLevels_pooled {S : scope_backend.Storage} {p : scope_backend.PackedNode} {l : List U32}
    {n : U32} (hb : p.b.val < 2 ^ 31) (hb0 : 0 < p.b.val)
    (hlen : arenaCell S.level_args (p.b.val - 1) = some n) (hn : n.val = l.length)
    (hcells : ∀ j < l.length, arenaCell S.level_args (p.b.val - 1 + 1 + j) = l[j]?) :
    constLevels S p = some l := by
  unfold constLevels
  have hne : p.b ≠ 0#u32 := fun h0 => by rw [h0] at hb0; simp at hb0
  rw [if_neg hne, if_neg (by rw [and_wide_zero hb]; simp)]
  simp only [hlen, Option.bind_eq_bind, Option.bind_some, hn]
  have : ∀ m (hm : m ≤ l.length), (List.range' (l.length - m) m).mapM
      (fun j => arenaCell S.level_args (p.b.val - 1 + 1 + j)) = some (l.drop (l.length - m)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hj : l.length - (m + 1) < l.length := by omega
      rw [List.range'_succ, List.mapM_cons, hcells _ hj, show l.length - (m + 1) + 1 = l.length - m by omega,
        ih (by omega)]
      simp only [List.getElem?_eq_getElem hj, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      conv_rhs => rw [List.drop_eq_getElem_cons hj]
      rw [show l.length - (m + 1) + 1 = l.length - m by omega]
  have h := this l.length (le_refl _)
  simp only [Nat.sub_self, List.drop_zero] at h
  rw [List.range_eq_range']
  exact h

/-- The term-arena facts depend only on the seven arenas. -/
theorem arenas_transfer {sc S S' : scope_backend.Storage} {node : expr_ast.Node} {i : U32}
    (hp : S'.packed = S.packed) (he : S'.extra = S.extra) (hl : S'.level_args = S.level_args)
    (hw : S'.wide_masks = S.wide_masks) (hn : S'.nats = S.nats) (hs : S'.strs = S.strs)
    (hf : S'.free_bounds = S.free_bounds)
    (h : TermStoreWF S ∧ TermArenasExtend sc S ∧ Found S node i ∧ termLen S = termLen sc + 1) :
    TermStoreWF S' ∧ TermArenasExtend sc S' ∧ Found S' node i ∧ termLen S' = termLen sc + 1 := by
  obtain ⟨hwf, hx, ⟨old, hold, hsame⟩, hlen⟩ := h
  have hpt : packedTerm S' = packedTerm S := by
    funext p; unfold packedTerm constLevels; simp only [he, hl, hn, hs]
  have hcell : ∀ k, termCell S' k = termCell S k := by
    intro k; rw [termCell_eq, termCell_eq, hp, hpt]
  refine ⟨?_, ?_, ⟨old, (hcell _).trans hold, hsame⟩, by simp only [termLen, hp]; exact hlen⟩
  · obtain ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6⟩ := hwf
    exact ⟨hp ▸ a, he ▸ b, hl ▸ c, hw ▸ d, hn ▸ e, hs ▸ f, hf ▸ g, hp ▸ h1, hp ▸ he ▸ h2,
      hp ▸ hn ▸ h3, hp ▸ hs ▸ h4, hl ▸ h5, hw ▸ h6⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hx
    exact ⟨hp ▸ a, he ▸ b, hl ▸ c, hw ▸ d, hn ▸ e, hs ▸ f, hf ▸ g⟩

end Layered.Terms
