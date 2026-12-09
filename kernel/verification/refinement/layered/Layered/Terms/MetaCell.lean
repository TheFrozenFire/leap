import Layered.Terms.Poly
import Layered.Terms.Build

/-!
# Packed Term Metadata (`scope_backend.rs`: `PackedNode`, `Storage::meta_at`)

A packed cell stores its term's metadata in its own fields: the loose bound in `rng` (`u16::MAX`
when it does not fit, the bound then living in `wide_masks`), the loose-index mask in `u` (inline
below `WIDE_BIT`, `U_ALL` for every index, otherwise a `wide_masks` slot), and the free bound and
polymorphism flag in `flags` (a saturated free bound living in the free-bound tail or base).
`CellMetaOK` states that these fields encode exact metadata for the term the cell decodes to;
`Storage::meta_at` then reads exact metadata (`CellMetaOK.meta_at`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-! ### Default and leaf metadata -/

theorem meta_default_spec {m : scope_backend.Meta}
    (h : scope_backend.Meta.Insts.CoreDefaultDefault.default = ok m) :
    m.support_or_bound.val = 0 ∧ m.short_bound = 0#u16 ∧ m.key_support = .Closed ∧ m.free.val = 0 := by
  unfold scope_backend.Meta.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, hks, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.KeySupport.Insts.CoreDefaultDefault.default at hks
  cases Result.ok_injective hks
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Default metadata with free bound `fv` is exact for a closed term without loose indices. -/
theorem exact_of_default {m : scope_backend.Meta} {raw : RawTerm}
    (hd : scope_backend.Meta.Insts.CoreDefaultDefault.default = ok m)
    (hl : raw.looseBound = 0) (ho : ∀ i, ¬ raw.Occurs i) (fv : U32) (hf : fv.val = raw.freeBound) :
    MetaExact { m with free := fv } raw := by
  obtain ⟨hsob, hsb, hks, _⟩ := meta_default_spec hd
  have hne : (0#u16 : U16) ≠ core.num.U16.MAX := fun he => by
    have := congrArg UScalar.val he
    rw [u16max_val] at this
    cases this
  refine ⟨hf, fun _ => ?_, fun he => absurd (hsb ▸ he) hne, fun _ => fun _ i => ?_, ?_, ?_⟩
  · change m.short_bound.val = _; rw [hsb, hl]; rfl
  · change (i < 64 ∧ m.support_or_bound.val.testBit i = true) ↔ _
    rw [hsob, Nat.zero_testBit]
    exact ⟨fun h => (by cases h.2), fun h => absurd h (ho i)⟩
  · change m.key_support = .Closed ↔ m.short_bound = 0#u16
    exact ⟨fun _ => hsb, fun _ => hks⟩
  · change m.key_support = .Masked → _
    rw [hks]; intro h; cases h

theorem MetaExact.withPoly {m : scope_backend.Meta} {raw : RawTerm} (h : MetaExact m raw) (p : Bool) :
    MetaExact { m with polymorphic := p } raw :=
  ⟨h.free, h.sbound, h.lbound, h.mask, h.closed, h.masked⟩

theorem max_free_val {a b c : U32} (h : verified_metadata.max_free a b = ok c) :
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

theorem meta_new_poly {l mk : U64} {f : U32} {p : Bool} {m : scope_backend.Meta}
    (h : scope_backend.Meta.new l mk f p = ok m) : m.polymorphic = p := by
  unfold scope_backend.Meta.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl

theorem meta_combine_poly {a b : scope_backend.Meta} {binder : Bool} {f : U32}
    {m : scope_backend.Meta} (h : scope_backend.Meta.combine a b binder f = ok m) :
    m.polymorphic = (a.polymorphic || b.polymorphic) := by
  unfold scope_backend.Meta.combine at h
  obtain ⟨sm, hs, h⟩ := bind_eq_ok h
  cases sm with
  | inl _ =>
    cases binder <;>
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact meta_new_poly h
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

/-! ### Scalars of the packed encoding -/

theorem free_sat_val : scope_backend.FREE_SAT = 127#u8 := by unfold scope_backend.FREE_SAT; rfl

theorem free_shift_val : scope_backend.FREE_SHIFT = 1#u8 := by unfold scope_backend.FREE_SHIFT; rfl

theorem flag_poly_eq : scope_backend.FLAG_POLY = ok 1#u8 := by unfold scope_backend.FLAG_POLY; rfl

theorem u_all_val : scope_backend.U_ALL.val = 2 ^ 32 - 1 := by
  unfold scope_backend.U_ALL; simp [core.num.U32.MAX, U32.rMax]

theorem u_all_wide : (scope_backend.U_ALL &&& 2147483648#u32) ≠ 0#u32 := by
  intro h
  have := congrArg UScalar.val h
  rw [UScalar.val_and, u_all_val] at this
  simp at this

theorem not_wide_mask : (~~~ 2147483648#u32 : U32) = 2147483647#u32 := by decide

/-- The free bound a packed cell stores inline (`PackedNode::inline_free`), saturating at
`FREE_SAT`. -/
def inlineFree (p : scope_backend.PackedNode) : U8 :=
  UScalar.wrapping_shr_UScalar p.flags scope_backend.FREE_SHIFT

theorem inline_free_eq (p : scope_backend.PackedNode) :
    scope_backend.PackedNode.inline_free p = ok (inlineFree p) := rfl

theorem polymorphic_eq (p : scope_backend.PackedNode) :
    scope_backend.PackedNode.polymorphic p = ok ((p.flags &&& 1#u8) != 0#u8) := by
  unfold scope_backend.PackedNode.polymorphic
  simp only [flag_poly_eq, lift, bind_ok]

theorem tryGet_of_arenaCell {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} {i : Usize}
    {v : α} (hw : InMemoryArenaWF a) (h : arenaCell a i.val = some v) :
    verified_arena.Arena.try_get ArenaRecord.record a i = ok (some v) := by
  rw [arena_try_get_eq_append _ i hw, ← arenaCell_eq_append hw, h]

/-! ### Exact packed metadata -/

/-- The metadata fields of cell `e`, holding `p`, encode exact metadata for `raw`, and a cell not
marked polymorphic mentions only levels closed in `L`. -/
structure CellMetaOK (L : verified_arena.Arena level_ast.Univ) (s : scope_backend.Storage) (e : U32)
    (p : scope_backend.PackedNode) (raw : RawTerm) : Prop where
  freeInline : inlineFree p < scope_backend.FREE_SAT → (inlineFree p).val = raw.freeBound
  freeSat : ¬ inlineFree p < scope_backend.FREE_SAT →
    ∃ f : U32, scope_backend.Storage.free_slow s e = ok f ∧ f.val = raw.freeBound
  short : p.rng ≠ core.num.U16.MAX → p.rng.val = raw.looseBound
  wideBound : p.rng = core.num.U16.MAX → (p.u &&& 2147483648#u32) ≠ 0#u32 ∧
    ∃ w : U64, arenaCell s.wide_masks (p.u &&& 2147483647#u32).val = some w ∧ w.val = raw.looseBound
  mask : p.rng ≠ core.num.U16.MAX →
    p.u = scope_backend.U_ALL ∨
    ((p.u &&& 2147483648#u32) = 0#u32 ∧ MaskP (core.convert.num.FromU64U32.from p.u) raw.Occurs) ∨
    ((p.u &&& 2147483648#u32) ≠ 0#u32 ∧ p.u ≠ scope_backend.U_ALL ∧
      ∃ w : U64, arenaCell s.wide_masks (p.u &&& 2147483647#u32).val = some w ∧ MaskP w raw.Occurs)
  poly : (p.flags &&& 1#u8) = 0#u8 → raw.LevelsOK (LevelClosedA (arenaCell L))

/-- The saturated free-bound read of `Storage::meta_slow` is `Storage::free_slow`. -/
theorem free_bound_lookup_expect {s : scope_backend.Storage} {e : U32} {p : scope_backend.PackedNode}
    (hw : InMemoryArenaWF s.packed) (hc : arenaCell s.packed e.val = some p)
    (hsat : ¬ inlineFree p < scope_backend.FREE_SAT) :
    (do
      let o ← scope_backend.Storage.free_bound_lookup s e
      core.option.Option.expect o (toStr "missing saturated free bound")) =
      scope_backend.Storage.free_slow s e := by
  unfold scope_backend.Storage.free_bound_lookup scope_backend.Storage.free_slow
  simp only [lift, bind_ok]
  rw [show verified_arena.Arena.try_get scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord
      s.packed (UScalar.cast .Usize e) = ok (some p) from
    tryGet_of_arenaCell hw (by rw [cast_usize_val]; exact hc)]
  simp only [bind_ok, inline_free_eq, hsat, ↓reduceIte]
  split
  · rfl
  · simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok]
    split
    · rfl
    · split
      · rename_i hget _
        rw [Slice.getElem?_Usize_eq] at hget
        simp [core.option.Option.expect, hget]
      · rfl

/-- `Storage::meta_slow` reads exact metadata from a cell whose fields encode it. -/
theorem meta_slow_exact {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} {m : scope_backend.Meta}
    (hw : InMemoryArenaWF s.packed) (hc : arenaCell s.packed e.val = some p)
    (hm : CellMetaOK L s e p raw) (h : scope_backend.Storage.meta_slow s e p = ok m) :
    MetaExact m raw ∧ (m.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L))) := by
  unfold scope_backend.Storage.meta_slow at h
  simp only [inline_free_eq, bind_ok] at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  have hfv : f.val = raw.freeBound := by
    split at hf
    · rename_i hlt
      cases Result.ok_injective hf
      rw [core.convert.num.FromU32U8.from_val_eq]
      exact hm.freeInline hlt
    · rename_i hsat
      rw [free_bound_lookup_expect hw hc hsat] at hf
      obtain ⟨f', hf', hv⟩ := hm.freeSat hsat
      rw [hf'] at hf
      cases Result.ok_injective hf
      exact hv
  simp only [polymorphic_eq, bind_ok] at h
  have hpoly : ∀ (b : Bool) (m' : scope_backend.Meta), m'.polymorphic = ((p.flags &&& 1#u8) != 0#u8) →
      (m'.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L))) := by
    intro _ m' hp hf0
    rw [hp] at hf0
    exact hm.poly (by simpa using hf0)
  obtain ⟨mt, hmt, h⟩ := bind_eq_ok h
  unfold scope_backend.PackedNode.decode_meta_tag at hmt
  simp only [wide_bit_eq, lift, bind_ok, not_wide_mask] at hmt
  split at hmt
  · rename_i hmax
    cases Result.ok_injective hmt
    simp only at h
    obtain ⟨w, hw', h⟩ := bind_eq_ok h
    obtain ⟨-, w0, hw0, hwv⟩ := hm.wideBound hmax
    have hcw := arenaCell_of_index (a := s.wide_masks) hw'
    rw [cast_usize_val, hw0] at hcw
    cases hcw
    exact ⟨meta_new_exact h hwv (MaskP.all _) hfv, hpoly true m (meta_new_poly h)⟩
  · rename_i hmax
    split at hmt
    · rename_i hall
      cases Result.ok_injective hmt
      simp only [lift, bind_ok] at h
      refine ⟨meta_new_exact h ?_ (MaskP.all _) hfv, hpoly true m (meta_new_poly h)⟩
      rw [u16_to_u64_val]; exact hm.short hmax
    · rename_i hall
      split at hmt
      · rename_i hz
        cases Result.ok_injective hmt
        simp only [lift, bind_ok] at h
        refine ⟨meta_new_exact h ?_ ?_ hfv, hpoly true m (meta_new_poly h)⟩
        · rw [u16_to_u64_val]; exact hm.short hmax
        · rcases hm.mask hmax with hu | ⟨-, hmk⟩ | ⟨hnz, -⟩
          · exact absurd hu hall
          · exact hmk
          · exact absurd hz hnz
      · rename_i hz
        cases Result.ok_injective hmt
        simp only [lift, bind_ok] at h
        obtain ⟨w, hw', h⟩ := bind_eq_ok h
        have hcw := arenaCell_of_index (a := s.wide_masks) hw'
        rw [cast_usize_val] at hcw
        refine ⟨meta_new_exact h ?_ ?_ hfv, hpoly true m (meta_new_poly h)⟩
        · rw [u16_to_u64_val]; exact hm.short hmax
        · rcases hm.mask hmax with hu | ⟨hz', -⟩ | ⟨-, -, w0, hw0, hmk⟩
          · exact absurd hu hall
          · exact absurd hz' hz
          · rw [hw0] at hcw; cases hcw; exact hmk

/-- `Storage::meta_at` reads exact metadata from a cell whose fields encode it. -/
theorem CellMetaOK.meta_at {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} {m : scope_backend.Meta}
    (hm : CellMetaOK L s e p raw) (hw : InMemoryArenaWF s.packed)
    (hc : arenaCell s.packed e.val = some p) (h : scope_backend.Storage.meta_at s e = ok m) :
    MetaExact m raw ∧ (m.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L))) := by
  unfold scope_backend.Storage.meta_at at h
  simp only [lift, bind_ok] at h
  obtain ⟨p', hp', h⟩ := bind_eq_ok h
  have hc' := arenaCell_of_index (a := s.packed) hp'
  rw [cast_usize_val, hc] at hc'
  cases hc'
  unfold scope_backend.Storage.meta_from_packed at h
  simp only [inline_free_eq, wide_bit_eq, lift, bind_ok] at h
  split at h
  · rename_i hz
    split at h
    · rename_i hlt
      obtain ⟨ks, hks, h⟩ := bind_eq_ok h
      simp only [polymorphic_eq, bind_ok] at h
      cases Result.ok_injective h
      obtain ⟨hcl, hmk⟩ := classify_spec hks
      have hnmax : p.rng ≠ core.num.U16.MAX := fun hmax => (hm.wideBound hmax).1 hz
      refine ⟨⟨?_, fun _ => hm.short hnmax, fun hmax => absurd hmax hnmax, fun _ => ?_, hcl,
        fun hk => ⟨hnmax, hmk hk⟩⟩, fun hf0 => hm.poly (by simpa using hf0)⟩
      · rw [core.convert.num.FromU32U8.from_val_eq]; exact hm.freeInline hlt
      · rcases hm.mask hnmax with hu | ⟨-, hmk'⟩ | ⟨hnz, -⟩
        · rw [hu] at hz; exact absurd hz u_all_wide
        · exact hmk'
        · exact absurd hz hnz
    · exact meta_slow_exact hw hc hm h
  · exact meta_slow_exact hw hc hm h


/-! ### The saturated free-bound tail -/

/-- The nonzero entry for cell `e` in the dense free-bound tail, which `Storage::free_slow` reads
before falling back to the sorted base table. -/
def tailBound (s : scope_backend.Storage) (e : Nat) : Option U32 :=
  if s.free_tail_base.val ≤ e then
    match s.free_tail.val[e - s.free_tail_base.val]? with
    | some b => if b = 0#u32 then none else some b
    | none => none
  else none

theorem free_slow_eq (s : scope_backend.Storage) (e : U32) :
    scope_backend.Storage.free_slow s e =
      match tailBound s e.val with
      | some b => ok b
      | none => (do
          let o ← scope_backend.Storage.free_bound_lookup_base s e
          core.option.Option.expect o (toStr "missing saturated free bound")) := by
  unfold scope_backend.Storage.free_slow tailBound
  simp only [lift, bind_ok]
  have hcs := Usize.checked_sub_bv_spec (UScalar.cast .Usize e) s.free_tail_base
  cases hsub : Usize.checked_sub (UScalar.cast .Usize e) s.free_tail_base with
  | none =>
    rw [hsub, cast_usize_val] at hcs
    simp only [show ¬ s.free_tail_base.val ≤ e.val by omega, ↓reduceIte]
  | some off =>
    rw [hsub] at hcs
    obtain ⟨hle, hoff, -⟩ := hcs
    rw [cast_usize_val] at hle hoff
    simp only [hle, ↓reduceIte, core.slice.Slice.get, core.slice.index.Usize.get, bind_ok,
      Slice.getElem?_Usize_eq, alloc.vec.Vec.deref, Slice.from_val, hoff]
    cases hget : s.free_tail.val[e.val - s.free_tail_base.val]? with
    | none => rfl
    | some b => by_cases hb : b = 0#u32 <;> simp [hb]

/-- `free_bound_lookup_base_loop` on a second storage, named apart from the loop under fixpoint
induction. -/
noncomputable def lookupLoopOn (s : scope_backend.Storage) (e : U32) (lo len : Usize) :
    Result (_root_.Sum U32 Unit) :=
  scope_backend.Storage.free_bound_lookup_base_loop s e lo len

theorem lookup_base_loop_mono {s s' : scope_backend.Storage} (hb : s'.free_bounds = s.free_bounds)
    (e : U32) :
    ∀ (lo len : Usize) (r : _root_.Sum U32 Unit),
      scope_backend.Storage.free_bound_lookup_base_loop s e lo len = ok r →
        lookupLoopOn s' e lo len = ok r := by
  partial_induct scope_backend.Storage.free_bound_lookup_base_loop
  intro loop ih lo len r h
  unfold lookupLoopOn
  rw [scope_backend.Storage.free_bound_lookup_base_loop, hb]
  dsimp only at h
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    rw [hi1, bind_ok]
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    rw [ha, bind_ok]
    obtain ⟨id, hid, h⟩ := bind_eq_ok h
    rw [hid, bind_ok]
    obtain ⟨bd, hbd, h⟩ := bind_eq_ok h
    rw [hbd, bind_ok]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact ih _ _ _ h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      split at h
      · rename_i hc2
        simp only [hc2, ↓reduceIte]
        exact ih _ _ _ h
      · rename_i hc2
        simp only [hc2, ↓reduceIte]
        exact h
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    exact h

theorem lookup_base_mono {s s' : scope_backend.Storage} (hb : s'.free_bounds = s.free_bounds)
    {e : U32} {o : Option U32} (h : scope_backend.Storage.free_bound_lookup_base s e = ok o) :
    scope_backend.Storage.free_bound_lookup_base s' e = ok o := by
  unfold scope_backend.Storage.free_bound_lookup_base at h ⊢
  rw [hb]
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  rw [hlen, bind_ok]
  split at h
  · rename_i h0
    simp only [h0, ↓reduceIte]
    exact h
  · rename_i h0
    simp only [h0, ↓reduceIte]
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have hr' := lookup_base_loop_mono hb e _ _ _ hr
    unfold lookupLoopOn at hr'
    rw [hr', bind_ok]
    exact h

/-- `Storage::free_slow` keeps its answer while the base table and the cell's tail entry stay. -/
theorem free_slow_mono {s s' : scope_backend.Storage} {e f : U32}
    (hb : s'.free_bounds = s.free_bounds) (ht : tailBound s' e.val = tailBound s e.val)
    (h : scope_backend.Storage.free_slow s e = ok f) : scope_backend.Storage.free_slow s' e = ok f := by
  rw [free_slow_eq] at h ⊢
  rw [ht]
  cases htb : tailBound s e.val with
  | some b => rw [htb] at h; exact h
  | none =>
    rw [htb] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    rw [lookup_base_mono hb ho, bind_ok]
    exact h

private theorem tail_push_val {v w : alloc.vec.Vec U32} {x : U32} (h : v.push x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · exact (vis_not_ok h).elim

private theorem tail_set_val {v : alloc.vec.Vec U32} {off : Usize} {x : U32}
    {r : U32 × (U32 → alloc.vec.Vec U32)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v off = ok r) :
    off.val < v.val.length ∧ (r.2 x).val = v.val.set off.val x := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.index_usize at hy
  split at hy
  · exact (vis_not_ok hy).elim
  · rename_i z hz
    have hz' : v.val[off.val]? = some z := hz
    exact ⟨(List.getElem?_eq_some_iff.mp hz').1, by simp [alloc.vec.Vec.set_val_eq]⟩

private theorem usize_wrapping_sub_le (i n : Usize) (hi : n.val ≤ i.val) :
    (Usize.wrapping_sub i n).val = i.val - n.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hb : i.val ≤ Usize.max := by scalar_tac
  have hn : n.val ≤ Usize.max := by scalar_tac
  rw [show i.val + (UScalar.size .Usize - n.val) =
      (i.val - n.val) + UScalar.size .Usize by omega]
  simp only [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- `Storage::record_free_bound` writes the saturated bound of the new cell `index` into the tail,
leaving every other storage field and the tail entries of the cells before `index` as they were. -/
theorem record_free_bound_spec {s s' : scope_backend.Storage} {index free : U32}
    (h : scope_backend.Storage.record_free_bound s index free = ok s')
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ index.val) (hnz : free ≠ 0#u32)
    (hmax : index.val < U32.max) :
    (∃ t b, s' = { s with free_tail := t, free_tail_base := b }) ∧
      (∀ e, e < index.val → tailBound s' e = tailBound s e) ∧
      tailBound s' index.val = some free ∧ s'.free_tail_base.val ≤ index.val := by
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold scope_backend.Storage.record_free_bound at h
  simp only [lift, bind_ok] at h
  have hcs := Usize.checked_sub_bv_spec (UScalar.cast .Usize index) s.free_tail_base
  -- the empty-tail branch of `record_free_bound_grow`
  have grow_empty : ∀ s1 : scope_backend.Storage, s1 = s → s.free_tail.val = [] →
      scope_backend.Storage.record_free_bound_grow s1 (UScalar.cast .Usize index) free = ok s' →
      (∃ t b, s' = { s with free_tail := t, free_tail_base := b }) ∧
        (∀ e, e < index.val → tailBound s' e = tailBound s e) ∧
        tailBound s' index.val = some free ∧ s'.free_tail_base.val ≤ index.val := by
    intro s1 hs1 hemp hg
    subst hs1
    unfold scope_backend.Storage.record_free_bound_grow at hg
    simp only [alloc.vec.Vec.is_empty, hemp, List.isEmpty_nil, ↓reduceIte, bind_ok] at hg
    obtain ⟨v, hv, hg⟩ := bind_eq_ok hg
    cases Result.ok_injective hg
    have hvv := tail_push_val hv
    rw [hemp, List.nil_append] at hvv
    refine ⟨⟨_, _, rfl⟩, fun e he => ?_, ?_, by simp [cast_usize_val]⟩
    · unfold tailBound
      simp only [cast_usize_val, show ¬ index.val ≤ e by omega, ↓reduceIte, hemp]
      split <;> simp
    · unfold tailBound
      simp only [cast_usize_val, le_refl, ↓reduceIte, Nat.sub_self, hvv, List.getElem?_cons_zero, hnz]
  cases hsub : Usize.checked_sub (UScalar.cast .Usize index) s.free_tail_base with
  | none =>
    rw [hsub, cast_usize_val] at hcs
    rw [hsub] at h
    have hemp : s.free_tail.val = [] := by
      by_contra hne; have := hbase hne; omega
    exact grow_empty s rfl hemp h
  | some off =>
    rw [hsub] at hcs
    obtain ⟨hle, hoff, -⟩ := hcs
    rw [cast_usize_val] at hle hoff
    rw [hsub] at h
    simp only at h
    split at h
    · rename_i hlen
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hvv := tail_push_val hv
      have hlv : off.val = s.free_tail.val.length := by
        have := congrArg UScalar.val hlen; simpa using this
      refine ⟨⟨_, _, rfl⟩, fun e he => ?_, ?_, hle⟩
      · unfold tailBound
        simp only
        split
        · rw [hvv, List.getElem?_append_left (by omega)]
        · rfl
      · unfold tailBound
        simp only [hle, ↓reduceIte, hvv]
        rw [List.getElem?_append_right (by omega), show index.val - s.free_tail_base.val -
          s.free_tail.val.length = 0 by omega, List.getElem?_cons_zero]
        simp [hnz]
    · rename_i hlen
      split at h
      · rename_i hlt
        obtain ⟨r, hr, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨hoffl, hset⟩ := tail_set_val (x := free) hr
        refine ⟨⟨_, _, rfl⟩, fun e he => ?_, ?_, hle⟩
        · unfold tailBound
          simp only
          split
          · rw [hset, List.getElem?_set_ne (by omega)]
          · rfl
        · unfold tailBound
          simp only [hle, ↓reduceIte, hset, ← hoff, List.getElem?_set_self hoffl]
          simp [hnz]
      · rename_i hlt
        unfold scope_backend.Storage.record_free_bound_grow at h
        simp only [alloc.vec.Vec.is_empty] at h
        by_cases hemp : s.free_tail.val = []
        · exact grow_empty s rfl hemp (by
            unfold scope_backend.Storage.record_free_bound_grow
            simpa [alloc.vec.Vec.is_empty] using h)
        · simp only [List.isEmpty_eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte, lift,
            bind_ok] at h
          have hlenv : s.free_tail.val.length < off.val := by
            have h1 : ¬ off.val = s.free_tail.val.length := fun he =>
              hlen (UScalar.eq_of_val_eq (by simpa using he))
            have h2 : ¬ off.val < s.free_tail.val.length := fun hl => hlt (by simpa using hl)
            omega
          have hws : (Usize.wrapping_sub (UScalar.cast .Usize index) s.free_tail_base).val = off.val := by
            rw [usize_wrapping_sub_le _ _ (by rw [cast_usize_val]; exact hle), cast_usize_val, hoff]
          have hwa : (Usize.wrapping_add (Usize.wrapping_sub (UScalar.cast .Usize index)
              s.free_tail_base) 1#usize).val = off.val + 1 :=
            by rw [usize_wrapping_add_val _ _ (by rw [hws]; simp; omega), hws]; rfl
          obtain ⟨v, hv, h⟩ := bind_eq_ok h
          have hvv : v.val = s.free_tail.val.resize (off.val + 1) 0#u32 := by
            have hsp := alloc.vec.Vec.resize_spec core.clone.CloneU32 s.free_tail
              (Usize.wrapping_add (Usize.wrapping_sub (UScalar.cast .Usize index) s.free_tail_base)
                1#usize) 0#u32 rfl
            rw [hv, WP.spec_ok] at hsp
            rw [hsp, hwa]
          obtain ⟨r, hr, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          obtain ⟨hoffl, hset⟩ := tail_set_val (x := free) hr
          rw [hws] at hoffl hset
          have hres : ∀ j, (s.free_tail.val.resize (off.val + 1) 0#u32)[j]? =
              if j < s.free_tail.val.length then s.free_tail.val[j]?
              else if j ≤ off.val then some 0#u32 else none := by
            intro j
            simp only [List.resize, ge_iff_le, Nat.zero_le, ↓reduceIte,
              List.take_of_length_le (show s.free_tail.val.length ≤ off.val + 1 by omega)]
            split
            · rw [List.getElem?_append_left (by omega)]
            · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
              split <;> split <;> first | rfl | omega
          refine ⟨⟨_, _, rfl⟩, fun e he => ?_, ?_, hle⟩
          · unfold tailBound
            simp only
            by_cases hbe : s.free_tail_base.val ≤ e
            · simp only [hbe, ↓reduceIte]
              rw [hset, List.getElem?_set_ne (by omega), hvv, hres]
              by_cases hj : e - s.free_tail_base.val < s.free_tail.val.length
              · simp only [hj, ↓reduceIte]
              · simp only [hj, ↓reduceIte, show e - s.free_tail_base.val ≤ off.val by omega,
                  List.getElem?_eq_none (show s.free_tail.val.length ≤ e - s.free_tail_base.val by omega)]
            · simp only [hbe, ↓reduceIte]
          · unfold tailBound
            simp only [hle, ↓reduceIte, hset, ← hoff, List.getElem?_set_self hoffl]
            simp [hnz]

end Layered.Terms
