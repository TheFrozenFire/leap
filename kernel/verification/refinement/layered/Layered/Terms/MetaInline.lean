import Layered.Terms.MetaPush

/-!
# Decoupled Inline Packed Metadata (`scope_backend.rs`: `free_variable`, `push_binary_inline`, `try_push_inline`, `meta_of`)

Factors the inline packed-metadata push paths into independent, reusable bit-arithmetic lemmas:
- `MaskFieldOK` and `CellMetaOK.of_inline_parts` decouple the mask (`u`), loose bound (`rng`),
  free bound (`flags` / `free_tail`), and polymorphism flag (`flags &&& 1`).
- Pure bit helpers (`inline_u32_or_shr1`, `inline_rng_combine`, `inline_flags_of_free`,
  `inline_flags_sat`, `inline_poly_or`, `inline_bound_lt31_mask`, `inline_bound_lt64_mask`,
  `cellMeta_of_closed_inline`) eliminate per-path combinatorial case splits across `Bound`,
  `Sort`, `Const`, `App`, `Lam`, `Pi`, `Let`, `Proj`, `Nat`, and `Str`.
- Top-level statements: `free_variable_meta`, `push_binary_inline_meta`, `try_push_inline_meta`,
  `meta_of_exact_packed`, `meta_of_poly_packed`, and `storage_node_termStoreOK`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-! ### Decoupled `MaskFieldOK` and assembly of `CellMetaOK` -/

/-- Exactness of the packed mask field `u` (when `rng ≠ U16.MAX`): either `U_ALL`, an inline
31-bit mask (`WIDE_BIT` clear), or a `wide_masks` slot (`WIDE_BIT` set, `u ≠ U_ALL`). -/
def MaskFieldOK (s : scope_backend.Storage) (u : U32) (P : Nat → Prop) : Prop :=
  u = scope_backend.U_ALL ∨
  ((u &&& 2147483648#u32) = 0#u32 ∧ MaskP (core.convert.num.FromU64U32.from u) P) ∨
  ((u &&& 2147483648#u32) ≠ 0#u32 ∧ u ≠ scope_backend.U_ALL ∧
    ∃ w : U64, arenaCell s.wide_masks (u &&& 2147483647#u32).val = some w ∧ MaskP w P)

theorem MaskFieldOK.mono {s s' : scope_backend.Storage} {u : U32} {P : Nat → Prop}
    (hx : ArenaExtends s.wide_masks s'.wide_masks) (h : MaskFieldOK s u P) :
    MaskFieldOK s' u P := by
  rcases h with rfl | h | ⟨h1, h2, w, hw, hmk⟩
  · exact .inl rfl
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, h2, w, hx _ _ hw, hmk⟩)

/-- Assemble `CellMetaOK` for any non-wide-bound inline cell (`rng ≠ U16.MAX`) from four
independent obligations: free bound, loose bound, `MaskFieldOK`, and polymorphism flag. -/
theorem CellMetaOK.of_inline_parts {L : verified_arena.Arena level_ast.Univ}
    {s' : scope_backend.Storage} {i : U32} {p : scope_backend.PackedNode} {raw : RawTerm}
    (hfreeIn : inlineFree p < scope_backend.FREE_SAT → (inlineFree p).val = raw.freeBound)
    (hfreeSat : ¬ inlineFree p < scope_backend.FREE_SAT →
      ∃ f : U32, scope_backend.Storage.free_slow s' i = ok f ∧ f.val = raw.freeBound ∧ 127 ≤ f.val)
    (hrngNe : p.rng ≠ core.num.U16.MAX)
    (hrngVal : p.rng.val = raw.looseBound)
    (hmask : MaskFieldOK s' p.u raw.Occurs)
    (hpoly : (p.flags &&& 1#u8) = 0#u8 → raw.LevelsOK (LevelClosedA (arenaCell L))) :
    CellMetaOK L s' i p raw :=
  ⟨hfreeIn, hfreeSat, fun _ => hrngVal, fun h => absurd h hrngNe, fun _ => hmask, hpoly⟩

/-! ### Pure bit-arithmetic building blocks -/

/-- `inlineFree p = p.flags >>> 1` is always at most `127 = FREE_SAT`, so `= FREE_SAT` is
equivalent to `¬ < FREE_SAT` (used in `Proj` and saturated-free checks). -/
theorem inlineFree_le_sat (p : scope_backend.PackedNode) :
    (inlineFree p).val ≤ 127 ∧
    (inlineFree p = scope_backend.FREE_SAT ↔ ¬ inlineFree p < scope_backend.FREE_SAT) := by
  sorry

/-- Contrapositive of `CellMetaOK.wideBound`: if `WIDE_BIT` is clear on `p.u`, then `p.rng` is
strictly below `U16.MAX` and `p.u` is an inline exact mask (justifies the fast path in
`push_binary_inline` and `Let` without checking `p.rng < U16.MAX`). -/
theorem CellMetaOK.rng_lt_max_of_no_wide {L : verified_arena.Arena level_ast.Univ}
    {s : scope_backend.Storage} {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm}
    (hm : CellMetaOK L s e p raw) (hz : (p.u &&& 2147483648#u32) = 0#u32) :
    p.rng ≠ core.num.U16.MAX ∧ MaskP (core.convert.num.FromU64U32.from p.u) raw.Occurs := by
  have hne : p.rng ≠ core.num.U16.MAX := fun hmax => (hm.wideBound hmax).1 hz
  refine ⟨hne, ?_⟩
  rcases hm.mask hne with hall | ⟨-, hmk⟩ | ⟨hnz, -⟩
  · exact absurd (hall ▸ hz) u_all_wide
  · exact hmk
  · exact absurd hz hnz

/-- Decoding a child's `U64` mask when `p.rng ≠ U16.MAX` and `p.u ≠ U_ALL` (shared by `ma`/`mb`
in `push_binary_inline`). -/
theorem cellMeta_decode_mask {L : verified_arena.Arena level_ast.Univ}
    {s : scope_backend.Storage} {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} {m : U64}
    (hm : CellMetaOK L s e p raw) (hne : p.rng ≠ core.num.U16.MAX) (hall : p.u ≠ scope_backend.U_ALL)
    (hdec : (if (p.u &&& 2147483648#u32) = 0#u32 then
        ok (core.convert.num.FromU64U32.from p.u)
      else
        verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          U64.Insts.Leap_kernelStoragePageRecord s.wide_masks
          (UScalar.cast .Usize (p.u &&& 2147483647#u32))) = ok m) :
    MaskP m raw.Occurs := by
  sorry

/-- Bitwise OR of two `U64` masks tracks disjunction of occurrences. -/
theorem maskP_or {ma mb : U64} {Pa Pb : Nat → Prop}
    (ha : MaskP ma Pa) (hb : MaskP mb Pb) :
    MaskP (ma ||| mb) (fun i => Pa i ∨ Pb i) := by
  sorry

/-- Shifting a `U64` mask right by 1 tracks occurrences under a binder (`i ↦ i + 1`). -/
theorem maskP_shr1 {mb : U64} {Pb : Nat → Prop}
    (hb : MaskP mb Pb) :
    MaskP (Std.UScalar.wrapping_shr_IScalar mb 1#i32) (fun i => Pb (i + 1)) := by
  sorry

/-- Fast-path inline `U32` mask combine (`App`/`Lam`/`Pi`): when `WIDE_BIT` is clear on both `ua`
and `ub`, `ua ||| (if binder then ub >>> 1 else ub)` keeps `WIDE_BIT` clear and is exact. -/
theorem inline_u32_or_shr1 {ua ub : U32} {Pa Pb : Nat → Prop} (binder : Bool)
    (hza : (ua &&& 2147483648#u32) = 0#u32) (hzb : (ub &&& 2147483648#u32) = 0#u32)
    (ha : MaskP (core.convert.num.FromU64U32.from ua) Pa)
    (hb : MaskP (core.convert.num.FromU64U32.from ub) Pb) :
    let right := if binder then Std.UScalar.wrapping_shr_IScalar ub 1#i32 else ub
    ((ua ||| right) &&& 2147483648#u32) = 0#u32 ∧
    MaskP (core.convert.num.FromU64U32.from (ua ||| right))
      (fun i => Pa i ∨ (if binder then Pb (i + 1) else Pb i)) := by
  sorry

/-- Fast-path inline `U32` mask combine for `Let` (`ut ||| uv ||| (ub >>> 1)`). -/
theorem inline_u32_or_shr1_let {ut uv ub : U32} {Pt Pv Pb : Nat → Prop}
    (hzt : (ut &&& 2147483648#u32) = 0#u32) (hzv : (uv &&& 2147483648#u32) = 0#u32)
    (hzb : (ub &&& 2147483648#u32) = 0#u32)
    (ht : MaskP (core.convert.num.FromU64U32.from ut) Pt)
    (hv : MaskP (core.convert.num.FromU64U32.from uv) Pv)
    (hb : MaskP (core.convert.num.FromU64U32.from ub) Pb) :
    let u := (ut ||| uv) ||| Std.UScalar.wrapping_shr_IScalar ub 1#i32
    (u &&& 2147483648#u32) = 0#u32 ∧
    MaskP (core.convert.num.FromU64U32.from u) (fun i => Pt i ∨ Pv i ∨ Pb (i + 1)) := by
  sorry

/-- Combining two non-MAX `U16` loose bounds (`max ra (rb.saturating_sub binder)`): stays below
`U16.MAX` and equals `max la (if binder then lb - 1 else lb)`. -/
theorem inline_rng_combine {ra rb : U16} {la lb : Nat} (binder : Bool)
    (haNe : ra ≠ core.num.U16.MAX) (hbNe : rb ≠ core.num.U16.MAX)
    (ha : ra.val = la) (hb : rb.val = lb) :
    let right := core.num.U16.saturating_sub rb (core.convert.num.FromU16Bool.from binder)
    let rng := core.cmp.impls.OrdU16.max ra right
    rng ≠ core.num.U16.MAX ∧ rng.val = max la (if binder then lb - 1 else lb) := by
  sorry

/-- Packing an unsaturated inline free bound (`f < 127`) with `poly ∈ {0, 1}` into `flags`. -/
theorem inline_flags_of_free {a b u : U32} {kind : scope_backend.PackedKind} {rng : U16}
    {f poly : U8} (hf : f < scope_backend.FREE_SAT) (hpoly : poly = 0#u8 ∨ poly = 1#u8) :
    let flags := Std.UScalar.wrapping_shl_UScalar f scope_backend.FREE_SHIFT ||| poly
    inlineFree ⟨a, b, u, kind, flags, rng⟩ = f ∧ (flags &&& 1#u8) = poly := by
  sorry

/-- Packing the saturated sentinel `FREE_SAT = 127` with `poly ∈ {0, 1}` into `flags`. -/
theorem inline_flags_sat {a b u : U32} {kind : scope_backend.PackedKind} {rng : U16}
    {poly : U8} (hpoly : poly = 0#u8 ∨ poly = 1#u8) :
    let flags := Std.UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT ||| poly
    inlineFree ⟨a, b, u, kind, flags, rng⟩ = scope_backend.FREE_SAT ∧ (flags &&& 1#u8) = poly := by
  sorry

/-- Bit 0 of `(fa ||| fb) &&& 1#u8` is `0` iff bit 0 is `0` in both `fa` and `fb`. -/
theorem inline_poly_or (fa fb : U8) :
    let poly := (fa ||| fb) &&& 1#u8
    (poly = 0#u8 ∨ poly = 1#u8) ∧
    (poly = 0#u8 ↔ (fa &&& 1#u8) = 0#u8 ∧ (fb &&& 1#u8) = 0#u8) := by
  sorry

/-- Reading a child's exact free bound via `if inlineFree p < FREE_SAT then inlineFree p else free_slow`:
always yields `f.val = raw.freeBound` (shared by `push_binary_inline`, `Let`, and `Proj`). -/
theorem cellMeta_read_free {L : verified_arena.Arena level_ast.Univ}
    {s : scope_backend.Storage} {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} {f : U32}
    (hm : CellMetaOK L s e p raw)
    (h : (if inlineFree p < scope_backend.FREE_SAT then
        ok (core.convert.num.FromU32U8.from (inlineFree p))
      else scope_backend.Storage.free_slow s e) = ok f) :
    f.val = raw.freeBound := by
  sorry

/-- Combined free-bound & tail step for a newly pushed cell at `i = termLen s` with precomputed
`poly ∈ {0, 1}`: handles both the fast path (`f < FREE_SAT`, no tail write) and the slow path
(`127 ≤ free.val`, `FREE_SAT` sentinel + `record_free_bound`), returning `TailKept` and the two
`CellMetaOK` free-bound clauses. -/
theorem inline_free_step_sat {s S s' : scope_backend.Storage} {a b u i free : U32}
    {kind : scope_backend.PackedKind} {rng : U16} {poly : U8} {raw : RawTerm}
    (hpoly : poly = 0#u8 ∨ poly = 1#u8)
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (hS : S.free_bounds = s.free_bounds ∧ S.free_tail = s.free_tail ∧
      S.free_tail_base = s.free_tail_base)
    (hi : i.val = termLen s) (hmax : i.val < U32.max)
    (hfreeVal : free.val = raw.freeBound) (hge : 127 ≤ free.val)
    (hrec : scope_backend.Storage.record_free_bound S i free = ok s') :
    let flags := Std.UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT ||| poly
    let p : scope_backend.PackedNode := ⟨a, b, u, kind, flags, rng⟩
    TailKept s s' ∧
    (inlineFree p < scope_backend.FREE_SAT → (inlineFree p).val = raw.freeBound) ∧
    (¬ inlineFree p < scope_backend.FREE_SAT →
      ∃ f : U32, scope_backend.Storage.free_slow s' i = ok f ∧ f.val = raw.freeBound ∧ 127 ≤ f.val) ∧
    (flags &&& 1#u8) = poly := by
  sorry

/-- `Bound i` with `i < 31`: `1#u32 <<< i` has `WIDE_BIT` clear and is exact for `RawTerm.bound i`. -/
theorem inline_bound_lt31_mask {i : U32} (hi : i.val < 31) :
    let u := Std.U32.wrapping_shl 1#u32 i
    (u &&& 2147483648#u32) = 0#u32 ∧
    MaskP (core.convert.num.FromU64U32.from u) (RawTerm.bound i.val).Occurs := by
  sorry

/-- `Bound i` with `i < 64`: `1#u64 <<< i` is exact for `RawTerm.bound i`. -/
theorem inline_bound_lt64_mask {i : U32} (hi : i.val < 64) :
    MaskP (Std.U64.wrapping_shl 1#u64 i) (RawTerm.bound i.val).Occurs := by
  sorry

/-- Closed leaf nodes (`Sort`, `Const`, `Nat`, `Str`): `u = 0`, `rng = 0`, `flags = FromU8Bool leaf`
(or `0#u8`) satisfy `CellMetaOK` whenever `raw.freeBound = 0`, `raw.looseBound = 0`, no loose
variables occur, and `leaf = false → raw.LevelsOK (LevelClosedA (arenaCell L))`. -/
theorem cellMeta_of_closed_inline {L : verified_arena.Arena level_ast.Univ}
    {s' : scope_backend.Storage} {i a b : U32} {kind : scope_backend.PackedKind}
    {leaf : Bool} {raw : RawTerm}
    (hf : raw.freeBound = 0) (hl : raw.looseBound = 0) (ho : ∀ k, ¬ raw.Occurs k)
    (hpoly : leaf = false → raw.LevelsOK (LevelClosedA (arenaCell L))) :
    CellMetaOK L s' i ⟨a, b, 0#u32, kind, core.convert.num.FromU8Bool.from leaf, 0#u16⟩ raw := by
  sorry

/-! ### Top-level inline push, `free_variable`, `meta_of`, and `Storage::node` theorems -/

/-- `Storage::free_variable` writes exact metadata (`CellMetaOK`) and preserves `TailKept` when it
allocates a fresh cell (or returns an existing cell without changing the store). -/
theorem free_variable_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {var i : U32} (hok : TermStoreOK L s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    TermStoreOK L s' ∧ TermArenasExtend s s' ∧
    termCell s' i.val = some (.Free var) := by
  sorry

/-- `Storage::push_binary_inline` writes exact metadata (`CellMetaOK`) for `App` (`binder = false`),
`Lam` (`binder = true`), and `Pi` (`binder = true`), preserving `TailKept`. -/
theorem push_binary_inline_meta {L : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b i : U32} {ra rb raw : RawTerm}
    (hok : TermStoreOK L s)
    (hkind : (kind = .App ∧ binder = false ∧ raw = .app ra rb) ∨
      (kind = .Lam ∧ binder = true ∧ raw = .lam ra rb) ∨
      (kind = .Pi ∧ binder = true ∧ raw = .pi ra rb))
    (ha : RawTermDenotes (termCell s) a ra) (hb : RawTermDenotes (termCell s) b rb)
    (h : scope_backend.Storage.push_binary_inline s kind binder a b = ok (some (some i), s')) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  sorry

/-- `Storage::try_push_inline` writes exact metadata (`CellMetaOK`) and preserves `TailKept`
whenever it handles a node inline (`some (some i)`). -/
theorem try_push_inline_meta {L : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool} {i : U32} {raw : RawTerm}
    (hok : TermStoreOK L s)
    (hr : RawOfNode (termCell s) node raw)
    (hleaf : leaf = false → match node with
      | .«Sort» l => LevelClosedA (arenaCell L) l
      | .Const _ us => ∀ l ∈ UniverseArgs.toList us, LevelClosedA (arenaCell L) l
      | _ => True)
    (h : scope_backend.Storage.try_push_inline s node leaf = ok (some (some i), s')) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  sorry

/-- `Storage::meta_of` over the packed store (`TermStoreOK`): exact metadata for `raw`. -/
theorem meta_of_exact_packed {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {m : scope_backend.Meta} {raw : RawTerm}
    (hok : TermStoreOK L s)
    (h : scope_backend.Storage.meta_of s node leaf = ok (some m))
    (hr : RawOfNode (termCell s) node raw) :
    MetaExact m raw := by
  sorry

/-- `Storage::meta_of` over the packed store (`TermStoreOK`): `polymorphic = false` guarantees
`LevelsOK` over `LevelClosedA (arenaCell L)`. -/
theorem meta_of_poly_packed {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {m : scope_backend.Meta} {raw : RawTerm}
    (hok : TermStoreOK L s)
    (h : scope_backend.Storage.meta_of s node leaf = ok (some m))
    (hr : RawOfNode (termCell s) node raw)
    (hleaf : leaf = false → match node with
      | .«Sort» l => LevelClosedA (arenaCell L) l
      | .Const _ us => ∀ l ∈ UniverseArgs.toList us, LevelClosedA (arenaCell L) l
      | _ => True)
    (hp : m.polymorphic = false) :
    raw.LevelsOK (LevelClosedA (arenaCell L)) := by
  sorry

/-- `Storage::node` preserves `TermStoreOK` on both the inline (`try_push_inline`) and slow
(`meta_of` + `pack_and_push`) paths. -/
theorem storage_node_termStoreOK {L : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf use_hints : Bool} {i : U32}
    (hok : TermStoreOK L s)
    (hcb : NodeChildrenBefore node (termLen s))
    (hin : NodeLevelsOK (fun l => l.val < arenaLen L) node)
    (hleaf : leaf = false → match node with
      | .«Sort» l => LevelClosedA (arenaCell L) l
      | .Const _ us => ∀ l ∈ UniverseArgs.toList us, LevelClosedA (arenaCell L) l
      | _ => True)
    (h : scope_backend.Storage.node s node leaf use_hints = ok (some i, s')) :
    TermStoreOK L s' ∧ TermArenasExtend s s' := by
  sorry

end Layered.Terms
