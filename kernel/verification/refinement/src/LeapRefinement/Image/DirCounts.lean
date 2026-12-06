module

public import LeapRefinement.Image.FreshSpine
public import LeapRefinement.Image.TableCapacity
public import LeapRefinement.Models.Host
public import LeapRefinement.Image.WriterSource

/-!
# The directory checks of the fresh branch's stream

`EncodeDirChecks` is the statement that the fresh branch's stream passes the loader's directory
checks (`FreshWriter`'s `hchk`), for an input whose four counted arenas have lengths within `usize`.
Two of its premises hold only at this pin: the metadata arena without a flat part and the bound
`hesc` on its escaping records. `write_meta` emits an escape index before checking the count it
leaves (`snapshot/encode.rs:370`), so a successful run can leave a count the loader refuses
(`flat.rs:222`); a writer refusing that count removes both.

Each loop of the fresh branch appends a fixed number of bytes per record to its section and
leaves the others: the level loop twelve per level (`levels_loop_count`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

/-- `write_meta`'s test for a record it writes inline (`snapshot/encode.rs:367`). -/
def MetaInline (m : Kernel.scope_backend.Meta) : Prop :=
  m.free = 0#u32 ∧ ∃ bits loose mask, Kernel.snapshot.decode.META_MASK_BITS = Result.ok bits ∧
    Kernel.scope_backend.Meta.loose m = Result.ok loose ∧ Kernel.scope_backend.Meta.mask m = Result.ok mask ∧
    mask.val ≤ bits.val ∧ loose.val = 64 - (core.num.U64.leading_zeros mask).val

open Classical in
def EncodeDirChecks : Prop :=
  ∀ {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W) (abs : W → FileSink)
    (input : Kernel.parse.Input) (source : U64 × U64) (w0 w : W) {fp : U64},
    SinkFollows wi si abs → UncachedReadLaw → DeclVisitLaw →
    _root_.flat.fingerprint = Result.ok fp → WriterInputOK input → ArenaFamilies input →
    Kernel.snapshot.encode.shared_base_image input = Result.ok none →
    Kernel.snapshot.encode.encode wi si input (Slice.from [] (by simp)) source w0 = Result.ok (.Ok w) →
    (abs w).bytes.length ≤ Isize.max.toNat →
    Leap.EndStatement.arenaLen input.t.scope.nodes ≤ Usize.max →
    Leap.EndStatement.arenaLen input.t.scope.meta ≤ Usize.max →
    Leap.EndStatement.arenaLen input.t.u.levels ≤ Usize.max →
    Leap.EndStatement.arenaLen input.env.names ≤ Usize.max →
    Leap.EndStatement.arenaLen input.t.scope.meta = Leap.EndStatement.arenaLen input.t.scope.nodes →
    0 < Leap.EndStatement.arenaLen input.t.u.levels → 0 < Leap.EndStatement.arenaLen input.env.names →
    input.t.scope.meta.base.flat = none →
    ((List.range (Leap.EndStatement.arenaLen input.t.scope.meta)).filter fun i =>
        decide (∃ m, Leap.EndStatement.arenaCell input.t.scope.meta i = some m ∧ ¬ MetaInline m)).length < 2 ^ 31 →
    ∀ (c : U64) secs, secs.length = 17 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes)

variable {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink}

theorem level_record_length (l : Kernel.level_ast.Univ) {a : Array U32 3#usize}
    (h : Kernel.term.level_record l = Result.ok a) : (Array.to_slice a).val.length = 3 := by
  simp [Array.to_slice]

theorem levels_loop_count (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (lh : alloc.vec.Vec U32) out' lh'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      Kernel.snapshot.encode.write_levels_loop wi si iter out inp lh = Result.ok (Sum.inl (out', lh')) →
      ∃ done' cur', WriterAt abs out' done' cur' ∧ lh'.val.length = lh.val.length ∧
        (∀ j, j ≠ Kernel.flat.LEVELS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (Kernel.flat.LEVELS.val - 1)).length =
          (secView done cur (Kernel.flat.LEVELS.val - 1)).length + 12 * (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.write_levels_loop
  intro f ih iter out lh out' lh' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hnx
  cases o with
  | none =>
    have hh := Result.ok_injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    exact ⟨done, cur, hx, rfl, fun _ _ => rfl, by omega⟩
  | some i1 =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨lvl, -, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    simp only [lift] at hsl
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e => exact absurd (Result.ok_injective h) (by simp)
    | Ok u =>
      simp only at h
      obtain ⟨i2, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨y, bk⟩, hix, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, hl2, ho2, hn2⟩ := ih _ _ _ _ _ _ _ hx1 h
      obtain ⟨-, hback⟩ := vec_index_mut_spec hix
      refine ⟨d2, c2, hx2, by rw [hl2, hback, List.length_set], fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, level_record_length _ ha, hst, hen]
      omega

end Leap.Image
