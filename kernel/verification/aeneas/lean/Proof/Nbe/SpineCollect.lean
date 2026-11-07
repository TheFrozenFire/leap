import Proof.Nbe.SpineCollectSupport

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A collector result retains the pair readings and reconstructs the original spines. -/
def CollectedSpines (W : World) (R : Rd) (G : Ghost) (key : Nat → Prop)
    (o : LocalOrigin) (h : CHead) (fullX fullY : List CElim)
    (out : SpinePairs × U32 × U32) : Prop :=
  out.2.1 = out.2.2 ∧ ∃ pre codes,
    Reads R .spine out.2.1 pre ∧
    ElimPairsIn R G key o out.1.data.val.reverse codes ∧
    SpineCompletion W G.locals o h fullX fullY pre pre codes

/-- The collector's generated body requires both inclusive projection counts to be zero. -/
noncomputable def checkedCollectorBody
    (recurse : nbe.Engine → U64 → SpinePairs → U32 → U32 → Result (SpinePairs × U32 × U32))
    (self : nbe.Engine) (mask : U64) (pairs : SpinePairs) (sx sy : U32) : Result (SpinePairs × U32 × U32) := do
  if sx != sy then
    let ix ← lift (UScalar.cast .Usize sx)
    let nx ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.SpineNode) self.s.spines ix
    let iy ← lift (UScalar.cast .Usize sy)
    let ny ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.SpineNode) self.s.spines iy
    let pos ← nx.len - 1#u32
    let choice : Sum Unit (SpinePairs × nbe.SpineNode × nbe.SpineNode) ← if pos < 64#u32 then do
      let bit ← 1#u64 <<< pos
      let masked ← lift (mask &&& bit)
      let skip : Sum Unit (SpinePairs × nbe.SpineNode × nbe.SpineNode) ← if masked != 0#u64 then
        if nx.projections = 0#u32 then
          if ny.projections = 0#u32 then ok (Sum.inr (pairs, nx, ny)) else ok (Sum.inl ())
        else ok (Sum.inl ())
      else ok (Sum.inl ())
      match skip with
      | .inl _ => ok (.inl ())
      | .inr _ => ok skip
    else ok (.inl ())
    let (pairs', nx', ny') ← match choice with
      | .inl _ => do
        let pairs' ← smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray SpinePair) pairs (pos, nx.elim, ny.elim)
        ok (pairs', nx, ny)
      | .inr t => ok t
    recurse self mask pairs' nx'.prev ny'.prev
  else ok (pairs, sx, sy)

/-- The translated collector satisfies the unfolding equation with the two-sided skip guard. -/
def CollectorSkipGuard
    (f : nbe.Engine → U64 → SpinePairs → U32 → U32 → Result (SpinePairs × U32 × U32))
    (self : nbe.Engine) : Prop :=
  ∀ mask pairs sx sy out, f self mask pairs sx sy = ok out →
    checkedCollectorBody f self mask pairs sx sy = ok out

/-- A natural-number bit selected by a nonzero masked power is set. -/
theorem mask_bit_of_nonzero {mask bit : U64} {i : U32}
    (hi : i.val < 64) (hshift : 1#u64 <<< i = ok bit)
    {masked : U64} (hand : lift (mask &&& bit) = ok masked) (hne : masked ≠ 0#u64) :
    mask.val.testBit i.val = true := by
  have hb := U64.ShiftLeft_spec 1#u64 i hi
  rw [hshift, WP.spec_ok] at hb
  have hbval : bit.val = 2 ^ i.val := by
    rw [hb.1, show (1#u64 : U64).val = 1 from rfl, Nat.one_shiftLeft,
      show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hi)]
  have hm : masked.val = mask.val &&& bit.val := by
    simp only [lift, Result.ok.injEq] at hand
    subst masked
    rfl
  have hn : masked.val ≠ 0 := fun hz => hne (UScalar.eq_of_val_eq hz)
  rw [hm, hbval, Nat.and_two_pow] at hn
  cases ht : mask.val.testBit i.val <;> simp_all

/-- Only the distinguished empty handle can read as an empty spine. -/
theorem Reads.spine_empty {R sp es} (hr : Reads R .spine sp es) (he : es = []) : sp = 0#u32 := by
  cases hr with
  | nil => rfl
  | snoc _ _ _ _ => simp at he

/-- Collecting matching-length prees preserves every comparison needed by their spines. -/
theorem conv_spines_collect {W names self G Δ key o hd fullX fullY mask}
    (hi : Inv W G Δ names self) (hmask : IgnorableMask W G.locals hd mask)
    (hguard : CollectorSkipGuard nbe.Engine.conv_spines_loop0 self) :
    ∀ (sx sy : U32) (pairs : SpinePairs) xs ys codes out,
      nbe.Engine.conv_spines_loop0 self mask pairs sx sy = ok out →
      Reads (Rd.ofEngine names self) .spine sx xs →
      Reads (Rd.ofEngine names self) .spine sy ys → xs.length = ys.length →
      (∀ k, key k → CElim.BelowAll k xs) → (∀ k, key k → CElim.BelowAll k ys) →
      UsableBy o (G.handles.spine sx) → UsableBy o (G.handles.spine sy) →
      ElimPairsIn (Rd.ofEngine names self) G key o pairs.data.val.reverse codes →
      SpineCompletion W G.locals o hd fullX fullY xs ys codes →
      CollectedSpines W (Rd.ofEngine names self) G key o hd fullX fullY out := by
  intro sx sy pairs xs
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing sx sy pairs xs with
  | h n ih =>
    intro ys codes out hc hx hy hlen hbx hby hux huy hp hcomp
    have hlen : xs.length = ys.length := hn.trans hlen
    have hc := hguard mask pairs sx sy out hc
    unfold checkedCollectorBody at hc
    split at hc
    · rename_i hne
      have hne' : sx ≠ sy := by simpa using hne
      have hsx : sx ≠ 0#u32 := by
        intro hz
        have hxl := Reads.functional hx (hz ▸ Reads.nil)
        have hyl : ys = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hxl]; rfl)
        exact hne' (hz.trans (hy.spine_empty hyl).symm)
      have hsy : sy ≠ 0#u32 := by
        intro hz
        have hyl := Reads.functional hy (hz ▸ Reads.nil)
        have hxl : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hyl]; rfl)
        exact hne' ((hx.spine_empty hxl).trans hz.symm)
      cases hx with
      | nil => contradiction
      | @snoc _ nx preX ex hnx hnodeX hpreX hex =>
        cases hy with
        | nil => contradiction
        | @snoc _ ny preY ey hny hnodeY hpreY hey =>
          obtain ⟨ix, hix, hc⟩ := bind_eq_ok hc
          obtain ⟨nx', hnx', hc⟩ := bind_eq_ok hc
          have hvx : nx' = nx := by
            have hget := vec_index hnx'
            have hiv : ix.val = sx.val := by
              simp only [lift, Result.ok.injEq] at hix
              rw [← hix, U32.cast_Usize_val_eq]
            rw [hiv, hnodeX] at hget
            exact (Option.some.inj hget).symm
          subst nx'
          obtain ⟨iy, hiy, hc⟩ := bind_eq_ok hc
          obtain ⟨ny', hny', hc⟩ := bind_eq_ok hc
          have hvy : ny' = ny := by
            have hget := vec_index hny'
            have hiv : iy.val = sy.val := by
              simp only [lift, Result.ok.injEq] at hiy
              rw [← hiy, U32.cast_Usize_val_eq]
            rw [hiv, hnodeY] at hget
            exact (Option.some.inj hget).symm
          subst ny'
          obtain ⟨pos, hpos, hc⟩ := bind_eq_ok hc
          have hmX := hi.store.spines.reads hnodeX (Reads.snoc hnx hnodeX hpreX hex)
          have hmY := hi.store.spines.reads hnodeY (Reads.snoc hny hnodeY hpreY hey)
          have hposval : pos.val = preX.length := by
            have hpv := U32.sub_spec (x := nx.len) (y := 1#u32) (by rw [hmX.1]; simp)
            rw [hpos, WP.spec_ok] at hpv
            simp only [List.length_append, List.length_singleton] at hmX
            change pos.val = nx.len.val - 1 ∧ 1 ≤ nx.len.val at hpv
            omega
          have hlen' : preX.length = preY.length := by simpa using hlen
          have hubX := hi.handles.spines sx nx hnx hnodeX
          have hubY := hi.handles.spines sy ny hny hnodeY
          have recur : ∀ ps cs,
              ElimPairsIn (Rd.ofEngine names self) G key o ps.data.val.reverse cs →
              SpineCompletion W G.locals o hd fullX fullY preX preY cs →
              nbe.Engine.conv_spines_loop0 self mask ps nx.prev ny.prev = ok out →
              CollectedSpines W (Rd.ofEngine names self) G key o hd fullX fullY out := by
            intro ps cs hps hcs hcall
            apply ih preX.length (by simp only [List.length_append, List.length_singleton] at hn; omega)
              nx.prev ny.prev ps preX rfl preY cs out hcall hpreX hpreY hlen'
              (fun k hk => ((CElim.belowAll_append _ _ _).mp (hbx k hk)).1) (fun k hk => ((CElim.belowAll_append _ _ _).mp (hby k hk)).1)
              (hubX.2.1.trans hux) (hubY.2.1.trans huy) hps hcs
          have compare : ∀ ps, smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray SpinePair)
              pairs (pos, nx.elim, ny.elim) = ok ps →
              nbe.Engine.conv_spines_loop0 self mask ps nx.prev ny.prev = ok out →
              CollectedSpines W (Rd.ofEngine names self) G key o hd fullX fullY out := by
            intro ps hpush hcall
            apply recur ps ((ex, ey) :: codes) (hp.push ?_ hpush) hcomp.compare hcall
            exact ⟨hex, hey, fun k hk => ((CElim.belowAll_append _ _ _).mp (hbx k hk)).2, fun k hk => ((CElim.belowAll_append _ _ _).mp (hby k hk)).2,
              fun v hv => (hubX.2.2 v hv).2.trans hux,
              fun v hv => (hubY.2.2 v hv).2.trans huy⟩
          try simp only [Aeneas.Std.bind_assoc] at hc
          split at hc
          · rename_i hlt
            have hlt' : pos.val < 64 := by simpa using hlt
            try simp only [Aeneas.Std.bind_assoc] at hc
            obtain ⟨bit, hbit, hc⟩ := bind_eq_ok hc
            obtain ⟨masked, hmasked, hc⟩ := bind_eq_ok hc
            split at hc
            · rename_i hmasked0
              split at hc
              · rename_i hprojX
                split at hc
                · rename_i hprojY
                  have hzeroX : NoProj (preX ++ [ex]) := noProj_of_count_zero (hmX.2.symm.trans (congrArg UScalar.val hprojX))
                  have hzeroY : NoProj (preY ++ [ey]) := noProj_of_count_zero (hmY.2.symm.trans (congrArg UScalar.val hprojY))
                  obtain ⟨a, rfl⟩ := hzeroX ex (by simp)
                  obtain ⟨b, rfl⟩ := hzeroY ey (by simp)
                  repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
                  apply recur pairs codes hp (hcomp.skip hmask (by omega)
                    (mask_bit_of_nonzero (by omega) hbit hmasked (by simpa using hmasked0)) hposval
                    (fun e he => hzeroX e (List.mem_append_left _ he))) hc
                · repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
                  obtain ⟨ps, hpush, hc⟩ := bind_eq_ok hc
                  exact compare ps hpush hc
              · repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
                obtain ⟨ps, hpush, hc⟩ := bind_eq_ok hc
                exact compare ps hpush hc
            · repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
              obtain ⟨ps, hpush, hc⟩ := bind_eq_ok hc
              exact compare ps hpush hc
          · repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
            obtain ⟨ps, hpush, hc⟩ := bind_eq_ok hc
            exact compare ps hpush hc
    · rename_i heq
      have heq' : sx = sy := by exact UScalar.eq_of_val_eq (by simpa using heq)
      subst sy
      cases Result.ok_injective hc
      have hxy := Reads.functional hx hy
      subst ys
      exact ⟨rfl, xs, codes, hx, hp, hcomp⟩

/-- Collecting matching-length prees preserves every comparison needed by their spines. -/
theorem probe_spines_collect {W names self G Δ key o hd fullX fullY mask}
    (hi : Inv W G Δ names self) (hmask : IgnorableMask W G.locals hd mask)
    (hguard : CollectorSkipGuard nbe.Engine.probe_spines_loop0 self) :
    ∀ (sx sy : U32) (pairs : SpinePairs) xs ys codes out,
      nbe.Engine.probe_spines_loop0 self mask pairs sx sy = ok out →
      Reads (Rd.ofEngine names self) .spine sx xs →
      Reads (Rd.ofEngine names self) .spine sy ys → xs.length = ys.length →
      (∀ k, key k → CElim.BelowAll k xs) → (∀ k, key k → CElim.BelowAll k ys) →
      UsableBy o (G.handles.spine sx) → UsableBy o (G.handles.spine sy) →
      ElimPairsIn (Rd.ofEngine names self) G key o pairs.data.val.reverse codes →
      SpineCompletion W G.locals o hd fullX fullY xs ys codes →
      CollectedSpines W (Rd.ofEngine names self) G key o hd fullX fullY out := by
  intro sx sy pairs xs
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing sx sy pairs xs with
  | h n ih =>
    intro ys codes out hc hx hy hlen hbx hby hux huy hp hcomp
    have hlen : xs.length = ys.length := hn.trans hlen
    have hc := hguard mask pairs sx sy out hc
    unfold checkedCollectorBody at hc
    split at hc
    · rename_i hne
      have hne' : sx ≠ sy := by simpa using hne
      have hsx : sx ≠ 0#u32 := by
        intro hz
        have hxl := Reads.functional hx (hz ▸ Reads.nil)
        have hyl : ys = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hxl]; rfl)
        exact hne' (hz.trans (hy.spine_empty hyl).symm)
      have hsy : sy ≠ 0#u32 := by
        intro hz
        have hyl := Reads.functional hy (hz ▸ Reads.nil)
        have hxl : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hyl]; rfl)
        exact hne' ((hx.spine_empty hxl).trans hz.symm)
      cases hx with
      | nil => contradiction
      | @snoc _ nx preX ex hnx hnodeX hpreX hex =>
        cases hy with
        | nil => contradiction
        | @snoc _ ny preY ey hny hnodeY hpreY hey =>
          obtain ⟨ix, hix, hc⟩ := bind_eq_ok hc
          obtain ⟨nx', hnx', hc⟩ := bind_eq_ok hc
          have hvx : nx' = nx := by
            have hget := vec_index hnx'
            have hiv : ix.val = sx.val := by
              simp only [lift, Result.ok.injEq] at hix
              rw [← hix, U32.cast_Usize_val_eq]
            rw [hiv, hnodeX] at hget
            exact (Option.some.inj hget).symm
          subst nx'
          obtain ⟨iy, hiy, hc⟩ := bind_eq_ok hc
          obtain ⟨ny', hny', hc⟩ := bind_eq_ok hc
          have hvy : ny' = ny := by
            have hget := vec_index hny'
            have hiv : iy.val = sy.val := by
              simp only [lift, Result.ok.injEq] at hiy
              rw [← hiy, U32.cast_Usize_val_eq]
            rw [hiv, hnodeY] at hget
            exact (Option.some.inj hget).symm
          subst ny'
          obtain ⟨pos, hpos, hc⟩ := bind_eq_ok hc
          have hmX := hi.store.spines.reads hnodeX (Reads.snoc hnx hnodeX hpreX hex)
          have hmY := hi.store.spines.reads hnodeY (Reads.snoc hny hnodeY hpreY hey)
          have hposval : pos.val = preX.length := by
            have hpv := U32.sub_spec (x := nx.len) (y := 1#u32) (by rw [hmX.1]; simp)
            rw [hpos, WP.spec_ok] at hpv
            simp only [List.length_append, List.length_singleton] at hmX
            change pos.val = nx.len.val - 1 ∧ 1 ≤ nx.len.val at hpv
            omega
          have hlen' : preX.length = preY.length := by simpa using hlen
          have hubX := hi.handles.spines sx nx hnx hnodeX
          have hubY := hi.handles.spines sy ny hny hnodeY
          have recur : ∀ ps cs,
              ElimPairsIn (Rd.ofEngine names self) G key o ps.data.val.reverse cs →
              SpineCompletion W G.locals o hd fullX fullY preX preY cs →
              nbe.Engine.probe_spines_loop0 self mask ps nx.prev ny.prev = ok out →
              CollectedSpines W (Rd.ofEngine names self) G key o hd fullX fullY out := by
            intro ps cs hps hcs hcall
            apply ih preX.length (by simp only [List.length_append, List.length_singleton] at hn; omega)
              nx.prev ny.prev ps preX rfl preY cs out hcall hpreX hpreY hlen'
              (fun k hk => ((CElim.belowAll_append _ _ _).mp (hbx k hk)).1) (fun k hk => ((CElim.belowAll_append _ _ _).mp (hby k hk)).1)
              (hubX.2.1.trans hux) (hubY.2.1.trans huy) hps hcs
          have compare : ∀ ps, smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray SpinePair)
              pairs (pos, nx.elim, ny.elim) = ok ps →
              nbe.Engine.probe_spines_loop0 self mask ps nx.prev ny.prev = ok out →
              CollectedSpines W (Rd.ofEngine names self) G key o hd fullX fullY out := by
            intro ps hpush hcall
            apply recur ps ((ex, ey) :: codes) (hp.push ?_ hpush) hcomp.compare hcall
            exact ⟨hex, hey, fun k hk => ((CElim.belowAll_append _ _ _).mp (hbx k hk)).2, fun k hk => ((CElim.belowAll_append _ _ _).mp (hby k hk)).2,
              fun v hv => (hubX.2.2 v hv).2.trans hux,
              fun v hv => (hubY.2.2 v hv).2.trans huy⟩
          try simp only [Aeneas.Std.bind_assoc] at hc
          split at hc
          · rename_i hlt
            have hlt' : pos.val < 64 := by simpa using hlt
            try simp only [Aeneas.Std.bind_assoc] at hc
            obtain ⟨bit, hbit, hc⟩ := bind_eq_ok hc
            obtain ⟨masked, hmasked, hc⟩ := bind_eq_ok hc
            split at hc
            · rename_i hmasked0
              split at hc
              · rename_i hprojX
                split at hc
                · rename_i hprojY
                  have hzeroX : NoProj (preX ++ [ex]) := noProj_of_count_zero (hmX.2.symm.trans (congrArg UScalar.val hprojX))
                  have hzeroY : NoProj (preY ++ [ey]) := noProj_of_count_zero (hmY.2.symm.trans (congrArg UScalar.val hprojY))
                  obtain ⟨a, rfl⟩ := hzeroX ex (by simp)
                  obtain ⟨b, rfl⟩ := hzeroY ey (by simp)
                  repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
                  apply recur pairs codes hp (hcomp.skip hmask (by omega)
                    (mask_bit_of_nonzero (by omega) hbit hmasked (by simpa using hmasked0)) hposval
                    (fun e he => hzeroX e (List.mem_append_left _ he))) hc
                · repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
                  obtain ⟨ps, hpush, hc⟩ := bind_eq_ok hc
                  exact compare ps hpush hc
              · repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
                obtain ⟨ps, hpush, hc⟩ := bind_eq_ok hc
                exact compare ps hpush hc
            · repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
              obtain ⟨ps, hpush, hc⟩ := bind_eq_ok hc
              exact compare ps hpush hc
          · repeat' (first | dsimp! at hc | simp only [bind_ok, Aeneas.Std.bind_assoc] at hc)
            obtain ⟨ps, hpush, hc⟩ := bind_eq_ok hc
            exact compare ps hpush hc
    · rename_i heq
      have heq' : sx = sy := by exact UScalar.eq_of_val_eq (by simpa using heq)
      subst sy
      cases Result.ok_injective hc
      have hxy := Reads.functional hx hy
      subst ys
      exact ⟨rfl, xs, codes, hx, hp, hcomp⟩


end Kernel.Proof.Nbe
