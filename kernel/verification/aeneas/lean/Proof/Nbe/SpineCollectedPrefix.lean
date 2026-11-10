import Proof.Nbe.SpineComparisonFootprint
import Proof.Nbe.SpineFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Every pair retained by spine collection inherits the source spines' common local prefix. -/
theorem conv_spines_collect_prefix {W names self G Δ key o hd fullX fullY mask N}
    (hi : Inv W G Δ names self) (hmask : IgnorableMask W G.locals hd mask) :
    ∀ (sx sy : U32) (pairs : SpinePairs) xs ys codes out,
      nbe.Engine.conv_spines_loop0 self mask pairs sx sy = ok out →
      Reads (Rd.ofEngine names self) .spine sx xs →
      Reads (Rd.ofEngine names self) .spine sy ys → xs.length = ys.length →
      (∀ k, key k → CElim.BelowAll k xs) → (∀ k, key k → CElim.BelowAll k ys) →
      UsableBy o (G.handles.spine sx) → UsableBy o (G.handles.spine sy) →
      ElimPairsIn (Rd.ofEngine names self) G key o pairs.data.val.reverse codes →
      SpineCompletion W G.locals o hd fullX fullY xs ys codes →
      CElim.LocalPrefixAll W N xs → CElim.LocalPrefixAll W N ys → ElimPairsPrefix W N codes →
      ∃ cs, ElimPairsIn (Rd.ofEngine names self) G key o out.1.data.val.reverse cs ∧ ElimPairsPrefix W N cs := by
  intro sx sy pairs xs
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing sx sy pairs xs with
  | h n ih =>
    intro ys codes out hc hx hy hlen hbx hby hux huy hp hcomp prefixX prefixY prefixCodes
    have hlen : xs.length = ys.length := hn.trans hlen
    rw [nbe.Engine.conv_spines_loop0] at hc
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
              ElimPairsPrefix W N cs →
              nbe.Engine.conv_spines_loop0 self mask ps nx.prev ny.prev = ok out →
              ∃ rest, ElimPairsIn (Rd.ofEngine names self) G key o out.1.data.val.reverse rest ∧ ElimPairsPrefix W N rest := by
            intro ps cs hps hcs prefixCs hcall
            apply ih preX.length (by simp only [List.length_append, List.length_singleton] at hn; omega)
              nx.prev ny.prev ps preX rfl preY cs out hcall hpreX hpreY hlen'
              (fun k hk => ((CElim.belowAll_append _ _ _).mp (hbx k hk)).1) (fun k hk => ((CElim.belowAll_append _ _ _).mp (hby k hk)).1)
              (hubX.2.1.trans hux) (hubY.2.1.trans huy) hps hcs
              (CElim.localPrefixAll_append_iff.mp prefixX).1
              (CElim.localPrefixAll_append_iff.mp prefixY).1 prefixCs
          have compare : ∀ ps, smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray SpinePair)
              pairs (pos, nx.elim, ny.elim) = ok ps →
              nbe.Engine.conv_spines_loop0 self mask ps nx.prev ny.prev = ok out →
              ∃ rest, ElimPairsIn (Rd.ofEngine names self) G key o out.1.data.val.reverse rest ∧ ElimPairsPrefix W N rest := by
            intro ps hpush hcall
            have pairReads : ElimPairsIn (Rd.ofEngine names self) G key o ps.data.val.reverse ((ex, ey) :: codes) := hp.push
              ⟨hex, hey, fun k hk => ((CElim.belowAll_append _ _ _).mp (hbx k hk)).2,
                fun k hk => ((CElim.belowAll_append _ _ _).mp (hby k hk)).2,
                fun v hv => (hubX.2.2 v hv).2.trans hux,
                fun v hv => (hubY.2.2 v hv).2.trans huy⟩ hpush
            apply recur ps ((ex, ey) :: codes) pairReads hcomp.compare ?_ hcall
            intro pair member
            rcases List.mem_cons.mp member with rfl | member
            · exact ⟨(CElim.localPrefixAll_append_iff.mp prefixX).2,
                (CElim.localPrefixAll_append_iff.mp prefixY).2⟩
            · exact prefixCodes pair member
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
                    (fun e he => hzeroX e (List.mem_append_left _ he))) prefixCodes hc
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
      exact ⟨codes, hp, prefixCodes⟩


/-- Every pair retained by spine collection inherits the source spines' common local prefix. -/
theorem probe_spines_collect_prefix {W names self G Δ key o hd fullX fullY mask N}
    (hi : Inv W G Δ names self) (hmask : IgnorableMask W G.locals hd mask) :
    ∀ (sx sy : U32) (pairs : SpinePairs) xs ys codes out,
      nbe.Engine.probe_spines_loop0 self mask pairs sx sy = ok out →
      Reads (Rd.ofEngine names self) .spine sx xs →
      Reads (Rd.ofEngine names self) .spine sy ys → xs.length = ys.length →
      (∀ k, key k → CElim.BelowAll k xs) → (∀ k, key k → CElim.BelowAll k ys) →
      UsableBy o (G.handles.spine sx) → UsableBy o (G.handles.spine sy) →
      ElimPairsIn (Rd.ofEngine names self) G key o pairs.data.val.reverse codes →
      SpineCompletion W G.locals o hd fullX fullY xs ys codes →
      CElim.LocalPrefixAll W N xs → CElim.LocalPrefixAll W N ys → ElimPairsPrefix W N codes →
      ∃ cs, ElimPairsIn (Rd.ofEngine names self) G key o out.1.data.val.reverse cs ∧ ElimPairsPrefix W N cs := by
  intro sx sy pairs xs
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing sx sy pairs xs with
  | h n ih =>
    intro ys codes out hc hx hy hlen hbx hby hux huy hp hcomp prefixX prefixY prefixCodes
    have hlen : xs.length = ys.length := hn.trans hlen
    rw [nbe.Engine.probe_spines_loop0] at hc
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
              ElimPairsPrefix W N cs →
              nbe.Engine.probe_spines_loop0 self mask ps nx.prev ny.prev = ok out →
              ∃ rest, ElimPairsIn (Rd.ofEngine names self) G key o out.1.data.val.reverse rest ∧ ElimPairsPrefix W N rest := by
            intro ps cs hps hcs prefixCs hcall
            apply ih preX.length (by simp only [List.length_append, List.length_singleton] at hn; omega)
              nx.prev ny.prev ps preX rfl preY cs out hcall hpreX hpreY hlen'
              (fun k hk => ((CElim.belowAll_append _ _ _).mp (hbx k hk)).1) (fun k hk => ((CElim.belowAll_append _ _ _).mp (hby k hk)).1)
              (hubX.2.1.trans hux) (hubY.2.1.trans huy) hps hcs
              (CElim.localPrefixAll_append_iff.mp prefixX).1
              (CElim.localPrefixAll_append_iff.mp prefixY).1 prefixCs
          have compare : ∀ ps, smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray SpinePair)
              pairs (pos, nx.elim, ny.elim) = ok ps →
              nbe.Engine.probe_spines_loop0 self mask ps nx.prev ny.prev = ok out →
              ∃ rest, ElimPairsIn (Rd.ofEngine names self) G key o out.1.data.val.reverse rest ∧ ElimPairsPrefix W N rest := by
            intro ps hpush hcall
            have pairReads : ElimPairsIn (Rd.ofEngine names self) G key o ps.data.val.reverse ((ex, ey) :: codes) := hp.push
              ⟨hex, hey, fun k hk => ((CElim.belowAll_append _ _ _).mp (hbx k hk)).2,
                fun k hk => ((CElim.belowAll_append _ _ _).mp (hby k hk)).2,
                fun v hv => (hubX.2.2 v hv).2.trans hux,
                fun v hv => (hubY.2.2 v hv).2.trans huy⟩ hpush
            apply recur ps ((ex, ey) :: codes) pairReads hcomp.compare ?_ hcall
            intro pair member
            rcases List.mem_cons.mp member with rfl | member
            · exact ⟨(CElim.localPrefixAll_append_iff.mp prefixX).2,
                (CElim.localPrefixAll_append_iff.mp prefixY).2⟩
            · exact prefixCodes pair member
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
                    (fun e he => hzeroX e (List.mem_append_left _ he))) prefixCodes hc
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
      exact ⟨codes, hp, prefixCodes⟩


end Kernel.Proof.Nbe
