import Proof.Nbe.StructureEta
import Proof.Nbe.CongruentDispatchFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- The field comparison loop retains the common prefix of the projected subject and constructor arguments. -/
def EtaCompareLoopFootprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ iter self x y c sp induct params fields tx ty args e s s1 e1 s2 s3 e2 s4 s5 e3 out,
    Proof.Core.conv_structure_eta_loop fs iter self x y c sp induct params fields tx ty args e s s1 e1 s2 s3 e2 s4 s5 e3 = ok out →
    ∀ G Δ X vs key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x X →
      ScopedBy key X → UsableBy o (G.handles.val x) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o args.data.val vs →
      iter.end = fields → vs.length = params.val + fields.val → fields.val ≤ U32.max →
      (∃ nm, Spec.CNameReads (Rd.ofEngine names self).environment induct nm) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → X.LocalPrefix W n →
      (∀ a ∈ vs, a.LocalPrefix W n) →
      LocalFootprint n self (match out with | .inl en => en | .inr p => p.2) ∧
        StorePrefixInv W (Rd.ofEngine names (match out with | .inl en => en | .inr p => p.2))

/-- Each field projection, comparison and recursive loop call preserves the common local prefix. -/
theorem conv_structure_eta_loop_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (conv : Scalar2FootprintContract W names (Proof.Core.conv fs))
    (loop : EtaCompareLoopFootprint W names fs) :
    EtaCompareLoopFootprint W names (Proof.Core.body fs) := by
  intro iter self x y c sp induct params fields tx ty args e s s1 e1 s2 s3 e2 s4 s5 e3
    out h G Δ X vs key o hi hx hb hu hk ho hargs hend hlen hfields hnm n prefixes withinX withinArgs
  dsimp only [Proof.Core.conv_structure_eta_loop, Proof.Core.body] at h
  obtain ⟨⟨next, iter'⟩, hnext, h⟩ := bind_eq_ok h
  have hstep := range_usize_next hnext
  cases next with
  | none =>
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes⟩
  | some f =>
    obtain ⟨hf, hbound, hstart, hend'⟩ := hstep
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    obtain ⟨i, hcast, h⟩ := bind_eq_ok h
    have hiv : i.val = f.val := by
      simp only [lift, Result.ok.injEq] at hcast
      rw [← hcast, UScalar.cast_val_mod_pow_of_inBounds_eq .U32 f]
      rw [hend] at hbound
      apply lt_of_lt_of_le hbound
      change fields.val ≤ 4294967296
      have hfields' : fields.val ≤ 4294967295 := by simpa [U32.max, U32.numBits] using hfields
      omega
    obtain ⟨⟨rp, en1⟩, hproject, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.project self x induct i _ hproject
      G Δ X hi hx (hb _ hk) (hu _ ho) hnm
    obtain ⟨foot1, prefixes1, bounded1⟩ := ih.project_footprint self x induct i _ hproject G Δ X hi hx
      (hb _ hk) (hu _ ho) hnm n prefixes withinX
    cases rp with
    | Err err =>
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1⟩
    | Ok p =>
      obtain ⟨P, hp, bp, up, _⟩ := result1 p rfl
      obtain ⟨P', hp', withinP⟩ := bounded1 p rfl
      cases Reads.functional hp' hp
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨idx, hadd, h⟩ := bind_eq_ok h
      have hidx : idx.val = params.val + f.val := by
        have hs := UScalar.add_equiv params f
        rw [hadd] at hs
        exact hs.2.1
      have hidxbound : idx.val < vs.length := by rw [hidx, hlen]; rw [hend] at hbound; omega
      have hargbound : idx.val < args.data.val.length := by rw [hargs.length_eq]; exact hidxbound
      obtain ⟨arg, hindex, h⟩ := bind_eq_ok h
      have indexed := Model.smallvec_index_usize_spec (ArrayT8.Insts.SmallvecArray nbe.V) args idx hargbound
      rw [hindex, WP.spec_ok] at indexed
      obtain ⟨ha, ba, ua⟩ := hargs.get hargbound hidxbound
      simp only [List.get_eq_getElem] at ha ba ua
      rw [← indexed] at ha ua
      obtain ⟨⟨rc, en2⟩, compared, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, _⟩ := ih.conv en1 p arg _ compared
        G1 Δ1 P vs[idx.val] inv1 hp (ha.mono growth1) (frame1.depth ▸ bp _ (hb _ hk))
        (frame1.depth ▸ ba _ hk) (up _ (frame1.allows (hu _ ho))) (ghost1.usableVal frame1 ha (ua _ ho))
      obtain ⟨foot2, prefixes2⟩ := conv en1 p arg _ compared G1 Δ1 P vs[idx.val] inv1 hp (ha.mono growth1)
        (frame1.depth ▸ bp _ (hb _ hk)) (frame1.depth ▸ ba _ hk)
        (up _ (frame1.allows (hu _ ho))) (ghost1.usableVal frame1 ha (ua _ ho)) n prefixes1
        withinP (withinArgs _ (List.getElem_mem hidxbound))
      cases rc with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2⟩
      | Ok same =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        split at h
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨foot3, prefixes3⟩ := loop iter' en2 x y c sp induct params fields tx ty args e s s1 e1 s2 s3 e2 s4 s5 e3
            out h G2 Δ2 X vs key o inv2 (hx.mono (growth1.trans growth2)) hb (by
              obtain ⟨slot, stored⟩ := Option.isSome_iff_exists.mp hx.isSome
              rw [(ghost1.trans ghost2 growth1).vals x slot stored]
              exact hu) ((frame1.trans frame2).depth ▸ hk) ((frame1.trans frame2).allows ho)
            ((hargs.grow growth1 ghost1).grow growth2 ghost2) (hend'.trans hend) hlen hfields
            (hnm.imp fun _ read => (growth1.trans growth2).cname read) n prefixes2 withinX withinArgs
          exact ⟨(foot1.trans foot2).trans foot3, prefixes3⟩
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨foot1.trans foot2, prefixes2⟩

/-- Application-only eliminations bound every extracted constructor argument. -/
theorem appArgs_localPrefix {W n es vs} (read : appArgs es = some vs)
    (within : CElim.LocalPrefixAll W n es) : ∀ a ∈ vs, a.LocalPrefix W n := by
  induction es generalizing vs with
  | nil => cases read; simp
  | cons e es ih =>
    cases e with
    | proj => simp [appArgs] at read
    | app a =>
      simp only [appArgs] at read
      cases tail : appArgs es with
      | none => simp [tail] at read
      | some rest =>
        simp only [tail, Option.bind_some, Option.map_some, Option.some.injEq] at read
        subst vs
        intro b member
        rcases List.mem_cons.mp member with rfl | member
        · exact within.1
        · exact ih tail within.2 b member

/-- Structure-eta conversion checks the inferred types and every constructor
field against the corresponding projection. -/
theorem conv_structure_eta_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (valueType : ValFootprintContract W names (Proof.Core.value_type fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs))
    (loop : EtaCompareLoopFootprint W names fs) :
    Scalar2FootprintContract W names (Proof.Core.conv_structure_eta (Proof.Core.body fs)) := by
  intro self x y out h G Δ a b hi hx hy hba hbb hux huy n prefixes withinA withinB
  dsimp only [Proof.Core.conv_structure_eta, Proof.Core.body] at h
  have hfalse : ∀ out : core.result.Result Bool nbe.Failure × nbe.Engine, ok (.Ok false, self) = ok out →
      LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) := by
    intro out heq
    cases Result.ok_injective heq
    exact ⟨.refl _ _, prefixes⟩
  have herr : ∀ err (out : core.result.Result Bool nbe.Failure × nbe.Engine), ok (.Err err, self) = ok out →
      LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) := by
    intro err out heq
    cases Result.ok_injective heq
    exact ⟨.refl _ _, prefixes⟩
  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective hv
  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
  obtain ⟨valY, hvY, h⟩ := bind_eq_ok h
  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
  split at h
  · rename_i head sp
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    split at h
    · rename_i c ls cls
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      split at h
      · obtain ⟨us, es, heq⟩ := constNeutral_of_runtime hy hvY
        subst b
        obtain ⟨hslot, hsp⟩ := neutral_spine_runtime hy hvY
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨xType, hxt, h⟩ := bind_eq_ok h
        cases xType with
        | true => exact hfalse out h
        | false =>
          have hnX := not_isTypeV hx hxt
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨projections, hproj, h⟩ := bind_eq_ok h
          cases projections with
          | true => exact hfalse out h
          | false =>
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            obtain ⟨dr, hdr, h⟩ := bind_eq_ok h
            cases dr with
            | Err err => exact herr err out h
            | Ok d =>
              obtain ⟨di, hdi, hrdi⟩ := declared_info hi hdr
              simp only [bind_ok] at h
              repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
              split at h
              · rename_i induct params fields hkind
                have hnm := hi.world.constructorParentName (view_decl_lookup hdr) hkind
                repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                obtain ⟨structureTest, hnr, h⟩ := bind_eq_ok h
                cases structureTest with
                | false => exact hfalse out h
                | true =>
                  simp only [ite_true] at h
                  have hnr := nonrec_structure_of_test hi hnr
                  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
                  have hspLen := spine_len_spec hi.store.spines hsp hlen
                  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                  obtain ⟨usizeLen, hcast, h⟩ := bind_eq_ok h
                  have hcastLen : usizeLen.val = len.val := by
                    simp only [lift, Result.ok.injEq] at hcast
                    rw [← hcast, U32.cast_Usize_val_eq]
                  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                  obtain ⟨total, htotal, h⟩ := bind_eq_ok h
                  have htotalVal : total.val = params.val + fields.val := by
                    have hs := UScalar.add_equiv params fields
                    rw [htotal] at hs
                    exact hs.2.1
                  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                  split at h
                  · exact hfalse out h
                  · rename_i hequal
                    have hlenEq : es.length = params.val + fields.val := by
                      have heq : usizeLen = total := by apply UScalar.eq_of_val_eq; simpa using hequal
                      rw [← hspLen, ← hcastLen, heq, htotalVal]
                    have hfields : fields.val ≤ U32.max := by
                      have hbound := len.hmax
                      rw [hspLen, hlenEq] at hbound
                      simp [U32.max, UScalar.max, U32.numBits, UScalarTy.numBits] at *
                      omega
                    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
                    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
                      (ih.value_type.exact) self x _ hc1 G Δ a hi hx hba hux
                    obtain ⟨foot1, prefixes1, bounded1⟩ := valueType self x _ hc1 G Δ a hi hx hba hux n prefixes withinA
                    cases r1 with
                    | Err err =>
                      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                      cases Result.ok_injective h
                      exact ⟨foot1, prefixes1⟩
                    | Ok tx =>
                      obtain ⟨TX, htx, hscTX, huTX, hatTX⟩ := hq1 tx rfl
                      obtain ⟨TX', htx', withinTX⟩ := bounded1 tx rfl
                      cases Reads.functional htx' htx
                      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                      obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
                      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
                        (ih.value_type.exact) en1 y _ hc2 G1 Δ1 _ hi1 (hy.mono hs1)
                          (by rw [hf1.depth]; exact hbb) (hg1.usableVal hf1 hy huy)
                      obtain ⟨foot2, prefixes2, bounded2⟩ := valueType en1 y _ hc2 G1 Δ1 _ hi1 (hy.mono hs1)
                        (hf1.depth ▸ hbb) (hg1.usableVal hf1 hy huy) n prefixes1 withinB
                      have hg02 := hg1.trans hg2 hs1
                      have hf02 := hf1.trans hf2
                      have hs02 := hs1.trans hs2
                      cases r2 with
                      | Err err =>
                        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                        cases Result.ok_injective h
                        exact ⟨foot1.trans foot2, prefixes2⟩
                      | Ok ty =>
                        obtain ⟨TY, hty, hscTY, huTY, hatTY⟩ := hq2 ty rfl
                        obtain ⟨TY', hty', withinTY⟩ := bounded2 ty rfl
                        cases Reads.functional hty' hty
                        obtain ⟨yslot, hyslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
                        rw [hg1.vals y yslot hyslot] at huTY hatTY
                        obtain ⟨txslot, htxslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome htx)
                        have huTX2 : UsableBy (G.handles.val x) (G2.handles.val tx) := by
                          rw [hg2.vals tx txslot htxslot]
                          exact huTX
                        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                        obtain ⟨⟨rc, en3⟩, hconv, h⟩ := bind_eq_ok h
                        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.conv_types en2 tx ty _ hconv
                          G2 Δ2 TX TY hi2 (htx.mono hs2) hty
                          (by rw [hf02.depth]; exact hscTX _ hba)
                          (by rw [hf02.depth]; exact hscTY _ hbb)
                          (huTX2 _ (hf02.allows hux)) (huTY _ (hf02.allows huy))
                        obtain ⟨foot3, prefixes3⟩ := conv en2 tx ty _ hconv G2 Δ2 TX TY hi2 (htx.mono hs2) hty
                          (hf02.depth ▸ hscTX _ hba) (hf02.depth ▸ hscTY _ hbb)
                          (huTX2 _ (hf02.allows hux)) (huTY _ (hf02.allows huy)) n prefixes2 withinTX withinTY
                        have foot03 := (foot1.trans foot2).trans foot3
                        have hg03 := hg02.trans hg3 hs02
                        have hf03 := hf02.trans hf3
                        have hs03 := hs02.trans hs3
                        cases rc with
                        | Err err =>
                          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                          cases Result.ok_injective h
                          exact ⟨foot03, prefixes3⟩
                        | Ok same =>
                          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                          split at h
                          · rename_i hsame
                            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                            obtain ⟨view3, hv3, h⟩ := bind_eq_ok h
                            cases Result.ok_injective hv3
                            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                            obtain ⟨args, hargs, h⟩ := bind_eq_ok h
                            let key := fun k => a.Below k ∧ (CVal.neutral (.const c us .Constructor) es).Below k
                            let o := G.pairOrigin x y
                            have hol : (G.handles.val x).Refines o := LocalOrigin.Refines.join_left _ _
                            have hor : (G.handles.val y).Refines o := LocalOrigin.Refines.join_right hux huy
                            obtain ⟨vs, hvs, hreads⟩ := NeedsBC.neutralArguments_spec W names en3 y _ sp _ es args
                              (hs03.vals _ _ hslot) (hy.mono hs03) hargs G3 Δ3 key o hi3
                              (fun k hk => hk.2)
                              (by rw [hg03.vals y yslot hyslot]; exact hor)
                            have hreadsLen : vs.length = params.val + fields.val :=
                              (appArgs_length hvs).trans hlenEq
                            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                            obtain ⟨loopOut, hloop, h⟩ := bind_eq_ok h
                            obtain ⟨foot4, prefixes4⟩ :=
                              loop {start := 0#usize, «end» := fields} en3 x y c sp induct
                                params fields tx ty args self.env en1.nodes en1.meta en1.env en2.nodes en2.meta en2.env
                                en3.nodes en3.meta en3.env loopOut hloop G3 Δ3 a vs key o hi3
                                (hx.mono hs03) (fun k hk => hk.1)
                                (by
                                  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
                                  rw [hg03.vals x slot hslot]
                                  exact hol)
                                (by rw [hf03.depth]; exact ⟨hba, hbb⟩)
                                (hf03.allows (LocalOrigin.join_allows hux huy)) hreads rfl hreadsLen hfields (hnm.imp fun _ h => hs03.cname h) n prefixes3 withinA (appArgs_localPrefix hvs withinB.2)
                            cases loopOut <;> cases Result.ok_injective h <;> exact ⟨foot03.trans foot4, prefixes4⟩
                          · cases Result.ok_injective h
                            exact ⟨foot03, prefixes3⟩
              · exact hfalse out h
      · exact hfalse out h
    · exact hfalse out h
  · exact hfalse out h

end Kernel.Proof.Nbe
