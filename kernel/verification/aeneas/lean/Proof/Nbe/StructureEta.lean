import Proof.Nbe.Unit
import Proof.Nbe.EtaFields
import Proof.Nbe.StructuralNames
import Proof.Nbe.ReductionDecl

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A neutral runtime value exposes the spine of its code reading. -/
theorem neutral_spine_runtime {names} {view : nbe.View} {v ch es rh sp}
    (hr : ReadsVal ⟨names, view.s, view.env⟩ v (.neutral ch es))
    (hv : nbe.View.val view v = ok (.Neutral rh sp)) :
    Rd.slotVal ⟨names, view.s, view.env⟩ v = some (.Neutral rh sp) ∧ Reads ⟨names, view.s, view.env⟩ .spine sp es := by
  cases hr with
  | neutral hs hh hsp =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv' := view_val_of_slot view v slot hslot
    rw [hval] at hv'
    cases Result.ok_injective (hv'.symm.trans hv)
    exact ⟨hs, hsp⟩

/-- Reading only application eliminations preserves their number. -/
theorem appArgs_length {es vs} (h : appArgs es = some vs) : vs.length = es.length := by
  induction es generalizing vs with
  | nil => cases h; rfl
  | cons e es ih =>
    cases e with
    | proj => simp [appArgs] at h
    | app a =>
      simp only [appArgs] at h
      cases hh : appArgs es with
      | none => simp [hh] at h
      | some tail =>
        simp only [hh, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst vs
        simp only [List.length_cons]
        exact congrArg (· + 1) (ih hh)

/-- Structure-eta conversion checks the inferred types and every constructor
field against the corresponding projection. -/
theorem conv_structure_eta_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    :
    Contract.conv_structure_eta W names (Proof.Core.body fs) := by
  intro self x y out h G Δ a b hi hx hy hba hbb hux huy
  dsimp only [Proof.Core.conv_structure_eta, Proof.Core.body] at h
  have hfalse : ∀ out, ok (.Ok false, self) = ok out →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => Derives W Δ'' (.etaConv a b)) := by
    intro out heq
    cases Result.ok_injective heq
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr ht => by cases hr; cases ht⟩
  have herr : ∀ err out, ok (.Err err, self) = ok out →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => Derives W Δ'' (.etaConv a b)) := by
    intro err out heq
    cases Result.ok_injective heq
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr => by cases hr⟩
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
                    cases r1 with
                    | Err err =>
                      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                      cases Result.ok_injective h
                      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
                    | Ok tx =>
                      obtain ⟨TX, htx, hscTX, huTX, hatTX⟩ := hq1 tx rfl
                      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                      obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
                      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
                        (ih.value_type.exact) en1 y _ hc2 G1 Δ1 _ hi1 (hy.mono hs1)
                          (by rw [hf1.depth]; exact hbb) (hg1.usableVal hf1 hy huy)
                      have hg02 := hg1.trans hg2 hs1
                      have hf02 := hf1.trans hf2
                      have hs02 := hs1.trans hs2
                      cases r2 with
                      | Err err =>
                        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                        cases Result.ok_injective h
                        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
                      | Ok ty =>
                        obtain ⟨TY, hty, hscTY, huTY, hatTY⟩ := hq2 ty rfl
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
                        have hg03 := hg02.trans hg3 hs02
                        have hf03 := hf02.trans hf3
                        have hs03 := hs02.trans hs3
                        cases rc with
                        | Err err =>
                          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                          cases Result.ok_injective h
                          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr => by cases hr⟩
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
                            obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ :=
                              ih.conv_structure_eta_loop {start := 0#usize, «end» := fields} en3 x y c sp induct
                                params fields tx ty args self.env en1.nodes en1.meta en1.env en2.nodes en2.meta en2.env
                                en3.nodes en3.meta en3.env loopOut hloop G3 Δ3 a vs key o hi3
                                (hx.mono hs03) (fun k hk => hk.1)
                                (by
                                  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
                                  rw [hg03.vals x slot hslot]
                                  exact hol)
                                (by rw [hf03.depth]; exact ⟨hba, hbb⟩)
                                (hf03.allows (LocalOrigin.join_allows hux huy)) hreads rfl hreadsLen hfields (hnm.imp fun _ h => hs03.cname h)
                            refine ⟨G4, Δ4, hg03.trans hg4 hs03, hf03.trans hf4, ?_, ?_, ?_⟩
                            · cases loopOut <;> cases Result.ok_injective h <;> exact hi4
                            · cases loopOut <;> cases Result.ok_injective h <;> exact hs03.trans hs4
                            · intro verdict hr ht
                              have hfieldsD := hq4 verdict (by
                                cases loopOut <;> cases Result.ok_injective h <;> simpa [hsame] using hr) ht
                              have hTX := ((((hatTX.evidence rfl).grow hg2.locals).grow hg3.locals).grow hg4.locals).restrict hol
                              have hTY := (((hatTY.evidence rfl).grow hg3.locals).grow hg4.locals).restrict hor
                              have hCT := (((hq3 same rfl hsame).conversionEvidence).grow hg4.locals).restrict
                                (LocalOrigin.Refines.join (huTX2.trans hol) (huTY.trans hor))
                              intro Δ'' hcur ho hps hscope
                              obtain ⟨dir, hf, hr⟩ := ConvD.oriented (hCT Δ'' hcur ho)
                              exact .etaConv (dir := dir) hnX hvs hdi (hrdi.kind.trans hkind) hnr hreadsLen
                                (hTX Δ'' hcur ho) (hTY Δ'' hcur ho) hf hr
                                (by simpa only [UScalar.ofNatCore_val_eq, Nat.add_zero] using hfieldsD Δ'' hcur ho hps hscope)
                          · cases Result.ok_injective h
                            exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun verdict hr ht => by cases hr; contradiction⟩
              · exact hfalse out h
      · exact hfalse out h
    · exact hfalse out h
  · exact hfalse out h

end Kernel.Proof.Nbe
