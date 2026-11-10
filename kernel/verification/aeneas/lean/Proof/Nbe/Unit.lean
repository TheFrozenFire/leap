import Proof.Nbe.ConversionEffects
import Proof.Nbe.DeclaredSignature

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A false runtime type test excludes the type-code constructors. -/
theorem not_isTypeV {names} {view : nbe.View} {v a}
    (ha : ReadsVal ⟨names, view.s, view.env⟩ v a)
    (hc : nbe.View.is_type view v = ok false) : ¬ IsTypeV a := by
  cases ha with
  | neutral | lam | nat | str | unused => exact not_false
  | pi hs | lamType hs | sort hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    simp only [nbe.View.is_type, view_val_of_slot view v slot hslot, hval, bind_ok] at hc
    simp at hc

/-- The runtime nonrecursive-structure test certifies the declaration shape. -/
theorem nonrec_structure_of_test {W G Δ names self n}
    (hi : Inv W G Δ names self)
    (h : nbe.View.nonrec_structure
      ⟨self.t, self.s, self.nodes, self.meta, self.env, alloc.vec.Vec.deref self.locals, self.known⟩ n = ok true) :
    NonrecStructure W n := by
  unfold nbe.View.nonrec_structure at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
  rcases hi.world.decls n with ⟨d, di, hd, hw, hr⟩ | ⟨hd, -⟩
  · rw [show storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket Std.U32)
        self.env.decls n = ok (some d) from hd] at h
    simp [bind_ok, core.option.Option.map,
      nbe.View.nonrec_structure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind.call_once,
      lift, alloc.sync.Arc.deref] at h
    have hk : ∃ np ni ctors recursive reflexive nested all, d.kind = .Inductive np ni ctors recursive reflexive nested all := by
      split at h
      · rename_i np ni ctors recursive reflexive nested all hk
        exact ⟨np, ni, ctors, recursive, reflexive, nested, all, hk⟩
      · simp at h
    obtain ⟨np, ni, ctors, recursive, reflexive, nested, all, hk⟩ := hk
    simp only [hk] at h
    cases hz : ni.val with
    | zero =>
      have hni : ni = 0#usize := UScalar.eq_of_val_eq hz
      subst ni
      cases recursive with
      | true => simp at h
      | false =>
        simp only [show (0#usize : Usize).val = 0 from rfl, Bool.false_eq_true, ite_false] at h
        split at h
        · rename_i hlen
          refine ⟨di, np, ctors, reflexive, nested, all, hw, hr.kind.trans hk, ?_⟩
          have hv := congrArg UScalar.val hlen
          simpa [alloc.vec.Vec.len] using hv
        · simp at h
    | succ k => simp [hz] at h
  · rw [show storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket Std.U32)
        self.env.decls n = ok none from hd] at h
    simp [bind_ok, core.option.Option.map] at h

/-- A constant-neutral runtime slot reads as a constant-neutral code. -/
theorem constNeutral_of_runtime {names} {view : nbe.View} {v a n l c sp}
    (ha : ReadsVal ⟨names, view.s, view.env⟩ v a)
    (hc : nbe.View.val view v = ok (.Neutral (.Const n l c) sp)) :
    ∃ us es, a = .neutral (.const n us c) es := by
  cases ha with
  | neutral hs hh hsp =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv := view_val_of_slot view v slot hslot
    rw [hval] at hv
    cases Result.ok_injective (hv.symm.trans hc)
    cases hh
    exact ⟨_, _, rfl⟩
  | lam hs | pi hs | lamType hs | sort hs | nat hs | str hs | unused hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    simp only [view_val_of_slot view v slot hslot, hval] at hc
    cases Result.ok_injective hc

/-- Unit conversion recognizes a nonrecursive structure with one fieldless
 constructor, infers both value types and compares them. -/
theorem conv_unit_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.conv_unit W names (Proof.Core.body fs) := by
  intro self x y out h G Δ a b hi hx hy hba hbb hux huy
  dsimp only [Proof.Core.conv_unit, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective hv
  obtain ⟨xType, hxt, h⟩ := bind_eq_ok h
  cases xType with
  | true =>
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr ht => by cases hr; cases ht⟩
  | false =>
    have hnX := not_isTypeV hx hxt
    obtain ⟨yType, hyt, h⟩ := bind_eq_ok h
    cases yType with
    | true =>
      cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
        fun _ hr ht => by cases hr; cases ht⟩
    | false =>
      have hnY := not_isTypeV hy hyt
      obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := (ih.value_type.exact) self x _ hc1 G Δ a hi hx hba hux
      cases r1 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
      | Ok t =>
        obtain ⟨T, ht, hscT, huT, hatT⟩ := hq1 t rfl
        obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.whnf en1 t _ hc2 G1 Δ1 T hi1 ht
          (by rw [hf1.depth]; exact hscT Δ.depth hba) (huT Δ1 (hf1.allows hux))
        have hg02 := hg1.trans hg2 hs1
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        cases r2 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
        | Ok p =>
          obtain ⟨P, hp, hscP, huP, hatP⟩ := hq2 p rfl
          have huP2 := huP.trans huT
          have hfalse : ∀ out, ok (core.result.Result.Ok false, en2) = ok out →
              EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
                AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a) := by
            intro out heq
            cases Result.ok_injective heq
            exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr ht => by cases hr; cases ht⟩
          have herr : ∀ err out, ok (core.result.Result.Err err, en2) = ok out →
              EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
                AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a) := by
            intro err out heq
            cases Result.ok_injective heq
            exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
          obtain ⟨view, hv, h⟩ := bind_eq_ok h
          cases Result.ok_injective hv
          obtain ⟨valP, hvP, h⟩ := bind_eq_ok h
          split at h
          · rename_i head sp
            split at h
            · rename_i n l cls
              split at h
              · obtain ⟨us, es, hP⟩ := constNeutral_of_runtime hp hvP
                subst P
                obtain ⟨structureTest, hnr, h⟩ := bind_eq_ok h
                cases structureTest with
                | false => exact hfalse out h
                | true =>
                  simp only [ite_true] at h
                  have hnr := nonrec_structure_of_test hi2 hnr
                  obtain ⟨dr, hdr, h⟩ := bind_eq_ok h
                  cases dr with
                  | Err err => exact herr err out h
                  | Ok d =>
                    obtain ⟨di, hdi, hrdi⟩ := declared_info hi2 hdr
                    dsimp only at h
                    split at h
                    · rename_i np ni ctors recursive reflexive nested all hkind
                      obtain ⟨ctor, hctor, h⟩ := bind_eq_ok h
                      have hctor0 : ctors.val[0]? = some ctor := by
                        simpa using vec_index hctor
                      obtain ⟨cr, hcr, h⟩ := bind_eq_ok h
                      cases cr with
                      | Err err => exact herr err out h
                      | Ok cd =>
                        obtain ⟨ci, hci, hrci⟩ := declared_info hi2 hcr
                        obtain ⟨fieldless, hfieldless, h⟩ := bind_eq_ok h
                        cases fieldless with
                        | false => exact hfalse out h
                        | true =>
                          simp only [ite_true] at h
                          have hck : ∃ parent params, ci.kind = .Constructor parent params 0#usize := by
                            split at hfieldless
                            · rename_i parent params fields hk
                              split at hfieldless
                              · rename_i hzero
                                refine ⟨parent, params, hrci.kind.trans ?_⟩
                                rw [hk]
                                congr 1
                                exact UScalar.eq_of_val_eq hzero
                              · simp at hfieldless
                            · simp at hfieldless
                          obtain ⟨parent, params, hck⟩ := hck
                          obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
                          obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := (ih.value_type.exact) en2 y _ hc3 G2 Δ2 b hi2
                            (hy.mono hs02) (by rw [hf02.depth]; exact hbb) (hg02.usableVal hf02 hy huy)
                          have hg03 := hg02.trans hg3 hs02
                          have hf03 := hf02.trans hf3
                          have hs03 := hs02.trans hs3
                          cases r3 with
                          | Err err =>
                            cases Result.ok_injective h
                            exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr => by cases hr⟩
                          | Ok ty =>
                            obtain ⟨Y, hty, hscY, huY, hatY⟩ := hq3 ty rfl
                            obtain ⟨yv, hyv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
                            rw [hg02.vals y yv hyv] at huY hatY
                            obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hp)
                            have huP3 : UsableBy (G.handles.val x) (G3.handles.val p) := by
                              rw [hg3.vals p pv hpv]; exact huP2
                            obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := ih.conv_types en3 p ty out h G3 Δ3 _ Y hi3
                              (hp.mono hs3) hty (by rw [hf03.depth]; exact hscP Δ.depth (hscT Δ.depth hba))
                              (by rw [hf03.depth]; exact hscY Δ.depth hbb)
                              (huP3 Δ3 (hf03.allows hux)) (huY Δ3 (hf03.allows huy))
                            have hol := LocalOrigin.Refines.join_left (G.handles.val x) (G.handles.val y)
                            have hor := LocalOrigin.Refines.join_right hux huy
                            refine ⟨G4, Δ4, hg03.trans hg4 hs03, hf03.trans hf4, hi4, hs03.trans hs4, ?_⟩
                            intro verdict hr hv
                            have hT := ((((hatT.evidence rfl).grow hg2.locals).grow hg3.locals).grow hg4.locals).restrict hol
                            have hP := ((((hatP.evidence trivial).grow hg3.locals).grow hg4.locals).restrict huT).restrict hol
                            have hY := ((hatY.evidence rfl).grow hg4.locals).restrict hor
                            have hconv := (hq4 verdict hr hv).restrict
                              (LocalOrigin.Refines.join (huP3.trans hol) (huY.trans hor))
                            intro Δ'' hcur ho hps hscope
                            obtain ⟨dir, hf, hr⟩ := ConvD.oriented (hconv Δ'' hcur ho hps hscope)
                            exact .inl (.convUnit (dir := dir) hnX hnY (hT Δ'' hcur ho) (hP Δ'' hcur ho) hnr hdi
                              (hrdi.kind.trans hkind) hctor0 hci hck (hY Δ'' hcur ho)
                              hf hr)
                    · exact hfalse out h
              · exact hfalse out h
            · exact hfalse out h
          · exact hfalse out h

end Kernel.Proof.Nbe
