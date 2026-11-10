import Proof.Nbe.StringSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000000000000

/-- The character loop prepends each Unicode scalar and checks each constructed list when requested. -/
theorem string_list_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) (hnat : NeedsBE.NatSpec W names) :
    Contract.string_list_loop W names (Proof.Core.body fs) := by
  intro iter self s check e text char_ nil cons of_nat char_ty nil1 cons1 of_nat1 list cons2
    s1 s2 a a1 a2 a3 e1 s3 s4 e2 s5 s6 e3 s7 s8 e4 s9 s10 e5 s11 s12 e6 s13 s14 e7
    out h G Δ o chars suffix hinv ho hiter st
  dsimp only [Proof.Core.string_list_loop, Proof.Core.body] at h
  obtain ⟨⟨next, iter1⟩, hn, h⟩ := bind_eq_ok h
  cases hiter with
  | nil hnil =>
    rw [hnil] at hn
    cases Result.ok_injective hn
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, fun v hv => by
      cases hv
      exact ⟨st.listVal, st.built⟩⟩
  | @cons iter it' c cs hnext hrest =>
    rw [hnext] at hn
    cases Result.ok_injective hn
    obtain ⟨index, hi, h⟩ := bind_eq_ok h
    have hi' : index.val = c.toNat := by
      have he : index = UScalar.cast_fromChar .U32 c := (Result.ok_injective hi).symm
      subst index
      change c.toNat % 2^32 = c.toNat
      exact Nat.mod_eq_of_lt (UInt32.toNat_lt c.val)
    obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
    have hbu' : bu.val = c.toNat := by
      cases Result.ok_injective hbu
      exact hi'
    obtain ⟨⟨code, self1⟩, hnum, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ := hnat _ _ _ _ hnum G Δ hinv
    obtain ⟨hcode, hcodeOrigin⟩ := hq1 code rfl
    rw [hbu'] at hcode
    let code1 : ClosedHandle G1 (Rd.ofEngine names self1) o code :=
      ⟨.nat c.toNat, hcode, fun _ => trivial, by rw [hcodeOrigin]; exact .independent _⟩
    let st1 := st.grow hg1 hf1 hs1.toStoreExtends
    obtain ⟨⟨r2, self2⟩, happ2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, hq2⟩ :=
      closed_apply ih hinv1 st1.ofNatVal code1 (hf1.allows ho) happ2
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r2 with
    | Err err =>
      obtain ⟨step, hstep, h⟩ := bind_eq_ok h
      cases Result.ok_injective hstep
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hinv2, hs02, fun _ h => by cases h⟩
    | Ok ch =>
      obtain ⟨ch2, hat2⟩ := hq2 ch rfl
      let st2 := st.grow hg02 hf02 hs02.toStoreExtends
      obtain ⟨step, hstep, h⟩ := bind_eq_ok h
      obtain ⟨⟨r3, self3⟩, happ3, hstep⟩ := bind_eq_ok hstep
      obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, hq3⟩ :=
        closed_apply ih hinv2 st2.partialVal ch2 (hf02.allows ho) happ3
      have hg03 := hg02.trans hg3 hs02
      have hf03 := hf02.trans hf3
      have hs03 := hs02.trans hs3
      cases r3 with
      | Err err =>
        obtain ⟨step1, hstep1, hstep⟩ := bind_eq_ok hstep
        cases Result.ok_injective hstep1
        cases Result.ok_injective hstep
        cases Result.ok_injective h
        exact ⟨G3, Δ3, hg03, hf03, hinv3, hs03, fun _ h => by cases h⟩
      | Ok pa =>
        obtain ⟨pa3, hat3⟩ := hq3 pa rfl
        let st3 := st.grow hg03 hf03 hs03.toStoreExtends
        obtain ⟨step1, hstep1, hstep⟩ := bind_eq_ok hstep
        obtain ⟨⟨r4, self4⟩, happ4, hstep1⟩ := bind_eq_ok hstep1
        obtain ⟨G4, Δ4, hg4, hf4, hinv4, hs4, hq4⟩ :=
          closed_apply ih hinv3 pa3 st3.listVal (hf03.allows ho) happ4
        have hg04 := hg03.trans hg4 hs03
        have hf04 := hf03.trans hf4
        have hs04 := hs03.trans hs4
        cases r4 with
        | Err err =>
          cases Result.ok_injective hstep1
          cases Result.ok_injective hstep
          cases Result.ok_injective h
          exact ⟨G4, Δ4, hg04, hf04, hinv4, hs04, fun _ h => by cases h⟩
        | Ok li =>
          obtain ⟨li4, hat4⟩ := hq4 li rfl
          have build : ∀ G5 Δ5 self5 (hg45 : GhostExtends G4 G5 (Rd.ofEngine names self4))
              (hf45 : FrameGrows Δ4 Δ5) (hs45 : EngineExtends G4 G5 (Rd.ofEngine names self4) (Rd.ofEngine names self5)) T,
              (check = true → AtOrigin G5 o Δ5 (fun Δ'' => VTypeD W Δ'' .full li4.code T)) →
              AtOrigin G5 o Δ5 (fun Δ'' => Derives W Δ'' (.strList check (c :: suffix) li4.code)) := by
            intro G5 Δ5 self5 hg45 hf45 hs45 T htype Δ'' hc huo hp hscope
            have hg05 := hg04.trans hg45 hs04
            have hg25 := hg3.trans (hg4.trans hg45 hs4) hs3
            have hg35 := hg4.trans hg45 hs4
            have hf05 := hf04.trans hf45
            have hf25 := (hf3.trans hf4).trans hf45
            have hf35 := hf4.trans hf45
            apply Derives.strCons
              ((st.built.grow hg05.locals) Δ'' hc huo (hp.trans hf05.extends_.params) (hscope.trans hf05.scope))
              st.knownChar st.knownCons st.knownOfNat st.namedChar st.namedCons st.namedOfNat
              ((st.consApply.grow hg05.locals) Δ'' hc huo (hp.trans hf05.extends_.params) (hscope.trans hf05.scope))
              ((hat2.grow hg25.locals) Δ'' hc huo (hp.trans hf25.extends_.params) (hscope.trans hf25.scope))
              ((hat3.grow hg35.locals) Δ'' hc huo (hp.trans hf35.extends_.params) (hscope.trans hf35.scope))
              ((hat4.grow hg45.locals) Δ'' hc huo (hp.trans hf45.extends_.params) (hscope.trans hf45.scope))
              (fun ht => htype ht Δ'' hc huo hp hscope)
          have finish : ∀ G5 Δ5 self5 (hg45 : GhostExtends G4 G5 (Rd.ofEngine names self4))
              (hf45 : FrameGrows Δ4 Δ5) (hs45 : EngineExtends G4 G5 (Rd.ofEngine names self4) (Rd.ofEngine names self5)),
              Inv W G5 Δ5 names self5 →
              AtOrigin G5 o Δ5 (fun Δ'' => Derives W Δ'' (.strList check (c :: suffix) li4.code)) →
              Proof.Core.string_list_loop fs iter1 self5 s check e text char_ nil cons of_nat
                char_ty nil1 cons1 of_nat1 li cons2 s1 s2 a a1 a2 a3 e1 s3 s4 e2 s5 s6 e3 s7 s8
                e4 s9 s10 e5 s11 s12 e6 s13 s14 e7 = ok out →
              EnginePost W names G Δ self (stringLoopResult out) (fun Δ' G' R v =>
                ∃ hr : ClosedHandle G' R o v,
                  AtOrigin G' o Δ' fun Δ'' => Derives W Δ'' (.strList check ((c :: cs).reverse ++ suffix) hr.code)) := by
            intro G5 Δ5 self5 hg45 hf45 hs45 hinv5 hbuilt hloop
            have hg05 := hg04.trans hg45 hs04
            have hf05 := hf04.trans hf45
            have hs05 := hs04.trans hs45
            let st5 := st.grow hg05 hf05 hs05.toStoreExtends
            let newState : StringBuildState W check G5 Δ5 (Rd.ofEngine names self5) o
                char_ty cons1 of_nat1 li cons2 (c :: suffix) :=
              { st5 with listVal := li4.grow hg45 hs45, built := hbuilt }
            obtain ⟨G6, Δ6, hg6, hf6, hinv6, hs6, hq6⟩ :=
              ih.string_list_loop iter1 self5 s check e text char_ nil cons of_nat
                char_ty nil1 cons1 of_nat1 li cons2 s1 s2 a a1 a2 a3 e1 s3 s4 e2 s5 s6 e3 s7 s8
                e4 s9 s10 e5 s11 s12 e6 s13 s14 e7 out
                hloop G5 Δ5 o cs (c :: suffix) hinv5 (hf05.allows ho) hrest newState
            refine ⟨G6, Δ6, hg05.trans hg6 hs05, hf05.trans hf6, hinv6, hs05.trans hs6, ?_⟩
            simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hq6
          split at hstep1
          · obtain ⟨⟨r5, self5⟩, hcheck, hstep1⟩ := bind_eq_ok hstep1
            obtain ⟨G5, Δ5, hg5, hf5, hinv5, hs5, hq5⟩ :=
              (ih.checked_type.exact) self4 li _ hcheck G4 Δ4 li4.code hinv4 li4.reads (li4.closed _)
                (li4.origin _ (hf04.allows ho))
            cases r5 with
            | Err err =>
              cases Result.ok_injective hstep1
              cases Result.ok_injective hstep
              cases Result.ok_injective h
              exact ⟨G5, Δ5, hg04.trans hg5 hs04, hf04.trans hf5, hinv5, hs04.trans hs5,
                fun _ h => by cases h⟩
            | Ok ty =>
              obtain ⟨T, hT, hscT, huT, hatT⟩ := hq5 ty rfl
              cases Result.ok_injective hstep1
              cases Result.ok_injective hstep
              exact finish G5 Δ5 self5 hg5 hf5 hs5 hinv5
                (build G5 Δ5 self5 hg5 hf5 hs5 T (fun _ => hatT.restrict li4.origin)) h
          · rename_i hfalse
            cases Result.ok_injective hstep1
            cases Result.ok_injective hstep
            exact finish G4 Δ4 self4 (.refl _ _) (.refl _) (.refl _) hinv4
              (build G4 Δ4 self4 (.refl _ _) (.refl _) (.refl _) .unused (by
                intro htrue
                exact (hfalse htrue).elim)) h

end Kernel.Proof.Nbe
