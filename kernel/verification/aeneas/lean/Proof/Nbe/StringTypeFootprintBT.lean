import Proof.Nbe.TypingStringBT
import Proof.Nbe.StringPrefixSupportBE
import Proof.Nbe.FamilyFootprint
import Proof.Nbe.PrefixOrigin

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- String typing bounds local creation and its independent named result at either checking grade. -/
def StringTypeFootprintContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Bool →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ check self s out, f self s check = ok out → ∀ G Δ e,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) s (.str e) →
    G.UsableVal Δ s → ∀ n, StorePrefixInv W (Rd.ofEngine names self) → PrefixPost W names n self out

/-- String typing validates the constructor form against its named operand and stores
scoped evidence reusable by every fitting representation of the known string name. -/
theorem string_type_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hnamed : NamedEmptyBT W names)
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs)) :
    StringTypeFootprintContractBT W names (Proof.Core.string_type (Proof.Core.body fs)) := by
  have hlist := stringList_of_coreBT ih
  have hconv := convNamed_of_coreBT ih
  intro check self s out h G Δ e hinv ha hu bound prefixes
  have hb : (CVal.str e).Below Δ.depth := trivial
  dsimp only [Proof.Core.string_type, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨r, hk, h⟩ := bind_eq_ok h
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
  | Ok n =>
    have hkn := (knownConstant_of_worldBT W names) self view self.known.string _ n G Δ hv hk hinv
    have hkn' : W.Known W.known.string n := by simpa only [hinv.world.known] using hkn
    obtain ⟨levels, he, h⟩ := bind_eq_ok h
    have hempty : levels.val = [] := by
      simp only [lift, Array.to_slice, Std.Array.empty] at he
      cases Result.ok_injective he
      rfl
    obtain ⟨⟨string, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hnamed self n levels string en1 G Δ hc1 hempty hinv (hinv.world.declaredName hkn'.2)
    obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 string rfl
    have hnamedT := hatT.here hi1.current trivial
    have withinT := hT.independentPrefix hi1.handles (LocalOrigin.refines_independentBT Δ1 huT) bound
    have foot1 := (NeedsBE.namedFootprint_spec self n levels string en1 hc1).mono (Nat.zero_le bound)
    have namedResult : ∀ {G' Δ' en}, Inv W G' Δ' names en →
        StoreExtends (Rd.ofEngine names en1) (Rd.ofEngine names en) → LocalFootprint bound self en →
        PrefixPost W names bound self (.Ok string, en) := by
      intro G' Δ' en ready growth foot
      exact ⟨foot, ready.prefixes, fun r hr => by cases hr; exact ⟨T, hT.mono growth, withinT⟩⟩
    have hoT : G1.handles.val string = .independent := LocalOrigin.refines_independentBT Δ1 huT
    cases check with
    | false =>
      cases Result.ok_injective h
      exact namedResult hi1 (.refl _) foot1
    | true =>
      obtain ⟨view1, hv1, h⟩ := bind_eq_ok h
      obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
      have ha1 := ha.mono hs1.toStoreExtends
      cases ha1 with
      | str hstr =>
        obtain ⟨view', hv', hval⟩ := engine_view_val hstr
        have he := Result.ok_injective (hv1.symm.trans hv')
        subst view1
        have he := Result.ok_injective (hslot.symm.trans hval)
        subst slot
        obtain ⟨cached, hc, h⟩ := bind_eq_ok h
        cases cached with
        | true =>
          cases Result.ok_injective h
          obtain ⟨t, ht⟩ := contains_stringBT hc
          obtain ⟨n', hn', hev⟩ := hi1.cache.stringTypes e en1.scope t ht
          have he : n' = n := Option.some.inj (hn'.1.symm.trans hkn'.1)
          subst n'
          obtain ⟨ps, hps, hev⟩ := hev T hnamedT
          have hp : ps = Δ1.params := by
            rw [← hi1.frame.scope, hi1.scope.1] at hps
            exact Option.some.inj hps.symm
          subst ps
          exact namedResult hi1 (.refl _) foot1
        | false =>
          obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
          obtain ⟨foot2, prefixes2, _⟩ := ih.string_list_footprint true en1 s _ hc2 G1 Δ1 (.str e) hi1 (ha.mono hs1.toStoreExtends) trivial
            (by change (G1.handles.val s).Allows Δ1; rw [hg1.valBT ha]; exact hf1.usable hu)
            bound hi1.prefixes trivial
          obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hlist en1 s _ hc2 G1 Δ1 e hi1 (ha.mono hs1.toStoreExtends)
            (by change (G1.handles.val s).Allows Δ1; rw [hg1.valBT ha]; exact LocalOrigin.allows_frameBT hu hf1)
          have hg02 := hg1.trans hg2 hs1
          have hf02 := hf1.trans hf2
          have hs02 := hs1.trans hs2
          cases r2 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨foot1.trans foot2, prefixes2, fun _ h => by cases h⟩
          | Ok list =>
            obtain ⟨L, hL, hscL, huL, hatL⟩ := hq2 list rfl
            obtain ⟨str, hnode, _⟩ := hatL.here hi2.current trivial
            have hatL' : AtOrigin G2 .independent Δ2 fun Δ'' =>
                Derives W Δ'' (.strList true (alloc.sync.Arc.deref str).toList L) := by
              intro Δ'' hc ho hp hs
              obtain ⟨str', hn, hd⟩ := hatL Δ'' hc ho hp hs
              rw [hnode] at hn
              cases Option.some.inj hn
              exact hd
            have hoL := LocalOrigin.refines_independentBT Δ2 huL
            obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
            obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := (stringParts_of_worldBT W names) en2 _ hc3 G2 Δ2 hi2
            have same3 := (string_parts_spec hi2.world hc3).1
            have foot3 : LocalFootprint bound en2 en3 := .of_eq (congrArg (fun en => en.s.local_ids.contents) same3)
            have hg03 := hg02.trans hg3 hs02
            have hf03 := hf02.trans hf3
            have hs03 := hs02.trans hs3
            cases r3 with
            | Err err =>
              cases Result.ok_injective h
              exact ⟨(foot1.trans foot2).trans foot3, hi3.prefixes, fun _ h => by cases h⟩
            | Ok parts =>
              have hkol := hq3 parts rfl
              obtain ⟨levels1, he, h⟩ := bind_eq_ok h
              have hempty1 : levels1.val = [] := by
                simp only [lift, Array.to_slice, Std.Array.empty] at he
                cases Result.ok_injective he
                rfl
              obtain ⟨⟨oflist, en4⟩, hc4, h⟩ := bind_eq_ok h
              have foot4 := (NeedsBE.namedFootprint_spec en3 parts.2.2.2.2 levels1 oflist en4 hc4).mono (Nat.zero_le bound)
              obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := hnamed en3 parts.2.2.2.2 levels1 oflist en4 G3 Δ3 hc4 hempty1 hi3
                (hi3.world.declaredName hkol.2)
              obtain ⟨OL, hOL, hscOL, huOL, hatOL⟩ := hq4 oflist rfl
              have hnOL := hatOL.here hi4.current trivial
              have hoOL := LocalOrigin.refines_independentBT Δ4 huOL
              have hg04 := hg03.trans hg4 hs03
              have hf04 := hf03.trans hf4
              have hs04 := hs03.trans hs4
              obtain ⟨⟨r5, en5⟩, hc5, h⟩ := bind_eq_ok h
              obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := ih.apply en4 oflist list _ hc5 G4 Δ4 OL L hi4
                hOL (hL.mono (hs3.trans hs4)) (hscOL _ trivial) (hscL _ trivial)
                (huOL _ trivial) (by change (G4.handles.val list).Allows Δ4; rw [hg4.valBT (hL.mono hs3), hg3.valBT hL, hoL]; trivial)
              obtain ⟨foot5, prefixes5, _⟩ := ih.apply_footprint en4 oflist list _ hc5 G4 Δ4 OL L hi4
                hOL (hL.mono (hs3.trans hs4)) (hscOL _ trivial) (hscL _ trivial)
                (huOL _ trivial) (by change (G4.handles.val list).Allows Δ4; rw [hg4.valBT (hL.mono hs3), hg3.valBT hL, hoL]; trivial)
                bound hi4.prefixes (hOL.independentPrefix hi4.handles hoOL bound)
                (hL.independentPrefix hi2.handles hoL bound)
              have hopair : G4.pairOrigin oflist list = .independent := by
                unfold Ghost.pairOrigin
                rw [hoOL, hg4.valBT (hL.mono hs3), hg3.valBT hL, hoL]
                rfl
              have hg05 := hg04.trans hg5 hs04
              have hf05 := hf04.trans hf5
              have hs05 := hs04.trans hs5
              cases r5 with
              | Err err =>
                cases Result.ok_injective h
                exact ⟨(((foot1.trans foot2).trans foot3).trans foot4).trans foot5, prefixes5, fun _ h => by cases h⟩
              | Ok ctor =>
                obtain ⟨C, hC, hscC, huC, hatC⟩ := hq5 ctor rfl
                rw [hopair] at huC hatC
                have hoC := LocalOrigin.refines_independentBT Δ5 huC
                obtain ⟨⟨r6, en6⟩, hc6, h⟩ := bind_eq_ok h
                obtain ⟨G6, Δ6, hg6, hf6, hi6, hs6, hq6⟩ := (ih.checked_type.exact) en5 ctor _ hc6 G5 Δ5 C hi5 hC
                  (hscC _ ⟨hscOL _ trivial, hscL _ trivial⟩) (huC _ trivial)
                obtain ⟨foot6, prefixes6, _⟩ := checked en5 ctor _ hc6 G5 Δ5 C hi5 hC
                  (hscC _ ⟨hscOL _ trivial, hscL _ trivial⟩) (huC _ trivial) bound prefixes5
                  (hC.independentPrefix hi5.handles hoC bound)
                have hg06 := hg05.trans hg6 hs05
                have hf06 := hf05.trans hf6
                have hs06 := hs05.trans hs6
                cases r6 with
                | Err err =>
                  cases Result.ok_injective h
                  exact ⟨((((foot1.trans foot2).trans foot3).trans foot4).trans foot5).trans foot6, prefixes6, fun _ h => by cases h⟩
                | Ok actual =>
                  obtain ⟨A, hA, hscA, huA, hatA⟩ := hq6 actual rfl
                  rw [hoC] at huA hatA
                  have hoA := LocalOrigin.refines_independentBT Δ6 huA
                  obtain ⟨⟨r7, en7⟩, hc7, h⟩ := bind_eq_ok h
                  have hT6 := hT.mono (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))).toStoreExtends
                  have hoT6 : G6.handles.val string = .independent := by
                    rw [(hg2.trans (hg3.trans (hg4.trans (hg5.trans hg6 hs5) hs4) hs3) hs2).valBT hT, hoT]
                  obtain ⟨G7, Δ7, hg7, hf7, hi7, hs7, hq7⟩ := hconv en6 actual string _ hc7 G6 Δ6 A T n hi6 hA hT6 hnamedT
                    (hscA _ (hscC _ ⟨hscOL _ trivial, hscL _ trivial⟩)) (hscT _ trivial)
                    (huA _ trivial) (by change (G6.handles.val string).Allows Δ6; rw [hoT6]; trivial)
                  obtain ⟨foot7, prefixes7⟩ := conv en6 actual string _ hc7 G6 Δ6 A T hi6 hA hT6
                    (hscA _ (hscC _ ⟨hscOL _ trivial, hscL _ trivial⟩)) (hscT _ trivial)
                    (huA _ trivial) (by change (G6.handles.val string).Allows Δ6; rw [hoT6]; trivial)
                    bound prefixes6 (hA.independentPrefix hi6.handles hoA bound) withinT
                  have foot07 := (((((foot1.trans foot2).trans foot3).trans foot4).trans foot5).trans foot6).trans foot7
                  have hopair6 : G6.pairOrigin actual string = .independent := by
                    unfold Ghost.pairOrigin; rw [hoA, hoT6]; rfl
                  have hg07 := hg06.trans hg7 hs06
                  have hf07 := hf06.trans hf7
                  have hs07 := hs06.trans hs7
                  cases r7 with
                  | Err err =>
                    cases Result.ok_injective h
                    exact ⟨foot07, prefixes7, fun _ h => by cases h⟩
                  | Ok answer =>
                    cases answer with
                    | false =>
                      obtain ⟨err, _, h⟩ := bind_eq_ok h
                      cases Result.ok_injective h
                      exact ⟨foot07, prefixes7, fun _ h => by cases h⟩
                    | true =>
                      have hatConv := hq7 true rfl rfl
                      rw [hopair6] at hatConv
                      have hatFull : ∀ τ, W.Named n [] τ → AtOrigin G7 .independent Δ7
                          fun Δ'' => Derives W Δ'' (.stringType .full (.str e) τ) := by
                        intro τ hnτ Δ'' hc _ hp hs
                        have hls := ((((hatL'.grow hg3.locals).grow hg4.locals).grow hg5.locals).grow hg6.locals).grow hg7.locals
                        have hls := hls.frameBT (hf3.trans (hf4.trans (hf5.trans (hf6.trans hf7))))
                        have hd := hls Δ'' hc trivial hp hs
                        have happ := ((hatC.grow hg6.locals).grow hg7.locals).frameBT (hf6.trans hf7)
                        have hvt := (hatA.grow hg7.locals).frameBT hf7
                        obtain ⟨dir, hf, hr⟩ := ConvD.oriented (hatConv Δ'' hc trivial hp hs)
                        exact .stringFull (dir := dir) hkn' hnτ hnode hd hkol hnOL (happ Δ'' hc trivial hp hs)
                          (hvt Δ'' hc trivial hp hs) hf hr hnamedT
                      obtain ⟨⟨old, string_types⟩, hc8, h⟩ := bind_eq_ok h
                      cases Result.ok_injective h
                      have hi8 : Inv W G7 Δ7 names { en7 with s := { en7.s with string_types } } := by
                        apply hi7.setStringTypesBT string_types
                        intro e' sc t' he
                        rw [Terms.map_insert_contents string_key_eqBT hc8] at he
                        by_cases hk : (e', sc) = (e, en7.scope)
                        · obtain ⟨he', hsc⟩ := Prod.mk.inj hk
                          subst e' sc
                          exact ⟨n, hkn', fun τ hnτ => ⟨Δ7.params,
                            by simpa only [← hi7.frame.scope] using hi7.scope.1,
                            fun Δ'' hc hp hs _ => hatFull τ hnτ Δ'' hc trivial hp (hs.trans hi7.frame.scope.symm)⟩⟩
                        · rw [Kernel.Model.FiniteMap.lookup_put_other _ _ _ _ hk] at he
                          exact hi7.cache.stringTypes _ _ _ he
                      have hs8 := stringTypes_store_extendsBT (Rd.ofEngine names en7) string_types
                      exact namedResult hi8 ((hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans hs7))))).toStoreExtends.trans hs8) foot07

end Kernel.Proof.Nbe
