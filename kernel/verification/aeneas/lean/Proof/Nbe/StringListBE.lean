import Proof.Nbe.StringLoopBE
import Proof.Terms.EvalConstruction

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000000000000

/-- String-list construction names the five checked constructors and builds the literal's exact Unicode list. -/
theorem string_list_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hnamed : NeedsBE.NamedSpec W names)
    (hiterator : NeedsBE.StringIteratorSpec) :
    Contract.string_list W names (Proof.Core.body fs) := by
  intro check self s out h G Δ original hinv hreading hb hu
  dsimp only [Proof.Core.string_list, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨value, hval, h⟩ := bind_eq_ok h
  have hslot := view_val_slot (names := names) hv hval
  cases value <;> try simp at h
  rename_i e
  have ha : original = .str e := by
    cases hreading <;> simp_all
  subst original
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hW := hinv.world.terms view e node hv hnode
  obtain ⟨node1, hclone, h⟩ := bind_eq_ok h
  rw [Terms.clone_node] at hclone
  cases Result.ok_injective hclone
  cases node with
  | Str text =>
    obtain ⟨⟨parts, self1⟩, hparts, h⟩ := bind_eq_ok h
    obtain ⟨hself1, hknown⟩ := string_parts_spec hinv.world hparts
    change self1 = self at hself1
    subst self1
    cases parts with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, fun _ h => by cases h⟩
    | Ok parts =>
      obtain ⟨ch, ni, co, cn, ol⟩ := parts
      obtain ⟨hch, hni, hco, hcn, hol⟩ := hknown _ _ _ _ _ rfl
      let o : LocalOrigin := .independent
      obtain ⟨empty, hempty, h⟩ := bind_eq_ok h
      have he : empty.val = [] := by
        cases Result.ok_injective hempty
        rfl
      obtain ⟨⟨char_ty, self2⟩, hnamed2, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, hq2⟩ :=
        named_closed (o := o) hnamed hinv (hinv.world.declaredName hch.2) (by rw [he]; exact .nil) hnamed2
      obtain ⟨ch2, hnch⟩ := hq2 char_ty rfl
      obtain ⟨zero1, hzero1, h⟩ := bind_eq_ok h
      have hz1 : zero1.val = [0#u32] := by cases Result.ok_injective hzero1; rfl
      obtain ⟨⟨nil1, self3⟩, hnamed3, h⟩ := bind_eq_ok h
      obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, hq3⟩ :=
        named_closed (o := o) hnamed hinv2 (hinv2.world.declaredName hni.2) (by rw [hz1]; exact .cons (NeedsBE.zeroLevel_spec W names hinv2) .nil) hnamed3
      obtain ⟨ni3, hnni⟩ := hq3 nil1 rfl
      have hg03 := hg2.trans hg3 hs2
      have hf03 := hf2.trans hf3
      have hs03 := hs2.trans hs3
      obtain ⟨zero2, hzero2, h⟩ := bind_eq_ok h
      have hz2 : zero2.val = [0#u32] := by cases Result.ok_injective hzero2; rfl
      obtain ⟨⟨cons1, self4⟩, hnamed4, h⟩ := bind_eq_ok h
      obtain ⟨G4, Δ4, hg4, hf4, hinv4, hs4, hq4⟩ :=
        named_closed (o := o) hnamed hinv3 (hinv3.world.declaredName hco.2) (by rw [hz2]; exact .cons (NeedsBE.zeroLevel_spec W names hinv3) .nil) hnamed4
      obtain ⟨co4, hnco⟩ := hq4 cons1 rfl
      have hg04 := hg03.trans hg4 hs03
      have hf04 := hf03.trans hf4
      have hs04 := hs03.trans hs4
      obtain ⟨empty1, hempty1, h⟩ := bind_eq_ok h
      have he1 : empty1.val = [] := by cases Result.ok_injective hempty1; rfl
      obtain ⟨⟨of_nat1, self5⟩, hnamed5, h⟩ := bind_eq_ok h
      obtain ⟨G5, Δ5, hg5, hf5, hinv5, hs5, hq5⟩ :=
        named_closed (o := o) hnamed hinv4 (hinv4.world.declaredName hcn.2) (by rw [he1]; exact .nil) hnamed5
      obtain ⟨cn5, hncn⟩ := hq5 of_nat1 rfl
      have hg05 := hg04.trans hg5 hs04
      have hf05 := hf04.trans hf5
      have hs05 := hs04.trans hs5
      let ch5 := ch2.grow ((hg3.trans hg4 hs3).trans hg5 (hs3.trans hs4)) ((hs3.trans hs4).trans hs5).toStoreExtends
      let ni5 := ni3.grow (hg4.trans hg5 hs4) (hs4.trans hs5).toStoreExtends
      let co5 := co4.grow hg5 hs5.toStoreExtends
      obtain ⟨⟨r6, self6⟩, happ6, h⟩ := bind_eq_ok h
      obtain ⟨G6, Δ6, hg6, hf6, hinv6, hs6, hq6⟩ :=
        closed_apply ih hinv5 ni5 ch5 True.intro happ6
      have hg06 := hg05.trans hg6 hs05
      have hf06 := hf05.trans hf6
      have hs06 := hs05.trans hs6
      cases r6 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G6, Δ6, hg06, hf06, hinv6, hs06, fun _ h => by cases h⟩
      | Ok li =>
        obtain ⟨li6, hat6⟩ := hq6 li rfl
        obtain ⟨prepared, hprepared, h⟩ := bind_eq_ok h
        have after_check : ∀ G7 Δ7 self7 (hg67 : GhostExtends G6 G7 (Rd.ofEngine names self6))
            (hf67 : FrameGrows Δ6 Δ7) (hs67 : EngineExtends G6 G7 (Rd.ofEngine names self6) (Rd.ofEngine names self7)),
            Inv W G7 Δ7 names self7 →
            AtOrigin G7 o Δ7 (fun Δ'' => Derives W Δ'' (.strList check [] li6.code)) →
            prepared = Sum.inl self7 →
            EnginePost W names G Δ self out (fun Δ' G' => ValOut (CVal.str e).Below o
              (fun Δ'' b => StringListRel W check Δ'' (.str e) b) Δ' G') := by
          intro G7 Δ7 self7 hg67 hf67 hs67 hinv7 hbuilt hprep
          subst prepared
          have hg07 := hg06.trans hg67 hs06
          have hf07 := hf06.trans hf67
          have hs07 := hs06.trans hs67
          let ch7 := ch5.grow (hg6.trans hg67 hs6) (hs6.trans hs67).toStoreExtends
          let co7 := co5.grow (hg6.trans hg67 hs6) (hs6.trans hs67).toStoreExtends
          let cn7 := cn5.grow (hg6.trans hg67 hs6) (hs6.trans hs67).toStoreExtends
          obtain ⟨⟨r8, self8⟩, happ8, h⟩ := bind_eq_ok h
          obtain ⟨G8, Δ8, hg8, hf8, hinv8, hs8, hq8⟩ :=
            closed_apply ih hinv7 co7 ch7 True.intro happ8
          have hg08 := hg07.trans hg8 hs07
          have hf08 := hf07.trans hf8
          have hs08 := hs07.trans hs8
          cases r8 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨G8, Δ8, hg08, hf08, hinv8, hs08, fun _ h => by cases h⟩
          | Ok cons2 =>
            obtain ⟨co8, hat8⟩ := hq8 cons2 rfl
            obtain ⟨string, hstring, h⟩ := bind_eq_ok h
            obtain ⟨str, hstr, h⟩ := bind_eq_ok h
            obtain ⟨chars, hchars, h⟩ := bind_eq_ok h
            obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
            have hiterRead := hiterator text str string chars iter hstring hstr hchars hiter
            obtain ⟨loopout, hloop, h⟩ := bind_eq_ok h
            have hout : out = stringLoopResult loopout := by
              cases loopout <;> exact (Result.ok_injective h).symm
            rw [hout]
            let state : StringBuildState W check G8 Δ8 (Rd.ofEngine names self8) o
                char_ty cons1 of_nat1 li cons2 [] :=
              ⟨ch, co, cn, hch, hco, hcn, ch7.grow hg8 hs8, co7.grow hg8 hs8,
                cn7.grow hg8 hs8, li6.grow (hg67.trans hg8 hs67) (hs67.trans hs8), co8,
                hnch, hnco, hncn, hat8, fun Δ'' hc ho hp hs =>
                  (hbuilt.grow hg8.locals) Δ'' hc ho (hp.trans hf8.extends_.params) (hs.trans hf8.scope)⟩
            obtain ⟨G9, Δ9, hg9, hf9, hinv9, hs9, hq9⟩ :=
              ih.string_list_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loopout
                hloop G8 Δ8 o _ [] hinv8 True.intro hiterRead state
            refine ⟨G9, Δ9, hg08.trans hg9 hs08, hf08.trans hf9, hinv9, hs08.trans hs9, fun v hv => ?_⟩
            obtain ⟨hr, hat⟩ := hq9 v hv
            refine ⟨hr.code, hr.reads, fun k _ => hr.closed k, hr.origin, ?_⟩
            intro Δ'' hc ho hp hs
            refine ⟨e, text, rfl, hW, ?_⟩
            simpa only [List.reverse_reverse, List.append_nil] using hat Δ'' hc ho hp hs
        have base : ∀ G7 Δ7 (self7 : nbe.Engine) (hg67 : GhostExtends G6 G7 (Rd.ofEngine names self6))
            (hf67 : FrameGrows Δ6 Δ7) T,
            (check = true → AtOrigin G7 o Δ7 (fun Δ'' => VTypeD W Δ'' .full li6.code T)) →
            AtOrigin G7 o Δ7 (fun Δ'' => Derives W Δ'' (.strList check [] li6.code)) := by
          intro G7 Δ7 self7 hg67 hf67 T htype Δ'' hc ho hp hs
          exact .strNil hch hni hco hcn hol hnch hnni
            ((hat6.grow hg67.locals) Δ'' hc ho (hp.trans hf67.extends_.params) (hs.trans hf67.scope))
            (fun ht => htype ht Δ'' hc ho hp hs)
        split at hprepared
        · obtain ⟨⟨r7, self7⟩, hcheck, hprepared⟩ := bind_eq_ok hprepared
          obtain ⟨G7, Δ7, hg7, hf7, hinv7, hs7, hq7⟩ :=
            (ih.checked_type.exact) self6 li _ hcheck G6 Δ6 li6.code hinv6 li6.reads (li6.closed _)
              (li6.origin _ True.intro)
          cases r7 with
          | Err err =>
            cases Result.ok_injective hprepared
            cases Result.ok_injective h
            exact ⟨G7, Δ7, hg06.trans hg7 hs06, hf06.trans hf7, hinv7, hs06.trans hs7,
              fun _ h => by cases h⟩
          | Ok ty =>
            obtain ⟨T, hT, hscT, huT, hatT⟩ := hq7 ty rfl
            exact after_check G7 Δ7 self7 hg7 hf7 hs7 hinv7
              (base G7 Δ7 self7 hg7 hf7 T (fun _ => hatT.restrict li6.origin))
              (Result.ok_injective hprepared).symm
        · rename_i hfalse
          exact after_check G6 Δ6 self6 (.refl _ _) (.refl _) (.refl _) hinv6
            (base G6 Δ6 self6 (.refl _ _) (.refl _) .unused (by
              intro ht
              exact (hfalse ht).elim)) (Result.ok_injective hprepared).symm
  | _ => simp at h

end Kernel.Proof.Nbe
