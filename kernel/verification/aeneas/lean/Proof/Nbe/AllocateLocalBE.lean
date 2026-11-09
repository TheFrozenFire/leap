import Proof.Nbe.RegisterLocalBE
import Proof.Nbe.LocalPrefixAllocBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Joint allocation of a local's head, metadata and context-keyed identity preserves the invariant. -/
theorem allocate_local {W G Δ names self self2} (h : Inv W G Δ names self)
    (i ty : U32) (value : Option U32) (typeVal idLocal v : U32)
    (locals : alloc.vec.Vec nbe.LocalInfo)
    (table : std.collections.hash.map.HashMap (U32 × U32 × U32 × Option U32) nbe.V
      rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hn : Δ.locals i.val = none) (ht : self.locals.val[i.val]? = some (ty, value))
    (a : CVal) (ha : ReadsVal (Rd.ofEngine names self) typeVal a) (hclosed : Closed a)
    (hap : a.LocalPrefix W i.val) (hvp : ∀ e, value = some e → TermScoped W i.val e)
    (href : (G.handles.val typeVal).Refines (.dependent Δ.context))
    (hev : EvalD W Δ (.mk id []) ty a)
    (hid : nbe.id (alloc.vec.Vec.len self.s.locals) = ok idLocal)
    (hpush : nbe.Engine.push self (.Neutral (.Local idLocal) 0#u32) = ok (v, self2))
    (hlpush : alloc.vec.Vec.push self2.s.locals ⟨i, typeVal, value, v⟩ = ok locals)
    (hput : table.contents = self2.s.local_ids.contents.put (self.s.context, i, ty, value) v) :
    EnginePost W names G Δ self (.Ok v, { self2 with s := { self2.s with locals := locals, local_ids := table } })
      (fun Δ' G' => ValOut (fun _ => True) (.dependent Δ.context)
        (fun Δ'' a => ∃ l, Δ''.locals i.val = some l ∧ a = l.code i.val) Δ' G') := by
  classical
  obtain ⟨hvlen, vals, hvals, rfl⟩ := push_structure hpush
  have hloc : locals.val = self.s.locals.val ++ [⟨i, typeVal, value, v⟩] := vec_push hlpush
  have hidval : idLocal.val = self.s.locals.val.length := id_val hid
  have hold : ∀ (j : Nat) info, self.s.locals.val[j]? = some info → locals.val[j]? = some info := by
    intro j info hi
    rw [hloc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  have hinfo : locals.val[idLocal.val]? = some ⟨i, typeVal, value, v⟩ := by simp [hloc, hidval]
  have hpre := h.prefixes.appendLocal locals ⟨i, typeVal, value, v⟩ hloc a ha hclosed hap hvp
  have rootValues : ∀ e, value = some e → (W.node e).isSome :=
    (h.termRoots.declarations i.val ty value (h.frame.termLocals.symm ▸ ht)).2
  have hinv0 := h.appendLocals locals hold hpre (by
    intro j info raw e he
    rw [hloc] at raw
    by_cases old : j < self.s.locals.val.length
    · rw [List.getElem?_append_left old] at raw
      exact h.termRoots.locals j info raw e he
    · rw [List.getElem?_append_right (by omega)] at raw
      have atEnd : j = self.s.locals.val.length := by
        have := (List.getElem?_eq_some_iff.mp raw).1
        simp only [List.length_singleton] at this
        omega
      rw [atEnd, Nat.sub_self] at raw
      cases Option.some.inj raw
      exact rootValues e he)
  have hs0 := StoreExtends.appendLocals (Rd.ofEngine names self) locals hold
  have holdv : ∀ (j : Nat) slot, self.s.vals.val[j]? = some slot → vals.val[j]? = some slot := by
    intro j slot hj
    rw [hvals, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  have hsp := StoreExtends.appendVals
    (Rd.ofEngine names { self with s := { self.s with locals := locals } }) vals holdv
  have hne : typeVal ≠ v := by
    intro heq
    obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.mp ha.isSome
    obtain ⟨slot, hs, _⟩ := Option.map_eq_some_iff.mp hnode
    have hb := (List.getElem?_eq_some_iff.mp hs).1
    change typeVal.val < self.s.vals.val.length at hb
    rw [heq, hvlen] at hb
    omega
  have hparts : SlotOrigins W (G.withVal v (.dependent Δ.context)).handles
      (Rd.ofEngine names { self with s := { self.s with locals := locals, vals := vals } })
      v (.Neutral (.Local idLocal) 0#u32) := by
    refine ⟨h.store.emptySpine, ?_, ⟨⟨i, typeVal, value, v⟩, hinfo, ?_, ?_, ?_, ?_⟩⟩
    · simp only [Ghost.withVal, Function.update_self]
      rw [h.handles.empty]
      exact LocalOrigin.Refines.independent _
    · exact (hs0.trans hsp).isSome_val ha.isSome
    · simpa [Ghost.withVal, Function.update_of_ne hne] using href
    · simp [Rd.slotVal, hvals, hvlen]
    · exact LocalOrigin.Refines.refl _
  obtain ⟨hinv1, hg1, hs1, hslot⟩ := hinv0.push (push_appendLocals hpush locals)
    (.dependent Δ.context) hparts (by intro n l c sp hc; cases hc) trivial
    (by intro e he; cases he) (by
      intro lid sp he
      cases he
      constructor
      · intro he; cases he
      · refine ⟨_, hinfo, ?_⟩
        rw [h.frame.termLocals]
        exact (List.getElem?_eq_some_iff.mp ht).1) trivial
  let localCode : LocalCode := ⟨idLocal.val, a, value⟩
  have hr : ReadsVal
      (Rd.ofEngine names { self with s := { self.s with locals := locals, vals := vals } }) v
      (localCode.code i.val) :=
    .neutral hslot (.loc (info := ⟨i, typeVal, value, v⟩) hinfo (ha.mono (hs0.trans hs1))) .nil
  have hnew := hinv1.registerLocal i ty value localCode v table hput hn ht
    ⟨⟨i, typeVal, value, v⟩, hinfo, rfl, rfl, ha.mono (hs0.trans hs1)⟩ rfl hev (hclosed 0) hr
    (by simp [Ghost.withVal])
  have hgl := Ghost.withLocal_grows (l := localCode) hinv1.current hn
  have hg2 : GhostExtends (G.withVal v (.dependent Δ.context))
      ((G.withVal v (.dependent Δ.context)).withLocal Δ.context i.val localCode)
      (Rd.ofEngine names { self with s := { self.s with locals := locals, vals := vals } }) :=
    ⟨fun _ _ h => h, hgl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hs2 := StoreExtends.localIdTable
    (Rd.ofEngine names { self with s := { self.s with locals := locals, vals := vals } }) table
  refine ⟨_, Δ.withLocal i.val localCode, (hg1.trans hg2 hs1).restrict hs0,
    FrameGrows.withLocal hn, hnew, (hs0.trans (hs1.trans hs2)).issued (by
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro c j declaration present
        by_cases active : c = Δ.context
        · exact .inr (active.trans h.frame.context)
        · left
          simpa only [Ghost.withLocal, Ghost.withVal, Function.update_of_ne active] using present
      · exact (EvaluatorIssuance.push (G := G) (o := .dependent Δ.context) hpush
          (fun c equal => by cases equal; exact h.frame.context)).values
      · intro c j keyTy keyValue handle present
        change Model.FiniteMap.lookup table.contents (c, j, keyTy, keyValue) = some handle at present
        rw [hput] at present
        by_cases active : c = self.s.context
        · exact .inr active
        · left
          have different : (c, j, keyTy, keyValue) ≠ (self.s.context, i, ty, value) := by
            intro equal
            exact active (congrArg Prod.fst equal)
          rw [Model.FiniteMap.lookup_put_other _ _ _ _ different] at present
          exact present), fun w hw => ?_⟩
  cases hw
  refine ⟨localCode.code i.val, hr.mono hs2, fun k _ => ⟨hclosed k, trivial⟩, ?_, ?_⟩
  · simp only [Ghost.withLocal, Ghost.withVal, Function.update_self]
    exact LocalOrigin.Refines.refl _
  · intro Δ'' hc ho hp hs
    refine ⟨localCode, ?_, rfl⟩
    rw [hc]
    have hc' : Δ''.context = Δ.context := ho
    simp [Ghost.withLocal, hc']

end Kernel.Proof.Nbe
