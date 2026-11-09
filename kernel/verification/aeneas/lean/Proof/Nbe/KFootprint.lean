import Proof.Nbe.ReductionK
import Proof.Nbe.FamilyFootprint
import Proof.Nbe.NativeFootprint
import Proof.Nbe.PrefixOrigin
import Proof.Nbe.ReductionStep
import Proof.Nbe.StructuralNames

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- K-constructor selection preserves the prefix of its major premise. -/
def KFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ induct params self major out, Proof.Core.k_constructor fs self induct params major = ok out →
    ∀ G Δ m, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) major m →
      m.Below Δ.depth → G.UsableVal Δ major → ∀ n,
      StorePrefixInv W (Rd.ofEngine names self) → m.LocalPrefix W n →
      StepFootprintPost W names n self out

private theorem argsIn_mem_right {R G key o vs codes a}
    (reads : ArgsIn R G key o vs codes) (member : a ∈ codes) :
    ∃ v, v ∈ vs ∧ ReadsVal R v a ∧ ScopedBy key a ∧ (G.handles.val v).Refines o := by
  induction reads with
  | nil => simp at member
  | @cons v b vs codes head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨v, by simp, head⟩
    · obtain ⟨w, hw, rest⟩ := ih member
      exact ⟨w, List.mem_cons_of_mem _ hw, rest⟩

private theorem argsIn_mem_left {R G key o vs codes v}
    (reads : ArgsIn R G key o vs codes) (member : v ∈ vs) :
    ∃ a, a ∈ codes ∧ ReadsVal R v a ∧ ScopedBy key a ∧ (G.handles.val v).Refines o := by
  induction reads with
  | nil => simp at member
  | @cons w a vs codes head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨a, by simp, head⟩
    · obtain ⟨b, hb, rest⟩ := ih member
      exact ⟨b, List.mem_cons_of_mem _ hb, rest⟩

private theorem constant_local_ids {self self' : nbe.Engine} {n l v}
    (h : nbe.Engine.constant self n l = ok (v, self')) : self'.s.local_ids = self.s.local_ids := by
  unfold nbe.Engine.constant at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨hit, _, h⟩ := bind_eq_ok h
  cases hit with
  | some cached => cases Result.ok_injective h; rfl
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, en⟩, hp, h⟩ := bind_eq_ok h
    have he : en.s.local_ids = self.s.local_ids := by
      obtain ⟨_, _, _, rfl⟩ := push_structure hp
      rfl
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact he
    · cases Result.ok_injective h
      exact he

/-- The K-constructor body constructs the first constructor forced by the major's type. -/
theorem k_constructor_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hconstant : NeedsBR.ConstantSpec W names) (hmany : NeedsBR.ApplyManySpec W names fs)
    (valueType : ValFootprintContract W names (Proof.Core.value_type fs))
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs)) :
    KFootprintContract W names (Proof.Core.body fs) := by
  intro induct params self major out h G Δ m hinv hm hbm hum bound prefixes bounded
  dsimp only [Proof.Core.k_constructor, Proof.Core.body] at h
  obtain ⟨⟨rt, en1⟩, ht, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
    (ih.value_type.exact) self major _ ht G Δ m hinv hm hbm hum
  obtain ⟨foot1, prefixes1, bounded1⟩ := valueType self major _ ht G Δ m hinv hm hbm hum bound prefixes bounded
  cases rt with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨foot1, prefixes1, fun _ hv => by cases hv⟩
  | Ok ty =>
    obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 ty rfl
    obtain ⟨T', hT', typeBounded⟩ := bounded1 ty rfl
    cases Reads.functional hT' hT
    dsimp! at h
    obtain ⟨⟨rw, en2⟩, hw, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
      ih.whnf en1 ty _ hw G1 Δ1 T hinv1 hT (hscT _ (hfg1.depth ▸ hbm))
        (huT _ (hfg1.usable hum))
    obtain ⟨foot2, prefixes2, bounded2⟩ := whnf en1 ty _ hw G1 Δ1 T hinv1 hT
      (hscT _ (hfg1.depth ▸ hbm)) (huT _ (hfg1.usable hum)) bound prefixes1 typeBounded
    have hg12 := hg1.trans hg2 hx1
    have hfg12 := hfg1.trans hfg2
    have hx12 := hx1.trans hx2
    cases rw with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
    | Ok tyw =>
      obtain ⟨TW, hTW, hscTW, huTW, hatTW⟩ := hq2 tyw rfl
      obtain ⟨TW', hTW', whnfBounded⟩ := bounded2 tyw rfl
      cases Reads.functional hTW' hTW
      dsimp! at h
      obtain ⟨x, hs⟩ := Option.isSome_iff_exists.mp hTW.isSome
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      cases Result.ok_injective hv
      obtain ⟨view', hv', hval⟩ := engine_view_val hs
      cases Result.ok_injective hv'
      simp only [hval, bind_ok] at h
      cases hxx : x <;> try simp only [hxx] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
      rename_i head sp
      cases hhead : head <;> try simp only [hhead] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
      rename_i i ls cls
      have hslot : (Rd.ofEngine names en2).slotVal tyw = some (.Neutral (.Const i ls cls) sp) := by
        rw [hs, hxx, hhead]
      obtain ⟨_, es, rfl, hh, hsp⟩ := reads_neutral hslot hTW
      cases hh with
      | const hnm hus =>
        split at h
        · cases Result.ok_injective h
          exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
        · rename_i heq
          have heq : i = induct := UScalar.eq_of_val_eq (by simpa using heq)
          subst i
          obtain ⟨bp, hp, h⟩ := bind_eq_ok h
          split at h
          · cases Result.ok_injective h
            exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
          · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
            simp only [lift, bind_ok] at h
            split at h
            · cases Result.ok_injective h
              exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
            · obtain ⟨rd, hd, h⟩ := bind_eq_ok h
              cases rd with
              | Err err =>
                dsimp! at h
                cases Result.ok_injective h
                exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
              | Ok decl =>
                obtain ⟨di, hdi, hread⟩ := hinv2.world.declRead hd
                cases hkind : decl.kind <;> simp only [hkind] at h
                all_goals try
                  cases Result.ok_injective h
                  exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
                rename_i inp ini ctors recursive reflexive nested all
                obtain ⟨first, hfirst, h⟩ := bind_eq_ok h
                cases first with
                | none =>
                  dsimp! at h
                  cases Result.ok_injective h
                  exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
                | some ctor =>
                  have hctor : ctors.val.head? = some ctor := by
                    simpa [core.slice.Slice.first, alloc.vec.Vec.deref, alloc.vec.Vec.val] using
                      Result.ok_injective hfirst
                  dsimp! at h
                  obtain ⟨⟨c, en3⟩, hc, h⟩ := bind_eq_ok h
                  obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
                    hconstant en2 ctor ls _ hc G2 Δ2 _ hinv2 (hinv2.world.ctorName (view_decl_lookup hd) hkind (List.mem_of_head? hctor)) hus
                  obtain ⟨CC, hCC, hscCC, huCC, hatCC⟩ := hq3 c rfl
                  have hnamed := hatCC.here hinv3.current trivial
                  have foot3 : LocalFootprint bound en2 en3 := (.of_eq (congrArg (·.contents) (constant_local_ids hc)))
                  have constBounded := hCC.independentPrefix hinv3.handles huCC.eq_independent bound
                  dsimp! at h
                  obtain ⟨view3, hv3, h⟩ := bind_eq_ok h
                  cases Result.ok_injective hv3
                  obtain ⟨args, hargs, h⟩ := bind_eq_ok h
                  have huty : (G2.handles.val tyw).Refines (G.handles.val major) := by
                    exact huTW.trans huT
                  have hso : (G3.handles.spine sp).Refines (G.handles.val major) := by
                    apply ((hinv3.handles.slotVal (hx3.vals tyw _ hslot)).2.1).trans
                    rw [hg3.val_read hTW]
                    exact huty
                  have hbsp : ∀ k, m.Below k → CElim.BelowAll k es := fun k hk =>
                    (hscTW k (hscT k hk)).2
                  obtain ⟨codes, hes, hai⟩ := args_in_spec hinv3.handles (hsp.mono hx3) hso hbsp hargs
                  obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
                  obtain ⟨hbound, hpreeq⟩ := smallvec_prefix hpre
                  have hbound' : params.val ≤ codes.length := by rw [← hai.length_eq]; exact hbound
                  obtain ⟨⟨ra, en4⟩, happ, h⟩ := bind_eq_ok h
                  obtain ⟨G4, Δ4, hg4, hfg4, hinv4, hx4, hq4⟩ :=
                    hmany en3 c pre _ happ G3 Δ3 CC (codes.take params.val) m.Below
                      (G.handles.val major) hinv3 hCC (fun k _ => hscCC k trivial)
                      (huCC.trans (LocalOrigin.Refines.independent _))
                      (by rw [hpreeq]; exact List.forall₂_take _ hai)
                      (by rw [hfg3.depth, hfg12.depth]; exact hbm) (hfg3.usable (hfg12.usable hum))
                  have preReads := List.forall₂_take params.val hai
                  have argBounds := CElim.localPrefix_appElims.mp (hes ▸ whnfBounded.2)
                  obtain ⟨foot4, prefixes4, bounded4⟩ := ih.apply_many_footprint en3 c pre _ happ G3 Δ3 CC
                    (codes.take params.val) (G.handles.val major) hinv3 hCC
                    (by rw [hpreeq]; exact List.Forall₂.imp (fun _ _ h => h.1) preReads)
                    (hscCC _ trivial)
                    (fun a ha => by
                      obtain ⟨w, hw, hr, hb, hu⟩ := argsIn_mem_right preReads ha
                      exact hb _ (hfg3.depth ▸ hfg12.depth ▸ hbm))
                    (hfg3.usable (hfg12.usable hum)) (huCC.trans (.independent _))
                    (by
                      intro w hw
                      rw [hpreeq] at hw
                      obtain ⟨a, ha, hr, hb, hu⟩ := argsIn_mem_left preReads hw
                      exact hu)
                    bound hinv3.prefixes constBounded
                    (fun a ha => argBounds a (List.mem_of_mem_take ha))
                  have hg123 := hg12.trans hg3 hx12
                  have hx123 := hx12.trans hx3
                  have hfg123 := hfg12.trans hfg3
                  have hg1234 := hg123.trans hg4 hx123
                  have hx1234 := hx123.trans hx4
                  have hfg1234 := hfg123.trans hfg4
                  cases ra with
                  | Err err =>
                    dsimp! at h
                    cases Result.ok_injective h
                    exact ⟨((foot1.trans foot2).trans foot3).trans foot4, prefixes4, fun _ hv => by cases hv⟩
                  | Ok constructed =>
                    obtain ⟨C, hC, hscC, huC, hatC⟩ := hq4 constructed rfl
                    obtain ⟨C', hC', constructedBounded⟩ := bounded4 constructed rfl
                    cases Reads.functional hC' hC
                    dsimp! at h
                    obtain ⟨⟨rc, en5⟩, hct, h⟩ := bind_eq_ok h
                    obtain ⟨G5, Δ5, hg5, hfg5, hinv5, hx5, hq5⟩ :=
                      (ih.value_type.exact) en4 constructed _ hct G4 Δ4 C hinv4 hC
                        (hscC _ (hfg1234.depth ▸ hbm)) (huC _ (hfg1234.usable hum))
                    obtain ⟨foot5, prefixes5, bounded5⟩ := valueType en4 constructed _ hct G4 Δ4 C hinv4 hC
                      (hscC _ (hfg1234.depth ▸ hbm)) (huC _ (hfg1234.usable hum)) bound prefixes4 constructedBounded
                    have hg12345 := hg1234.trans hg5 hx1234
                    have hx12345 := hx1234.trans hx5
                    have hfg12345 := hfg1234.trans hfg5
                    cases rc with
                    | Err err =>
                      dsimp! at h
                      cases Result.ok_injective h
                      exact ⟨(((foot1.trans foot2).trans foot3).trans foot4).trans foot5, prefixes5, fun _ hv => by cases hv⟩
                    | Ok ct =>
                      obtain ⟨CT, hCT, hscCT, huCT, hatCT⟩ := hq5 ct rfl
                      obtain ⟨CT', hCT', ctorTypeBounded⟩ := bounded5 ct rfl
                      cases Reads.functional hCT' hCT
                      dsimp! at h
                      obtain ⟨⟨rcv, en6⟩, hcv, h⟩ := bind_eq_ok h
                      have hx2345 := ((hx3.trans hx4).trans hx5)
                      have hg2345 := (hg3.trans hg4 hx3).trans hg5 (hx3.trans hx4)
                      have hfg2345 := (hfg3.trans hfg4).trans hfg5
                      have huC5 : (G5.handles.val constructed).Refines (G.handles.val major) := by
                        rw [hg5.val_read hC]; exact huC
                      have huCT5 := huCT.trans huC
                      have huty5 : (G5.handles.val tyw).Refines (G.handles.val major) := by
                        rw [hg2345.val_read hTW]; exact huty
                      obtain ⟨G6, Δ6, hg6, hfg6, hinv6, hx6, hq6⟩ :=
                        ih.conv_types en5 ct tyw _ hcv G5 Δ5 CT (.neutral (.const induct _ cls) es)
                          hinv5 hCT (hTW.mono hx2345)
                          (hscCT _ (hscC _ (hfg12345.depth ▸ hbm)))
                          (by rw [hfg2345.depth, hfg12.depth]; exact hscTW _ (hscT _ hbm))
                          (huCT5 _ (hfg12345.usable hum)) (huty5 _ (hfg12345.usable hum))
                      obtain ⟨foot6, prefixes6⟩ := conv en5 ct tyw _ hcv G5 Δ5 CT (.neutral (.const induct _ cls) es)
                        hinv5 hCT (hTW.mono hx2345)
                        (hscCT _ (hscC _ (hfg12345.depth ▸ hbm)))
                        (by rw [hfg2345.depth, hfg12.depth]; exact hscTW _ (hscT _ hbm))
                        (huCT5 _ (hfg12345.usable hum)) (huty5 _ (hfg12345.usable hum))
                        bound prefixes5 ctorTypeBounded whnfBounded
                      cases rcv with
                      | Err err =>
                        dsimp! at h
                        cases Result.ok_injective h
                        exact ⟨((((foot1.trans foot2).trans foot3).trans foot4).trans foot5).trans foot6, prefixes6, fun _ hv => by cases hv⟩
                      | Ok verdict =>
                        dsimp! at h
                        split at h
                        · rename_i htrue
                          cases Result.ok_injective h
                          exact ⟨(((((foot1.trans foot2).trans foot3).trans foot4).trans foot5).trans foot6),
                            prefixes6, fun r hr => by cases hr; exact ⟨C, hC.mono (hx5.trans hx6), constructedBounded⟩⟩
                        · cases Result.ok_injective h
                          exact ⟨((((foot1.trans foot2).trans foot3).trans foot4).trans foot5).trans foot6, prefixes6, fun _ hv => by cases hv⟩

end Kernel.Proof.Nbe
