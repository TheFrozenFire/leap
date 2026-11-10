import Proof.Nbe.ReductionProofOnly
import Proof.Nbe.ReductionStep
import Proof.Nbe.StructuralNames

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The K-constructor body constructs the first constructor forced by the major's type. -/
theorem k_constructor_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hconstant : NeedsBR.ConstantSpec W names) (hmany : NeedsBR.ApplyManySpec W names fs) :
    Contract.k_constructor W names (Proof.Core.body fs) := by
  intro induct params self major out h G Δ m hinv hm hbm hum
  dsimp only [Proof.Core.k_constructor, Proof.Core.body] at h
  obtain ⟨⟨rt, en1⟩, ht, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
    (ih.value_type.exact) self major _ ht G Δ m hinv hm hbm hum
  cases rt with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
  | Ok ty =>
    obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 ty rfl
    dsimp! at h
    obtain ⟨⟨rw, en2⟩, hw, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
      ih.whnf en1 ty _ hw G1 Δ1 T hinv1 hT (hscT _ (hfg1.depth ▸ hbm))
        (huT _ (hfg1.usable hum))
    have hg12 := hg1.trans hg2 hx1
    have hfg12 := hfg1.trans hfg2
    have hx12 := hx1.trans hx2
    cases rw with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun _ hv => by cases hv⟩
    | Ok tyw =>
      obtain ⟨TW, hTW, hscTW, huTW, hatTW⟩ := hq2 tyw rfl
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
        exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun opt hop _ hr => by cases hop; cases hr⟩
      rename_i head sp
      cases hhead : head <;> try simp only [hhead] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun opt hop _ hr => by cases hop; cases hr⟩
      rename_i i ls cls
      have hslot : (Rd.ofEngine names en2).slotVal tyw = some (.Neutral (.Const i ls cls) sp) := by
        rw [hs, hxx, hhead]
      obtain ⟨_, es, rfl, hh, hsp⟩ := reads_neutral hslot hTW
      cases hh with
      | const hnm hus =>
        split at h
        · cases Result.ok_injective h
          exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun opt hop _ hr => by cases hop; cases hr⟩
        · rename_i heq
          have heq : i = induct := UScalar.eq_of_val_eq (by simpa using heq)
          subst i
          obtain ⟨bp, hp, h⟩ := bind_eq_ok h
          split at h
          · cases Result.ok_injective h
            exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun opt hop _ hr => by cases hop; cases hr⟩
          · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
            simp only [lift, bind_ok] at h
            split at h
            · cases Result.ok_injective h
              exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun opt hop _ hr => by cases hop; cases hr⟩
            · obtain ⟨rd, hd, h⟩ := bind_eq_ok h
              cases rd with
              | Err err =>
                dsimp! at h
                cases Result.ok_injective h
                exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun _ hv => by cases hv⟩
              | Ok decl =>
                obtain ⟨di, hdi, hread⟩ := hinv2.world.declRead hd
                cases hkind : decl.kind <;> simp only [hkind] at h
                all_goals try
                  cases Result.ok_injective h
                  exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun opt hop _ hr => by cases hop; cases hr⟩
                rename_i inp ini ctors recursive reflexive nested all
                obtain ⟨first, hfirst, h⟩ := bind_eq_ok h
                cases first with
                | none =>
                  dsimp! at h
                  cases Result.ok_injective h
                  exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun opt hop _ hr => by cases hop; cases hr⟩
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
                    exact ⟨G4, Δ4, hg1234, hfg1234, hinv4, hx1234, fun _ hv => by cases hv⟩
                  | Ok constructed =>
                    obtain ⟨C, hC, hscC, huC, hatC⟩ := hq4 constructed rfl
                    dsimp! at h
                    obtain ⟨⟨rc, en5⟩, hct, h⟩ := bind_eq_ok h
                    obtain ⟨G5, Δ5, hg5, hfg5, hinv5, hx5, hq5⟩ :=
                      (ih.value_type.exact) en4 constructed _ hct G4 Δ4 C hinv4 hC
                        (hscC _ (hfg1234.depth ▸ hbm)) (huC _ (hfg1234.usable hum))
                    have hg12345 := hg1234.trans hg5 hx1234
                    have hx12345 := hx1234.trans hx5
                    have hfg12345 := hfg1234.trans hfg5
                    cases rc with
                    | Err err =>
                      dsimp! at h
                      cases Result.ok_injective h
                      exact ⟨G5, Δ5, hg12345, hfg12345, hinv5, hx12345, fun _ hv => by cases hv⟩
                    | Ok ct =>
                      obtain ⟨CT, hCT, hscCT, huCT, hatCT⟩ := hq5 ct rfl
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
                      cases rcv with
                      | Err err =>
                        dsimp! at h
                        cases Result.ok_injective h
                        exact ⟨G6, Δ6, hg12345.trans hg6 hx12345, hfg12345.trans hfg6, hinv6,
                          hx12345.trans hx6, fun _ hv => by cases hv⟩
                      | Ok verdict =>
                        dsimp! at h
                        split at h
                        · rename_i htrue
                          cases Result.ok_injective h
                          have href : (G5.pairOrigin ct tyw).Refines (G.handles.val major) :=
                            LocalOrigin.Refines.join huCT5 huty5
                          have hconv := (hq6 verdict rfl htrue).restrict href
                          have htyped := (((((hatT.grow hg2.locals).grow hg3.locals).grow hg4.locals).grow hg5.locals).grow hg6.locals).frameGrows
                            ((((hfg2.trans hfg3).trans hfg4).trans hfg5).trans hfg6)
                          have hwhnf := (((((hatTW.restrict huT).grow hg3.locals).grow hg4.locals).grow hg5.locals).grow hg6.locals).frameGrows
                            (((hfg3.trans hfg4).trans hfg5).trans hfg6)
                          have happly := ((hatC.grow hg5.locals).grow hg6.locals).frameGrows (hfg5.trans hfg6)
                          have hctype := ((hatCT.restrict huC).grow hg6.locals).frameGrows hfg6
                          refine ⟨G6, Δ6, hg12345.trans hg6 hx12345, hfg12345.trans hfg6, hinv6,
                            hx12345.trans hx6, fun opt hop r hr => ?_⟩
                          cases hop; cases hr
                          exact ⟨C, hC.mono (hx5.trans hx6), hscC,
                            by rw [hg6.val_read (hC.mono hx5), hg5.val_read hC]; exact huC,
                            fun d hc ho hp hs => by
                              obtain ⟨dir, hf, hr⟩ := ConvD.oriented (hconv d hc ho hp hs)
                              exact .kCtor (dir := dir) (htyped d hc ho hp hs)
                                (hwhnf d hc ho hp hs) rfl (hes ▸ appArgs_appElims codes) hbound'
                                hdi (hread.kind.trans hkind) hctor hnamed (happly d hc ho hp hs)
                                (hctype d hc ho hp hs) hf hr⟩
                        · cases Result.ok_injective h
                          exact ⟨G6, Δ6, hg12345.trans hg6 hx12345, hfg12345.trans hfg6, hinv6,
                            hx12345.trans hx6, fun opt hop _ hr => by cases hop; cases hr⟩

end Kernel.Proof.Nbe
