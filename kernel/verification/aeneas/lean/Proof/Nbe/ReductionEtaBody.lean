import Proof.Nbe.ReductionEta
import Proof.Nbe.ReductionK
import Proof.Nbe.Unit

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Reusing a stored value gives the reflexive eta choice at its original origin. -/
theorem eta_same_out {W G G' Δ names} {self en : nbe.Engine} {major m induct}
    (hg : GhostExtends G G' (Rd.ofEngine names self))
    (hx : StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names en))
    (hm : ReadsVal (Rd.ofEngine names self) major m) :
    ValOut m.Below (G.handles.val major) (fun d r => Derives W d (.iotaEta induct m r))
      Δ G' (Rd.ofEngine names en) major :=
  ⟨m, hm.mono hx, fun _ h => h, by rw [hg.val_read hm]; exact LocalOrigin.Refines.refl _,
    fun _ _ _ _ _ => .etaSame⟩

/-- The nonrecursive-structure reader recognizes the world's declaration metadata. -/
theorem nonrecStructure_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBR.NonrecStructureSpec W names := by
  intro self G Δ n hi b hb htrue
  subst htrue
  exact nonrec_structure_of_test hi hb

/-- The structure-eta body checks the family and proposition gate before projecting every field. -/
theorem structure_eta_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hconstant : NeedsBR.ConstantSpec W names) (hmany : NeedsBR.ApplyManySpec W names fs)
    (hfields : NeedsBR.ConstructorFieldsBound W) :
    Contract.structure_eta W names (Proof.Core.body fs) := by
  intro self induct major out h G Δ m hinv hm hbm hum hnot
  have same : ∀ {G' Δ' en}, GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' →
      Inv W G' Δ' names en → EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names en) →
      EnginePost W names G Δ self (.Ok major, en) (fun d g =>
        ValOut m.Below (G.handles.val major) (fun d' r => Derives W d' (.iotaEta induct m r)) d g) := by
    intro G' Δ' en hg hfg hi hx
    exact ⟨G', Δ', hg, hfg, hi, hx, fun v hv => by cases hv; exact eta_same_out hg hx hm⟩
  dsimp only [Proof.Core.structure_eta, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective hv
  obtain ⟨isstruct, hstruct, h⟩ := bind_eq_ok h
  split at h
  · rename_i htrue
    have hnonrec := nonrecStructure_spec W names self G Δ induct hinv isstruct hstruct htrue
    obtain ⟨slot, hs⟩ := Option.isSome_iff_exists.mp hm.isSome
    obtain ⟨view', hv', hval⟩ := engine_view_val hs
    cases Result.ok_injective hv'
    simp only [hval, bind_ok] at h
    cases hvslot : slot <;> try simp only [hvslot, bind_ok, ite_true, Bool.false_eq_true, ite_false] at h
    all_goals try
      cases Result.ok_injective h
      exact same (GhostExtends.refl G _) (FrameGrows.refl Δ) hinv (EngineExtends.refl _)
    rename_i head msp
    have hmneutral : m.IsNeutral := by
      obtain ⟨_, _, rfl, _, _⟩ := reads_neutral (hs.trans (congrArg some hvslot)) hm
      trivial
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
        obtain ⟨x, hslot⟩ := Option.isSome_iff_exists.mp hTW.isSome
        obtain ⟨view2, hv2, h⟩ := bind_eq_ok h
        cases Result.ok_injective hv2
        obtain ⟨view', hv', hval⟩ := engine_view_val hslot
        cases Result.ok_injective hv'
        simp only [hval, bind_ok] at h
        cases hx : x <;> try simp only [hx] at h
        all_goals try
          cases Result.ok_injective h
          exact same hg12 hfg12 hinv2 hx12
        rename_i hd sp
        cases hhead : hd <;> try simp only [hhead] at h
        all_goals try
          cases Result.ok_injective h
          exact same hg12 hfg12 hinv2 hx12
        rename_i i ls cls
        have hneutral : (Rd.ofEngine names en2).slotVal tyw = some (.Neutral (.Const i ls cls) sp) := by
          rw [hslot, hx, hhead]
        obtain ⟨_, es, rfl, hh, hsp⟩ := reads_neutral hneutral hTW
        cases hh with
        | @const _ _ _ us hnm hus =>
          split at h
          · cases Result.ok_injective h
            exact same hg12 hfg12 hinv2 hx12
          · rename_i heq
            have heq : i = induct := UScalar.eq_of_val_eq (by simpa using heq)
            subst i
            obtain ⟨bp, hp, h⟩ := bind_eq_ok h
            split at h
            · cases Result.ok_injective h
              exact same hg12 hfg12 hinv2 hx12
            · obtain ⟨⟨rp, en3⟩, hprop, h⟩ := bind_eq_ok h
              have huty := huTW.trans huT
              have hbsp : ∀ k, m.Below k → CElim.BelowAll k es := fun k hk =>
                (hscTW k (hscT k hk)).2
              obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
                ih.is_prop_type en2 tyw _ hprop G2 Δ2 _ hinv2 hTW
                  (hscTW _ (hscT _ (hfg12.depth ▸ hbm))) (huty _ (hfg12.usable hum))
              have hg123 := hg12.trans hg3 hx12
              have hx123 := hx12.trans hx3
              have hfg123 := hfg12.trans hfg3
              cases rp with
              | Err err =>
                dsimp! at h
                cases Result.ok_injective h
                exact ⟨G3, Δ3, hg123, hfg123, hinv3, hx123, fun _ hv => by cases hv⟩
              | Ok isprop =>
                dsimp! at h
                obtain ⟨choice, hchoice, h⟩ := bind_eq_ok h
                have hpropOrigin := (hq3 isprop rfl).restrict huty
                have hgate : match choice with
                    | .inl en => EnginePost W names G3 Δ3 en3 (.Ok (), en)
                        (fun d g _ _ => ∀ args, appArgs es = some args →
                          AtOrigin g (G.handles.val major) d fun d' =>
                            Derives W d' (.etaProp (.neutral (.const induct us cls) es) induct us args))
                    | .inr p => EnginePost W names G Δ self p (fun d g =>
                        ValOut m.Below (G.handles.val major)
                          (fun d' r => Derives W d' (.iotaEta induct m r)) d g) := by
                  cases isprop with
                  | false =>
                    dsimp! at hchoice
                    cases Result.ok_injective hchoice
                    exact ⟨G3, Δ3, GhostExtends.refl G3 _, FrameGrows.refl Δ3, hinv3, EngineExtends.refl _,
                      fun _ hv args ha d hc ho hp hs => .etaNotProp (hpropOrigin d hc ho hp hs)⟩
                  | true =>
                    dsimp! at hchoice
                    obtain ⟨⟨rb, en4⟩, hproof, hchoice⟩ := bind_eq_ok hchoice
                    have hso : (G3.handles.spine sp).Refines (G.handles.val major) := by
                      apply ((hinv3.handles.slotVal (hx3.vals tyw _ hneutral)).2.1).trans
                      rw [hg3.val_read hTW]; exact huty
                    obtain ⟨G4, Δ4, hg4, hfg4, hinv4, hx4, hq4⟩ :=
                      ih.proof_only_structure en3 induct ls sp _ hproof G3 Δ3 _ es m.Below
                        (G.handles.val major) hinv3 (hx3.lvls hus) (hsp.mono hx3) hbsp hso
                        (hfg123.depth ▸ hbm) (hfg123.usable hum)
                    cases rb with
                    | Err err =>
                      dsimp! at hchoice
                      cases Result.ok_injective hchoice
                      exact ⟨G4, Δ4, hg123.trans hg4 hx123, hfg123.trans hfg4, hinv4, hx123.trans hx4,
                        fun _ hv => by cases hv⟩
                    | Ok verdict =>
                      dsimp! at hchoice
                      split at hchoice
                      · rename_i htrue
                        cases Result.ok_injective hchoice
                        have hp' := (hpropOrigin.grow hg4.locals).frameGrows hfg4
                        exact ⟨G4, Δ4, hg4, hfg4, hinv4, hx4, fun _ hv args ha d hc ho hp hs => by
                          obtain ⟨proofArgs, has, hd⟩ := hq4 verdict rfl htrue d hc ho hp hs
                          have he : proofArgs = args := Option.some.inj (has.symm.trans ha)
                          subst proofArgs
                          exact .etaProofOnly (hp' d hc ho hp hs) hd⟩
                      · cases Result.ok_injective hchoice
                        exact same (hg123.trans hg4 hx123) (hfg123.trans hfg4) hinv4 (hx123.trans hx4)
                cases choice with
                | inr p =>
                  dsimp! at h
                  cases Result.ok_injective h
                  exact hgate
                | inl en4 =>
                  obtain ⟨G4, Δ4, hg4, hfg4, hinv4, hx4, hq4⟩ := hgate
                  have hg1234 := hg123.trans hg4 hx123
                  have hx1234 := hx123.trans hx4
                  have hfg1234 := hfg123.trans hfg4
                  dsimp! at h
                  obtain ⟨view4, hv4, h⟩ := bind_eq_ok h
                  cases Result.ok_injective hv4
                  obtain ⟨rd, hd, h⟩ := bind_eq_ok h
                  cases rd with
                  | Err err =>
                    dsimp! at h
                    cases Result.ok_injective h
                    exact ⟨G4, Δ4, hg1234, hfg1234, hinv4, hx1234, fun _ hv => by cases hv⟩
                  | Ok decl =>
                    obtain ⟨di, hdi, hread⟩ := hinv4.world.declRead hd
                    cases hkind : decl.kind <;> simp only [hkind] at h
                    all_goals try
                      cases Result.ok_injective h
                      exact same hg1234 hfg1234 hinv4 hx1234
                    rename_i params ni ctors recursive reflexive nested all
                    obtain ⟨ctor, hctor, h⟩ := bind_eq_ok h
                    have hctor0 : ctors.val[0]? = some ctor := by simpa using vec_index hctor
                    obtain ⟨rcd, hcd, h⟩ := bind_eq_ok h
                    cases rcd with
                    | Err err =>
                      dsimp! at h
                      cases Result.ok_injective h
                      exact ⟨G4, Δ4, hg1234, hfg1234, hinv4, hx1234, fun _ hv => by cases hv⟩
                    | Ok cdecl =>
                      obtain ⟨cdi, hcdi, hcread⟩ := hinv4.world.declRead hcd
                      cases hckind : cdecl.kind <;> simp only [hckind] at h
                      all_goals try
                        cases Result.ok_injective h
                        exact same hg1234 hfg1234 hinv4 hx1234
                      rename_i cparent cparams fields
                      obtain ⟨args, hargs, h⟩ := bind_eq_ok h
                      have hso : (G4.handles.spine sp).Refines (G.handles.val major) := by
                        apply ((hinv4.handles.slotVal ((hx3.trans hx4).vals tyw _ hneutral)).2.1).trans
                        rw [hg4.val_read (hTW.mono hx3), hg3.val_read hTW]; exact huty
                      obtain ⟨codes, hes, hai⟩ := args_in_spec hinv4.handles (hsp.mono (hx3.trans hx4)) hso hbsp hargs
                      obtain ⟨len, hlen, h⟩ := bind_eq_ok h
                      split at h
                      · cases Result.ok_injective h
                        exact same hg1234 hfg1234 hinv4 hx1234
                      · obtain ⟨⟨c, en5⟩, hc, h⟩ := bind_eq_ok h
                        obtain ⟨G5, Δ5, hg5, hfg5, hinv5, hx5, hq5⟩ :=
                          hconstant en4 ctor ls _ hc G4 Δ4 _ hinv4 (hinv4.world.declName hcdi) ((hx3.trans hx4).lvls hus)
                        obtain ⟨CC, hCC, hscCC, huCC, hatCC⟩ := hq5 c rfl
                        have hnamed := hatCC.here hinv5.current trivial
                        obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
                        obtain ⟨hbound, hpreeq⟩ := smallvec_prefix hpre
                        obtain ⟨⟨ra, en6⟩, happ, h⟩ := bind_eq_ok h
                        obtain ⟨G6, Δ6, hg6, hfg6, hinv6, hx6, hq6⟩ :=
                          hmany en5 c pre _ happ G5 Δ5 CC (codes.take params.val) m.Below (G.handles.val major)
                            hinv5 hCC (fun k _ => hscCC k trivial)
                            (huCC.trans (LocalOrigin.Refines.independent _))
                            (by rw [hpreeq]; exact ArgsIn.grow (List.forall₂_take _ hai) hx5 hg5)
                            (by rw [hfg5.depth, hfg1234.depth]; exact hbm)
                            (hfg5.usable (hfg1234.usable hum))
                        have hg12345 := hg1234.trans hg5 hx1234
                        have hx12345 := hx1234.trans hx5
                        have hfg12345 := hfg1234.trans hfg5
                        have hg123456 := hg12345.trans hg6 hx12345
                        have hx123456 := hx12345.trans hx6
                        have hfg123456 := hfg12345.trans hfg6
                        cases ra with
                        | Err err =>
                          dsimp! at h
                          cases Result.ok_injective h
                          exact ⟨G6, Δ6, hg123456, hfg123456, hinv6, hx123456, fun _ hv => by cases hv⟩
                        | Ok acc =>
                          obtain ⟨ACC, hACC, hscACC, huACC, hatACC⟩ := hq6 acc rfl
                          dsimp! at h
                          obtain ⟨tail, htail, h⟩ := bind_eq_ok h
                          obtain ⟨G7, Δ7, hg7, hfg7, hinv7, hx7, hq7⟩ :=
                            ih.structure_eta_loop ⟨0#usize, fields⟩ en6 induct major ty tyw induct ls sp params ctors
                              decl.name decl.params decl.ty params ni recursive reflexive nested all decl.unsafe_ decl.partial decl.identity ctor fields
                              args c acc self.env en1.nodes en1.meta en1.env en2.nodes en2.meta en2.env
                              en4.nodes en4.meta en4.env en4.nodes en4.meta en4.env en5.nodes en5.meta en5.env
                              tail htail G6 Δ6 m ACC m.Below (G.handles.val major) hinv6 (hm.mono hx123456)
                              hACC (fun _ h => h) hscACC
                              (by rw [hg123456.val_read hm]; exact LocalOrigin.Refines.refl _) huACC
                              (hfg123456.depth ▸ hbm) (hfg123456.usable hum) (Nat.zero_le _)
                              (by have := hfields ctor cdi cparent cparams fields hcdi (hcread.kind.trans hckind); dsimp; omega)
                              (hnm.imp fun _ h => (hx3.trans (hx4.trans (hx5.trans hx6))).cname h)
                          have htyped := ((((((hatT.grow hg2.locals).grow hg3.locals).grow hg4.locals).grow hg5.locals).grow hg6.locals).grow hg7.locals).frameGrows
                            (((((hfg2.trans hfg3).trans hfg4).trans hfg5).trans hfg6).trans hfg7)
                          have hwhnf := (((((hatTW.restrict huT).grow hg3.locals).grow hg4.locals).grow hg5.locals).grow hg6.locals).grow hg7.locals
                          have hwhnf := hwhnf.frameGrows ((((hfg3.trans hfg4).trans hfg5).trans hfg6).trans hfg7)
                          have hgateArgs := (((hq4 () rfl codes (hes ▸ appArgs_appElims codes)).grow hg5.locals).grow hg6.locals).grow hg7.locals
                          have hgateArgs := hgateArgs.frameGrows ((hfg5.trans hfg6).trans hfg7)
                          have happly := (hatACC.grow hg7.locals).frameGrows hfg7
                          cases tail <;> dsimp! at h <;> cases Result.ok_injective h
                          all_goals
                            refine ⟨G7, Δ7, hg123456.trans hg7 hx123456, hfg123456.trans hfg7, hinv7,
                              hx123456.trans hx7, fun v hv => ?_⟩
                            obtain ⟨R, hR, hbR, huR, hatR⟩ := hq7 v hv
                            exact ⟨R, hR, hbR, huR, fun d hc ho hp hs =>
                              .etaExpand hnot (.structEta hnonrec hmneutral (htyped d hc ho hp hs)
                                (hwhnf d hc ho hp hs) (hes ▸ appArgs_appElims codes)
                                (hgateArgs d hc ho hp hs) hdi (hread.kind.trans hkind) hctor0 hcdi
                                (hcread.kind.trans hckind) (by rw [← hai.length_eq]; exact hbound)
                                hnamed (happly d hc ho hp hs) (hatR d hc ho hp hs))⟩
  · cases Result.ok_injective h
    exact same (GhostExtends.refl G _) (FrameGrows.refl Δ) hinv (EngineExtends.refl _)

end Kernel.Proof.Nbe
