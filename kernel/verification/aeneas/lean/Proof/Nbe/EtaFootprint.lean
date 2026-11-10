import Proof.Nbe.ProofOnlyFootprint
import Proof.Nbe.EtaFieldsFootprint
import Proof.Nbe.ReductionEtaBody
import Proof.Nbe.KFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Structure expansion preserves its major premise's local prefix. -/
def EtaFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → nbe.V → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self induct major out, f self induct major = ok out → ∀ G Δ m,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) major m →
    m.Below Δ.depth → G.UsableVal Δ major → ¬ IsCtorV m → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → m.LocalPrefix W n → PrefixPost W names n self out

private theorem argsIn_mem_right_eta {R G key o vs codes a}
    (reads : ArgsIn R G key o vs codes) (member : a ∈ codes) :
    ∃ v, v ∈ vs ∧ ReadsVal R v a ∧ ScopedBy key a ∧ (G.handles.val v).Refines o := by
  induction reads with
  | nil => simp at member
  | @cons v b vs codes head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨v, by simp, head⟩
    · obtain ⟨w, hw, rest⟩ := ih member
      exact ⟨w, List.mem_cons_of_mem _ hw, rest⟩

private theorem argsIn_mem_left_eta {R G key o vs codes v}
    (reads : ArgsIn R G key o vs codes) (member : v ∈ vs) :
    ∃ a, a ∈ codes ∧ ReadsVal R v a ∧ ScopedBy key a ∧ (G.handles.val v).Refines o := by
  induction reads with
  | nil => simp at member
  | @cons w a vs codes head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨a, by simp, head⟩
    · obtain ⟨b, hb, rest⟩ := ih member
      exact ⟨b, List.mem_cons_of_mem _ hb, rest⟩

private theorem constant_local_ids_eta {self self' : nbe.Engine} {n l v}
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

/-- The structure-eta body checks the family and proposition gate before projecting every field. -/
theorem structure_eta_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hconstant : NeedsBR.ConstantSpec W names) (hmany : NeedsBR.ApplyManySpec W names fs)
    (hfields : NeedsBR.ConstructorFieldsBound W)
    (valueType : ValFootprintContract W names (Proof.Core.value_type fs))
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (prop : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    (proofOnly : ProofOnlyFootprintContract W names (Proof.Core.proof_only_structure fs))
    (loop : EtaFieldsFootprintContract W names (Proof.Core.structure_eta_loop fs)) :
    EtaFootprintContract W names (Proof.Core.structure_eta (Proof.Core.body fs)) := by
  intro self induct major out h G Δ m hinv hm hbm hum hnot n prefixes bounded
  have same : ∀ {G' Δ' en}, GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' →
      Inv W G' Δ' names en → EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names en) →
      LocalFootprint n self en → StorePrefixInv W (Rd.ofEngine names en) →
      PrefixPost W names n self (.Ok major, en) := by
    intro G' Δ' en _ _ _ growth foot prefixes
    exact ⟨foot, prefixes, fun v hv => by cases hv; exact ⟨m, hm.mono growth, bounded⟩⟩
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
      exact same (GhostExtends.refl G _) (FrameGrows.refl Δ) hinv (EngineExtends.refl _) (.refl _ _) prefixes
    rename_i head msp
    have hmneutral : m.IsNeutral := by
      obtain ⟨_, _, rfl, _, _⟩ := reads_neutral (hs.trans (congrArg some hvslot)) hm
      trivial
    obtain ⟨⟨rt, en1⟩, ht, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      (ih.value_type.exact) self major _ ht G Δ m hinv hm hbm hum
    obtain ⟨foot1, prefixes1, bounded1⟩ := valueType self major _ ht G Δ m hinv hm hbm hum n prefixes bounded
    cases rt with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ hv => by cases hv⟩
    | Ok ty =>
      obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 ty rfl
      obtain ⟨T', hT', withinT⟩ := bounded1 ty rfl
      cases Reads.functional hT' hT
      dsimp! at h
      obtain ⟨⟨rw, en2⟩, hw, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
        ih.whnf en1 ty _ hw G1 Δ1 T hinv1 hT (hscT _ (hfg1.depth ▸ hbm))
          (huT _ (hfg1.usable hum))
      obtain ⟨foot2, prefixes2, bounded2⟩ := whnf en1 ty _ hw G1 Δ1 T hinv1 hT
        (hscT _ (hfg1.depth ▸ hbm)) (huT _ (hfg1.usable hum)) n prefixes1 withinT
      have foot12 := foot1.trans foot2
      have hg12 := hg1.trans hg2 hx1
      have hfg12 := hfg1.trans hfg2
      have hx12 := hx1.trans hx2
      cases rw with
      | Err err =>
        dsimp! at h
        cases Result.ok_injective h
        exact ⟨foot12, prefixes2, fun _ hv => by cases hv⟩
      | Ok tyw =>
        obtain ⟨TW, hTW, hscTW, huTW, hatTW⟩ := hq2 tyw rfl
        obtain ⟨TW', hTW', withinTW⟩ := bounded2 tyw rfl
        cases Reads.functional hTW' hTW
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
          exact same hg12 hfg12 hinv2 hx12 foot12 prefixes2
        rename_i hd sp
        cases hhead : hd <;> try simp only [hhead] at h
        all_goals try
          cases Result.ok_injective h
          exact same hg12 hfg12 hinv2 hx12 foot12 prefixes2
        rename_i i ls cls
        have hneutral : (Rd.ofEngine names en2).slotVal tyw = some (.Neutral (.Const i ls cls) sp) := by
          rw [hslot, hx, hhead]
        obtain ⟨_, es, rfl, hh, hsp⟩ := reads_neutral hneutral hTW
        cases hh with
        | @const _ _ _ us hnm hus =>
          split at h
          · cases Result.ok_injective h
            exact same hg12 hfg12 hinv2 hx12 foot12 prefixes2
          · rename_i heq
            have heq : i = induct := UScalar.eq_of_val_eq (by simpa using heq)
            subst i
            obtain ⟨bp, hp, h⟩ := bind_eq_ok h
            split at h
            · cases Result.ok_injective h
              exact same hg12 hfg12 hinv2 hx12 foot12 prefixes2
            · obtain ⟨⟨rp, en3⟩, hprop, h⟩ := bind_eq_ok h
              have huty := huTW.trans huT
              have hbsp : ∀ k, m.Below k → CElim.BelowAll k es := fun k hk =>
                (hscTW k (hscT k hk)).2
              obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
                ih.is_prop_type en2 tyw _ hprop G2 Δ2 _ hinv2 hTW
                  (hscTW _ (hscT _ (hfg12.depth ▸ hbm))) (huty _ (hfg12.usable hum))
              obtain ⟨foot3, prefixes3⟩ := prop en2 tyw _ hprop G2 Δ2 _ hinv2 hTW
                (hscTW _ (hscT _ (hfg12.depth ▸ hbm))) (huty _ (hfg12.usable hum)) n prefixes2 withinTW
              have foot123 := foot12.trans foot3
              have hg123 := hg12.trans hg3 hx12
              have hx123 := hx12.trans hx3
              have hfg123 := hfg12.trans hfg3
              cases rp with
              | Err err =>
                dsimp! at h
                cases Result.ok_injective h
                exact ⟨foot123, prefixes3, fun _ hv => by cases hv⟩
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
                        exact ⟨G4, Δ4, hg123.trans hg4 hx123, hfg123.trans hfg4, hinv4, hx123.trans hx4,
                          fun v hv => by cases hv; exact eta_same_out (hg123.trans hg4 hx123) (hx123.trans hx4) hm⟩
                have gateFoot : match choice with
                    | .inl en => LocalFootprint n en3 en ∧ StorePrefixInv W (Rd.ofEngine names en)
                    | .inr p => PrefixPost W names n self p := by
                  cases isprop with
                  | false =>
                    dsimp! at hchoice
                    cases Result.ok_injective hchoice
                    exact ⟨.refl _ _, prefixes3⟩
                  | true =>
                    dsimp! at hchoice
                    obtain ⟨⟨rb, en4⟩, hproof, hchoice⟩ := bind_eq_ok hchoice
                    have hso : (G3.handles.spine sp).Refines (G.handles.val major) := by
                      apply ((hinv3.handles.slotVal (hx3.vals tyw _ hneutral)).2.1).trans
                      rw [hg3.val_read hTW]; exact huty
                    obtain ⟨foot4, prefixes4⟩ := proofOnly en3 induct ls sp _ hproof G3 Δ3 _ es m.Below
                      (G.handles.val major) hinv3 (hx3.lvls hus) (hsp.mono hx3) hbsp hso
                      (hfg123.depth ▸ hbm) (hfg123.usable hum) n prefixes3 withinTW.2
                    have total := foot123.trans foot4
                    cases rb with
                    | Err err =>
                      dsimp! at hchoice
                      cases Result.ok_injective hchoice
                      exact ⟨total, prefixes4, fun _ hv => by cases hv⟩
                    | Ok verdict =>
                      dsimp! at hchoice
                      split at hchoice
                      · cases Result.ok_injective hchoice
                        exact ⟨foot4, prefixes4⟩
                      · cases Result.ok_injective hchoice
                        obtain ⟨_, _, _, _, _, growth4, _⟩ :=
                          ih.proof_only_structure en3 induct ls sp _ hproof G3 Δ3 _ es m.Below
                            (G.handles.val major) hinv3 (hx3.lvls hus) (hsp.mono hx3) hbsp hso
                            (hfg123.depth ▸ hbm) (hfg123.usable hum)
                        exact ⟨total, prefixes4, fun v hv => by
                          cases hv; exact ⟨m, hm.mono (hx123.trans growth4), bounded⟩⟩
                cases choice with
                | inr p =>
                  dsimp! at h
                  cases Result.ok_injective h
                  exact gateFoot
                | inl en4 =>
                  obtain ⟨G4, Δ4, hg4, hfg4, hinv4, hx4, hq4⟩ := hgate
                  obtain ⟨foot4, prefixes4⟩ := gateFoot
                  have foot1234 := foot123.trans foot4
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
                    exact ⟨foot1234, prefixes4, fun _ hv => by cases hv⟩
                  | Ok decl =>
                    obtain ⟨di, hdi, hread⟩ := hinv4.world.declRead hd
                    cases hkind : decl.kind <;> simp only [hkind] at h
                    all_goals try
                      cases Result.ok_injective h
                      exact same hg1234 hfg1234 hinv4 hx1234 foot1234 prefixes4
                    rename_i params ni ctors recursive reflexive nested all
                    obtain ⟨ctor, hctor, h⟩ := bind_eq_ok h
                    have hctor0 : ctors.val[0]? = some ctor := by simpa using vec_index hctor
                    obtain ⟨rcd, hcd, h⟩ := bind_eq_ok h
                    cases rcd with
                    | Err err =>
                      dsimp! at h
                      cases Result.ok_injective h
                      exact ⟨foot1234, prefixes4, fun _ hv => by cases hv⟩
                    | Ok cdecl =>
                      obtain ⟨cdi, hcdi, hcread⟩ := hinv4.world.declRead hcd
                      cases hckind : cdecl.kind <;> simp only [hckind] at h
                      all_goals try
                        cases Result.ok_injective h
                        exact same hg1234 hfg1234 hinv4 hx1234 foot1234 prefixes4
                      rename_i cparent cparams fields
                      obtain ⟨args, hargs, h⟩ := bind_eq_ok h
                      have hso : (G4.handles.spine sp).Refines (G.handles.val major) := by
                        apply ((hinv4.handles.slotVal ((hx3.trans hx4).vals tyw _ hneutral)).2.1).trans
                        rw [hg4.val_read (hTW.mono hx3), hg3.val_read hTW]; exact huty
                      obtain ⟨codes, hes, hai⟩ := args_in_spec hinv4.handles (hsp.mono (hx3.trans hx4)) hso hbsp hargs
                      obtain ⟨len, hlen, h⟩ := bind_eq_ok h
                      split at h
                      · cases Result.ok_injective h
                        exact same hg1234 hfg1234 hinv4 hx1234 foot1234 prefixes4
                      · obtain ⟨⟨c, en5⟩, hc, h⟩ := bind_eq_ok h
                        obtain ⟨G5, Δ5, hg5, hfg5, hinv5, hx5, hq5⟩ :=
                          hconstant en4 ctor ls _ hc G4 Δ4 _ hinv4 (hinv4.world.declName hcdi) ((hx3.trans hx4).lvls hus)
                        obtain ⟨CC, hCC, hscCC, huCC, hatCC⟩ := hq5 c rfl
                        have hnamed := hatCC.here hinv5.current trivial
                        have foot5 : LocalFootprint n en4 en5 := .of_eq (congrArg (·.contents) (constant_local_ids_eta hc))
                        have prefixes5 := hinv5.prefixes
                        have withinCC := hCC.independentPrefix hinv5.handles huCC.eq_independent n
                        obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
                        obtain ⟨hbound, hpreeq⟩ := smallvec_prefix hpre
                        obtain ⟨⟨ra, en6⟩, happ, h⟩ := bind_eq_ok h
                        obtain ⟨G6, Δ6, hg6, hfg6, hinv6, hx6, hq6⟩ :=
                          hmany en5 c pre _ happ G5 Δ5 CC (codes.take params.val) m.Below (G.handles.val major)
                            hinv5 hCC (fun k _ => hscCC k trivial)
                            (huCC.trans (LocalOrigin.Refines.independent _))
                            (by rw [hpreeq]; exact ArgsIn.grow (List.forall₂_take _ hai) hx5.toStoreExtends hg5)
                            (by rw [hfg5.depth, hfg1234.depth]; exact hbm)
                            (hfg5.usable (hfg1234.usable hum))
                        have preReads := ArgsIn.grow (List.forall₂_take params.val hai) hx5.toStoreExtends hg5
                        have preWithin : ∀ a ∈ codes.take params.val, a.LocalPrefix W n := by
                          intro a ha
                          exact CElim.localPrefix_appElims.mp (hes ▸ withinTW.2) a (List.mem_of_mem_take ha)
                        have preValues : List.Forall₂ (ReadsVal (Rd.ofEngine names en5)) pre.val (codes.take params.val) := by
                          rw [hpreeq]; exact preReads.imp fun _ _ h => h.1
                        obtain ⟨foot6, prefixes6, bounded6⟩ := ih.apply_many_footprint en5 c pre _ happ G5 Δ5 CC
                          (codes.take params.val) (G.handles.val major) hinv5 hCC preValues
                          (hscCC _ trivial) (fun a ha => by
                            obtain ⟨v, _, hr, hb, hu⟩ := argsIn_mem_right_eta preReads ha
                            exact hb _ ((hfg1234.trans hfg5).depth ▸ hbm))
                          (hfg5.usable (hfg1234.usable hum))
                          (huCC.trans (LocalOrigin.Refines.independent _))
                          (fun v hv => by rw [hpreeq] at hv; exact (argsIn_mem_left_eta preReads hv).choose_spec.2.2.2)
                          n prefixes5 withinCC preWithin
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
                          exact ⟨(((foot1234.trans foot5).trans foot6)), prefixes6, fun _ hv => by cases hv⟩
                        | Ok acc =>
                          obtain ⟨ACC, hACC, hscACC, huACC, hatACC⟩ := hq6 acc rfl
                          obtain ⟨ACC', hACC', withinACC⟩ := bounded6 acc rfl
                          cases Reads.functional hACC' hACC
                          dsimp! at h
                          obtain ⟨tail, htail, h⟩ := bind_eq_ok h
                          obtain ⟨foot7, prefixes7, bounded7⟩ :=
                            loop ⟨0#usize, fields⟩ en6 induct major ty tyw induct ls sp params ctors
                              decl.name decl.params decl.ty params ni recursive reflexive nested all decl.unsafe_ decl.partial decl.identity ctor fields
                              args c acc self.env en1.nodes en1.meta en1.env en2.nodes en2.meta en2.env
                              en4.nodes en4.meta en4.env en4.nodes en4.meta en4.env en5.nodes en5.meta en5.env
                              tail htail G6 Δ6 m ACC m.Below (G.handles.val major) hinv6 (hm.mono hx123456)
                              hACC (fun _ h => h) hscACC
                              (by rw [hg123456.val_read hm]; exact LocalOrigin.Refines.refl _) huACC
                              (hfg123456.depth ▸ hbm) (hfg123456.usable hum) (Nat.zero_le _)
                              (by have := hfields ctor cdi cparent cparams fields hcdi (hcread.kind.trans hckind); dsimp; omega)
                              (hnm.imp fun _ h => (hx3.trans (hx4.trans (hx5.trans hx6))).cname h)
                              n prefixes6 bounded withinACC
                          cases tail <;> dsimp! at h <;> cases Result.ok_injective h
                          all_goals exact ⟨((foot1234.trans foot5).trans foot6).trans foot7, prefixes7, bounded7⟩
  · cases Result.ok_injective h
    exact same (GhostExtends.refl G _) (FrameGrows.refl Δ) hinv (EngineExtends.refl _) (.refl _ _) prefixes

end Kernel.Proof.Nbe
