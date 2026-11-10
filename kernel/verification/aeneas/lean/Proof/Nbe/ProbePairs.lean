import Proof.Nbe.SpinePairs

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Probe status fields do not affect represented data or cache evidence. -/
theorem Inv.probeStatus {W G Δ names} {self : nbe.Engine}
    (h : Inv W G Δ names self) (probe : Option U32) (exhausted aborted : Bool) :
    Inv W G Δ names { self with probe, exhausted, aborted } :=
  ⟨⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context,
      h.frame.locals, h.frame.rigidFree, h.frame.created, h.frame.termLocals, h.frame.recorded⟩, h.current, h.scope,
    ⟨h.world.nameKeys, h.world.terms, h.world.levels, h.world.decls,
      h.world.installer, h.world.known, h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩,
    h.store, h.cache, h.handles, h.termScopes, h.prefixes, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, (by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), h.localFresh⟩

/-- Spine probes certify every pair on a positive return; an undecided probe
 prevents a positive verdict even when the remaining pairs compare equal. -/
theorem probe_spines_loop1_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.probe_spines_loop1 W names (Proof.Core.body fs) := by
  intro iter self x y sx sy ignored pairs sx1 sy1 decided slice env nodes metadata env1 out h G Δ codes key o hi hk ho hpairs
  dsimp only [Proof.Core.probe_spines_loop1, Proof.Core.body] at h
  obtain ⟨⟨next, iter'⟩, hnext, h⟩ := bind_eq_ok h
  have hremaining := reverse_next_remaining hnext
  cases next with
  | none =>
    rw [hremaining] at hpairs
    cases hpairs
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr ht => by cases hr; exact ⟨ht, fun _ _ _ _ _ => trivial⟩⟩
  | some p =>
    rw [hremaining] at hpairs
    cases hpairs with
    | @cons p code ps tail hp htail =>
      obtain ⟨pos, ex, ey⟩ := p
      obtain ⟨cx, cy⟩ := code
      obtain ⟨hcx, hcy, hbcx, hbcy, hux, huy⟩ := hp
      have recurse : ∀ en G1 Δ1 decided1,
          GhostExtends G G1 (Rd.ofEngine names self) → FrameGrows Δ Δ1 → Inv W G1 Δ1 names en →
          EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en) →
          (decided1 = true → decided = true ∧
            ∀ Δ', Δ'.Current G1.locals → o.Allows Δ' → ElimPairD W Δ' (cx, cy)) →
          Proof.Core.probe_spines_loop1 fs iter' en x y sx sy ignored pairs sx1 sy1 decided1 slice env nodes metadata env1 = ok out →
          EnginePost W names G Δ self
            (match out with | .inl p => (.Ok p.1, p.2) | .inr p => p)
            (fun Δ' G' _ result => result = true → decided = true ∧
              AtOrigin G' o Δ' fun Δ'' => ElimPairsD W Δ'' ((cx, cy) :: tail)) := by
        intro en G1 Δ1 decided1 hg1 hf1 hi1 hs1 hhead hloop
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
          ih.probe_spines_loop1 iter' en x y sx sy ignored pairs sx1 sy1 decided1 slice env nodes metadata env1 out hloop
            G1 Δ1 _ key o hi1 (by rw [hf1.depth]; exact hk) (hf1.allows ho) (ElimPairsIn.grow htail hs1 hg1)
        refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, ?_⟩
        intro verdict hr ht
        obtain ⟨hd, ht'⟩ := hq2 verdict hr ht
        obtain ⟨hd', hhead'⟩ := hhead hd
        refine ⟨hd', ?_⟩
        intro Δ' hc hoa hp hs
        have hlocal := hhead' (Δ'.restrictTo G1.locals) rfl (by cases o <;> exact hoa)
        have hhead'' : ElimPairD W Δ' (cx, cy) := by
          cases cx <;> cases cy <;> simp only [ElimPairD] at hlocal ⊢
          · exact hlocal.imp (fun h => h.unscoped trivial (by intro i l hl; rw [hc]; exact hg2.locals _ _ _ hl))
              (fun h => h.unscoped trivial (by intro i l hl; rw [hc]; exact hg2.locals _ _ _ hl))
          · exact hlocal
        exact ⟨hhead'', ht' Δ' hc hoa hp hs⟩
      cases ex with
      | App ax =>
        cases hcx with
        | app ha =>
          cases ey with
          | Proj n i =>
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
              fun _ hr ht => by cases hr; cases ht⟩
          | App ay =>
            cases hcy with
            | app hb =>
              repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
              obtain ⟨⟨result, en1⟩, hconv, h⟩ := bind_eq_ok h
              obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
                ih.conv _ ax ay _ hconv G Δ _ _ (hi.probeControls (some nbe.PROBE_BUDGET) false)
                  ha hb (hbcx _ hk).1 (hbcy _ hk).1 (hux ax rfl _ ho) (huy ay rfl _ ho)
              simp only [core.mem.take, Bool.Insts.CoreDefaultDefault, core.default.DefaultBool.default, bind_ok] at h
              split at h
              · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                exact recurse _ G1 Δ1 false hg1 hf1 (hi1.probeStatus none en1.exhausted false) hs1
                  (fun ht => by cases ht) h
              · cases result with
                | Err err =>
                  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                  cases Result.ok_injective h
                  exact ⟨G1, Δ1, hg1, hf1, hi1.probeStatus none en1.exhausted false, hs1,
                    fun _ hr => by cases hr⟩
                | Ok same =>
                  cases same with
                  | true =>
                    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc, ite_true] at h)
                    exact recurse _ G1 Δ1 decided hg1 hf1 (hi1.probeStatus none false false) hs1
                      (fun hd => ⟨hd, ((hq1 true rfl rfl).conversionEvidence).restrict
                        (LocalOrigin.Refines.join (hux ax rfl) (huy ay rfl))⟩) h
                  | false =>
                    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc, ite_false] at h)
                    split at h
                    · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                      exact recurse _ G1 Δ1 false hg1 hf1 (hi1.probeStatus none false false) hs1
                        (fun ht => by cases ht) h
                    · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                      cases Result.ok_injective h
                      exact ⟨G1, Δ1, hg1, hf1, hi1.probeStatus none false false, hs1,
                        fun _ hr ht => by cases hr; cases ht⟩
      | Proj n i =>
        cases hcx
        cases ey with
        | App ay =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
            fun _ hr ht => by cases hr; cases ht⟩
        | Proj m j =>
          cases hcy
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨same, heq, h⟩ := bind_eq_ok h
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          split at h
          · rename_i hsame
            have hequal := projection_eq_true (by simpa only [hsame] using heq)
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            exact recurse self G Δ decided (GhostExtends.refl G _) (FrameGrows.refl Δ) hi (EngineExtends.refl _)
              (fun hd => ⟨hd, fun _ _ _ => ⟨hequal.1, congrArg UScalar.val hequal.2⟩⟩) h
          · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
              fun _ hr ht => by cases hr; cases ht⟩

end Kernel.Proof.Nbe
