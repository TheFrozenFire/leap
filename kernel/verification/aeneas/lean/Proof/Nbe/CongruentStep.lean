import Proof.Nbe.HeadComparisonBC
import Proof.Nbe.CongruentBinder
import Proof.Nbe.CongruentSpines
import Proof.Nbe.LevelPrimitives

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A runtime neutral preserves the corresponding code reading. -/
theorem neutral_of_runtime {names} {view : nbe.View} {v a rh sp}
    (ha : ReadsVal ⟨names, view.s, view.env⟩ v a)
    (hc : nbe.View.val view v = ok (.Neutral rh sp)) :
    ∃ ch es, a = .neutral ch es ∧ Reads ⟨names, view.s, view.env⟩ .head rh ch ∧ Reads ⟨names, view.s, view.env⟩ .spine sp es := by
  cases ha with
  | neutral hs hh hsp =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv := view_val_of_slot view v slot hslot
    rw [hval] at hv
    cases Result.ok_injective (hv.symm.trans hc)
    exact ⟨_, _, rfl, hh, hsp⟩
  | lam hs | pi hs | lamType hs | sort hs | nat hs | str hs | unused hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    simp only [view_val_of_slot view v slot hslot, hval] at hc
    cases Result.ok_injective hc

/-- A runtime lam preserves the corresponding code reading. -/
theorem lam_of_runtime {names} {view : nbe.View} {v a d b env}
    (ha : ReadsVal ⟨names, view.s, view.env⟩ v a)
    (hc : nbe.View.val view v = ok (.Lam d env b)) :
    ∃ σ, a = .lam d σ b := by
  cases ha with
  | lam hs henv =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv := view_val_of_slot view v slot hslot
    rw [hval] at hv
    cases Result.ok_injective (hv.symm.trans hc)
    exact ⟨_, rfl⟩
  | neutral hs | pi hs | lamType hs | sort hs | nat hs | str hs | unused hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    simp only [view_val_of_slot view v slot hslot, hval] at hc
    cases Result.ok_injective hc

/-- A runtime pi preserves the corresponding code reading. -/
theorem pi_of_runtime {names} {view : nbe.View} {v a d b env}
    (ha : ReadsVal ⟨names, view.s, view.env⟩ v a)
    (hc : nbe.View.val view v = ok (.Pi d env b)) :
    ∃ σ, a = .pi d σ b := by
  cases ha with
  | pi hs henv =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv := view_val_of_slot view v slot hslot
    rw [hval] at hv
    cases Result.ok_injective (hv.symm.trans hc)
    exact ⟨_, rfl⟩
  | neutral hs | lam hs | lamType hs | sort hs | nat hs | str hs | unused hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    simp only [view_val_of_slot view v slot hslot, hval] at hc
    cases Result.ok_injective hc

/-- A runtime sort preserves the corresponding code reading. -/
theorem sort_of_runtime {names} {view : nbe.View} {v a l}
    (ha : ReadsVal ⟨names, view.s, view.env⟩ v a)
    (hc : nbe.View.val view v = ok (.Sort l)) :
    ∃ u, a = .sort u ∧ (Rd.mk names view.s view.env).LvlReads l u := by
  cases ha with
  | sort hs hl =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv := view_val_of_slot view v slot hslot
    rw [hval] at hv
    cases Result.ok_injective (hv.symm.trans hc)
    exact ⟨_, rfl, hl⟩
  | neutral hs | lam hs | pi hs | lamType hs | nat hs | str hs | unused hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    simp only [view_val_of_slot view v slot hslot, hval] at hc
    cases Result.ok_injective hc

/-- A runtime nat preserves the corresponding code reading. -/
theorem nat_of_runtime {names} {view : nbe.View} {v a idx}
    (ha : ReadsVal ⟨names, view.s, view.env⟩ v a)
    (hc : nbe.View.val view v = ok (.Nat idx)) :
    ∃ n, a = .nat n ∧ (Rd.mk names view.s view.env).NatAt idx n := by
  cases ha with
  | nat hs hn =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv := view_val_of_slot view v slot hslot
    rw [hval] at hv
    cases Result.ok_injective (hv.symm.trans hc)
    exact ⟨_, rfl, hn⟩
  | neutral hs | lam hs | pi hs | lamType hs | sort hs | str hs | unused hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    simp only [view_val_of_slot view v slot hslot, hval] at hc
    cases Result.ok_injective hc

/-- The two binder forms compared by structural congruence. -/
def congruentBinder (useApply : Bool) (d : U32) (σ : CEnv) (b : U32) : CVal :=
  if useApply then .lam d σ b else .pi d σ b

/-- The runtime lambda test agrees with the binder's code constructor. -/
theorem binder_test_of_runtime {names} {view : nbe.View} {v useApply d σ b runtime}
    (ha : ReadsVal ⟨names, view.s, view.env⟩ v (congruentBinder useApply d σ b))
    (hc : nbe.View.val view v = ok runtime) :
    (match runtime with | .Lam .. => true | _ => false) = useApply := by
  cases useApply <;> simp only [congruentBinder, Bool.false_eq_true, ite_false, ite_true] at ha
  · cases ha with
    | pi hs he =>
      obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
      have hv := view_val_of_slot view v slot hslot
      rw [hval] at hv
      cases Result.ok_injective (hv.symm.trans hc)
      rfl
  · cases ha with
    | lam hs he =>
      obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
      have hv := view_val_of_slot view v slot hslot
      rw [hval] at hv
      cases Result.ok_injective (hv.symm.trans hc)
      rfl

/-- Domain and body congruence at a fresh rigid variable prove binder congruence. -/
theorem cong_binder {W Δ useApply d σ b d' σ' b' D E k B C}
    (hd : Derives W Δ (.dom (congruentBinder useApply d σ b) D))
    (he : Derives W Δ (.dom (congruentBinder useApply d' σ' b') E))
    (hde : Derives W Δ (.cong D E) ∨ Derives W Δ (.cong E D)) (hf : σ.Below k) (hf' : σ'.Below k)
    (hD : D.Below k) (hE : E.Below k)
    (hB : Derives W Δ (if useApply then .apply (congruentBinder useApply d σ b) (.rigidVar k D) B
      else .inst (congruentBinder useApply d σ b) (.rigidVar k D) B))
    (hC : Derives W Δ (if useApply then .apply (congruentBinder useApply d' σ' b') (.rigidVar k D) C
      else .inst (congruentBinder useApply d' σ' b') (.rigidVar k D) C))
    (hBC : Derives W Δ (.cong B C) ∨ Derives W Δ (.cong C B)) :
    Derives W Δ (.cong (congruentBinder useApply d σ b) (congruentBinder useApply d' σ' b')) := by
  obtain ⟨dirD, hdForward, hdReverse⟩ := Derives.cong_oriented hde
  obtain ⟨dirB, hbForward, hbReverse⟩ := Derives.cong_oriented hBC
  cases useApply <;> simp only [congruentBinder, Bool.false_eq_true, ite_false, ite_true] at *
  · exact .congPi (dirD := dirD) (dirB := dirB) hd he hdForward hdReverse hf hf' hD hE hB hC hbForward hbReverse
  · exact .congLam (dirD := dirD) (dirB := dirB) hd he hdForward hdReverse hf hf' hD hE hB hC hbForward hbReverse

/-- The domain-and-body branch of structural binder congruence. -/
noncomputable def compareBinders (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) (budget : U32) :
    Result (core.result.Result Bool nbe.Failure × nbe.Engine × U32) := do
  let (r, self1) ← Proof.Core.lam_domain fs self x
  match r with
  | core.result.Result.Ok val =>
    let (r1, self2) ← Proof.Core.lam_domain fs self1 y
    match r1 with
    | core.result.Result.Ok val1 =>
      let (r2, self3, budget1) ← Proof.Core.congruent fs self2 val val1 budget
      match r2 with
      | core.result.Result.Ok val2 =>
        if val2
        then
          let v3 ← nbe.Engine.view self3
          let v4 ← nbe.View.val v3 x
          match v4 with
          | nbe.Val.Lam _ _ _ =>
            let (r3, self4, c) ←
              Proof.Core.under01Boolcongruent_stepclosure fs self3 val (true, x,
                y, budget1)
            let (_, _, _, budget2) := c
            ok (r3, self4, budget2)
          | _ =>
            let (r3, self4, c) ←
              Proof.Core.under01Boolcongruent_stepclosure fs self3 val (false,
                x, y, budget1)
            let (_, _, _, budget2) := c
            ok (r3, self4, budget2)
        else ok (r2, self3, budget1)
      | core.result.Result.Err _ => ok (r2, self3, budget1)
    | core.result.Result.Err e =>
      ok (core.result.Result.Err e, self2, budget)
  | core.result.Result.Err e => ok (core.result.Result.Err e, self1, budget)

/-- Comparing scoped binders' domains and their bodies proves congruence. -/
theorem compareBinders_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    {self x y budget out} (h : compareBinders fs self x y budget = ok out)
    {G Δ useApply d σ body d' σ' body'} (hi : Inv W G Δ names self)
    (hx : ReadsVal (Rd.ofEngine names self) x (congruentBinder useApply d σ body))
    (hy : ReadsVal (Rd.ofEngine names self) y (congruentBinder useApply d' σ' body'))
    (hba : (congruentBinder useApply d σ body).Below Δ.depth)
    (hbb : (congruentBinder useApply d' σ' body').Below Δ.depth)
    (hux : G.UsableVal Δ x) (huy : G.UsableVal Δ y) :
    EnginePost W names G Δ self (out.1, out.2.1) (fun Δ' G' _ r => r = true →
      AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' =>
        Derives W Δ'' (.cong (congruentBinder useApply d σ body) (congruentBinder useApply d' σ' body')) ∨
          Derives W Δ'' (.cong (congruentBinder useApply d' σ' body') (congruentBinder useApply d σ body))) := by
  unfold compareBinders at h
  let a := congruentBinder useApply d σ body
  let b := congruentBinder useApply d' σ' body'
  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.lam_domain self x _ hc1 G Δ a hi hx hba hux
  cases r1 with
  | Err err =>
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok dx =>
    obtain ⟨D, hd, hscD, huD, hatD⟩ := hq1 dx rfl
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.lam_domain en1 y _ hc2 G1 Δ1 b hi1
      (hy.mono hs1) (by rw [hf1.depth]; exact hbb) (hg1.usableVal hf1 hy huy)
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r2 with
    | Err err =>
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
    | Ok dy =>
      obtain ⟨E, he, hscE, huE, hatE⟩ := hq2 dy rfl
      obtain ⟨yv, hyv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
      rw [hg1.vals y yv hyv] at huE hatE
      obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hd)
      have huD2 : UsableBy (G.handles.val x) (G2.handles.val dx) := by
        rw [hg2.vals dx dv hdv]; exact huD
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨⟨r3, en3, budget1⟩, hc3, h⟩ := bind_eq_ok h
      obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.congruent en2 dx dy budget _ hc3 G2 Δ2 D E hi2
        (hd.mono hs2) he (by rw [hf02.depth]; exact hscD Δ.depth hba)
        (by rw [hf02.depth]; exact hscE Δ.depth hbb)
        (huD2 Δ2 (hf02.allows hux)) (huE Δ2 (hf02.allows huy))
      have hg03 := hg02.trans hg3 hs02
      have hf03 := hf02.trans hf3
      have hs03 := hs02.trans hs3
      cases r3 with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr => by cases hr⟩
      | Ok equal =>
        cases equal with
        | false =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr ht => by cases hr; cases ht⟩
        | true =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨view3, hv3, h⟩ := bind_eq_ok h
          cases Result.ok_injective hv3
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨runtime, hruntime, h⟩ := bind_eq_ok h
          have htest := binder_test_of_runtime (hx.mono hs03.toStoreExtends) hruntime
          have hcall : (do
              let (r, en, c) ← Proof.Core.under01Boolcongruent_stepclosure fs en3 dx (useApply, x, y, budget1)
              let (_, _, _, budget2) := c
              ok (r, en, budget2)) = ok out := by
            cases runtime <;> simp only at htest h <;> rw [← htest] <;> exact h
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨⟨r4, en4, capture⟩, hc4, h⟩ := bind_eq_ok hcall
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ :=
            ih.under01Boolcongruent_stepclosure en3 dx useApply x y budget1 _ hc4 G3 Δ3 a b D hi3
              (hx.mono hs03.toStoreExtends) (hy.mono hs03) (hd.mono (hs2.trans hs3))
              (by rw [hf03.depth]; exact hba) (by rw [hf03.depth]; exact hbb)
              (by rw [hf03.depth]; exact hscD Δ.depth hba)
              (hg03.usableVal hf03 hx hux) (hg03.usableVal hf03 hy huy)
              (hg3.usableVal hf3 (hd.mono hs2) (huD2 Δ2 (hf02.allows hux)))
          obtain ⟨useApply', x', y', budget2⟩ := capture
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          have hol := LocalOrigin.Refines.join_left (G.handles.val x) (G.handles.val y)
          have hor := LocalOrigin.Refines.join_right hux huy
          have hdoms : (G2.pairOrigin dx dy).Refines (G.pairOrigin x y) :=
            LocalOrigin.Refines.join (huD2.trans hol) (huE.trans hor)
          obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
          have hdom3 : (G3.handles.val dx).Refines (G.pairOrigin x y) := by
            rw [hg3.vals dx dv (hs2.vals dx dv hdv)]
            exact huD2.trans hol
          have hcaptures : ((G3.pairOrigin x y).join (G3.handles.val dx)).Refines (G.pairOrigin x y) := by
            have hpairs : G3.pairOrigin x y = G.pairOrigin x y := by
              simp only [Ghost.pairOrigin, hg03.vals x xv hxv, hg03.vals y yv hyv]
            rw [hpairs]
            exact LocalOrigin.Refines.join (LocalOrigin.Refines.refl _) hdom3
          refine ⟨G4, Δ4, hg03.trans hg4 hs03, hf03.trans hf4, hi4, hs03.trans hs4, ?_⟩
          intro verdict hr hv
          have hbodies := (hq4 verdict hr hv).restrict hcaptures
          have hd0 := ((((hatD.evidence trivial).grow hg2.locals).grow hg3.locals).grow hg4.locals).restrict hol
          have he0 := (((hatE.evidence trivial).grow hg3.locals).grow hg4.locals).restrict hor
          have hdc := (((hq3 true rfl rfl).grow_congruence hg4.locals).reframe hf4).restrict hdoms
          intro Δ'' hcur ho hps hscope
          obtain ⟨B, C, hiB, hiC, hcBC⟩ := hbodies Δ'' hcur ho hps hscope
          have hσ : σ.Below Δ.depth := by cases useApply <;> simpa [congruentBinder, CVal.Below] using hba
          have hσ' : σ'.Below Δ.depth := by cases useApply <;> simpa [congruentBinder, CVal.Below] using hbb
          refine .inl (cong_binder (hd0 Δ'' hcur ho) (he0 Δ'' hcur ho) (hdc Δ'' hcur ho hps hscope)
            (hσ.mono ?_) (hσ'.mono ?_) ((hscD _ hba).mono ?_) ((hscE _ hbb).mono ?_) hiB hiC hcBC)
          all_goals rw [hf03.depth]

/-- A neutral's spine origin refines the origin of its value handle. -/
theorem neutral_spine_origins {W G Δ names self v rh sp ch es}
    (hi : Inv W G Δ names self)
    (hr : ReadsVal (Rd.ofEngine names self) v (.neutral ch es))
    (hv : nbe.View.val ⟨self.t, self.s, self.nodes, self.meta, self.env,
      alloc.vec.Vec.deref self.locals, self.known⟩ v = ok (.Neutral rh sp)) :
    (self.s.spines.val[sp.val]?).isSome ∧ UsableBy (G.handles.val v) (G.handles.spine sp) := by
  cases hr with
  | neutral hs hh hsp =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv' := view_val_of_slot ⟨self.t, self.s, self.nodes, self.meta, self.env,
      alloc.vec.Vec.deref self.locals, self.known⟩ v slot hslot
    rw [hval] at hv'
    cases Result.ok_injective (hv'.symm.trans hv)
    have hso := hi.handles.slots v slot hslot
    rw [hval] at hso
    exact ⟨hso.1, hso.2.1⟩

/-- Structural congruence compares neutral spines, binder domains and bodies,
 universe levels, and natural-number payloads. -/
theorem congruent_step_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.congruent_step W names (Proof.Core.body fs) := by
  intro self x y budget out h G Δ a b hi hx hy hba hbb hux huy
  dsimp only [Proof.Core.congruent_step, Proof.Core.body] at h
  have hfalse : ∀ out, ok (.Ok false, self, budget) = ok out →
      EnginePost W names G Δ self (out.1, out.2.1) (fun Δ' G' _ r => r = true →
        AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => Derives W Δ'' (.cong a b) ∨ Derives W Δ'' (.cong b a)) := by
    intro out heq
    cases Result.ok_injective heq
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr ht => by cases hr; cases ht⟩
  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective hv
  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
  obtain ⟨vx, hvx, h⟩ := bind_eq_ok h
  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
  obtain ⟨vy, hvy, h⟩ := bind_eq_ok h
  cases vx with
  | Neutral rh sx =>
    cases vy with
    | Neutral rh1 sy =>
      obtain ⟨ch, xs, rfl, hheadX, hspX⟩ := neutral_of_runtime hx hvx
      obtain ⟨ch1, ys, rfl, hheadY, hspY⟩ := neutral_of_runtime hy hvy
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨⟨same, en1⟩, hsame, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
        NeedsBC.sameHead_spec W names self x y same en1 hsame G Δ ch xs ch1 ys hi hx hy hux huy
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      split at h
      · rename_i hhead
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨view1, hv1, h⟩ := bind_eq_ok h
        cases Result.ok_injective hv1
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨lenX, hlenX, h⟩ := bind_eq_ok h
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨lenY, hlenY, h⟩ := bind_eq_ok h
        have hlenX' := spine_len_spec hi1.store.spines (hspX.mono hs1.toStoreExtends) hlenX
        have hlenY' := spine_len_spec hi1.store.spines (hspY.mono hs1.toStoreExtends) hlenY
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        split at h
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr ht => by cases hr; cases ht⟩
        · rename_i hlenEq
          have hlen : xs.length = ys.length := by
            have hlenEq : lenX.val = lenY.val := by simpa using hlenEq
            omega
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨loopOut, hloop, h⟩ := bind_eq_ok h
          obtain ⟨hslotX, huSpX⟩ := neutral_spine_origins hi hx hvx
          obtain ⟨hslotY, huSpY⟩ := neutral_spine_origins hi hy hvy
          obtain ⟨nodeX, hnodeX⟩ := Option.isSome_iff_exists.mp hslotX
          obtain ⟨nodeY, hnodeY⟩ := Option.isSome_iff_exists.mp hslotY
          let o := G.pairOrigin x y
          obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
            ih.congruent_step_loop en1 x y budget rh sx rh1 sy sx sy sx sy self.env
              en1.nodes en1.meta en1.env loopOut hloop G1 Δ1 xs ys o hi1
              (hspX.mono hs1.toStoreExtends) (hspY.mono hs1.toStoreExtends) hlen (by rw [hf1.depth]; exact hba.2)
              (by rw [hf1.depth]; exact hbb.2)
              (by rw [hg1.spines _ _ hnodeX]; exact huSpX.trans (LocalOrigin.Refines.join_left _ _))
              (by rw [hg1.spines _ _ hnodeY]; exact huSpY.trans (LocalOrigin.Refines.join_right hux huy))
              (hf1.allows (LocalOrigin.join_allows hux huy))
          refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, ?_, ?_, ?_⟩
          · cases loopOut <;> simp only [bind_ok] at h <;> cases Result.ok_injective h <;> exact hi2
          · cases loopOut <;> simp only [bind_ok] at h <;> cases Result.ok_injective h <;> exact hs1.trans hs2
          · intro verdict hr ht
            have hspines := hq2 verdict (by
              cases loopOut <;> simp only [bind_ok] at h <;> cases Result.ok_injective h <;> exact hr) ht
            intro Δ' hc ho hp hs
            exact .inl (.congNeutral (hq1 same rfl hhead) (hspines Δ' hc ho hp hs))
      · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr ht => by cases hr; cases ht⟩
    | _ => all_goals simp only [bind_ok] at h; exact hfalse out h
  | Lam d env body =>
    cases vy with
    | Lam d' env' body' =>
      obtain ⟨σ, rfl⟩ := lam_of_runtime hx hvx
      obtain ⟨σ', rfl⟩ := lam_of_runtime hy hvy
      simp only [bind_ok] at h
      exact compareBinders_spec W names fs ih (useApply := true) h hi hx hy hba hbb hux huy
    | _ => all_goals simp only [bind_ok] at h; exact hfalse out h
  | Pi d env body =>
    cases vy with
    | Pi d' env' body' =>
      obtain ⟨σ, rfl⟩ := pi_of_runtime hx hvx
      obtain ⟨σ', rfl⟩ := pi_of_runtime hy hvy
      simp only [bind_ok] at h
      exact compareBinders_spec W names fs ih (useApply := false) h hi hx hy hba hbb hux huy
    | _ => all_goals simp only [bind_ok] at h; exact hfalse out h
  | «Sort» l =>
    cases vy with
    | «Sort» l' =>
      obtain ⟨u, rfl, hu⟩ := sort_of_runtime hx hvx
      obtain ⟨v, rfl, hv⟩ := sort_of_runtime hy hvy
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨⟨same, en1⟩, hlevel, h⟩ := bind_eq_ok h
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := levelEq_spec hi hu hv hlevel
      refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr ht => ?_⟩
      cases hr
      rw [hq1 same rfl ht]
      exact fun _ _ _ _ _ => .inl (.congConv .convRefl)
    | _ => all_goals simp only [bind_ok] at h; exact hfalse out h
  | Nat ix =>
    cases vy with
    | Nat iy =>
      obtain ⟨nx, rfl, hnx⟩ := nat_of_runtime hx hvx
      obtain ⟨ny, rfl, hny⟩ := nat_of_runtime hy hvy
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨ix', hix, h⟩ := bind_eq_ok h
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨bx, hbx, h⟩ := bind_eq_ok h
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨iy', hiy, h⟩ := bind_eq_ok h
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨by', hby, h⟩ := bind_eq_ok h
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨same, heq, h⟩ := bind_eq_ok h
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _, fun _ hr ht => ?_⟩
      cases hr
      have hixVal : ix'.val = ix.val := by
        simp only [lift, Result.ok.injEq] at hix
        rw [← hix, U32.cast_Usize_val_eq]
      have hiyVal : iy'.val = iy.val := by
        simp only [lift, Result.ok.injEq] at hiy
        rw [← hiy, U32.cast_Usize_val_eq]
      have hbx' := vec_index hbx
      have hby' := vec_index hby
      rw [hixVal] at hbx'
      rw [hiyVal] at hby'
      obtain ⟨bx', hbx'', hnx'⟩ := hnx
      obtain ⟨by'', hby'', hny'⟩ := hny
      cases Option.some.inj (hbx'.symm.trans hbx'')
      cases Option.some.inj (hby'.symm.trans hby'')
      have heq' : nx = ny := by
        rw [ht] at heq
        simp only [alloc.sync.Arc.eq, num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint,
          num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq, Result.ok.injEq, decide_eq_true_eq] at heq
        exact hnx'.trans (heq.trans hny'.symm)
      rw [heq']
      exact fun _ _ _ _ _ => .inl (.congConv .convRefl)
    | _ => all_goals simp only [bind_ok] at h; exact hfalse out h
  | LamType | Str | Unused => all_goals simp only [bind_ok] at h; exact hfalse out h

end Kernel.Proof.Nbe
