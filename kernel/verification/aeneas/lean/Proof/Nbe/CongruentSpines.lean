import Proof.Nbe.ConversionEffects
import Proof.Nbe.ReductionReads

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Elimination scope bounds split over concatenation. -/
theorem CElim.belowAll_append (k : Nat) (xs ys : List CElim) :
    CElim.BelowAll k (xs ++ ys) ↔ CElim.BelowAll k xs ∧ CElim.BelowAll k ys := by
  induction xs with
  | nil => simp [CElim.BelowAll]
  | cons e xs ih => cases e <;> simp [CElim.BelowAll, ih, and_assoc]

/-- Every elimination sequence is congruent to itself. -/
theorem congElims_refl (W : World) (Δ : Ctx) (es : List CElim) : Derives W Δ (.congElims es es) := by
  induction es with
  | nil => exact .congElimsNil
  | cons e es ih => cases e with
    | app a => exact .congElimsApp (dir := true) (fun _ => .congConv .convRefl) (fun h => Bool.noConfusion h) ih
    | proj n i => exact .congElimsProj ih

/-- Structural elimination congruence composes over concatenation. -/
theorem congElims_append {W Δ xs ys tailX tailY}
    (h : Derives W Δ (.congElims xs ys)) (ht : Derives W Δ (.congElims tailX tailY)) :
    Derives W Δ (.congElims (xs ++ tailX) (ys ++ tailY)) := by
  induction xs generalizing ys with
  | nil => cases h; exact ht
  | cons e xs ih =>
    cases h with
    | congElimsApp ha ha' hs => exact .congElimsApp ha ha' (ih hs)
    | congElimsProj hs => exact .congElimsProj (ih hs)

/-- A nonempty spine reading exposes its last elimination and predecessor. -/
theorem Reads.spine_node {R : Rd} {sp node es}
    (hne : sp ≠ 0#u32) (hn : R.s.spines.val[sp.val]? = some node)
    (hr : Reads R .spine sp es) :
    ∃ pre ce, es = pre ++ [ce] ∧ Reads R .spine node.prev pre ∧ Reads R .elim node.elim ce := by
  cases hr with
  | nil => contradiction
  | snoc _ hn' hp he =>
    cases Option.some.inj (hn.symm.trans hn')
    exact ⟨_, _, rfl, hp, he⟩

/-- Distinct equally long spine readings both have a nonempty final node. -/
theorem spine_ne_zero_of_ne {R : Rd} {sx sy xs ys}
    (hx : Reads R .spine sx xs) (hy : Reads R .spine sy ys)
    (hlen : xs.length = ys.length) (hne : sx ≠ sy) : sx ≠ 0#u32 ∧ sy ≠ 0#u32 := by
  have go : ∀ {sx sy xs ys}, Reads R .spine sx xs → Reads R .spine sy ys →
      xs.length = ys.length → sx ≠ sy → sx ≠ 0#u32 := by
    intro sx sy xs ys hx hy hlen hne hz
    subst sx
    have hxnil := Reads.functional hx (Reads.nil (R := R))
    subst xs
    have hynil : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst ys
    exact hne (spine_reads_nil hy).symm
  exact ⟨go hx hy hlen hne, go hy hx hlen.symm (Ne.symm hne)⟩

/-- A projection comparison certifies both its declaration and field index. -/
theorem projection_eq_true {n i m j : U32}
    (h : nbe.Elim.Insts.CoreCmpPartialEqElim.eq (.Proj n i) (.Proj m j) = ok true) :
    n = m ∧ i = j := by
  by_cases hij : i = j
  · subst j
    simp [nbe.Elim.Insts.CoreCmpPartialEqElim.eq, nbe.Elim.read_discriminant,
      lift, core.cmp.impls.PartialEqU32.eq, bind_ok] at h
    exact ⟨h, rfl⟩
  · simp [nbe.Elim.Insts.CoreCmpPartialEqElim.eq, nbe.Elim.read_discriminant,
      lift, core.cmp.impls.PartialEqU32.eq, bind_ok, hij] at h

/-- The congruence spine loop compares final nodes and recurses to the shared
 prefix, preserving every argument's scope and origin. -/
theorem congruent_step_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.congruent_step_loop W names (Proof.Core.body fs) := by
  intro self x y budget rh sx rh1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 out h
    G Δ xs ys o hi hx hy hlen hbX hbY huX huY ho
  dsimp only [Proof.Core.congruent_step_loop, Proof.Core.body] at h
  split at h
  · rename_i hne
    have hne : sx2 ≠ sy2 := by simpa only [bne_iff_ne] using hne
    obtain ⟨hnX, hnY⟩ := spine_ne_zero_of_ne hx hy hlen hne
    obtain ⟨ix, hix, h⟩ := bind_eq_ok h
    obtain ⟨nx, hnx, h⟩ := bind_eq_ok h
    obtain ⟨iy, hiy, h⟩ := bind_eq_ok h
    obtain ⟨ny, hny, h⟩ := bind_eq_ok h
    have hixVal : ix.val = sx2.val := by
      simp only [lift, Result.ok.injEq] at hix
      rw [← hix, U32.cast_Usize_val_eq]
    have hiyVal : iy.val = sy2.val := by
      simp only [lift, Result.ok.injEq] at hiy
      rw [← hiy, U32.cast_Usize_val_eq]
    have hnx' := vec_index hnx
    have hny' := vec_index hny
    rw [hixVal] at hnx'
    rw [hiyVal] at hny'
    obtain ⟨px, cx, rfl, hpx, hcx⟩ := hx.spine_node hnX hnx'
    obtain ⟨py, cy, rfl, hpy, hcy⟩ := hy.spine_node hnY hny'
    obtain ⟨hbpx, hbcx⟩ := (CElim.belowAll_append _ _ _).mp hbX
    obtain ⟨hbpy, hbcy⟩ := (CElim.belowAll_append _ _ _).mp hbY
    have hplen : px.length = py.length := by simpa using hlen
    obtain ⟨hprevX, huPrevX, hargX⟩ := hi.handles.spines sx2 nx hnX hnx'
    obtain ⟨hprevY, huPrevY, hargY⟩ := hi.handles.spines sy2 ny hnY hny'
    have finish : ∀ en budget1 G1 Δ1,
        GhostExtends G G1 (Rd.ofEngine names self) → FrameGrows Δ Δ1 → Inv W G1 Δ1 names en →
        EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en) →
        AtOrigin G1 o Δ1 (fun Δ'' => Derives W Δ'' (.congElims [cx] [cy])) →
        Proof.Core.congruent_step_loop fs en x y budget1 rh sx rh1 sy sx1 sy1 nx.prev ny.prev e1 s s1 e2 = ok out →
        EnginePost W names G Δ self
          (match out with | .inl t => (t.1, t.2.1) | .inr p => (.Ok true, p.1))
          (fun Δ' G' _ result => result = true → AtOrigin G' o Δ' fun Δ'' =>
            Derives W Δ'' (.congElims (px ++ [cx]) (py ++ [cy]))) := by
      intro en budget1 G1 Δ1 hg1 hf1 hi1 hs1 hlast hloop
      obtain ⟨nxprev, hnxprev⟩ := Option.isSome_iff_exists.mp hprevX
      obtain ⟨nyprev, hnyprev⟩ := Option.isSome_iff_exists.mp hprevY
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
        ih.congruent_step_loop en x y budget1 rh sx rh1 sy sx1 sy1 nx.prev ny.prev e1 s s1 e2 out hloop
          G1 Δ1 px py o hi1 (hpx.mono hs1) (hpy.mono hs1) hplen
          (by rw [hf1.depth]; exact hbpx) (by rw [hf1.depth]; exact hbpy)
          (by rw [hg1.spines _ _ hnxprev]; exact huPrevX.trans huX)
          (by rw [hg1.spines _ _ hnyprev]; exact huPrevY.trans huY) (hf1.allows ho)
      refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, ?_⟩
      intro verdict hr ht Δ' hc hoa hp hs
      have hp' := hq2 verdict hr ht Δ' hc hoa hp hs
      have hl' := (hlast.evidence trivial).grow hg2.locals
      exact congElims_append hp' (hl' Δ' hc hoa)
    cases hex : nx.elim with
    | App ax =>
      rw [hex] at hcx
      cases hcx with
      | app ha =>
        cases hey : ny.elim with
        | Proj n i =>
          repeat' (first | dsimp! at h | simp only [hex, hey, bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
            fun _ hr ht => by cases hr; cases ht⟩
        | App ay =>
          rw [hey] at hcy
          cases hcy with
          | app hb =>
            repeat' (first | dsimp! at h | simp only [hex, hey, bind_ok, Aeneas.Std.bind_assoc] at h)
            obtain ⟨⟨result, en1, budget1⟩, hcompare, h⟩ := bind_eq_ok h
            have huax := (hargX ax hex).2.trans huX
            have huay := (hargY ay hey).2.trans huY
            obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
              ih.congruent self ax ay budget _ hcompare G Δ _ _ hi ha hb
                hbcx.1 hbcy.1 (huax _ ho) (huay _ ho)
            cases result with
            | Err err =>
              repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
              cases Result.ok_injective h
              exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
            | Ok same =>
              repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
              split at h
              · rename_i hsame
                repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                apply finish en1 budget1 G1 Δ1 hg1 hf1 hi1 hs1 _ h
                have hl := (hq1 same rfl hsame).restrict (LocalOrigin.Refines.join huax huay)
                intro Δ' hc hoa hp hs
                obtain ⟨dir, hf, hr⟩ := Derives.cong_oriented (hl Δ' hc hoa hp hs)
                exact .congElimsApp (dir := dir) hf hr .congElimsNil
              · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                cases Result.ok_injective h
                exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr ht => by cases hr; contradiction⟩
    | Proj n i =>
      rw [hex] at hcx
      cases hcx
      cases hey : ny.elim with
      | App ay =>
        repeat' (first | dsimp! at h | simp only [hex, hey, bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
          fun _ hr ht => by cases hr; cases ht⟩
      | Proj m j =>
        rw [hey] at hcy
        cases hcy
        repeat' (first | dsimp! at h | simp only [hex, hey, bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨same, heq, h⟩ := bind_eq_ok h
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        split at h
        · rename_i hsame
          subst same
          have heq' : n = m ∧ i = j := projection_eq_true (by simpa only [hex, hey] using heq)
          obtain ⟨rfl, rfl⟩ := heq'
          simp only [heq, bind_ok, ite_true] at h
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          exact finish self budget G Δ (GhostExtends.refl G _) (FrameGrows.refl Δ) hi
            (EngineExtends.refl _) (fun _ _ _ _ _ => .congElimsProj .congElimsNil) h
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
            fun _ hr ht => by cases hr; contradiction⟩
  · rename_i heq
    have heq : sx2 = sy2 := by apply UScalar.eq_of_val_eq; simpa using heq
    subst sy2
    have heq := Reads.functional hx hy
    subst ys
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr _ => by cases hr; exact fun Δ' _ _ _ _ => congElims_refl W Δ' xs⟩

end Kernel.Proof.Nbe
