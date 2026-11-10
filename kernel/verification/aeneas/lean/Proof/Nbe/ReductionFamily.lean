import Proof.Nbe.ReductionMajor

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Zip exhaustion ends one input; a yielded pair removes a head from each input. -/
theorem zip_next_remaining
    {iter iter' : core.iter.adapters.zip.Zip (core.slice.iter.Iter nbe.V) (core.slice.iter.Iter nbe.V)}
    {o : Option (nbe.V × nbe.V)}
    (h : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter nbe.V)
      (core.iter.traits.iterator.IteratorSliceIter nbe.V) iter = ok (o, iter')) :
    match o with
    | none => iter.fst.slice.val.drop iter.fst.i = [] ∨ iter.snd.slice.val.drop iter.snd.i = []
    | some (a, b) =>
      iter.fst.slice.val.drop iter.fst.i = a :: iter'.fst.slice.val.drop iter'.fst.i ∧
      iter.snd.slice.val.drop iter.snd.i = b :: iter'.snd.slice.val.drop iter'.snd.i := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h
  obtain ⟨⟨a, ia⟩, ha, h⟩ := bind_eq_ok h
  cases a with
  | none =>
    dsimp! at h
    cases Result.ok_injective h
    exact Or.inl (slice_next_remaining ha)
  | some a =>
    dsimp! at h
    obtain ⟨⟨b, ib⟩, hb, h⟩ := bind_eq_ok h
    cases b with
    | none =>
      dsimp! at h
      cases Result.ok_injective h
      exact Or.inr (slice_next_remaining hb)
    | some b =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨slice_next_remaining ha, slice_next_remaining hb⟩

/-- The same-family loop derives conversion of every remaining argument pair. -/
theorem same_family_instance_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.same_family_instance_loop W names (Proof.Core.body fs) := by
  intro iter self actual expected actual1 expected1 an al asp en el esp aa ea s s1 s2 s3 e
    s4 s5 e1 s6 s7 e2 out h G Δ xs ys key o hinv hk hu hxs hys hlen
  dsimp only [Proof.Core.same_family_instance_loop, Proof.Core.body] at h
  obtain ⟨⟨arg, iter'⟩, hi, h⟩ := bind_eq_ok h
  have hit := zip_next_remaining hi
  cases arg with
  | none =>
    have hxy : xs = [] ∧ ys = [] := by
      rcases hit with hx | hy
      · rw [hx] at hxs
        cases hxs
        exact ⟨rfl, List.eq_nil_of_length_eq_zero hlen.symm⟩
      · rw [hy] at hys
        cases hys
        exact ⟨List.eq_nil_of_length_eq_zero hlen, rfl⟩
    obtain ⟨rfl, rfl⟩ := hxy
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun b hb _ => by cases hb; exact fun _ _ _ _ _ => .convArgsNil⟩
  | some pair =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨hitx, hity⟩ := hit
    rw [hitx] at hxs
    rw [hity] at hys
    cases hxs with
    | @cons _ ca _ cxs ha hxs =>
      cases hys with
      | @cons _ cb _ cys hb hys =>
        obtain ⟨ha, hba, hua⟩ := ha
        obtain ⟨hb, hbb, hub⟩ := hb
        dsimp! at h
        obtain ⟨⟨r, en1⟩, hc, h⟩ := bind_eq_ok h
        obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
          ih.conv_types self a b _ hc G Δ ca cb hinv ha hb (hba _ hk) (hbb _ hk) (hua _ hu) (hub _ hu)
        cases r with
        | Err err =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
        | Ok verdict =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          split at h
          · rename_i htrue
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
              ih.same_family_instance_loop iter' en1 actual expected actual1 expected1 an al asp
                en el esp aa ea s s1 s2 s3 e s4 s5 e1 s6 s7 e2 out h G1 Δ1 cxs cys key o hinv1
                (by rw [hfg1.depth]; exact hk) (hfg1.usable hu) (ArgsIn.grow hxs hx1 hg1)
                (ArgsIn.grow hys hx1 hg1) (by simpa using hlen)
            have href : (G.pairOrigin a b).Refines o := LocalOrigin.Refines.join hua hub
            have hat := (((hq1 verdict rfl htrue).restrict href).grow hg2.locals).frameGrows hfg2
            refine ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
              fun v hv ht d hd ho hps hss => ?_⟩
            obtain ⟨dir, hf, hr⟩ := (hat d hd ho hps hss).oriented
            exact .convArgsCons (dir := dir) hf hr (hq2 v hv ht d hd ho hps hss)
          · rename_i hfalse
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun v hv ht => by cases hv; exact False.elim (hfalse ht)⟩

end Kernel.Proof.Nbe
