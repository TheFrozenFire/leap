import Proof.Nbe.LocalMapBE
import Proof.Nbe.LocalGapBE
import Proof.Nbe.Evaluation

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- A usable origin refines its current local context. -/
theorem LocalOrigin.refines_context {o : LocalOrigin} {Δ : Ctx} (h : o.Allows Δ) :
    o.Refines (.dependent Δ.context) := by
  cases o with
  | independent => exact .independent _
  | dependent c => exact fun Δ' h' => h'.trans h

/-- Lazy local types contain no rigid variables because they were evaluated under ROOT. -/
theorem Inv.local_closed {W G Δ names self} (h : Inv W G Δ names self) {i l}
    (hl : Δ.locals i = some l) : Closed (l.code i) := by
  obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
  obtain ⟨a, ha, hc, hp, hv⟩ := h.prefixes.locals l.id info hi
  have heq := Reads.functional ha hr
  subst a
  exact fun k => ⟨hc k, trivial⟩

/-- A created local and its captured type and value stay within any prefix containing its index. -/
theorem Inv.local_prefix {W G Δ names self} (h : Inv W G Δ names self) {i l n}
    (hl : Δ.locals i = some l) (hi : i < n) : (l.code i).LocalPrefix W n := by
  obtain ⟨info, term, ht, hinfo, hidx, hvalue, hr, he⟩ := h.frame.locals i l hl
  obtain ⟨a, ha, hc, hp, hv⟩ := h.prefixes.locals l.id info hinfo
  have heq := Reads.functional ha hr
  subst a
  rw [hidx] at hp hv
  exact ⟨⟨hi, hp.mono (Nat.le_of_lt hi), fun e he =>
    (hv e (hvalue.trans he)).mono (Nat.le_of_lt hi)⟩, trivial⟩

/-- A represented local of the current context has replayable local-lookup evidence. -/
theorem local_hit {W G Δ names self} (h : Inv W G Δ names self) (i : U32) (l : LocalCode)
    (hl : Δ.locals i.val = some l) (v : nbe.V)
    (hv : ReadsVal (Rd.ofEngine names self) v (l.code i.val))
    (hu : (G.handles.val v).Refines (.dependent Δ.context)) :
    EnginePost W names G Δ self (.Ok v, self) (fun Δ' G' =>
      ValOut (fun _ => True) (.dependent Δ.context)
        (fun Δ'' a => ∃ l, Δ''.locals i.val = some l ∧ a = l.code i.val) Δ' G') := by
  refine ⟨G, Δ, .refl _ _, .refl _, h, .refl _, fun w hw => ?_⟩
  cases hw
  refine ⟨l.code i.val, hv, fun k _ => h.local_closed hl k, hu, ?_⟩
  intro Δ'' hc ho hp hs
  refine ⟨l, ?_, rfl⟩
  have hctx : Δ''.context = Δ.context := ho
  rw [hc, hctx, ← h.current]
  exact hl

/-- Local lookup evaluates a missing declaration's type below its own index, then allocates its head jointly. -/
theorem local_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    LocalSemantics W names (Proof.Core.«local» (Proof.Core.body fs)) := by
  intro self i out h G Δ hinv
  dsimp only [Proof.Core.«local», Proof.Core.body] at h
  obtain ⟨i1, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  cases Result.ok_injective hi
  simp only [alloc.vec.Vec.deref, Slice.from_val, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq, bind_ok] at h
  cases ht : self.locals.val[i.val]? with
  | none =>
    rw [ht] at h
    unfold core.option.Option.ok_or_else at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    obtain ⟨err, herr, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    dsimp only at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, fun _ h => by cases h⟩
  | some decl =>
    obtain ⟨ty, value⟩ := decl
    rw [ht] at h
    simp only [core.option.Option.ok_or_else, bind_ok] at h
    obtain ⟨hit, hget, h⟩ := bind_eq_ok h
    have hlookup := map_get_lookup local_key_eq_spec hget
    cases hit with
    | some v =>
      cases Result.ok_injective h
      obtain ⟨l, hl, hv⟩ := hinv.frame.created i ty value v hlookup
      obtain ⟨hex, horigin⟩ := hinv.cache.localIds self.s.context i ty value v hlookup
      apply local_hit hinv i l hl v hv
      rcases horigin with ho | ho
      · rw [ho]; exact LocalOrigin.Refines.independent _
      · rw [ho, ← hinv.frame.context]; exact .refl _
    | none =>
      have hdecl : Δ.termLocals[i.val]? = some (ty, value) := hinv.frame.termLocals.symm ▸ ht
      obtain ⟨hscope, hvscope⟩ := hinv.termScopes.declarations i.val ty value hdecl
      have hcount : i.val < Δ.termLocals.length := (List.getElem?_eq_some_iff.mp hdecl).1
      have hterms := hscope.mono (Nat.le_of_lt hcount)
      have huRoot : G.UsableEnv Δ nbe.ROOT := by
        change (G.handles.env nbe.ROOT).Allows Δ
        rw [hinv.handles.root]; trivial
      obtain ⟨⟨r, self1⟩, heval, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ := ih.eval self nbe.ROOT ty _ heval G Δ
        (.mk id []) hinv hinv.store.rootEnv trivial huRoot hterms
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
      | Ok typeVal =>
        obtain ⟨a, ha, hsc, huse, hat⟩ := hq1 typeVal rfl
        have hfp := ih.eval_footprint self nbe.ROOT ty _ heval G Δ (.mk id []) hinv
          hinv.store.rootEnv trivial huRoot hterms i.val hinv.prefixes hscope trivial
        have hnone := hinv.local_absent_of_footprint hinv1 hf1 i ty value ht hlookup hfp.1
        obtain ⟨ap, hap, happ⟩ := hfp.2.2 typeVal rfl
        have heq := Reads.functional hap ha
        subst ap
        have hctx : self1.s.context = self.s.context := by
          apply UScalar.eq_of_val_eq
          exact hinv1.frame.context.symm.trans (hf1.context.trans hinv.frame.context)
        have hdecl1 : self1.locals.val[i.val]? = some (ty, value) := by
          rw [← hinv1.frame.termLocals, hf1.termLocals]
          exact hdecl
        have ho : (G.termOrigin W Δ nbe.ROOT ty).Allows Δ1 :=
          hf1.allows (LocalOrigin.join_allows huRoot (termOrigin_allows W Δ ty))
        obtain ⟨idLocal, hid, h⟩ := bind_eq_ok h
        obtain ⟨⟨v, self2⟩, hpush, h⟩ := bind_eq_ok h
        obtain ⟨locals, hlpush, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, table⟩, hputcall, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hput := Terms.map_insert_contents local_key_eq_spec hputcall
        rw [← hctx] at hput
        obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, hq2⟩ := allocate_local hinv1 i ty value typeVal idLocal v
          locals table hnone hdecl1 a ha (fun k => hsc k trivial) happ hvscope
          (LocalOrigin.refines_context (huse Δ1 ho)) (hat.here hinv1.current ho)
          hid hpush hlpush hput
        refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hinv2, hs1.trans hs2, ?_⟩
        intro w hw
        obtain ⟨b, hb, hscb, hub, hatb⟩ := hq2 w hw
        refine ⟨b, hb, hscb, ?_, ?_⟩
        · rw [← hf1.context]; exact hub
        · rw [← hf1.context]; exact hatb

end Kernel.Proof.Nbe
