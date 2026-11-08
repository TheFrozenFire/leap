import Proof.Nbe.LocalBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Local lookup creates locals only below a prefix containing its own index. -/
theorem local_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    LocalFootprintContract W names (Proof.Core.«local» (Proof.Core.body fs)) := by
  intro self i out h G Δ hinv n hp hin
  obtain ⟨Gout, Δout, hgout, hfout, hinvout, hsout, hqout⟩ := local_semantics W names fs ih self i out h G Δ hinv
  have finish : LocalFootprint n self out.2 → PrefixPost W names n self out := by
    intro hfoot
    refine ⟨hfoot, hinvout.prefixes, fun v hv => ?_⟩
    obtain ⟨a, ha, hsc, hu, hat⟩ := hqout v hv
    have ho : (LocalOrigin.dependent Δ.context).Allows Δout := hfout.context
    obtain ⟨l, hl, rfl⟩ := hat.here hinvout.current ho
    exact ⟨l.code i.val, ha, hinvout.local_prefix hl hin⟩
  apply finish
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
    exact .refl _ _
  | some decl =>
    obtain ⟨ty, value⟩ := decl
    rw [ht] at h
    simp only [core.option.Option.ok_or_else, bind_ok] at h
    obtain ⟨hit, hget, h⟩ := bind_eq_ok h
    cases hit with
    | some v => cases Result.ok_injective h; exact .refl _ _
    | none =>
      have hdecl : Δ.termLocals[i.val]? = some (ty, value) := hinv.frame.termLocals.symm ▸ ht
      obtain ⟨hscope, hvscope⟩ := hinv.termScopes.declarations i.val ty value hdecl
      have hcount : i.val < Δ.termLocals.length := (List.getElem?_eq_some_iff.mp hdecl).1
      have hterms := hscope.mono (Nat.le_of_lt hcount)
      have huRoot : G.UsableEnv Δ nbe.ROOT := by
        change (G.handles.env nbe.ROOT).Allows Δ
        rw [hinv.handles.root]; trivial
      obtain ⟨⟨r, self1⟩, heval, h⟩ := bind_eq_ok h
      have hfp := ih.eval_footprint self nbe.ROOT ty _ heval G Δ (.mk id []) hinv
        hinv.store.rootEnv trivial huRoot hterms n hp (hscope.mono (Nat.le_of_lt hin)) trivial
      cases r with
      | Err err => cases Result.ok_injective h; exact hfp.1
      | Ok typeVal =>
        obtain ⟨idLocal, hid, h⟩ := bind_eq_ok h
        obtain ⟨⟨v, self2⟩, hpush, h⟩ := bind_eq_ok h
        obtain ⟨locals, hlpush, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, table⟩, hputcall, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hput := Terms.map_insert_contents local_key_eq_spec hputcall
        obtain ⟨hvlen, vals, hvals, rfl⟩ := push_structure hpush
        apply hfp.1.trans
        intro c j rawTy rawValue hj
        change Model.FiniteMap.lookup table.contents (c, j, rawTy, rawValue) = _
        rw [hput, Model.FiniteMap.lookup_put_other]
        intro heq
        have hji : j = i := (Prod.mk.inj (Prod.mk.inj heq).2).1
        rw [hji] at hj
        omega

/-- Lazy local lookup supplies its semantic result and bounded local-creation footprint. -/
theorem local_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.«local» W names (Proof.Core.body fs) :=
  ⟨local_semantics W names fs ih, local_footprint_body W names fs ih⟩

end Kernel.Proof.Nbe
