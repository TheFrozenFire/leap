import Proof.Nbe.TypingCheckedBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A constant's type is evaluated at its declared universe arity and cached
as a closed value independent of the checking frame. -/
theorem const_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hroot : SubstRootBT W names) :
    Contract.const_type_semantics W names (Proof.Core.body fs) := by
  intro self n l out h G Δ us hinv hl
  dsimp only [Proof.Core.const_type, Proof.Core.body] at h
  obtain ⟨found, hget, h⟩ := bind_eq_ok h
  have hlookup := get_constBT hget
  cases found with
  | some t =>
    cases Result.ok_injective h
    obtain ⟨us', T, hl', hT, hsc, hut, hev⟩ := hinv.cache.constTypes n l t hlookup
    have he := Rd.LvlsReads.functional hl hl'
    subst us'
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _,
      fun _ he => by
        cases he
        exact ⟨T, hT, fun k _ => hsc k, by rw [hut]; exact LocalOrigin.Refines.refl _,
          fun Δ'' hc _ _ _ => hev Δ'' hc trivial⟩⟩
  | none =>
    obtain ⟨view, hv, h⟩ := bind_eq_ok h
    obtain ⟨decl, hd, h⟩ := bind_eq_ok h
    cases decl with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun _ h => by cases h⟩
    | Ok d =>
      obtain ⟨di, hdi, hparams, hty, hfree⟩ := declView_of_invBT W names self view n d G Δ hv hd hinv
      obtain ⟨levels, hlevels, h⟩ := bind_eq_ok h
      have hlen := view_levels_lengthBT hv hlevels hl
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun _ h => by cases h⟩
      · rename_i heq
        have harity : di.params.length = us.length := by
          have heq' : d.params.val.length = levels.val.length := by simpa using heq
          omega
        obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
        obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hroot self n l _ hc1 G Δ us di hinv hl hdi harity
        cases r1 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
        | Ok root =>
          obtain ⟨hr, hro⟩ := hq1 root rfl
          obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
          have hb : (CEnv.root di.params us).Below Δ1.depth := trivial
          obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.eval en1 root d.ty _ hc2 G1 Δ1
            (CEnv.root di.params us) hi1 hr hb (by change (G1.handles.env root).Allows Δ1; rw [hro]; trivial)
            (TermScoped.of_no_free (hty ▸ hfree))
          have ho : G1.termOrigin W Δ1 root d.ty = .independent := by
            unfold Ghost.termOrigin
            rw [hro, ← hty, termOrigin_closed hfree]
            rfl
          have hg02 := hg1.trans hg2 hs1
          have hf02 := hf1.trans hf2
          have hs02 := hs1.trans hs2
          cases r2 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
          | Ok t =>
            obtain ⟨T, hT, hsc, hut, hat⟩ := hq2 t rfl
            rw [ho] at hut hat
            have hsc' : Closed T := fun k => hsc k trivial
            have hut' : G2.handles.val t = .independent := LocalOrigin.refines_independentBT Δ2 hut
            have hat' : AtOrigin G2 .independent Δ2 fun Δ'' => Derives W Δ'' (.constType n us T) :=
              hat.mono fun _ he => .constType hdi harity (hty ▸ he)
            obtain ⟨⟨old, const_types⟩, hc3, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            have hi3 : Inv W G2 Δ2 names { en2 with s := { en2.s with const_types } } := by
              apply hi2.setConstTypesBT const_types
              intro n' l' t' he
              rw [Terms.map_insert_contents const_key_eqBT hc3] at he
              by_cases hk : (n', l') = (n, l)
              · obtain ⟨hn, hl'⟩ := Prod.mk.inj hk
                subst n' l'
                rw [Kernel.Model.FiniteMap.lookup_put_same] at he
                cases Option.some.inj he
                exact ⟨us, T, hs02.lvls hl, hT, hsc', hut', hat'.evidence trivial⟩
              · rw [Kernel.Model.FiniteMap.lookup_put_other _ _ _ _ hk] at he
                exact hi2.cache.constTypes _ _ _ he
            have hs3 := constTypes_store_extendsBT (Rd.ofEngine names en2) const_types
            exact ⟨G2, Δ2, hg02, hf02, hi3, hs02.trans hs3.issued,
              fun _ he => by
                cases he
                exact ⟨T, hT.mono hs3, fun k _ => hsc' k, hut, hat'⟩⟩

end Kernel.Proof.Nbe
