import Proof.Levels.Positive

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

noncomputable local instance : DecidableEq level_ast.Univ := Classical.decEq _

instance (node : level_ast.Univ) (i : Nat) : Decidable (Earlier node i) := by
  cases node <;> simp only [Earlier] <;> infer_instance

@[simp] theorem same_spec (a b : level_ast.Univ) :
    verified_level_store.same a b = ok (decide (a = b)) := by
  classical
  cases a <;> cases b <;>
    simp [verified_level_store.same, lift, core.cmp.impls.PartialEqU32.eq] <;> split <;> simp_all

@[simp] theorem fits_spec (node : level_ast.Univ) (length : Usize) :
    verified_level_store.fits node length = ok (decide (Earlier node length.val)) := by
  cases node <;>
    simp [verified_level_store.fits, Earlier, lift, UScalar.lt_equiv,
      ] <;> split <;> simp_all

@[step] theorem same_progress (a b : level_ast.Univ) :
    verified_level_store.same a b ⦃ r => r = true ↔ a = b ⦄ := by
  rw [same_spec]
  simp [WP.spec_ok]

@[step] theorem fits_progress (node : level_ast.Univ) (length : Usize) :
    verified_level_store.fits node length ⦃ r => r = true ↔ Earlier node length.val ⦄ := by
  rw [fits_spec]
  simp [WP.spec_ok]

/-- Successful interning preserves old handles and gives the returned handle the requested structural reading. No invariant is required of the interner's hints. -/
theorem intern_spec {names source hints node u out}
    (hw : ArenaWF source)
    (hn : NodeReads names source node u)
    (h : verified_level_store.intern source hints node = ok out) :
    ArenaExtends source out.2.1 ∧
      (∀ i, out.1 = some i → LevelReads names out.2.1 i u) ∧
      (arenaData out.2.1 = arenaData source ∨
        arenaData out.2.1 = arenaData source ++ [node] ∧ Earlier node (arenaData source).length) := by
  unfold verified_level_store.intern at h
  obtain ⟨length, hlen, h⟩ := bind_eq_ok h
  simp only [fits_spec, bind_ok] at h
  split at h
  · rename_i hfits
    have hfit : Earlier node (arenaData source).length := by simpa [arena_len hlen hw.base] using hfits
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      simp only [bind_ok] at h
      split at h
      · cases Result.ok_injective h
        exact ⟨.refl _, (fun _ hi => by cases hi), .inl rfl⟩
      · simp only [lift, bind_ok] at h
        split at h
        · cases Result.ok_injective h
          exact ⟨.refl _, (fun _ hi => by cases hi), .inl rfl⟩
        · obtain ⟨source', hp, h⟩ := bind_eq_ok h
          obtain ⟨hints', _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have he := arena_push_extends hp
          refine ⟨he, ?_, .inr ⟨arena_push hp, hfit⟩⟩
          intro i hi
          cases Option.some.inj hi
          apply (hn.mono he).at
          rw [arena_push hp]
          have hl := arena_len hlen hw.base
          have hc : (UScalar.cast .U32 length).val = length.val := by
            have hm : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits, UScalarTy.numBits]
            simp only [UScalar.cast_val_eq]
            apply Nat.mod_eq_of_lt
            scalar_tac
          rw [hc, hl]
          simp
    | some index =>
      try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
      obtain ⟨old, hget, h⟩ := bind_eq_ok h
      cases old with
      | none =>
        simp only [bind_ok] at h
        split at h
        · cases Result.ok_injective h
          exact ⟨.refl _, (fun _ hi => by cases hi), .inl rfl⟩
        · split at h
          · cases Result.ok_injective h
            exact ⟨.refl _, (fun _ hi => by cases hi), .inl rfl⟩
          · obtain ⟨source', hp, h⟩ := bind_eq_ok h
            obtain ⟨hints', _, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            have he := arena_push_extends hp
            refine ⟨he, ?_, .inr ⟨arena_push hp, hfit⟩⟩
            intro i hi
            cases Option.some.inj hi
            apply (hn.mono he).at
            rw [arena_push hp]
            have hl := arena_len hlen hw.base
            have hc : (UScalar.cast .U32 length).val = length.val := by
              have hm : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits, UScalarTy.numBits]
              simp only [UScalar.cast_val_eq]
              apply Nat.mod_eq_of_lt
              scalar_tac
            rw [hc, hl]
            simp
      | some old =>
        simp only [same_spec, bind_ok] at h
        split at h
        · next hsame =>
          have hsame' : old = node := by simpa using hsame
          subst old
          simp only [bind_ok] at h
          cases Result.ok_injective h
          refine ⟨.refl _, ?_, .inl rfl⟩
          intro i hi
          cases Option.some.inj hi
          apply hn.at
          have := arena_try_get hget hw
          simpa using this
        · simp only [bind_ok] at h
          split at h
          · cases Result.ok_injective h
            exact ⟨.refl _, (fun _ hi => by cases hi), .inl rfl⟩
          · split at h
            · cases Result.ok_injective h
              exact ⟨.refl _, (fun _ hi => by cases hi), .inl rfl⟩
            · obtain ⟨source', hp, h⟩ := bind_eq_ok h
              obtain ⟨hints', _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              have he := arena_push_extends hp
              refine ⟨he, ?_, .inr ⟨arena_push hp, hfit⟩⟩
              intro i hi
              cases Option.some.inj hi
              apply (hn.mono he).at
              rw [arena_push hp]
              have hl := arena_len hlen hw.base
              have hc : (UScalar.cast .U32 length).val = length.val := by
                have hm : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits, UScalarTy.numBits]
                simp only [UScalar.cast_val_eq]
                apply Nat.mod_eq_of_lt
                scalar_tac
              rw [hc, hl]
              simp
  · cases Result.ok_injective h
    exact ⟨.refl _, (fun _ hi => by cases hi), .inl rfl⟩

/-- Appending a readable constructor with earlier children preserves the universe invariant. -/
theorem LevelArenaWF.append {names a b node u}
    (hw : LevelArenaWF names a) (hn : NodeReads names a node u)
    (he : Earlier node (arenaData a).length)
    (hb : arenaData b = arenaData a ++ [node]) (hs : ArenaWF b) : LevelArenaWF names b := by
  have hg : ArenaExtends a b := arenaExtends_of_prefix (by rw [hb]; exact List.prefix_append _ _)
  refine ⟨hg _ _ hw.zero, ?_, ?_, hs⟩
  · intro i x hi
    rw [hb] at hi
    by_cases hlt : i < (arenaData a).length
    · rw [List.getElem?_append_left hlt] at hi
      exact hw.earlier i x hi
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hlt)] at hi
      have hidx := (List.getElem_of_getElem? hi).choose
      simp only [List.length_singleton] at hidx
      have hi' : i = (arenaData a).length := by omega
      subst i
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst x
      exact he
  · intro i x hi
    rw [hb] at hi
    by_cases hlt : i.val < (arenaData a).length
    · rw [List.getElem?_append_left hlt] at hi
      obtain ⟨v, hv⟩ := hw.reads i x hi
      exact ⟨v, hv.mono (.refl _) hg⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hlt)] at hi
      have hidx := (List.getElem_of_getElem? hi).choose
      simp only [List.length_singleton] at hidx
      have hi' : i.val = (arenaData a).length := by omega
      refine ⟨u, (hn.mono hg).at ?_⟩
      rw [hb, hi']
      simp

/-- Interning maintains the readable, topologically ordered universe arena. -/
theorem intern_wf {names source hints node u out}
    (hw : LevelArenaWF names source) (hn : NodeReads names source node u)
    (h : verified_level_store.intern source hints node = ok out) :
    LevelArenaWF names out.2.1 := by
  rcases (intern_spec hw.storage hn h).2.2 with heq | ⟨ha, he⟩
  · refine ⟨?_, ?_, ?_, intern_arena_wf hw.storage h⟩
    · simpa [heq] using hw.zero
    · intro i node hi
      exact hw.earlier i node (by simpa [heq] using hi)
    · intro i node hi
      obtain ⟨v, hv⟩ := hw.reads i node (by simpa [heq] using hi)
      exact ⟨v, hv.mono (.refl _) (intern_spec hw.storage hn h).1⟩
  · exact hw.append hn he ha (intern_arena_wf hw.storage h)

end Kernel.Proof.Levels
