import Proof.Levels.Substitution

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

private theorem slice_index {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

private theorem suffix_get {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi, hx]

/-- A successful identity scan checks that each remaining argument is its corresponding parameter node. -/
theorem identity_loop_spec (ps args : Slice U32) (source : verified_arena.Arena level_ast.Univ)
    (hw : ArenaWF source) (hlen : ps.val.length = args.val.length) :
    ∀ i, verified_level_subst.identity_loop ps args source i = ok (.inr ()) →
      List.Forall₂ (fun p a => (arenaData source)[a.val]? = some (.Param p))
        (ps.val.drop i.val) (args.val.drop i.val) := by
  partial_induct verified_level_subst.identity_loop
  intro f ih i h
  dsimp only at h
  split at h
  · obtain ⟨arg, ha, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨len, hl, h⟩ := bind_eq_ok h
    split at h
    · simp [bind_ok] at h
    · simp only [Aeneas.Std.bind_assoc] at h
      obtain ⟨node, hn, h⟩ := bind_eq_ok h
      cases node <;> try { simp only [bind_ok] at h } <;> try { simp at h }
      next nm =>
        simp only [Aeneas.Std.bind_assoc] at h
        obtain ⟨p, hp, h⟩ := bind_eq_ok h
        split at h
        · simp [bind_ok] at h
        · simp only [Aeneas.Std.bind_assoc, bind_ok] at h
          obtain ⟨next, hs, h⟩ := bind_eq_ok h
          have hi := ih next h
          have he : nm = p := by scalar_tac
          subst nm
          have hn' := arena_get hn hw
          simp only [U32.cast_Usize_val_eq] at hn'
          have hstep := UScalar.add_equiv i 1#usize
          rw [hs] at hstep
          simp only [Result.match.ok] at hstep
          rw [suffix_get (slice_index hp), suffix_get (slice_index ha)]
          exact .cons hn' (by simpa [hstep.2.1] using hi)
  · simp only at h
    have hb : ps.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hb, List.drop_eq_nil_iff.mpr (show args.val.length ≤ i.val by omega)]

/-- The generated identity shortcut establishes the exact structural parameter list, including duplicate declarations. -/
theorem identity_spec {names source ps args ks vs}
    (hw : ArenaWF source)
    (hp : ParamsRead names ps.val ks)
    (ha : List.Forall₂ (LevelReads names source) args.val vs)
    (h : verified_level_subst.identity source ps args = ok true) :
    vs = ks.map ConLeche.Level.param := by
  unfold verified_level_subst.identity at h
  dsimp only at h
  split at h
  · simp at h
  · next hlen =>
    have hlen' : ps.val.length = args.val.length := by scalar_tac
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | inl u => simp at h
    | inr u =>
      cases u
      have hi := identity_loop_spec ps args source hw hlen' 0#usize hr
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at hi
      have aux : ∀ {ps args ks vs},
          ParamsRead names ps ks → List.Forall₂ (LevelReads names source) args vs →
          List.Forall₂ (fun p a => (arenaData source)[a.val]? = some (.Param p)) ps args →
          vs = ks.map ConLeche.Level.param := by
        intro ps args ks vs hp
        induction hp generalizing args vs with
        | nil => intro ha hi; cases hi; cases ha; rfl
        | cons hp hps ih =>
          intro ha hi
          cases hi with
          | cons hn hns =>
            cases ha with
            | cons hv hvs =>
              obtain ⟨nm, hnm, rfl⟩ := hp
              have he := hv.functional (.param hn hnm)
              simp only [List.map_cons, he, ih hvs hns]
      exact aux hp ha hi

private theorem subst_go_params (ks : List ConLeche.Name) (n : ConLeche.Name) :
    ConLeche.Level.subst.go ks (ks.map .param) n = .param n := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [ConLeche.Level.subst.go, ih]

/-- Replacing every parameter by itself leaves a level structurally unchanged. -/
theorem subst_params (ks : List ConLeche.Name) (u : ConLeche.Level) :
    ConLeche.Level.subst ks (ks.map .param) u = u := by
  induction u <;> simp_all [ConLeche.Level.subst, subst_go_params]

/-- A true identity verdict justifies skipping level substitution for any readable level. -/
theorem identity_subst {names source ps args ks vs}
    (hw : ArenaWF source)
    (hp : ParamsRead names ps.val ks)
    (ha : List.Forall₂ (LevelReads names source) args.val vs)
    (h : verified_level_subst.identity source ps args = ok true) :
    ∀ u, ConLeche.Level.subst ks vs u = u := by
  rw [identity_spec hw hp ha h]
  exact subst_params ks

/-- Identity universe arguments leave the entire con-leche term unchanged, including local type annotations. -/
theorem instantiate_params (ks : List ConLeche.Name) (e : ConLeche.Expr) :
    e.instantiateLevelParams ks (ks.map .param) = e := by
  have hl : ConLeche.Level.subst ks (ks.map .param) = id := by
    funext u
    exact subst_params ks u
  induction e <;> simp_all [ConLeche.Expr.instantiateLevelParams]

/-- The public term instantiator returns the original term and store whenever its identity shortcut succeeds. -/
theorem instantiate_levels_identity_return {self index ps args result self'}
    (hid : verified_level_subst.identity self.u.levels ps args = ok true)
    (h : term.Terms.instantiate_levels self index ps args = ok (result, self')) :
    result = index ∧ self' = self := by
  unfold term.Terms.instantiate_levels at h
  obtain ⟨empty, _, h⟩ := bind_eq_ok h
  cases empty with
  | true => cases Result.ok_injective h; exact ⟨rfl, rfl⟩
  | false =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨m, _, h⟩ := bind_eq_ok h
    split at h
    · rw [hid] at h
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact ⟨rfl, rfl⟩
    · cases Result.ok_injective h
      exact ⟨rfl, rfl⟩

/-- The whole-term identity shortcut refines con-leche universe instantiation through the arena reading. -/
theorem instantiate_levels_identity_spec {self env locals index e ps args ks vs result self'}
    (hw : UniversesWF env.name_keys self.u)
    (hr : ExprReads self env locals index e)
    (hp : ParamsRead env.name_keys ps.val ks)
    (ha : List.Forall₂ (LevelReads env.name_keys self.u.levels) args.val vs)
    (hid : verified_level_subst.identity self.u.levels ps args = ok true)
    (h : term.Terms.instantiate_levels self index ps args = ok (result, self')) :
    self' = self ∧ ExprReads self' env locals result (e.instantiateLevelParams ks vs) := by
  obtain ⟨rfl, rfl⟩ := instantiate_levels_identity_return hid h
  rw [identity_spec hw.storage hp ha hid, instantiate_params]
  exact ⟨rfl, hr⟩

end Kernel.Proof.Levels
