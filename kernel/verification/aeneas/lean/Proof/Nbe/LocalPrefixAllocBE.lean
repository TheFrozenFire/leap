import Proof.Nbe.AppendLocalBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Appending a local whose type and optional value use only earlier declarations preserves prefix evidence. -/
theorem StorePrefixInv.appendLocal {W R} (h : StorePrefixInv W R)
    (locals : alloc.vec.Vec nbe.LocalInfo) (info : nbe.LocalInfo)
    (hl : locals.val = R.s.locals.val ++ [info])
    (a : CVal) (ha : ReadsVal R info.ty a) (hc : Closed a) (hp : a.LocalPrefix W info.index.val)
    (hv : ∀ e, info.value = some e → TermScoped W info.index.val e) :
    StorePrefixInv W ⟨R.names, { R.s with locals := locals }, R.environment⟩ := by
  have hold : ∀ (i : Nat) old, R.s.locals.val[i]? = some old → locals.val[i]? = some old := by
    intro i old hi
    rw [hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  have hx := StoreExtends.appendLocals R locals hold
  refine ⟨?_, ?_⟩
  · intro i old hi
    by_cases hlt : i < R.s.locals.val.length
    · rw [hl, List.getElem?_append_left hlt] at hi
      obtain ⟨b, hb, hbc, hbp, hbv⟩ := h.locals i old hi
      exact ⟨b, hb.mono hx, hbc, hbp, hbv⟩
    · rw [hl, List.getElem?_append_right (by omega)] at hi
      have hoff : i - R.s.locals.val.length = 0 := by
        by_contra hne
        simp [hne] at hi
      simp only [hoff, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst old
      exact ⟨a, ha.mono hx, hc, hp, hv⟩
  · intro key v hv
    obtain ⟨env, e, σ, a, hk, hσ, ha, hp⟩ := h.eval key v hv
    exact ⟨env, e, σ, a, hk, hσ.mono hx, ha.mono hx, hp⟩

/-- Origin preservation for a larger store also covers every handle of its prefix. -/
theorem GhostExtends.restrict {G G' R R'} (h : GhostExtends G G' R')
    (hx : StoreExtends R R') : GhostExtends G G' R :=
  ⟨h.scopes, h.locals, fun v x hv => h.vals v x (hx.vals v x hv),
    fun env x he => h.envs env x (hx.envs env x he),
    fun sp x hs => h.spines sp x (hx.spines sp.val x hs)⟩

/-- Slot allocation commutes with appending local metadata. -/
theorem push_appendLocals {self self' : nbe.Engine} {val v}
    (hp : nbe.Engine.push self val = ok (v, self')) (locals : alloc.vec.Vec nbe.LocalInfo) :
    nbe.Engine.push { self with s := { self.s with locals := locals } } val =
      ok (v, { self' with s := { self'.s with locals := locals } }) := by
  unfold nbe.Engine.push at hp ⊢
  obtain ⟨id, hi, hp⟩ := bind_eq_ok hp
  obtain ⟨slot, hs, hp⟩ := bind_eq_ok hp
  obtain ⟨vals, hv, hp⟩ := bind_eq_ok hp
  cases Result.ok_injective hp
  simp only [hi, hs, hv, bind_ok]

end Kernel.Proof.Nbe
