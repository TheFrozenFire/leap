import Layered.Check.QuotientDeclare

/-!
# Keeping the Environment Invariant

`EnvOK` survives interning names, growing the term store, and installing a quotient primitive that
is closed, safe and named.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem resolve_live_get (ev : env.Environment) (ctx : synthetic.Context) (text : Str)
    (hl : ctx.live = true) :
    synthetic.resolve ev ctx text = (do let o ← nameGet ev text; ok o) := by
  obtain ⟨r, hr⟩ := position_ok text
  unfold synthetic.resolve
  rw [hr, bind_ok]
  simp only [hl, ↓reduceIte, env.Environment.impl.name_map, bind_ok, core.option.OptionShared0T.copied]
  rfl

private theorem resolve_dead (ev ev' : env.Environment) (ctx : synthetic.Context) (text : Str)
    (hl : ctx.live = false) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  unfold synthetic.resolve
  simp only [hl, Bool.false_eq_true, ↓reduceIte]

/-- After interning, a name resolves as before or to a name past the earlier arena. -/
theorem resolve_grow {ev ev' : env.Environment} {ctx : synthetic.Context} {text : Str} {n : U32}
    (hg : NamesGrow ev ev') (h : synthetic.resolve ev' ctx text = ok (some n)) :
    synthetic.resolve ev ctx text = ok (some n) ∨ arenaLen ev.names ≤ n.val := by
  cases hl : ctx.live
  · rw [resolve_dead ev ev' ctx text hl] at h; exact .inl h
  · rw [resolve_live_get ev' ctx text hl] at h
    rw [resolve_live_get ev ctx text hl]
    rcases hg.2 text with e | ⟨n', e, hn'⟩
    · rw [e] at h; exact .inl h
    · rw [e, bind_ok] at h
      cases Result.ok_injective h
      exact .inr hn'

variable {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}

/-- Interning a name keeps the environment invariant. -/
theorem EnvOK.name (hE : EnvOK t ev ctx rows) {s : Str} {n : U32}
    (h : env.Environment.name ev s = ok (n, ev')) : EnvOK t ev' ctx rows where
  table := hE.table.kept (name_kept h)
  tyClosed := hE.tyClosed
  valueClosed := hE.valueClosed
  rhsClosed := hE.rhsClosed
  resLevel := hE.resLevel
  ctorFields := hE.ctorFields
  reservedSafe text m d ht hr hd := by
    rcases resolve_grow (name_grow h) hr with e | hge
    · exact hE.reservedSafe text m d ht e hd
    · have := hE.rowsNamed m d hd; omega
  rowsNamed m d hd := Nat.lt_of_lt_of_le (hE.rowsNamed m d hd) (name_grow h).1

/-- A larger term store keeps the environment invariant. -/
theorem EnvOK.grow {t' : term.Terms} (hE : EnvOK t ev ctx rows)
    (hn : ArenaExtends t.scope.nodes t'.scope.nodes) (hlw : InMemoryArenaWF t.u.levels)
    (hlw' : InMemoryArenaWF t'.u.levels) (hl : ArenaExtends t.u.levels t'.u.levels) :
    EnvOK t' ev ctx rows where
  table := hE.table
  tyClosed n d hd := by
    obtain ⟨raw, hr, h0⟩ := hE.tyClosed n d hd
    exact ⟨raw, hr.mono hn, h0⟩
  valueClosed n d val hints hd hk := by
    obtain ⟨raw, hr, h0⟩ := hE.valueClosed n d val hints hd hk
    exact ⟨raw, hr.mono hn, h0⟩
  rhsClosed n d np ni nm nmin rules k ind r hd hk hm := by
    obtain ⟨raw, hr, h0⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hm
    exact ⟨raw, hr.mono hn, h0⟩
  resLevel n d np ni ctors rec refl nst all res idx hd hk :=
    Nat.lt_of_lt_of_le (hE.resLevel n d np ni ctors rec refl nst all res idx hd hk)
      (arenaLen_le_of_extends hlw hlw' hl)
  ctorFields := hE.ctorFields
  reservedSafe := hE.reservedSafe
  rowsNamed := hE.rowsNamed

/-- Installing a closed, safe quotient primitive under a name of the arena keeps the environment
invariant. -/
theorem EnvOK.insert_quot (hE : EnvOK t ev ctx rows) {d : env.Decl} {k : String}
    (h : env.Environment.insert ev d = ok (.Ok (), ev')) (hk : d.kind = .Quot k)
    (hty : TermClosed t d.ty) (hsafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hnamed : d.name.val < arenaLen ev.names) :
    EnvOK t ev' ctx (Function.update rows d.name (some d)) := by
  obtain ⟨hnone, htab, hnames, hmap⟩ := env_insert_rows hE.table h
  have hres : ∀ text, synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
    intro text
    unfold synthetic.resolve
    simp only [env.Environment.impl.name_map, hmap]
  have row : ∀ n d', Function.update rows d.name (some d) n = some d' →
      (n = d.name ∧ d' = d) ∨ rows n = some d' := by
    intro n d' hn
    by_cases e : n = d.name
    · subst e; simp at hn; exact .inl ⟨rfl, hn.symm⟩
    · rw [Function.update_of_ne e] at hn; exact .inr hn
  refine ⟨htab, fun n d' hn => ?_, fun n d' val hints hn hk' => ?_, fun n d' np ni nm nmin rules k' ind r hn hk' hm => ?_,
    fun n d' np ni ctors rec refl nst all res idx hn hk' => ?_, fun n d' parent cparams fields hn hk' => ?_,
    fun text n d' ht hr hn => ?_, fun n d' hn => ?_⟩
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hty
    · exact hE.tyClosed n d' e
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · rw [hk] at hk'; cases hk'
    · exact hE.valueClosed n d' val hints e hk'
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · rw [hk] at hk'; cases hk'
    · exact hE.rhsClosed n d' np ni nm nmin rules k' ind r e hk' hm
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · rw [hk] at hk'; cases hk'
    · exact hE.resLevel n d' np ni ctors rec refl nst all res idx e hk'
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · rw [hk] at hk'; cases hk'
    · exact hE.ctorFields n d' parent cparams fields e hk'
  · rw [hres] at hr
    rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hsafe
    · exact hE.reservedSafe text n d' ht hr e
  · rw [hnames]
    rcases row n d' hn with ⟨rfl, -⟩ | e
    · exact hnamed
    · exact hE.rowsNamed n d' e

end Layered.Check
