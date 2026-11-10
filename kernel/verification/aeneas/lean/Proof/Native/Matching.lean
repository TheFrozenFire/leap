import Proof.Spec.Read
import Proof.Levels.Arena

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

open Spec Proof.Fixpoint

private theorem name_key_read {e : env.Environment} {n : U32} {key : env.NameKey}
    (hw : ArenaWF e.name_keys)
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index e.name_keys
      (UScalar.cast .Usize n) = ok key) : (arenaData e.name_keys)[n.val]? = some key := by
  have hc : (UScalar.cast .Usize n).val = n.val := by scalar_tac
  simpa only [hc] using Levels.arena_get h hw

/-- A successful structural name comparison equates the mathematical names
read from the two environments, independently of their arena indices. -/
theorem same_name_reads {e e' : env.Environment} {a b : U32} {A B : Lean.Name}
    (hw : ArenaWF e.name_keys) (hw' : ArenaWF e'.name_keys)
    (ha : NameReads e.name_keys a A) (hb : NameReads e'.name_keys b B)
    (h : env.Environment.same_name e a e' b = ok true) : A = B := by
  induction ha generalizing e' b B with
  | root hi =>
    unfold env.Environment.same_name at h
    simp only [lift, bind_ok] at h
    obtain ⟨key, hk, h⟩ := bind_eq_ok h
    obtain ⟨key', hk', h⟩ := bind_eq_ok h
    have hk := name_key_read hw hk
    have hk' := name_key_read hw' hk'
    rw [hi] at hk
    cases Option.some.inj hk
    cases hb with
    | root => rfl
    | str hj _ _ => rw [hj] at hk'; cases Option.some.inj hk'; simp at h
    | num hj _ _ => rw [hj] at hk'; cases Option.some.inj hk'; simp at h
  | str hi hp hs ih =>
    unfold env.Environment.same_name at h
    simp only [lift, bind_ok] at h
    obtain ⟨key, hk, h⟩ := bind_eq_ok h
    obtain ⟨key', hk', h⟩ := bind_eq_ok h
    have hk := name_key_read hw hk
    have hk' := name_key_read hw' hk'
    rw [hi] at hk
    cases Option.some.inj hk
    cases hb with
    | root hj => rw [hj] at hk'; cases Option.some.inj hk'; simp at h
    | num hj _ _ => rw [hj] at hk'; cases Option.some.inj hk'; simp at h
    | str hj hp' hs' =>
      rw [hj] at hk'; cases Option.some.inj hk'
      simp only [alloc.sync.Arc.eq, Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at h
      split at h
      · rename_i heq
        have heq := of_decide_eq_true heq
        have hn := ih hw' hp' h
        subst heq
        rw [hn, hs.functional hs']
      · simp at h
  | num hi hp hn ih =>
    unfold env.Environment.same_name at h
    simp only [lift, bind_ok] at h
    obtain ⟨key, hk, h⟩ := bind_eq_ok h
    obtain ⟨key', hk', h⟩ := bind_eq_ok h
    have hk := name_key_read hw hk
    have hk' := name_key_read hw' hk'
    rw [hi] at hk
    cases Option.some.inj hk
    cases hb with
    | root hj => rw [hj] at hk'; cases Option.some.inj hk'; simp at h
    | str hj _ _ => rw [hj] at hk'; cases Option.some.inj hk'; simp at h
    | num hj hp' hn' =>
      rw [hj] at hk'; cases Option.some.inj hk'
      simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq, bind_ok] at h
      split at h
      · rename_i heq
        have heq := of_decide_eq_true heq
        rw [ih hw' hp' h]
        have heq' : _ = _ := hn.trans (heq.trans hn'.symm)
        rw [heq']
      · simp at h

/-- The matcher's name test preserves con-leche's structural name reading. -/
theorem match_name_reads {m : native.Match} {a b : U32} {A B : ConLeche.Name}
    (hw : ArenaWF m.env.name_keys) (hw' : ArenaWF m.reference.input.env.name_keys)
    (ha : CNameReads m.env a A) (hb : CNameReads m.reference.input.env b B)
    (h : native.Match.name m a b = ok true) : A = B := by
  obtain ⟨A', ha, rfl⟩ := ha
  obtain ⟨B', hb, rfl⟩ := hb
  rw [same_name_reads hw hw' ha hb h]

/-- Structural definition matching depends on the bodies and ignores both
declarations' reducibility hints. -/
theorem match_definition_hints (m : native.Match) (a b : U32)
    (ha hb ha' hb' : env.Hints) :
    native.Match.kind m (.Definition a ha) (.Definition b hb) =
      native.Match.kind m (.Definition a ha') (.Definition b hb') := rfl

/-- A successful body comparison authorizes definition-kind matching at
arbitrary reducibility hints. -/
theorem match_definition_of_expr {m m' : native.Match} {a b : U32}
    (h : native.Match.expr m a b = ok (true, m')) (ha hb : env.Hints) :
    native.Match.kind m (.Definition a ha) (.Definition b hb) = ok (true, m') := h

/-- The declaration reading preserves the hint that structural authorization
ignores. Exact equality of declaration readings therefore needs a quotient
by hints, or a stronger matcher. -/
theorem definition_reading_preserves_hint {t : term.Terms} {e : env.Environment}
    {cv : ConLeche.ConstantVal} {a : U32} {body : ConLeche.Expr}
    (h : Spec.ExprReads t e Spec.noLocals a body) :
    Spec.KindReads t e cv (.Definition a .Abbrev) (.defnInfo cv body .abbrev) ∧
      ¬ Spec.KindReads t e cv (.Definition a .Abbrev) (.defnInfo cv body .opaque) := by
  refine ⟨.definition h, ?_⟩
  intro hk
  cases hk

end Kernel.Proof.Native
