import Proof.Native.KindReading

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- A kind reading retains its own declaration signature. -/
theorem kindReads_signature {t e cv raw ci} (h : Spec.KindReads t e cv raw ci) :
    ci.toConstantVal = cv := by cases h <;> rfl

/-- The generated declaration comparison, starting with empty memos,
preserves the complete declaration reading up to bound universe names and
reducibility hints. The name-coherence premises belong to the two environments'
lookup invariants, and no equation about native evaluation is assumed. -/
theorem matched_declaration_boundReading {m typed out : native.Match} {a b : env.Decl}
    (hp : m.params.val = a.params.val) (hq : m.reference_params.val = b.params.val)
    (hlen : a.params.val.length = b.params.val.length)
    (hempty : cacheKeys m.expressions = []) (hlempty : cacheKeys m.levels = [])
    (storage : MatchStorage m)
    (hw : Spec.ArenaWF m.env.name_keys) (hw' : Spec.ArenaWF m.reference.input.env.name_keys)
    (hia : ∀ a b nm, Spec.CNameReads m.env a nm → Spec.CNameReads m.env b nm → a = b)
    (hib : ∀ a b nm, Spec.CNameReads m.reference.input.env a nm →
      Spec.CNameReads m.reference.input.env b nm → a = b)
    (hn : native.Match.name m a.name b.name = ok true)
    (ht : native.Match.expr m a.ty b.ty = ok (true, typed))
    (hk : native.Match.kind typed a.kind b.kind = ok (true, out))
    {A B : ConstantInfo} (ha : Spec.DeclReads m.actual m.env a A)
    (hb : Spec.DeclReads m.reference.input.t m.reference.input.env b B) : BoundReadingEq A B := by
  cases ha with
  | decl hva hka =>
    rename_i cvA
    cases hb with
    | decl hvb hkb =>
      rename_i cvB
      have hsigA := kindReads_signature hka
      have hsigB := kindReads_signature hkb
      have hi : BoundInputs m _ _ :=
        ⟨hia, hib, by simpa only [hp] using hva.params, by simpa only [hq] using hvb.params, hw, hw', storage⟩
      have he : ExprGraphOpen m [] := by intro p q hm; rw [hempty] at hm; cases hm
      have hl : LevelGraphOpen m [] := by intro p q hm; rw [hlempty] at hm; cases hm
      have htrace := match_expr_trace _ _ _ _ ht
      obtain ⟨he', hl'⟩ := htrace.graph hi.storage [] he hl
      have hf := htrace.growth.1.frame
      have harity : A.toConstantVal.levelParams.length = B.toConstantVal.levelParams.length := by
        rw [hsigA, hsigB, ← hva.params.length_eq, ← hvb.params.length_eq]
        exact hlen
      refine ⟨harity, ?_⟩
      intro us hu
      have hu' := hu
      rw [hsigA] at hu'
      have htype := htrace.reads hi he hl hva.type hvb.type us hu'
      have hnames := match_name_reads hw hw' hva.nm hvb.nm hn
      have hs : instantiateSignature cvA us = instantiateSignature cvB us := by
        unfold instantiateSignature
        congr 1
      apply (match_kind_trace hk).reads (hi.frame hf) he' hl'
        (by simpa only [hf.1, hf.2.1] using hka)
        (by simpa only [hf.2.2.1] using hkb) rfl rfl us hu' hs

end Kernel.Proof.Native
