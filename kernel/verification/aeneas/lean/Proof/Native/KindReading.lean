import Proof.Native.KindTrace
import Proof.Native.TraceReading

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

set_option backward.isDefEq.respectTransparency false

/-- Ordered rule checks preserve the matcher frame and retain all worklists. -/
theorem RuleSequence.growth {m out : native.Match} {pairs} (h : RuleSequence m pairs out) :
    MatchGrowth m out := by
  induction h with
  | nil => exact .refl _
  | cons _ _ head _ ih => exact head.growth.1.trans ih

/-- Ordered rule checks preserve the expression and universe memo graphs. -/
theorem RuleSequence.graph {m out : native.Match} {pairs} (h : RuleSequence m pairs out)
    (storage : MatchStorage m) {holes} (he : ExprGraphOpen m holes) (hl : LevelGraphOpen m []) :
    ExprGraphOpen out holes ∧ LevelGraphOpen out [] := by
  induction h with
  | nil => exact ⟨he, hl⟩
  | cons _ _ head _ ih =>
    obtain ⟨he, hl⟩ := head.graph storage holes he hl
    exact ih (storage.frame head.growth.1.frame) he hl

/-- Instantiation of the denotation reading of one recursor rule. -/
def instantiateRule (ps : List Name) (us : List Level) (rule : RecRule) : RecRule :=
  {rule with rhs := rule.rhs.instantiateLevelParams ps us}

/-- Full rule-list reading equality, including every positional body
instantiation. Constructor names and field counts are checked directly. -/
theorem RuleSequence.reads {m out : native.Match} {xs ys : List env.Rule}
    (ht : RuleSequence m (xs.zip ys) out) (hlen : xs.length = ys.length)
    {ps qs : List Name} (hi : BoundInputs m ps qs)
    (he : ExprGraphOpen m []) (hl : LevelGraphOpen m []) {As Bs : List RecRule}
    (ha : List.Forall₂ (Spec.RuleReads m.actual m.env) xs As)
    (hb : List.Forall₂ (Spec.RuleReads m.reference.input.t m.reference.input.env) ys Bs)
    (us : List Level) (hu : us.length = ps.length) :
    As.map (instantiateRule ps us) = Bs.map (instantiateRule qs us) := by
  induction xs generalizing m out ys As Bs with
  | nil =>
    cases ha
    cases hb <;> simp_all
  | cons a xs ih =>
    cases ha with
    | cons head tail =>
      cases hb with
      | nil => simp at hlen
      | @cons b B ys Bs head' tail' =>
        cases ht with
        | cons hn hf child rest =>
          cases head with
          | rule hname hbody =>
            cases head' with
            | rule hname' hbody' =>
              have hnm := match_name_reads hi.actualStorage hi.referenceStorage hname hname' hn
              have hexpr := child.reads hi he hl hbody hbody' us hu
              obtain ⟨he', hl'⟩ := child.graph hi.storage [] he hl
              have hi' := hi.frame child.growth.1.frame
              have hactual := child.growth.1.frame.1
              have henv := child.growth.1.frame.2.1
              have href := child.growth.1.frame.2.2.1
              have htail := ih rest (by simpa using hlen) hi' he' hl'
                (by simpa only [hactual, henv] using tail)
                (by simpa only [href] using tail')
              simp only [List.map_cons]
              congr 1
              · simp only [instantiateRule, hnm, hf, hexpr]

/-- Successful kind traces preserve the matcher frame and retain all memo
and dependency worklists. -/
theorem KindTrace.growth {m out : native.Match} {a b} (ht : KindTrace m a b out) :
    MatchGrowth m out := by
  cases ht with
  | axiomK | opaqueK | inductiveK | constructorK | quot => exact .refl _
  | definition h => exact h.growth.1
  | recursor _ h => exact h.growth

/-- Every successful kind trace preserves closed memo graphs from the type
comparison, so definition and rule bodies may reuse their entries. -/
theorem KindTrace.graph {m out : native.Match} {a b} (ht : KindTrace m a b out)
    (storage : MatchStorage m) {holes} (he : ExprGraphOpen m holes) (hl : LevelGraphOpen m []) :
    ExprGraphOpen out holes ∧ LevelGraphOpen out [] := by
  cases ht with
  | axiomK | opaqueK | inductiveK | constructorK | quot => exact ⟨he, hl⟩
  | definition h => exact h.graph storage holes he hl
  | recursor _ h => exact h.graph storage he hl

/-- Kind matching preserves complete denotation readings up to reducibility
hints, with the declaration's universe parameters bound independently on
each side and instantiated by position. -/
theorem KindTrace.reads {m out : native.Match} {a b : env.Kind} (ht : KindTrace m a b out)
    {ps qs : List Name} (hi : BoundInputs m ps qs)
    (he : ExprGraphOpen m []) (hl : LevelGraphOpen m [])
    {cv dv : ConstantVal} {A B : ConstantInfo}
    (ha : Spec.KindReads m.actual m.env cv a A)
    (hb : Spec.KindReads m.reference.input.t m.reference.input.env dv b B)
    (hps : cv.levelParams = ps) (hqs : dv.levelParams = qs)
    (us : List Level) (hu : us.length = ps.length)
    (hsig : instantiateSignature cv us = instantiateSignature dv us) :
    ReadingEq (instantiateReading A us) (instantiateReading B us) := by
  cases ht with
  | axiomK => cases ha; cases hb; simpa only [instantiateReading, ReadingEq, eraseHint] using congrArg ConstantInfo.axiomInfo hsig
  | opaqueK => cases ha; cases hb; simpa only [instantiateReading, ReadingEq, eraseHint] using congrArg ConstantInfo.thmInfo hsig
  | definition h =>
    cases ha with
    | definition ha =>
      cases hb with
      | definition hb =>
        exact (readingEq_definition _ _ _ _ _ _).mpr
          ⟨hsig, by simpa only [hps, hqs] using h.reads hi he hl ha hb us hu⟩
  | inductiveK hctors hall =>
    cases ha with
    | inductiveK ha hc =>
      cases hb with
      | inductiveK hb hd =>
        have hn := hall.reads hi.actualStorage hi.referenceStorage ha hb
        have hc := hctors.reads hi.actualStorage hi.referenceStorage hc hd
        simp only [instantiateReading, ReadingEq, eraseHint, hsig, hn, hc]
  | constructorK =>
    cases ha; cases hb
    simp only [instantiateReading, ReadingEq, eraseHint, hsig]
  | recursor hlen rules =>
    cases ha with
    | recursor ha =>
      cases hb with
      | recursor hb =>
        have hr := rules.reads hlen hi he hl ha hb us hu
        simp only [instantiateReading, ReadingEq, eraseHint, hsig, hps, hqs]
        exact congrArg (ConstantInfo.recInfo (instantiateSignature dv us) _ _) hr

  | quot => cases ha; cases hb; simpa only [instantiateReading, ReadingEq, eraseHint] using congrArg ConstantInfo.axiomInfo hsig

end Kernel.Proof.Native
