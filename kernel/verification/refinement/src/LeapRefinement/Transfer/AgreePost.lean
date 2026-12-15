module

public import LeapRefinement.Transfer.ReplyAgreement

/-! Reply agreement paired with a pure postcondition on returning twin runs. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Leap.Host.Transfer

/-- Consumed-reply agreement together with a postcondition `P` on the returning result. -/
def AgreePost {α : Type} (own : Option InputId)
    (core : Core pureSignature α) (P : α → Prop) : Prop :=
  ∀ q r rest, core q = ok (r, rest) → AllReplies (LegalReply pureClosures own) q →
    P r ∧ ∃ used, q = used ++ rest ∧ Matches pureSourceCall used

theorem AgreePost.agree {α : Type} {own : Option InputId}
    {core : Core pureSignature α} {P : α → Prop}
    (h : AgreePost own core P) : PureReplyAgreement own core :=
  fun q r rest run hq => (h q r rest run hq).2

theorem AgreePost.of_agree {α : Type} {own : Option InputId}
    {core : Core pureSignature α} (h : PureReplyAgreement own core) :
    AgreePost own core (fun _ => True) :=
  fun q r rest run hq => ⟨trivial, h q r rest run hq⟩

theorem AgreePost.mono {α : Type} {own : Option InputId}
    {core : Core pureSignature α} {P Q : α → Prop}
    (h : AgreePost own core P) (himp : ∀ a, P a → Q a) : AgreePost own core Q :=
  fun q r rest run hq => let ⟨hp, ha⟩ := h q r rest run hq; ⟨himp r hp, ha⟩

theorem AgreePost.lift {α : Type} {own : Option InputId}
    {value : Result α} {P : α → Prop}
    (hp : ∀ a, value = ok a → P a) :
    AgreePost own ((Body.lift (σ := pureSignature) value).eval (Body.lift value).entry) P := by
  intro q r rest run _
  obtain ⟨hv, hq⟩ := body_lift_ok run
  exact ⟨hp r hv, [], hq.symm, by simp [Matches]⟩

theorem AgreePost.bind {α β : Type} {own : Option InputId}
    {first : Body pureSignature α} {next : α → Body pureSignature β}
    {P : α → Prop} {Q : β → Prop}
    (h1 : AgreePost own (first.eval first.entry) P)
    (h2 : ∀ a, P a → AgreePost own ((next a).eval (next a).entry) Q) :
    AgreePost own ((first.bind next).eval (first.bind next).entry) Q := by
  intro q r rest run hq
  obtain ⟨a, mid, front, back⟩ := body_bind_ok run
  obtain ⟨pa, left, hleft, agreeLeft⟩ := h1 q a mid front hq
  have hmid : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hleft ▸ hq)
  obtain ⟨qr, right, hright, agreeRight⟩ := h2 a pa mid r rest back hmid
  refine ⟨qr, left ++ right, by rw [hleft, hright, List.append_assoc], fun ev mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact agreeLeft ev mem
  · exact agreeRight ev mem

theorem AgreePost.dite {α : Type} {own : Option InputId}
    {p : Prop} [decision : Decidable p] {t : p → Body pureSignature α} {e : ¬ p → Body pureSignature α}
    {P : α → Prop}
    (ht : ∀ hp, AgreePost own ((t hp).eval (t hp).entry) P)
    (he : ∀ hnp, AgreePost own ((e hnp).eval (e hnp).entry) P) :
    AgreePost own ((_root_.dite p t e).eval (_root_.dite p t e).entry) P := by
  cases decision with
  | isTrue hp => exact ht hp
  | isFalse hnp => exact he hnp

theorem AgreePost.mlift {I : Type} {In Out : I → Type} {own : Option InputId}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {α : Type} {v : Result α} {P : α → Prop}
    (hp : ∀ a, v = ok a → P a) :
    AgreePost own ((MBody.lift v).evalWith calls (MBody.lift v).entry) P := by
  intro q r rest run _
  obtain ⟨hv, hq⟩ := MBody.evalWith_lift_ok run
  exact ⟨hp r hv, [], hq.symm, by simp [Matches]⟩

theorem AgreePost.mbind {I : Type} {In Out : I → Type} {own : Option InputId}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {α β : Type}
    {first : MBody pureSignature I In Out α} {next : α → MBody pureSignature I In Out β}
    {P : α → Prop} {Q : β → Prop}
    (h1 : AgreePost own (first.evalWith calls first.entry) P)
    (h2 : ∀ a, P a → AgreePost own ((next a).evalWith calls (next a).entry) Q) :
    AgreePost own ((first.bind next).evalWith calls (first.bind next).entry) Q := by
  intro q r rest run hq
  obtain ⟨a, mid, front, back⟩ := MBody.evalWith_bind_ok run
  obtain ⟨pa, left, hleft, agreeLeft⟩ := h1 q a mid front hq
  have hmid : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hleft ▸ hq)
  obtain ⟨qr, right, hright, agreeRight⟩ := h2 a pa mid r rest back hmid
  refine ⟨qr, left ++ right, by rw [hleft, hright, List.append_assoc], fun ev mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact agreeLeft ev mem
  · exact agreeRight ev mem

theorem AgreePost.mdite {I : Type} {In Out : I → Type} {own : Option InputId}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {α : Type}
    {p : Prop} [decision : Decidable p]
    {t : p → MBody pureSignature I In Out α} {e : ¬ p → MBody pureSignature I In Out α}
    {P : α → Prop}
    (ht : ∀ hp, AgreePost own ((t hp).evalWith calls (t hp).entry) P)
    (he : ∀ hnp, AgreePost own ((e hnp).evalWith calls (e hnp).entry) P) :
    AgreePost own
      ((_root_.dite p t e).evalWith calls (_root_.dite p t e).entry) P := by
  cases decision with
  | isTrue hp => exact ht hp
  | isFalse hnp => exact he hnp

theorem AgreePost.membed {I : Type} {In Out : I → Type} {own : Option InputId}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {α : Type}
    {body : Body pureSignature α} {P : α → Prop}
    (h : AgreePost own (body.eval body.entry) P) :
    AgreePost own ((MBody.ofBody body).evalWith calls (MBody.ofBody body).entry) P :=
  fun q r rest run hq => h q r rest (MBody.evalWith_ofBody_ok run) hq

def MemberAgreePost {I : Type} {In Out : I → Type} (own : Option InputId)
    (Inv : ∀ i, In i → Prop) (Post : ∀ i, In i → Out i → Prop)
    (i : I) (st : In i)
    (q : Cursor pureSignature) (out : Out i) (rest : Cursor pureSignature) : Prop :=
  Inv i st → AllReplies (LegalReply pureClosures own) q →
    Post i st out ∧ ∃ used, q = used ++ rest ∧ Matches pureSourceCall used

theorem AgreePost.mcall {I : Type} {In Out : I → Type} {own : Option InputId}
    {Inv : ∀ i, In i → Prop} {Post : ∀ i, In i → Out i → Prop}
    {calls : ∀ i, In i → Core pureSignature (Out i)}
    {i : I} {st : In i}
    (oracle : CoreSpec (MemberAgreePost own Inv Post i st) (calls i st))
    (hinv : Inv i st) :
    AgreePost own ((MBody.call i st).evalWith calls (MBody.call i st).entry) (Post i st) :=
  fun q r rest run hq => oracle q r rest (MBody.evalWith_call_ok run) hinv hq

theorem AgreePost.mutual {I : Type} {In Out : I → Type} {own : Option InputId}
    {bodies : ∀ i, In i → MBody pureSignature I In Out (Out i)}
    {entry : I} {initial : In entry}
    (Inv : ∀ i, In i → Prop) (Post : ∀ i, In i → Out i → Prop)
    (members : ∀ i st calls,
      (∀ j st', CoreSpec (MemberAgreePost own Inv Post j st') (calls j st')) →
      Inv i st → AgreePost own ((bodies i st).evalWith calls (bodies i st).entry) (Post i st))
    (hstart : Inv entry initial) :
    AgreePost own ((Body.mutual bodies entry initial).eval (Body.mutual bodies entry initial).entry)
      (Post entry initial) :=
  fun q r rest run hq =>
    Body.mutual_spec bodies (fun i st calls oracle q' r' rest' run' hinv hq' =>
      members i st calls oracle hinv q' r' rest' run' hq') entry initial q r rest run hstart hq

theorem AgreePost.mutualUnit {In Out : Type} {own : Option InputId}
    {bodies : ∀ _ : Unit, (fun _ => In) () → MBody pureSignature Unit (fun _ => In) (fun _ => Out) Out}
    {initial : In} {Q : Out → Prop}
    (Inv : In → Prop)
    (members : ∀ st calls,
      (∀ st', CoreSpec (MemberAgreePost own (fun _ => Inv) (fun _ _ => Q) () st') (calls () st')) →
      Inv st → AgreePost own ((bodies () st).evalWith calls (bodies () st).entry) Q)
    (hstart : Inv initial) :
    AgreePost own ((Body.mutual bodies () initial).eval (Body.mutual bodies () initial).entry) Q :=
  AgreePost.mutual (fun _ => Inv) (fun _ _ => Q) (fun idx st calls oracle hinv => by
    cases idx; exact members st calls (fun st' => oracle () st') hinv) hstart

end Leap.Host.Transfer
