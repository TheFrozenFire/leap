module

public import LeapRefinement.Transfer.ReplyAgreement

/-! Reply agreement paired with a pure postcondition on returning twin runs. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Generated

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

/-! ### Unconditional `PrefixAgreement` for panic-decoded view maps -/

local macro "prove_packed_panic" idx:ident eqThm:ident : tactic =>
  `(tactic| (
    intro hpanic q v rest h hq
    simp only [Leap.Host.Accessors.twinGetPacked] at h
    rw [$eqThm:ident] at h
    obtain ⟨fo, _, h⟩ := body_bind_lift_ok h
    cases fo with
    | none => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
    | some fl =>
      dsimp only at h
      by_cases hs : $idx:ident ≥ fl.sealed_len
      · replace h := (body_dite_pos hs).symm.trans h
        exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
      · replace h := (body_dite_neg hs).symm.trans h
        by_cases hp : $idx:ident < fl.prefix_len
        · replace h := (body_dite_pos hp).symm.trans h
          obtain ⟨po, _, h⟩ := body_bind_lift_ok h
          cases po with
          | none => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
          | some pg =>
            dsimp only at h
            obtain ⟨_, _, hr, _⟩ := body_bind_ok h
            obtain ⟨_, hqe⟩ := body_read_ok hr
            have hdec := Leap.Host.Accessors.pagesGet_decode (hq _ (by rw [hqe]; exact List.mem_cons_self))
            rw [hpanic] at hdec
            exact absurd hdec (by simp)
        · replace h := (body_dite_neg hp).symm.trans h
          first
          | exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
          | (obtain ⟨_, _, h⟩ := body_bind_lift_ok h
             exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩)))

private abbrev PackedPanicGoal (k : PageRecordKind) (own : Option InputId)
    (base : storage.Base k.Elem) (index : Usize) : Prop :=
  (∀ img i, k.record.decode img i = .fail .panic) →
  PureReplyAgreement own ((Leap.Host.Accessors.twinGetPacked k base index).eval
    (Leap.Host.Accessors.twinGetPacked k base index).entry)

private theorem packed_agree_of_panic_ArrayU322 {own base index} : PackedPanicGoal .ArrayU322 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body
private theorem packed_agree_of_panic_PairArcStrU32 {own base index} : PackedPanicGoal .PairArcStrU32 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Arc_Str_U32_PairArcStrU32.eq_body
private theorem packed_agree_of_panic_PairNameKeyU32 {own base index} : PackedPanicGoal .PairNameKeyU32 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_NameKey_U32_PairNameKeyU32.eq_body
private theorem packed_agree_of_panic_PairU32ArcDecl {own base index} : PackedPanicGoal .PairU32ArcDecl own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body
private theorem packed_agree_of_panic_PairU32ArcInstalled {own base index} : PackedPanicGoal .PairU32ArcInstalled own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body
private theorem packed_agree_of_panic_PairU32ArcStr {own base index} : PackedPanicGoal .PairU32ArcStr own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Str_PairU32ArcStr.eq_body
private theorem packed_agree_of_panic_PairU32U32 {own base index} : PackedPanicGoal .PairU32U32 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_PairU32U32.eq_body
private theorem packed_agree_of_panic_PairU32VecU32 {own base index} : PackedPanicGoal .PairU32VecU32 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Vec_PairU32VecU32.eq_body
private theorem packed_agree_of_panic_PairUnivU32 {own base index} : PackedPanicGoal .PairUnivU32 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Univ_U32_PairUnivU32.eq_body
private theorem packed_agree_of_panic_U32 {own base index} : PackedPanicGoal .U32 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U32.eq_body
private theorem packed_agree_of_panic_U64 {own base index} : PackedPanicGoal .U64 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U64.eq_body
private theorem packed_agree_of_panic_ArcBigUint {own base index} : PackedPanicGoal .ArcBigUint own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_BigUint_ArcBigUint.eq_body
private theorem packed_agree_of_panic_ArcStr {own base index} : PackedPanicGoal .ArcStr own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_Str_ArcStr.eq_body
private theorem packed_agree_of_panic_ArcString {own base index} : PackedPanicGoal .ArcString own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_String_ArcString.eq_body
private theorem packed_agree_of_panic_VecU32 {own base index} : PackedPanicGoal .VecU32 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U32_VecU32.eq_body
private theorem packed_agree_of_panic_VecU64 {own base index} : PackedPanicGoal .VecU64 own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U64_VecU64.eq_body
private theorem packed_agree_of_panic_OptionArcStr {own base index} : PackedPanicGoal .OptionArcStr own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Option_Arc_Str_OptionArcStr.eq_body
private theorem packed_agree_of_panic_NameKey {own base index} : PackedPanicGoal .NameKey own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.NameKey.eq_body
private theorem packed_agree_of_panic_Univ {own base index} : PackedPanicGoal .Univ own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Univ.eq_body
private theorem packed_agree_of_panic_PackedNode {own base index} : PackedPanicGoal .PackedNode own base index := by prove_packed_panic index Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.PackedNode.eq_body

theorem packed_agree_of_panic (k : PageRecordKind) {own : Option InputId}
    {base : storage.Base k.Elem} {index : Usize}
    (hpanic : ∀ img i, k.record.decode img i = .fail .panic) :
    PureReplyAgreement own ((Leap.Host.Accessors.twinGetPacked k base index).eval
      (Leap.Host.Accessors.twinGetPacked k base index).entry) := by
  cases k with
  | ArrayU322 => exact packed_agree_of_panic_ArrayU322 hpanic
  | PairArcStrU32 => exact packed_agree_of_panic_PairArcStrU32 hpanic
  | PairNameKeyU32 => exact packed_agree_of_panic_PairNameKeyU32 hpanic
  | PairU32ArcDecl => exact packed_agree_of_panic_PairU32ArcDecl hpanic
  | PairU32ArcInstalled => exact packed_agree_of_panic_PairU32ArcInstalled hpanic
  | PairU32ArcStr => exact packed_agree_of_panic_PairU32ArcStr hpanic
  | PairU32U32 => exact packed_agree_of_panic_PairU32U32 hpanic
  | PairU32VecU32 => exact packed_agree_of_panic_PairU32VecU32 hpanic
  | PairUnivU32 => exact packed_agree_of_panic_PairUnivU32 hpanic
  | U32 => exact packed_agree_of_panic_U32 hpanic
  | U64 => exact packed_agree_of_panic_U64 hpanic
  | ArcBigUint => exact packed_agree_of_panic_ArcBigUint hpanic
  | ArcStr => exact packed_agree_of_panic_ArcStr hpanic
  | ArcString => exact packed_agree_of_panic_ArcString hpanic
  | VecU32 => exact packed_agree_of_panic_VecU32 hpanic
  | VecU64 => exact packed_agree_of_panic_VecU64 hpanic
  | OptionArcStr => exact packed_agree_of_panic_OptionArcStr hpanic
  | NameKey => exact packed_agree_of_panic_NameKey hpanic
  | Univ => exact packed_agree_of_panic_Univ hpanic
  | PackedNode => exact packed_agree_of_panic_PackedNode hpanic

theorem baseGet_agree_of_panic (g : Leap.Host.Accessors.GetKind) {own : Option InputId}
    {b : storage.Base g.kind.Elem} {i : Usize}
    (hpanic : ∀ img j, g.kind.record.decode img j = .fail .panic) :
    PureReplyAgreement own ((Leap.Host.Accessors.twinGet g b i).eval
      (Leap.Host.Accessors.twinGet g b i).entry) := by
  cases g with
  | PairArcStrU32 =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Arc_Str_U32_PairArcStrU32.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | PairNameKeyU32 =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_NameKey_U32_PairNameKeyU32.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | PairU32ArcDecl =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | PairU32ArcInstalled =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | PairU32ArcStr =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Str_PairU32ArcStr.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | PairU32U32 =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_PairU32U32.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | PairU32VecU32 =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Vec_PairU32VecU32.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | PairUnivU32 =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Univ_U32_PairUnivU32.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | U32 =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.U32.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | ArcStr =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Arc_Str_ArcStr.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | VecU32 =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U32_VecU32.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | VecU64 =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U64_VecU64.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic
  | OptionArcStr =>
    simp only [Leap.Host.Accessors.twinGet]
    rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Option_Arc_Str_OptionArcStr.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none => exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => packed_agree_of_panic _ hpanic

-- Unconditional `PureReplyAgreement` for a layer-specialized `Base.index` whose `PageRecord`
-- `decode` always panics.
macro "prove_baseIndex_agree_panic" idx:ident packedEqFn:ident getEqFn:ident indexEqFn:ident : tactic =>
  `(tactic| (
    rw [$indexEqFn:ident]
    refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
    rw [$getEqFn:ident]
    refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
    cases vo with
    | some _ => exact PrefixAgreement.lift
    | none =>
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
      intro q v rest h hq
      rw [$packedEqFn:ident] at h
      obtain ⟨fo, _, h⟩ := body_bind_lift_ok h
      cases fo with
      | none => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
      | some fl =>
        dsimp only at h
        by_cases hs : $idx:ident ≥ fl.sealed_len
        · replace h := (body_dite_pos hs).symm.trans h
          exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
        · replace h := (body_dite_neg hs).symm.trans h
          by_cases hp : $idx:ident < fl.prefix_len
          · replace h := (body_dite_pos hp).symm.trans h
            obtain ⟨po, _, h⟩ := body_bind_lift_ok h
            cases po with
            | none => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
            | some pg =>
              dsimp only at h
              obtain ⟨_, _, hr, _⟩ := body_bind_ok h
              obtain ⟨_, hqe⟩ := body_read_ok hr
              have hdec := Leap.Host.Accessors.pagesGet_decode (hq _ (by rw [hqe]; exact List.mem_cons_self))
              exact absurd (show Result.fail .panic = Result.ok _ from hdec) (by simp)
          · replace h := (body_dite_neg hp).symm.trans h
            first
            | exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
            | (obtain ⟨_, _, h⟩ := body_bind_lift_ok h
               exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩)))

macro "prove_mapGet_agree_panic" hidx:ident loopFn:ident loopEq:ident baseFn:ident baseEqFn:ident getEqFn:ident : tactic =>
  `(tactic| (
    have hloop : ∀ own m key val slots hash s remaining b slots1,
        PureReplyAgreement own
          (($loopFn m key val slots hash s remaining b slots1).eval
            ($loopFn m key val slots hash s remaining b slots1).entry) := by
      intro own m key val slots hash s remaining b slots1
      rw [$loopEq:ident]
      refine PrefixAgreement.mutual (fun _ _ => True) ?_ trivial
      intro i state; cases i; intro calls oracle
      refine MemberAgreement.introCore fun _ => ?_
      refine PrefixAgreement.mdite (fun _ => ?_) (fun _ => PrefixAgreement.mlift)
      refine PrefixAgreement.mbind PrefixAgreement.mlift fun entry _ _ _ _ => ?_
      refine PrefixAgreement.mbind ?_ fun step _ _ _ _ => ?_
      · refine PrefixAgreement.mdite (fun _ => PrefixAgreement.mlift) fun _ => ?_
        refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
        refine PrefixAgreement.mbind PrefixAgreement.mlift fun i1 _ _ _ _ => ?_
        refine PrefixAgreement.mbind ?_ fun _ _ _ _ _ => PrefixAgreement.mlift
        refine PrefixAgreement.mdite (fun _ => ?_) (fun _ => PrefixAgreement.mlift)
        refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
        refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
        refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
        refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
        refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
        refine PrefixAgreement.mbind (PrefixAgreement.membed $hidx) fun _ _ _ _ _ => PrefixAgreement.mlift
      · cases step with
        | inl _ => exact PrefixAgreement.mlift
        | inr next => exact PrefixAgreement.mcall (oracle () next) trivial
    have hbase : ∀ own m key, PureReplyAgreement own (($baseFn m key).eval ($baseFn m key).entry) := by
      intro own m key
      rw [$baseEqFn:ident]
      refine PrefixAgreement.bind PrefixAgreement.lift fun fo _ _ _ => ?_
      cases fo with
      | none => exact PrefixAgreement.lift
      | some val =>
        refine PrefixAgreement.bind PrefixAgreement.lift fun fm _ _ _ => ?_
        cases fm.lookup with
        | MappedHash slots =>
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.bind (hloop _ _ _ _ _ _ _ _ _ _) fun _ _ _ _ => PrefixAgreement.lift
        | MappedDense index =>
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun d _ _ _ => ?_
          cases d with
          | none => exact PrefixAgreement.lift
          | some _ =>
            refine PrefixAgreement.bind PrefixAgreement.lift fun g _ _ _ => ?_
            cases g with
            | none => exact PrefixAgreement.lift
            | some _ =>
              refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
              refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
              refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
              refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
              exact PrefixAgreement.bind $hidx fun _ _ _ _ => PrefixAgreement.lift
    rw [$getEqFn:ident]
    refine PrefixAgreement.bind PrefixAgreement.lift fun lo _ _ _ => ?_
    cases lo with
    | some _ => exact PrefixAgreement.lift
    | none =>
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => hbase _ _ _))

end Leap.Host.Transfer
