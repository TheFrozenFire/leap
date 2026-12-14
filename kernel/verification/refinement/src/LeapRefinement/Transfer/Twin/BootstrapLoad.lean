module

public import LeapRefinement.Transfer.Twin.ParseViewNames
public import LeapRefinement.Transfer.Twin.ReadOnlyLoopReplay
public import LeapRefinement.Host.Twin.Bodies.L000_11
public import LeapRefinement.Host.Twin.Bodies.L002_5
public import LeapRefinement.Host.Twin.Bodies.L006_3
public import LeapRefinement.Host.Twin.Bodies.L007_2
public import LeapRefinement.Host.Twin.Bodies.L008_1
public import LeapRefinement.Host.Twin.Recovers.L000_11
public import LeapRefinement.Host.Twin.Recovers.L002_5
public import LeapRefinement.Host.Twin.Recovers.L006_3
public import LeapRefinement.Host.Twin.Recovers.L007_2
public import LeapRefinement.Host.Twin.Recovers.L008_1
meta import LeapRefinement.Transfer.Derive

/-! Legal-reply source transfer for `parse.artifact.io.bootstrap.decode_bootstrap_registry`
(used by `snapshot.load_bootstrap_mapped{,_root}`). -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Generated

namespace Leap.Host.Transfer

/-! ### 1. `AgreePost`: reply agreement paired with a pure postcondition -/

private def AgreePost {α : Type} (own : Option InputId)
    (core : Core pureSignature α) (P : α → Prop) : Prop :=
  ∀ q r rest, core q = ok (r, rest) → AllReplies (LegalReply pureClosures own) q →
    P r ∧ ∃ used, q = used ++ rest ∧ Matches pureSourceCall used

private theorem AgreePost.agree {α : Type} {own : Option InputId}
    {core : Core pureSignature α} {P : α → Prop}
    (h : AgreePost own core P) : PureReplyAgreement own core :=
  fun q r rest run hq => (h q r rest run hq).2

private theorem AgreePost.of_agree {α : Type} {own : Option InputId}
    {core : Core pureSignature α} (h : PureReplyAgreement own core) :
    AgreePost own core (fun _ => True) :=
  fun q r rest run hq => ⟨trivial, h q r rest run hq⟩

private theorem AgreePost.lift {α : Type} {own : Option InputId}
    {value : Result α} {P : α → Prop}
    (hp : ∀ a, value = ok a → P a) :
    AgreePost own ((Body.lift (σ := pureSignature) value).eval (Body.lift value).entry) P := by
  intro q r rest run _
  obtain ⟨hv, hq⟩ := body_lift_ok run
  exact ⟨hp r hv, [], hq.symm, by simp [Matches]⟩

private theorem AgreePost.bind {α β : Type} {own : Option InputId}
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

private theorem AgreePost.dite {α : Type} {own : Option InputId}
    {p : Prop} [decision : Decidable p] {t : p → Body pureSignature α} {e : ¬ p → Body pureSignature α}
    {P : α → Prop}
    (ht : ∀ hp, AgreePost own ((t hp).eval (t hp).entry) P)
    (he : ∀ hnp, AgreePost own ((e hnp).eval (e hnp).entry) P) :
    AgreePost own ((_root_.dite p t e).eval (_root_.dite p t e).entry) P := by
  cases decision with
  | isTrue hp => exact ht hp
  | isFalse hnp => exact he hnp

private theorem AgreePost.mlift {I : Type} {In Out : I → Type} {own : Option InputId}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {α : Type} {v : Result α} {P : α → Prop}
    (hp : ∀ a, v = ok a → P a) :
    AgreePost own ((MBody.lift v).evalWith calls (MBody.lift v).entry) P := by
  intro q r rest run _
  obtain ⟨hv, hq⟩ := MBody.evalWith_lift_ok run
  exact ⟨hp r hv, [], hq.symm, by simp [Matches]⟩

private theorem AgreePost.mbind {I : Type} {In Out : I → Type} {own : Option InputId}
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

private theorem AgreePost.mdite {I : Type} {In Out : I → Type} {own : Option InputId}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {α : Type}
    {p : Prop} [decision : Decidable p]
    {t : p → MBody pureSignature I In Out α} {e : ¬ p → MBody pureSignature I In Out α}
    {P : α → Prop}
    (ht : ∀ hp, AgreePost own ((t hp).evalWith calls (t hp).entry) P)
    (he : ∀ hnp, AgreePost own ((e hnp).evalWith calls (e hnp).entry) P) :
    AgreePost own ((_root_.dite p t e).evalWith calls (_root_.dite p t e).entry) P := by
  cases decision with
  | isTrue hp => exact ht hp
  | isFalse hnp => exact he hnp

private theorem AgreePost.mofBody {I : Type} {In Out : I → Type} {own : Option InputId}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {α : Type}
    {body : Body pureSignature α} {P : α → Prop}
    (h : AgreePost own (body.eval body.entry) P) :
    AgreePost own ((MBody.ofBody body).evalWith calls (MBody.ofBody body).entry) P := by
  intro q r rest run hq
  exact h q r rest (MBody.evalWith_ofBody_ok run) hq

private def MemberAgreePost {I : Type} {In Out : I → Type} (own : Option InputId)
    (Inv : ∀ i, In i → Prop) (Post : ∀ i, In i → Out i → Prop) (i : I) (st : In i)
    (q : Cursor pureSignature) (r : Out i) (rest : Cursor pureSignature) : Prop :=
  Inv i st → AllReplies (LegalReply pureClosures own) q →
    Post i st r ∧ ∃ used, q = used ++ rest ∧ Matches pureSourceCall used

private theorem AgreePost.mcall {I : Type} {In Out : I → Type} {own : Option InputId}
    {Inv : ∀ i, In i → Prop} {Post : ∀ i, In i → Out i → Prop}
    {calls : ∀ i, In i → Core pureSignature (Out i)}
    {i : I} {st : In i}
    (oracle : CoreSpec (MemberAgreePost own Inv Post i st) (calls i st))
    (hinv : Inv i st) :
    AgreePost own ((MBody.call i st).evalWith calls (MBody.call i st).entry) (Post i st) := by
  intro q r rest run hq
  exact oracle q r rest (MBody.evalWith_call_ok run) hinv hq

private theorem AgreePost.mutual {I : Type} {In Out : I → Type} {own : Option InputId}
    {bodies : ∀ i, In i → MBody pureSignature I In Out (Out i)}
    {entry : I} {initial : In entry}
    (Inv : ∀ i, In i → Prop) (Post : ∀ i, In i → Out i → Prop)
    (members : ∀ i st, ∀ calls,
      (∀ j st', CoreSpec (MemberAgreePost own Inv Post j st') (calls j st')) →
      Inv i st → AgreePost own ((bodies i st).evalWith calls (bodies i st).entry) (Post i st))
    (hstart : Inv entry initial) :
    AgreePost own ((Body.mutual bodies entry initial).eval (Body.mutual bodies entry initial).entry)
      (Post entry initial) := by
  intro q r rest run hq
  exact Body.mutual_spec bodies (fun i st calls oracle q' r' rest' run' hinv hq' =>
    members i st calls oracle hinv q' r' rest' run' hq') entry initial q r rest run hstart hq

private theorem AgreePost.mutualUnit {In Out : Type} {own : Option InputId}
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

private theorem AgreePost.mono {α : Type} {own : Option InputId}
    {core : Core pureSignature α} {P Q : α → Prop}
    (h : AgreePost own core P) (himp : ∀ a, P a → Q a) : AgreePost own core Q :=
  fun q r rest run hq => let ⟨hp, ha⟩ := h q r rest run hq; ⟨himp r hp, ha⟩

/-! ### 2. `parse.artifact.io.bootstrap.decode_bootstrap_registry_src` -/

/-- All maps and bases of `ModuleViews` are unpacked local tables (`flat = none`), as holds on a fresh
loaded input throughout `decode_bootstrap_registry`. -/
def ViewsAllUnpacked (v : parse.views.ModuleViews) : Prop :=
  v.modules.flat = none ∧ v.ordinals_by_name.flat = none ∧ v.names.flat = none ∧
  v.closures.flat = none ∧ v.native_modules.flat = none ∧ v.native_indices.flat = none ∧
  v.artifacts.flat = none ∧ v.copies.flat = none ∧ v.copy_of.flat = none ∧
  v.«local».flat = none ∧ v.minted.flat = none

-- Map.get specialization for `env.name_map` in `parse.views.Input.spelling`.
derive_transfer_source Leap.Host.Transfer.storage.Map.get.i1040473751_L000_11_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_11
  with "0"

-- Map.contains_key specialization for `env.decls` in `parse.views.Input.spelling`.
derive_transfer_source Leap.Host.Transfer.storage.Map.contains_key.i2632023131_L000_1_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_1
  with "0"

local macro "unpacked_map_get_agree" eqName:ident hflat:ident : tactic =>
  `(tactic| (
    rw [$eqName:ident]
    refine PrefixAgreement.bind PrefixAgreement.lift fun a _ _ _ => ?_
    cases a with
    | some _ => exact PrefixAgreement.lift
    | none =>
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun hne => ?_
      exfalso; exact hne (by simp [$hflat:ident, core.option.Option.is_none])))

local macro "unpacked_map_insert_post" eqName:ident hflat:ident : tactic =>
  `(tactic| (
    rw [$eqName:ident]
    refine AgreePost.bind (P := fun a => a = Sum.inl () ∨ ∃ m, a = Sum.inr m ∧ m.flat = none)
      (AgreePost.lift fun a ha => ?_) fun a ha => ?_
    · simp only [$hflat:ident, core.option.Option.is_none, Option.isNone, ↓reduceIte] at ha
      split_ifs at ha
      · obtain ⟨_, _, ha⟩ := bind_eq_ok ha
        cases Result.ok_injective ha
        exact .inr ⟨_, rfl, rfl⟩
      · cases Result.ok_injective ha; exact .inl rfl
    · cases a with
      | inr m =>
        rcases ha with h | ⟨m', hm', hmFlat⟩
        · cases h
        · cases Sum.inr.inj hm'
          exact AgreePost.lift fun r hr => by cases Result.ok_injective hr; exact hmFlat
      | inl _ =>
        refine AgreePost.bind (P := fun _ => True)
          (AgreePost.dite (fun hsome => by exfalso; simp [$hflat:ident, core.option.Option.is_some] at hsome)
            fun _ => AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        exact AgreePost.lift fun r hr => by
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨uk, _, hr⟩ := bind_eq_ok hr
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          cases uk with
          | none => cases Result.ok_injective hr; exact $hflat
          | some _ =>
            obtain ⟨_, _, hr⟩ := bind_eq_ok hr
            obtain ⟨_, _, hr⟩ := bind_eq_ok hr
            obtain ⟨_, _, hr⟩ := bind_eq_ok hr
            cases Result.ok_injective hr; exact $hflat))

private theorem mapGet_i2580547887_L000_6_unpacked {own : Option InputId}
    {m : storage.Map U32 U32} {k : U32} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
  unpacked_map_get_agree Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body hflat

private theorem mapGet_i2580547887_L000_7_unpacked {own : Option InputId}
    {m : storage.Map U32 U32} {k : U32} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_7 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_7 m k).entry) := by
  unpacked_map_get_agree Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body hflat

private theorem mapGet_i2329875610_L000_7_unpacked {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc Str)} {k : U32} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7 m k).entry) := by
  unpacked_map_get_agree Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body hflat

private theorem mapGet_i2329875610_L000_6_unpacked {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc Str)} {k : U32} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
  unpacked_map_get_agree Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body hflat

private theorem mapGet_i1040473751_L000_6_unpacked {own : Option InputId}
    {m : storage.Map (alloc.sync.Arc Str) U32} {k : Str} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
  unpacked_map_get_agree Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body hflat

private theorem mapGet_i3752543803_L000_7_unpacked {own : Option InputId}
    {m : storage.Map U32 (alloc.vec.Vec U32)} {k : U32} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i3752543803.LeapRefinement.Host.Twin.Bodies.L000_7 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i3752543803.LeapRefinement.Host.Twin.Bodies.L000_7 m k).entry) := by
  unpacked_map_get_agree Twin.Body.Kernel.storage.Map.get.i3752543803.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body hflat

private theorem mapContains_i2134027708_L000_6_unpacked {own : Option InputId}
    {m : storage.Map U32 U32} {k : U32} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body]
  exact PrefixAgreement.bind (mapGet_i2580547887_L000_6_unpacked hflat) fun _ _ _ _ => PrefixAgreement.lift

private theorem mapContains_i2134027708_L000_7_unpacked {own : Option InputId}
    {m : storage.Map U32 U32} {k : U32} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_7 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_7 m k).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body]
  exact PrefixAgreement.bind (mapGet_i2580547887_L000_7_unpacked hflat) fun _ _ _ _ => PrefixAgreement.lift

private theorem mapContains_i3697110665_L000_6_unpacked {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc Str)} {k : U32} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i3697110665.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i3697110665.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i3697110665.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body]
  exact PrefixAgreement.bind (mapGet_i2329875610_L000_6_unpacked hflat) fun _ _ _ _ => PrefixAgreement.lift

private theorem mapContains_i2818844284_L000_6_unpacked {own : Option InputId}
    {m : storage.Map (alloc.sync.Arc Str) U32} {k : Str} (hflat : m.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body]
  exact PrefixAgreement.bind (mapGet_i1040473751_L000_6_unpacked hflat) fun _ _ _ _ => PrefixAgreement.lift

private theorem mapInsert_i98388396_L000_6_unpacked {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc Str)} {k : U32} {v : alloc.sync.Arc Str} (hflat : m.flat = none) :
    AgreePost own
      ((Twin.Body.Kernel.storage.Map.insert.i98388396.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i98388396.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).entry)
      (fun m' => m'.flat = none) := by
  unpacked_map_insert_post Twin.Body.Kernel.storage.Map.insert.i98388396.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body hflat

private theorem mapInsert_i3505436252_L000_6_unpacked {own : Option InputId}
    {m : storage.Map (alloc.sync.Arc Str) U32} {k : alloc.sync.Arc Str} {v : U32} (hflat : m.flat = none) :
    AgreePost own
      ((Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).entry)
      (fun m' => m'.flat = none) := by
  unpacked_map_insert_post Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body hflat

private theorem mapInsert_i3266835177_L000_7_unpacked {own : Option InputId}
    {m : storage.Map U32 U32} {k v : U32} (hflat : m.flat = none) :
    AgreePost own
      ((Twin.Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Twin.Bodies.L000_7 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Twin.Bodies.L000_7 m k v).entry)
      (fun m' => m'.flat = none) := by
  unpacked_map_insert_post Twin.Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body hflat

private theorem mapInsert_i1433144149_L000_7_unpacked {own : Option InputId}
    {m : storage.Map U32 (alloc.vec.Vec U32)} {k : U32} {v : alloc.vec.Vec U32} (hflat : m.flat = none) :
    AgreePost own
      ((Twin.Body.Kernel.storage.Map.insert.i1433144149.LeapRefinement.Host.Twin.Bodies.L000_7 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i1433144149.LeapRefinement.Host.Twin.Bodies.L000_7 m k v).entry)
      (fun m' => m'.flat = none) := by
  unpacked_map_insert_post Twin.Body.Kernel.storage.Map.insert.i1433144149.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body hflat

private theorem mapInsert_i4233408301_L006_3_unpacked {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)} {k : U32}
    {v : alloc.sync.Arc parse.artifact.Installed} (hflat : m.flat = none) :
    AgreePost own
      ((Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3 m k v).entry)
      (fun m' => m'.flat = none) := by
  unpacked_map_insert_post Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3.eq_body hflat

private theorem baseIndex_vecU64_L000_7_unpacked {own : Option InputId}
    {b : storage.Base (alloc.vec.Vec U64)} {i : Usize} (hflat : b.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3691625185.LeapRefinement.Host.Twin.Bodies.L000_7 b i).eval
       (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3691625185.LeapRefinement.Host.Twin.Bodies.L000_7 b i).entry) := by
  rw [Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3691625185.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body]
  refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
  rw [Twin.Body.Kernel.storage.Base.get.i1637874003.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun a _ _ _ => ?_
  cases a with
  | some _ => exact PrefixAgreement.lift
  | none =>
    dsimp only
    rw [hflat]
    exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun hne => by
      exfalso; exact hne rfl

private theorem basePush_flat_none {T : Type} {b b' : storage.Base T} {v : T}
    (hflat : b.flat = none) (h : storage.Base.push b v = ok b') : b'.flat = none := by
  unfold storage.Base.push at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [hflat] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h; rfl

private theorem visible_unpacked_agree {own : Option InputId} {v : parse.views.ModuleViews} {n : U32}
    (hclos : v.closures.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.ModuleViews.visible v n).eval
       (Twin.Body.Kernel.parse.views.ModuleViews.visible v n).entry) := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.visible.eq_body]
  cases v.current with
  | none => exact PrefixAgreement.lift
  | some _ =>
    refine PrefixAgreement.bind PrefixAgreement.lift fun oo _ _ _ => ?_
    cases oo with
    | none => exact PrefixAgreement.lift
    | some _ =>
      dsimp only
      rw [Twin.Body.Kernel.parse.views.ModuleViews.includes.eq_body]
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      exact PrefixAgreement.bind (baseIndex_vecU64_L000_7_unpacked hclos) fun _ _ _ _ => PrefixAgreement.lift

private theorem spelling_unpacked_agree {own : Option InputId} {self : parse.Input} {text : Str}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PageRecordKind.PairU32ArcDecl.record (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PageRecordKind.PairArcStrU32.record (alloc.sync.Arc.deref fm).entries)
    (hloc : self.views.«local».flat = none) (hclos : self.views.closures.flat = none) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.spelling self text).eval
       (Twin.Body.Kernel.parse.views.Input.spelling self text).entry) := by
  rw [Twin.Body.Kernel.parse.views.Input.spelling.eq_body]
  refine (AgreePost.bind (P := fun m => m = alloc.sync.Arc.deref self.env.name_map) (Q := fun _ => True)
    (AgreePost.lift fun m hm => by
      unfold env.Environment.impl.name_map at hm; exact (Result.ok_injective hm).symm) fun m hm => ?_).agree
  subst hm
  refine AgreePost.bind (AgreePost.of_agree (storage.Map.get.i1040473751_L000_11_src.agreement hnameMap))
    fun o _ => ?_
  cases o with
  | none => exact AgreePost.lift fun _ _ => trivial
  | some val =>
    have hvc : PureReplyAgreement own
        ((Twin.Body.Kernel.parse.views.Input.visible_constant self val).eval
         (Twin.Body.Kernel.parse.views.Input.visible_constant self val).entry) := by
      rw [Twin.Body.Kernel.parse.views.Input.visible_constant.eq_body]
      refine PrefixAgreement.bind PrefixAgreement.lift fun len _ _ _ => ?_
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
      exact PrefixAgreement.bind (mapGet_i2580547887_L000_6_unpacked hloc) fun _ _ _ _ => PrefixAgreement.lift
    refine AgreePost.bind (AgreePost.of_agree hvc) fun a _ => ?_
    refine AgreePost.dite (fun _ => ?_) (fun _ => AgreePost.lift fun _ _ => trivial)
    refine AgreePost.bind (P := fun d => d = alloc.sync.Arc.deref self.env.decls)
      (AgreePost.lift fun d hd => by
        unfold env.Environment.impl.decls at hd; exact (Result.ok_injective hd).symm) fun d hd => ?_
    subst hd
    refine AgreePost.bind (AgreePost.of_agree (storage.Map.contains_key.i2632023131_L000_1_src.agreement hdecls))
      fun b _ => ?_
    refine AgreePost.dite (fun _ => ?_) (fun _ => AgreePost.lift fun _ _ => trivial)
    exact AgreePost.bind (AgreePost.of_agree (visible_unpacked_agree hclos))
      fun _ _ => AgreePost.lift fun _ _ => trivial

private theorem refresh_context_unpacked_post {own : Option InputId} {self : parse.Input} {force : Bool}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PageRecordKind.PairU32ArcDecl.record (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PageRecordKind.PairArcStrU32.record (alloc.sync.Arc.deref fm).entries)
    (hv : ViewsAllUnpacked self.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.Input.refresh_context self force).eval
       (Twin.Body.Kernel.parse.views.Input.refresh_context self force).entry)
      (fun out => out.views = self.views ∧ out.env = self.env ∧ out.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.Input.refresh_context.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun iter _ => ?_
  have hLoop : PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.refresh_context_loop iter self (Array.repeat 25#usize none)).eval
       (Twin.Body.Kernel.parse.views.Input.refresh_context_loop iter self (Array.repeat 25#usize none)).entry) := by
    rw [Twin.Body.Kernel.parse.views.Input.refresh_context_loop.eq_body]
    refine (AgreePost.mutual (Inv := fun _ st => st.2.1 = self) (Post := fun _ _ _ => True) ?_ rfl).agree
    intro idx st calls oracle hst; cases idx; subst hst
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
    cases a.1 with
    | none => exact AgreePost.mlift fun _ _ => trivial
    | some _ =>
      refine AgreePost.mbind
        (AgreePost.mofBody (AgreePost.of_agree (spelling_unpacked_agree hdecls hnameMap hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.1)))
        fun _ _ => AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => AgreePost.mcall (oracle () _) rfl
  refine AgreePost.bind (AgreePost.of_agree hLoop) fun _ _ => ?_
  exact AgreePost.lift fun out hout => by
    split at hout
    · obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      cases Result.ok_injective hout; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      split at hout
      · cases Result.ok_injective hout; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, hout⟩ := bind_eq_ok hout
        obtain ⟨_, _, hout⟩ := bind_eq_ok hout
        obtain ⟨_, _, hout⟩ := bind_eq_ok hout
        obtain ⟨_, _, hout⟩ := bind_eq_ok hout
        cases Result.ok_injective hout; exact ⟨rfl, rfl, rfl⟩

private theorem finish_bootstrap_declarations_post {own : Option InputId} {self : parse.Input}
    {owners : storage.packed.OwnerMap}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PageRecordKind.PairU32ArcDecl.record (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PageRecordKind.PairArcStrU32.record (alloc.sync.Arc.deref fm).entries)
    (hv : ViewsAllUnpacked self.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.finish_bootstrap_declarations self owners).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.finish_bootstrap_declarations self owners).entry)
      (fun out => ViewsAllUnpacked out.views ∧ out.env = self.env ∧ out.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.bootstrap.Input.finish_bootstrap_declarations.eq_body]
  refine AgreePost.bind (P := fun mid => ViewsAllUnpacked mid.views ∧ mid.env = self.env ∧ mid.t = self.t)
    (AgreePost.lift fun mid hmid => by
      unfold declaration.identical.Input.forget_fingerprints at hmid
      obtain ⟨_, _, hmid⟩ := bind_eq_ok hmid
      cases Result.ok_injective hmid
      exact ⟨hv, rfl, rfl⟩) fun mid hmid => ?_
  · obtain ⟨hv', henv', ht'⟩ := hmid
    exact (refresh_context_unpacked_post (henv' ▸ hdecls) (henv' ▸ hnameMap) hv').mono
      fun _ ⟨hvOut, henvOut, htOut⟩ => ⟨hvOut ▸ hv', henvOut.trans henv', htOut.trans ht'⟩

private theorem bootstrap_layout_matches_unpacked_agree {own : Option InputId} {self : parse.Input}
    {sections : Slice (U32 × Array U8 32#usize)} (hv : ViewsAllUnpacked self.views) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_matches self sections).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_matches self sections).entry) := by
  have hAll1 : ∀ iter, PureReplyAgreement own
      ((Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_5 iter self).eval
       (Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_5 iter self).entry) := by
    intro iter
    rw [Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_5.eq_body]
    refine (AgreePost.mutual (Inv := fun _ st => st.2 = self) (Post := fun _ _ _ => True) ?_ rfl).agree
    intro idx st calls oracle hst; cases idx; subst hst
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
    cases a.1 with
    | none => exact AgreePost.mlift fun _ _ => trivial
    | some val =>
      have hcl : AgreePost own
          ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
              st.2 val).eval
           (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
              st.2 val).entry) (fun r => r.2 = st.2) := by
        rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut.eq_body]
        exact AgreePost.bind (AgreePost.of_agree (mapContains_i3697110665_L000_6_unpacked hv.2.2.2.2.1))
          fun _ _ => AgreePost.lift fun r hr => by cases Result.ok_injective hr; rfl
      refine AgreePost.mbind (AgreePost.mofBody hcl) fun a1 ha1 => ?_
      refine AgreePost.mdite (fun _ => AgreePost.mcall (oracle () _) ha1)
        (fun _ => AgreePost.mlift fun _ _ => trivial)
  have hAll2 : ∀ iter, PureReplyAgreement own
      ((Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_5 iter self).eval
       (Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_5 iter self).entry) := by
    intro iter
    rw [Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_5.eq_body]
    refine (AgreePost.mutual (Inv := fun _ st => st.2 = self) (Post := fun _ _ _ => True) ?_ rfl).agree
    intro idx st calls oracle hst; cases idx; subst hst
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
    cases a.1 with
    | none => exact AgreePost.mlift fun _ _ => trivial
    | some val =>
      have hcl : AgreePost own
          ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
              st.2 val).eval
           (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
              st.2 val).entry) (fun r => r.2 = st.2) := by
        rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut.eq_body]
        exact AgreePost.bind (AgreePost.of_agree (mapGet_i2580547887_L000_6_unpacked hv.1))
          fun _ _ => AgreePost.lift fun r hr => by
            obtain ⟨_, _, hr⟩ := bind_eq_ok hr
            cases Result.ok_injective hr; rfl
      refine AgreePost.mbind (AgreePost.mofBody hcl) fun a1 ha1 => ?_
      refine AgreePost.mdite (fun _ => AgreePost.mcall (oracle () _) ha1)
        (fun _ => AgreePost.mlift fun _ _ => trivial)
  have hWritable : PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable self sections).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable self sections).entry) := by
    rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.eq_body]
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.bind PrefixAgreement.lift fun iter _ _ _ => ?_
    refine PrefixAgreement.bind (hAll1 iter) fun a _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) (fun _ => ?_)
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun iter2 _ _ _ => ?_
    exact PrefixAgreement.bind (hAll2 iter2) fun _ _ _ _ => PrefixAgreement.lift
  rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_matches.eq_body]
  exact PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ =>
    PrefixAgreement.dite (fun _ => hWritable) (fun _ => PrefixAgreement.lift)

private theorem name_native_module_unpacked_post {own : Option InputId} {self : parse.Input}
    {modIdx : U32} {modName : Str} (hv : ViewsAllUnpacked self.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.Input.name_native_module self modIdx modName).eval
       (Twin.Body.Kernel.parse.views.Input.name_native_module self modIdx modName).entry)
      (fun out => ViewsAllUnpacked out.2.views ∧ out.2.env = self.env ∧ out.2.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.Input.name_native_module.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r0 _ => ?_
  cases r0 with
  | Err _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩
  | Ok _ =>
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.of_agree (mapContains_i2134027708_L000_6_unpacked hv.1)) fun _ _ => ?_
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.of_agree (mapContains_i3697110665_L000_6_unpacked hv.2.2.2.2.1)) fun _ _ => ?_
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.of_agree (mapContains_i2818844284_L000_6_unpacked hv.2.2.2.2.2.1)) fun _ _ => ?_
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (mapInsert_i98388396_L000_6_unpacked hv.2.2.2.2.1) fun nm hnm => ?_
    refine AgreePost.bind (mapInsert_i3505436252_L000_6_unpacked hv.2.2.2.2.2.1) fun ni hni => ?_
    exact AgreePost.lift fun out h => by
      cases Result.ok_injective h
      exact ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hnm, hni, hv.2.2.2.2.2.2⟩, rfl, rfl⟩

private theorem add_module_unpacked_post {own : Option InputId} {v : parse.views.ModuleViews}
    {modIdx : U32} {modName : Str} {direct : Slice U32} (hv : ViewsAllUnpacked v) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.ModuleViews.add_module v modIdx modName direct).eval
       (Twin.Body.Kernel.parse.views.ModuleViews.add_module v modIdx modName direct).entry)
      (fun out => ViewsAllUnpacked out.2) := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.add_module.eq_body]
  refine AgreePost.bind (AgreePost.of_agree (mapContains_i2134027708_L000_7_unpacked hv.1)) fun _ _ => ?_
  refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact hv) fun _ => ?_
  refine AgreePost.bind (AgreePost.of_agree (mapContains_i2818844284_L000_6_unpacked hv.2.1)) fun _ _ => ?_
  refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact hv) fun _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun rOrd _ => ?_
  cases rOrd with
  | Err _ =>
    exact AgreePost.lift fun out h => by
      obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact hv
  | Ok _ =>
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    have hAddLoop : ∀ imports (mv : parse.views.ModuleViews) modU closure parents idx0,
        ViewsAllUnpacked mv →
        AgreePost own
          ((Twin.Body.Kernel.parse.views.ModuleViews.add_module_loop imports mv modU closure parents idx0).eval
           (Twin.Body.Kernel.parse.views.ModuleViews.add_module_loop imports mv modU closure parents idx0).entry)
          (fun out => match out with | Sum.inl p => ViewsAllUnpacked p.2 | Sum.inr t => ViewsAllUnpacked t.1) := by
      intro imports mv modU closure parents idx0 hmv
      rw [Twin.Body.Kernel.parse.views.ModuleViews.add_module_loop.eq_body]
      refine AgreePost.mutualUnit (fun st => st.2.1 = mv) ?_ rfl
      intro st calls oracle hmvEq
      refine AgreePost.mdite (fun _ => ?_) (fun _ => AgreePost.mlift fun out h => by
          cases Result.ok_injective h; exact hmvEq ▸ hmv)
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mofBody (AgreePost.of_agree (mapGet_i2580547887_L000_7_unpacked (hmvEq ▸ hmv.1))))
        fun o _ => ?_
      cases o with
      | none =>
        exact AgreePost.mlift fun out h => by
          iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; exact hmvEq ▸ hmv
      | some _ =>
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mofBody (AgreePost.of_agree (baseIndex_vecU64_L000_7_unpacked (hmvEq ▸ hmv.2.2.2.1))))
          fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        exact AgreePost.mcall (oracle _) hmvEq
    refine AgreePost.bind (hAddLoop _ _ _ _ _ _ hv) fun a ha => ?_
    cases a with
    | inl _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ha
    | inr t =>
      refine AgreePost.bind (P := fun b => b.flat = none)
        (AgreePost.lift fun b hb => basePush_flat_none ha.2.2.2.1 hb) fun clB hclB => ?_
      refine AgreePost.bind (AgreePost.of_agree (mapGet_i2329875610_L000_7_unpacked ha.2.2.2.2.1)) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (mapInsert_i3266835177_L000_7_unpacked ha.1) fun modM hmodM => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (mapInsert_i3505436252_L000_6_unpacked ha.2.1) fun ordM hordM => ?_
      exact AgreePost.lift fun out h => by
        obtain ⟨nmB, hnmB, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨hmodM, hordM, basePush_flat_none ha.2.2.1 hnmB, hclB, ha.2.2.2.2⟩

private theorem restore_bootstrap_module_unpacked_post {own : Option InputId} {self : parse.Input}
    {modIdx : U32} {modName : Str} {direct : Slice U32} (hv : ViewsAllUnpacked self.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_module self modIdx modName direct).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_module self modIdx modName direct).entry)
      (fun out => ViewsAllUnpacked out.2.views ∧ out.2.env = self.env ∧ out.2.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_module.eq_body]
  refine AgreePost.bind (name_native_module_unpacked_post hv) fun a ha => ?_
  obtain ⟨hv1, henv1, ht1⟩ := ha
  cases a.1 with
  | Err _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1, ht1⟩
  | Ok _ =>
    refine AgreePost.bind (add_module_unpacked_post hv1) fun b hb => ?_
    exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hb, henv1, ht1⟩

private theorem restore_bootstrap_copy_unpacked_post {own : Option InputId} {self : parse.Input}
    {nm display : U32} {seen : Bool} (hv : ViewsAllUnpacked self.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy self nm display seen).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy self nm display seen).entry)
      (fun out => ViewsAllUnpacked out.views ∧ out.env = self.env ∧ out.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy.eq_body]
  refine AgreePost.dite (fun _ => ?_) (fun _ => ?_)
  · refine AgreePost.bind (AgreePost.of_agree (mapGet_i3752543803_L000_7_unpacked hv.2.2.2.2.2.2.2.1))
      fun o _ => ?_
    cases o with
    | none =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.dite (fun _ => ?_) (fun _ => ?_)
      · refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.bind (mapInsert_i1433144149_L000_7_unpacked hv.2.2.2.2.2.2.2.1) fun mC hmC => ?_
        refine AgreePost.bind (mapInsert_i3266835177_L000_7_unpacked hv.2.2.2.2.2.2.2.2.1) fun mCo hmCo => ?_
        exact AgreePost.lift fun out h => by
          cases Result.ok_injective h
          exact ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
            hmC, hmCo, hv.2.2.2.2.2.2.2.2.2⟩, rfl, rfl⟩
      · refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.bind (mapInsert_i1433144149_L000_7_unpacked hv.2.2.2.2.2.2.2.1) fun mC hmC => ?_
        refine AgreePost.bind (mapInsert_i3266835177_L000_7_unpacked hv.2.2.2.2.2.2.2.2.1) fun mCo hmCo => ?_
        exact AgreePost.lift fun out h => by
          cases Result.ok_injective h
          exact ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
            hmC, hmCo, hv.2.2.2.2.2.2.2.2.2⟩, rfl, rfl⟩
    | some _ =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (mapInsert_i1433144149_L000_7_unpacked hv.2.2.2.2.2.2.2.1) fun mC hmC => ?_
      refine AgreePost.bind (mapInsert_i3266835177_L000_7_unpacked hv.2.2.2.2.2.2.2.2.1) fun mCo hmCo => ?_
      exact AgreePost.lift fun out h => by
        cases Result.ok_injective h
        exact ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
          hmC, hmCo, hv.2.2.2.2.2.2.2.2.2⟩, rfl, rfl⟩
  · refine AgreePost.bind (AgreePost.of_agree (mapGet_i3752543803_L000_7_unpacked hv.2.2.2.2.2.2.2.1))
      fun o _ => ?_
    cases o with
    | none => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩
    | some _ =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
          cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (mapInsert_i1433144149_L000_7_unpacked hv.2.2.2.2.2.2.2.1) fun mC hmC => ?_
      exact AgreePost.lift fun out h => by
        cases Result.ok_injective h
        exact ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
          hmC, hv.2.2.2.2.2.2.2.2⟩, rfl, rfl⟩

private theorem read_module_unpacked_post {own : Option InputId} {input : parse.Input}
    {image : flat.Image} {reader : parse.artifact.wire.Reader}
    {mapped_owners : Slice U32} {seen : Slice U64} {seen_count : Usize}
    {modIdx : U32} {hash toolchain : Array U8 32#usize} {prov : parse.artifact.manifest.Provenance}
    (hv : ViewsAllUnpacked input.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module input image reader mapped_owners
          seen seen_count modIdx hash toolchain prov).eval
       (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module input image reader mapped_owners
          seen seen_count modIdx hash toolchain prov).entry)
      (fun out => ViewsAllUnpacked out.2.1.views ∧ out.2.1.env = input.env ∧ out.2.1.t = input.t) := by
  have hLoop2 : ∀ mapped_owners iter inp image reader seen seen_count modIdx hash toolchain prov
      nm count direct ordinal length names levels terms name_bound count1 start declIdx
      i i1 s s1 s2 s3 s4 s5,
      ViewsAllUnpacked inp.views →
      AgreePost own
        ((Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0 mapped_owners iter inp
            image reader seen seen_count modIdx hash toolchain prov nm count direct ordinal length
            names levels terms name_bound count1 start declIdx i i1 s s1 s2 s3 s4 s5).eval
         (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0 mapped_owners iter inp
            image reader seen seen_count modIdx hash toolchain prov nm count direct ordinal length
            names levels terms name_bound count1 start declIdx i i1 s s1 s2 s3 s4 s5).entry)
        (fun out => match out with
          | Sum.inl p => ViewsAllUnpacked p.2.1.views ∧ p.2.1.env = inp.env ∧ p.2.1.t = inp.t
          | Sum.inr p => ViewsAllUnpacked p.2.1.views ∧ p.2.1.env = inp.env ∧ p.2.1.t = inp.t) := by
    intro mapped_owners iter inp image reader seen seen_count modIdx hash toolchain prov
      nm count direct ordinal length names levels terms name_bound count1 start declIdx
      i i1 s s1 s2 s3 s4 s5 hv0
    rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0.eq_body]
    refine AgreePost.mutualUnit
      (fun st => ViewsAllUnpacked st.2.2.1.views ∧ st.2.2.1.env = inp.env ∧ st.2.2.1.t = inp.t)
      ?_ ⟨hv0, rfl, rfl⟩
    intro st calls oracle hst
    obtain ⟨hvSt, henvSt, htSt⟩ := hst
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
    cases a.1 with
    | none =>
      exact AgreePost.mlift fun out h => by
        iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ⟨hvSt, henvSt, htSt⟩
    | some _ =>
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a1 _ => ?_
      refine AgreePost.mbind (P := fun s => match s with
          | Sum.inl p => ViewsAllUnpacked p.2.1.views ∧ p.2.1.env = inp.env ∧ p.2.1.t = inp.t
          | Sum.inr p => ViewsAllUnpacked p.1.views ∧ p.1.env = inp.env ∧ p.1.t = inp.t) ?_ fun s hs => ?_
      · cases a1.1 with
        | Err _ =>
          exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hvSt, henvSt, htSt⟩
        | Ok _ =>
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a3 _ => ?_
          refine AgreePost.mbind (P := fun s => match s with
              | Sum.inl p => ViewsAllUnpacked p.2.1.views ∧ p.2.1.env = inp.env ∧ p.2.1.t = inp.t
              | Sum.inr p => ViewsAllUnpacked p.1.views ∧ p.1.env = inp.env ∧ p.1.t = inp.t) ?_
            fun s hs => AgreePost.mlift fun out h => by
              cases s <;> cases Result.ok_injective h <;> exact hs
          cases a3.1 with
          | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hvSt, henvSt, htSt⟩
          | Ok _ =>
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a7 _ => ?_
            cases a7 with
            | none =>
              exact AgreePost.mlift fun out h => by
                obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hvSt, henvSt, htSt⟩
            | some _ =>
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.mdite
                (fun _ => AgreePost.mlift fun out h => by
                  obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hvSt, henvSt, htSt⟩)
                fun _ => ?_
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun rRow _ => ?_
              refine AgreePost.mbind (P := fun s => match s with
                  | Sum.inl p => ViewsAllUnpacked p.2.1.views ∧ p.2.1.env = inp.env ∧ p.2.1.t = inp.t
                  | Sum.inr p => ViewsAllUnpacked p.1.views ∧ p.1.env = inp.env ∧ p.1.t = inp.t) ?_
                fun s hs => AgreePost.mlift fun out h => by
                  cases s <;> cases Result.ok_injective h <;> exact hs
              cases rRow with
              | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hvSt, henvSt, htSt⟩
              | Ok _ =>
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mbind (P := fun s => match s with
                    | Sum.inl _ => True
                    | Sum.inr s10 => match s10 with
                      | Sum.inl t => ViewsAllUnpacked t.1.views ∧ t.1.env = inp.env ∧ t.1.t = inp.t
                      | Sum.inr t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = inp.env ∧ t.2.1.t = inp.t) ?_
                  fun s hs => AgreePost.mlift fun out h => by
                    cases s with
                    | inl _ =>
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      cases Result.ok_injective h; exact ⟨hvSt, henvSt, htSt⟩
                    | inr s10 =>
                      cases s10 with
                      | inl _ => cases Result.ok_injective h; exact hs
                      | inr _ => cases Result.ok_injective h; exact hs
                refine AgreePost.mdite
                  (fun _ => AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial)
                  fun _ => ?_
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mdite
                  (fun _ => AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial)
                  fun _ => ?_
                iterate 12 refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mbind (AgreePost.mofBody (restore_bootstrap_copy_unpacked_post hvSt))
                  fun inp1 ⟨hv1, henv1, ht1⟩ => ?_
                exact AgreePost.mlift fun out h => by
                  obtain ⟨⟨r3, reader3⟩, _, h⟩ := bind_eq_ok h
                  cases r3 <;> cases Result.ok_injective h <;>
                    exact ⟨hv1, henv1.trans henvSt, ht1.trans htSt⟩
      · cases s with
        | inl p => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact hs
        | inr p => exact AgreePost.mcall (oracle _) hs
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun rTxt _ => ?_
  cases rTxt.1 with
  | Err _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩
  | Ok _ =>
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun rCnt _ => ?_
    cases rCnt.1 with
    | Err _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩
    | Ok _ =>
      refine AgreePost.bind (P := fun s => match s with
          | Sum.inl t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
          | Sum.inr t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
        fun s hs => AgreePost.lift fun out h => by
          cases s with
          | inl _ => cases Result.ok_injective h; exact hs
          | inr t => cases Result.ok_injective h; exact hs
      rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0.eq_body]
      refine AgreePost.mutualUnit (fun st => st.2.1 = input) ?_ rfl
      intro st calls oracle hst
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
      refine AgreePost.mbind (P := fun s => match s with
          | Sum.inl t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
          | Sum.inr s2 => match s2 with
            | Sum.inl t => t.1 = input
            | Sum.inr t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
        fun s hs => ?_
      · cases a.1 with
        | some _ =>
          exact AgreePost.mlift fun out h => by
            obtain ⟨⟨r, reader1⟩, _, h⟩ := bind_eq_ok h
            cases r with
            | Err _ => cases Result.ok_injective h; exact ⟨hst ▸ hv, by rw [hst], by rw [hst]⟩
            | Ok _ =>
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h; exact hst
        | none =>
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
          refine AgreePost.mbind (AgreePost.mofBody (restore_bootstrap_module_unpacked_post (hst ▸ hv)))
            fun aMod ⟨hv1, henv1, ht1⟩ => ?_
          have henv1' : aMod.2.env = input.env := henv1.trans (by rw [hst])
          have ht1' : aMod.2.t = input.t := ht1.trans (by rw [hst])
          refine AgreePost.mbind (P := fun s => match s with
              | Sum.inl t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
              | Sum.inr t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
            fun s hs => AgreePost.mlift fun out h => by
              cases s <;> (cases Result.ok_injective h; exact hs)
          cases aMod.1 with
          | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
          | Ok _ =>
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r1 _ => ?_
            refine AgreePost.mbind (P := fun s => match s with
                | Sum.inl t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
                | Sum.inr t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
              fun s hs => AgreePost.mlift fun out h => by cases s <;> (cases Result.ok_injective h; exact hs)
            cases r1.1 with
            | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
            | Ok _ =>
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r2 _ => ?_
              refine AgreePost.mbind (P := fun s => match s with
                  | Sum.inl t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
                  | Sum.inr t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
                fun s hs => AgreePost.mlift fun out h => by cases s <;> (cases Result.ok_injective h; exact hs)
              cases r2.1 with
              | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
              | Ok _ =>
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r3 _ => ?_
                refine AgreePost.mbind (P := fun s => match s with
                    | Sum.inl t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
                    | Sum.inr t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
                  fun s hs => AgreePost.mlift fun out h => by cases s <;> (cases Result.ok_injective h; exact hs)
                cases r3.1 with
                | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
                | Ok _ =>
                  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r4 _ => ?_
                  refine AgreePost.mbind (P := fun s => match s with
                      | Sum.inl t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
                      | Sum.inr t => ViewsAllUnpacked t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
                    fun s hs => AgreePost.mlift fun out h => by cases s <;> (cases Result.ok_injective h; exact hs)
                  cases r4.1 with
                  | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
                  | Ok _ =>
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.mbind (AgreePost.mofBody (hLoop2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv1))
                      fun s hs => ?_
                    exact AgreePost.mlift fun out h => by
                      cases s with
                      | inl p => cases Result.ok_injective h; exact ⟨hs.1, hs.2.1.trans henv1', hs.2.2.trans ht1'⟩
                      | inr p => cases Result.ok_injective h; exact ⟨hs.1, hs.2.1.trans henv1', hs.2.2.trans ht1'⟩
      · cases s with
        | inl _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact hs
        | inr s2 =>
          cases s2 with
          | inl _ => exact AgreePost.mcall (oracle _) hs
          | inr _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact hs

/-- A returning legal-reply Twin run of `parse.artifact.io.bootstrap.decode_bootstrap_registry` on a
freshly loaded input (`ViewsAllUnpacked input.views`) agrees with the source equation. -/
theorem parse.artifact.io.bootstrap.decode_bootstrap_registry_src {input : parse.Input}
    {image : flat.Image} {sections : Slice (U32 × Array U8 32#usize)}
    {toolchain : Array U8 32#usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PageRecordKind.PairU32ArcDecl.record (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PageRecordKind.PairArcStrU32.record (alloc.sync.Arc.deref fm).entries)
    (hv : ViewsAllUnpacked input.views)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain).entry q =
      ok (res, rest)) :
    parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain = ok res := by
  have hLoop2 : ∀ sections iter inp image toolchain bootstrap length reader val r pad val1 owners_start
      val2 r1 mapped_owners decl_records seen seen_count s s1 i i1 i2 i3 i4 s2 i5
      x1 x2 x3 x4 x5 x6 x7 x8 x9,
      ViewsAllUnpacked inp.views → inp.env = input.env → inp.t = input.t →
      PureReplyAgreement own
        ((Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0
            sections iter inp image toolchain bootstrap length reader val r pad val1 owners_start
            val2 r1 mapped_owners decl_records seen seen_count s s1 i i1 i2 i3 i4 s2 i5
            x1 x2 x3 x4 x5 x6 x7 x8 x9).eval
         (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0
            sections iter inp image toolchain bootstrap length reader val r pad val1 owners_start
            val2 r1 mapped_owners decl_records seen seen_count s s1 i i1 i2 i3 i4 s2 i5
            x1 x2 x3 x4 x5 x6 x7 x8 x9).entry) := by
    intro sections iter inp image toolchain bootstrap length reader val r pad val1 owners_start
      val2 r1 mapped_owners decl_records seen seen_count s s1 i i1 i2 i3 i4 s2 i5
      x1 x2 x3 x4 x5 x6 x7 x8 x9 hv0 henv0 ht0
    rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0.eq_body]
    refine (AgreePost.mutual
      (Inv := fun _ st => ViewsAllUnpacked st.2.2.1.views ∧ st.2.2.1.env = input.env ∧ st.2.2.1.t = input.t)
      (Post := fun _ _ _ => True) ?_ ⟨hv0, henv0, ht0⟩).agree
    intro idx st calls oracle hst; cases idx
    obtain ⟨hvSt, henvSt, htSt⟩ := hst
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
    cases a.1 with
    | none =>
      refine AgreePost.mdite (fun _ => AgreePost.mlift fun _ _ => trivial) fun _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mofBody (finish_bootstrap_declarations_post
        (henvSt ▸ hdecls) (henvSt ▸ hnameMap) hvSt)) fun inpFin ⟨hvFin, _, _⟩ => ?_
      refine AgreePost.mbind (AgreePost.mofBody (AgreePost.of_agree (bootstrap_layout_matches_unpacked_agree hvFin)))
        fun _ _ => ?_
      exact AgreePost.mlift fun _ _ => trivial
    | some _ =>
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a1 _ => ?_
      refine AgreePost.mbind (P := fun s => match s with
          | Sum.inl _ => True
          | Sum.inr p => match p with
            | Sum.inl t => ViewsAllUnpacked t.1.views ∧ t.1.env = input.env ∧ t.1.t = input.t
            | Sum.inr _ => True) ?_ fun s hs => ?_
      · cases a1.1 with
        | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
        | Ok _ =>
          refine AgreePost.mbind (P := fun s => match s with
              | Sum.inl _ => True
              | Sum.inr s15 => match s15 with
                | Sum.inl t => ViewsAllUnpacked t.1.views ∧ t.1.env = input.env ∧ t.1.t = input.t
                | Sum.inr _ => True) ?_ fun s hs => AgreePost.mlift fun out h => by
            obtain ⟨s14, hs14, h⟩ := bind_eq_ok h
            cases s with
            | inl _ =>
              obtain ⟨_, _, hs14⟩ := bind_eq_ok hs14
              cases Result.ok_injective hs14
              cases Result.ok_injective h; trivial
            | inr s15 =>
              cases s15 with
              | inl _ =>
                cases Result.ok_injective hs14
                cases Result.ok_injective h; exact hs
              | inr s16 =>
                cases s16 with
                | inl _ =>
                  cases Result.ok_injective hs14
                  cases Result.ok_injective h; trivial
                | inr _ =>
                  cases Result.ok_injective hs14
                  cases Result.ok_injective h; trivial
          refine AgreePost.mdite (fun _ => AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial) fun _ => ?_
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a3 _ => ?_
          cases a3.1 with
          | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
          | Ok _ =>
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mdite (fun _ => AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial) fun _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a6 _ => ?_
            refine AgreePost.mbind (P := fun s => match s with
                | Sum.inl _ => True
                | Sum.inr s16 => match s16 with
                  | Sum.inl t => ViewsAllUnpacked t.1.views ∧ t.1.env = input.env ∧ t.1.t = input.t
                  | Sum.inr _ => True) ?_ fun s14 hs14 => ?_
            · cases a6.1 with
              | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
              | Ok _ =>
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun s15 _ => ?_
                cases s15 with
                | inr _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
                | inl _ =>
                  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                  refine AgreePost.mbind (AgreePost.mofBody (read_module_unpacked_post hvSt))
                    fun aRM ⟨hvRM, henvRM, htRM⟩ => ?_
                  cases aRM.1 with
                  | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
                  | Ok _ =>
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.mbind (AgreePost.mofBody (mapInsert_i4233408301_L006_3_unpacked hvRM.2.2.2.2.2.2.1))
                      fun mArt hmArt => ?_
                    exact AgreePost.mlift fun out h => by
                      cases Result.ok_injective h
                      exact ⟨⟨hvRM.1, hvRM.2.1, hvRM.2.2.1, hvRM.2.2.2.1, hvRM.2.2.2.2.1,
                        hvRM.2.2.2.2.2.1, hmArt, hvRM.2.2.2.2.2.2.2⟩,
                        henvRM.trans henvSt, htRM.trans htSt⟩
            · exact AgreePost.mlift fun out h => by
                obtain ⟨s15, hs15, h⟩ := bind_eq_ok h
                cases s14 with
                | inl _ =>
                  cases Result.ok_injective hs15
                  cases Result.ok_injective h; trivial
                | inr s16 =>
                  cases s16 with
                  | inl _ =>
                    cases Result.ok_injective hs15
                    cases Result.ok_injective h; exact hs14
                  | inr _ =>
                    cases Result.ok_injective hs15
                    cases Result.ok_injective h; trivial
      · refine AgreePost.mbind (P := fun s' => match s' with
            | Sum.inl _ => True
            | Sum.inr t => ViewsAllUnpacked t.1.views ∧ t.1.env = input.env ∧ t.1.t = input.t)
          (AgreePost.mlift fun out h => by
            cases s with
            | inl _ => cases Result.ok_injective h; trivial
            | inr s14 =>
              cases s14 with
              | inl _ => cases Result.ok_injective h; exact hs
              | inr _ => cases Result.ok_injective h; trivial)
          fun s' hs' => ?_
        cases s' with
        | inl _ => exact AgreePost.mlift fun _ _ => trivial
        | inr _ => exact AgreePost.mcall (oracle () _) hs'
  have hAgree : PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain).eval
       (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain).entry) := by
    rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun a2 _ _ _ => ?_
    cases a2.1 with
    | Err _ => exact PrefixAgreement.lift
    | Ok _ =>
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
      refine PrefixAgreement.bind PrefixAgreement.lift fun a5 _ _ _ => ?_
      cases a5.1 with
      | Err _ => exact PrefixAgreement.lift
      | Ok _ =>
        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
        refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
        refine PrefixAgreement.bind PrefixAgreement.lift fun a9 _ _ _ => ?_
        cases a9.1 with
        | Err _ => exact PrefixAgreement.lift
        | Ok _ =>
          refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun a13 _ _ _ => ?_
          cases a13.1 with
          | Err _ => exact PrefixAgreement.lift
          | Ok _ =>
            iterate 6 refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
            refine PrefixAgreement.bind PrefixAgreement.lift fun a21 _ _ _ => ?_
            cases a21.1 with
            | Err _ => exact PrefixAgreement.lift
            | Ok _ =>
              iterate 2 refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
              refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
              refine PrefixAgreement.bind PrefixAgreement.lift fun a26 _ _ _ => ?_
              cases a26.1 with
              | Err _ => exact PrefixAgreement.lift
              | Ok _ =>
                refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
                iterate 3 refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                refine PrefixAgreement.bind PrefixAgreement.lift fun a32 _ _ _ => ?_
                cases a32.1 with
                | Err _ => exact PrefixAgreement.lift
                | Ok _ =>
                  iterate 8 refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                  refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
                  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0.eq_body]
                  refine (AgreePost.mutualUnit (Q := fun _ => True) (fun st => st.2.2.1 = input) ?_ rfl).agree
                  intro st calls oracle hst
                  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
                  cases a.1 with
                  | some _ =>
                    refine AgreePost.mdite (fun _ => AgreePost.mcall (oracle _) hst) fun _ => ?_
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    exact AgreePost.mdite (fun _ => AgreePost.mcall (oracle _) hst)
                      (fun _ => AgreePost.mlift fun _ _ => trivial)
                  | none =>
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.mdite (fun _ => AgreePost.mlift fun _ _ => trivial) fun _ => ?_
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.mbind
                      (AgreePost.mofBody (AgreePost.of_agree
                        (hLoop2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                          (hst ▸ hv) (by rw [hst]) (by rw [hst]))))
                      fun _ _ => AgreePost.mlift fun _ _ => trivial
  exact PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry.recovers input image sections toolchain)
    hAgree hrun hq

end Leap.Host.Transfer
