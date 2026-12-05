module

public import ModuleTheory.RuleWitnesses
public import SessionTheory.Inductive.IHWitness

/-! # Naturality of source-field tests under declaration-label placement -/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory

variable {Hd He : Type}

/-- The declarations referenced by a decoded expression, apart from implicit
literal support. -/
def _root_.Leap.SessionTheory.DExpr.heads : DExpr Hd → List Hd
  | .const h _ => [h]
  | .proj h _ e => h :: e.heads
  | .app f a | .lam f a | .pi f a => f.heads ++ a.heads
  | .letE t v e => t.heads ++ v.heads ++ e.heads
  | _ => []

/-- The membership, definition and gadget queries correspond on a specified
set of resolved labels. The literal tests use the captured support. -/
structure HeadTestsMatch (T : HeadTests Hd) (U : HeadTests He) (f : Hd → He) (domain : Set Hd) : Prop where
  member : ∀ h ∈ domain, U.memberOf (f h) = T.memberOf h
  definition : ∀ h ∈ domain, U.defs (f h) = (T.defs h).map (fun (ps, body) => (ps, body.mapHead f))
  unary : ∀ h ∈ domain, U.unary (f h) = T.unary h
  binary : ∀ h ∈ domain, U.binary (f h) = T.binary h
  natSupport : U.natSupportActive = T.natSupportActive
  strSupport : U.strSupportActive = T.strSupportActive

theorem HeadTestsMatch.mentions {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {domain : Set Hd}
    (tests : HeadTestsMatch T U f domain) {e : DExpr Hd} (within : ∀ h ∈ e.heads, h ∈ domain) :
    U.mentions (e.mapHead f) = T.mentions e := by
  induction e with
  | bound | sort => rfl
  | natLit => exact tests.natSupport
  | strLit => exact tests.strSupport
  | const h _ => exact congrArg Option.isSome (tests.member h (within h (by simp [DExpr.heads])))
  | proj h _ e ih =>
    have owner := tests.member h (within h (by simp [DExpr.heads]))
    have receiver := ih (fun n hn => within n (by simp [DExpr.heads, hn]))
    simp [DExpr.mapHead, HeadTests.mentions, owner, receiver]
  | app a b iha ihb | lam a b iha ihb | pi a b iha ihb =>
    have left := iha (fun h hh => within h (List.mem_append_left _ hh))
    have right := ihb (fun h hh => within h (List.mem_append_right _ hh))
    simp [DExpr.mapHead, HeadTests.mentions, left, right]
  | letE t v b iht ihv ihb =>
    have ty := iht (fun h hh => within h (List.mem_append_left _ (List.mem_append_left _ hh)))
    have val := ihv (fun h hh => within h (List.mem_append_left _ (List.mem_append_right _ hh)))
    have body := ihb (fun h hh => within h (List.mem_append_right _ hh))
    simp [DExpr.mapHead, HeadTests.mentions, ty, val, body]

theorem HeadTestsMatch.clean_iff {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {domain : Set Hd}
    (tests : HeadTestsMatch T U f domain) {isRec : Nat → Bool} {k : Nat} {e : DExpr Hd}
    (within : ∀ h ∈ e.heads, h ∈ domain) :
    srcClean U isRec k (e.mapHead f) ↔ srcClean T isRec k e := by
  simp only [srcClean, tests.mentions within, DExpr.refs_mapHead]

/-- The head exposure commutes with relocation and checks the corresponding
definition precisely when it takes the δ branch. -/
theorem expose_mapHead {T : HeadTests Hd} {U : HeadTests He} {f : Hd → He} {e result : DExpr Hd}
    (defs : ∀ h us args ps body, e.spine = (.const h us, args) → T.defs h = some (ps, body) →
      U.defs (f h) = some (ps, body.mapHead f))
    (source : T.Expose e result) : U.Expose (e.mapHead f) (result.mapHead f) := by
  rcases source with ⟨A, b, v, tail, sp, rfl⟩ | ⟨A, v, b, tail, sp, rfl⟩ |
      ⟨h, us, tail, ps, body, sp, defAt, hArity, rfl⟩
  · refine .inl ⟨A.mapHead f, b.mapHead f, v.mapHead f, tail.map (DExpr.mapHead f), ?_, ?_⟩
    · rw [DExpr.spine_mapHead, sp]
      rfl
    · rw [DExpr.mapHead_foldl_app, DExpr.mapHead_instAt]
  · refine .inr (.inl ⟨A.mapHead f, v.mapHead f, b.mapHead f, tail.map (DExpr.mapHead f), ?_, ?_⟩)
    · rw [DExpr.spine_mapHead, sp]
      rfl
    · rw [DExpr.mapHead_foldl_app, DExpr.mapHead_instAt]
  · refine .inr (.inr ⟨f h, us, tail.map (DExpr.mapHead f), ps, body.mapHead f,
      ?_, defs h us tail ps body sp defAt, hArity, ?_⟩)
    · rw [DExpr.spine_mapHead, sp]
      rfl
    · rw [DExpr.mapHead_foldl_app, DExpr.mapHead_instLevels]

end Leap.ModuleTheory
