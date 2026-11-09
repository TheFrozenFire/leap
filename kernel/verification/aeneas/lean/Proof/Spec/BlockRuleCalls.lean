import Proof.Spec.BlockRuleBody

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local Checking Opens FullTelescope FamilyApp IndependentPositive ReachesFamily
  renameLocals)

/-! ## Openings of recursive fields -/

/-- The levels after placing `xs` from `d` on top of `pairs`, innermost first. -/
def pushLocals : List Local → Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _, pairs => pairs
  | x :: xs, d, pairs => pushLocals xs (d + 1) ((x.id, d) :: pairs)

variable {J : Checking} {names : List Name} {nindices : Name → Nat} {levels : List Level}
  {params : List ConLeche.Expr} {avoid : List Nat} {acval : Name → (Name → Nat) → Term} {E : Env}
  {φ : Name → Nat} {holeLevel : Name → Nat}

/-- A hole reading is an independent positivity derivation. -/
theorem HoleRead.independent {pairs : List (Nat × Nat)} {d : Nat} {Γ : List Local} {e : ConLeche.Expr}
    {rec : Bool} {T : Term}
    (h : HoleRead J names nindices levels params avoid acval E φ holeLevel pairs d Γ e rec T) :
    IndependentPositive J names nindices levels params avoid Γ e rec := by
  induction h with
  | absent hw hocc hav _ => exact .absent hw hocc hav
  | function hw hocc hav hx hfresh _ _ ih => exact .function hw hocc hav hx hfresh ih
  | family hw hfam hav _ => exact .family hw hfam hav

/-- **A recursive hole reading opens its field type to a family application**: its Π domains read the opened locals' types at their pushed levels, and its body is the family's hole applied to the readings of the family's indices. -/
theorem HoleRead.recursive {pairs : List (Nat × Nat)} {d : Nat} {Γ : List Local} {e : ConLeche.Expr}
    {rec : Bool} {T : Term}
    (h : HoleRead J names nindices levels params avoid acval E φ holeLevel pairs d Γ e rec T) (hrec : rec = true) :
    ∃ (xs : List Local) (w : ConLeche.Expr) (n : Name) (is : List ConLeche.Expr) (As ts : List Term),
      Opening J Γ e xs w ∧ FamilyApp names nindices levels params w n is ∧
      ReachesFamily J names nindices levels params Γ e n ∧ As.length = xs.length ∧
      (∀ i x A, xs[i]? = some x → As[i]? = some A →
        denote acval E φ (d + i) (renameLocals (levelOf (pushLocals (xs.take i) d pairs)) x.type) = some A) ∧
      List.Forall₂ (fun i t => denote acval E φ (d + xs.length)
        (renameLocals (levelOf (pushLocals xs d pairs)) i) = some t) is ts ∧
      T = mkPisAV As (Term.mkAppN (.bvar (d + xs.length - 1 - holeLevel n)) ts) := by
  induction h with
  | absent => exact nomatch hrec
  | @function pairs d Γ e a b x recursive A B hw _ _ hx hfresh hA _ ih =>
    obtain ⟨xs, w, n, is, As, ts, hop, hfam, hreach, hlen, hAs, hts, rfl⟩ := ih hrec
    refine ⟨x :: xs, w, n, is, A :: As, ts, .bind hw (Or.inl hx) hfresh hop, hfam,
      .function hw hx hfresh hreach, by simp [hlen], fun i y A' hy hA' => ?_, ?_, ?_⟩
    · cases i with
      | zero => cases hy; cases hA'; simpa [pushLocals, hx] using hA
      | succ i => simpa [pushLocals, Nat.add_assoc, Nat.add_comm 1] using hAs i y A' hy hA'
    · simpa [pushLocals, Nat.add_assoc, Nat.add_comm 1] using hts
    · simp only [mkPisAV, List.length_cons, show d + 1 + xs.length = d + (xs.length + 1) by omega]
  | @family pairs d Γ e w n is ts hw hfam _ hts =>
    exact ⟨[], w, n, is, [], ts, .done hw, hfam, .family hw hfam, rfl, fun _ _ _ h _ => by simp at h,
      by simpa [pushLocals] using hts, rfl⟩

/-- A full telescope is an opening. -/
theorem Opens.opening : ∀ {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {tail rest : ConLeche.Expr},
    Opens J Γ e xs tail → J.whnf (Γ ++ xs) tail rest → Opening J Γ e xs rest
  | _, _, _, _, _, .nil, hw => .done (by simpa using hw)
  | Γ, _, x :: xs, _, _, .cons hw hdef hfresh rest, hw' =>
    .bind hw (Or.inr hdef) hfresh (Opens.opening rest (by simpa using hw'))

theorem FullTelescope.opening {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr}
    (h : FullTelescope J Γ e xs rest) : Opening J Γ e xs rest := by
  obtain ⟨tail, hop, hw, -⟩ := h
  exact Opens.opening hop hw

end Kernel.Proof.ModelConstruction
