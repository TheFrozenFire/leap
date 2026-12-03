import Layered.Check.CtorFieldsWF

/-!
# Constructor Target Indices Read Before Admission

A constructor's target `I_s params indices` is checked only inside the inference of the constructor's whole
type, under rigid binders. This module walks that inference (`ctorRigid_walk`), reads the target's spine
through the former's type (`rigidSpine_read`) and concludes the target indices' well-formedness for the
logical inductive that the constructor's rigid readings correspond to (`CtorRigidMatch`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The substitution a rigid constructor walk reads its binders through: a kept binder (`true`) becomes the
next variable of the context, a skipped one (`false`) a placeholder. -/
inductive FrameSub {ζ : Sigs} {ℓ : Nat} : List Bool → {len n : Nat} → Subst ζ ℓ len n → Prop
  | nil : FrameSub List.nil (Fin.elim0 : Subst ζ ℓ 0 0)
  | keep {bs : List Bool} {len n : Nat} {sub : Subst ζ ℓ len n} :
      FrameSub bs sub → FrameSub (bs ++ [true]) sub.lift
  | skip {bs : List Bool} {len n : Nat} {sub : Subst ζ ℓ len n} :
      FrameSub bs sub → FrameSub (bs ++ [false]) (sub.extend (.sort .zero))

/-- The binders a constructor walk keeps among its first `p`: the `np` parameters and the ordinary fields
(shape `none`) among the field shapes `sh`. -/
def keepBits (np : Nat) (sh : List (Option (U32 × Usize))) (p : Nat) : List Bool :=
  List.replicate (min p np) true ++ (sh.take (p - np)).map (·.isNone)

theorem keepBits_param {np p : Nat} (sh : List (Option (U32 × Usize))) (hp : p < np) :
    keepBits np sh (p + 1) = keepBits np sh p ++ [true] := by
  have h1 : min (p + 1) np = min p np + 1 := by omega
  have h2 : p + 1 - np = 0 := by omega
  have h3 : p - np = 0 := by omega
  simp [keepBits, h1, h2, h3, List.replicate_succ']

theorem keepBits_field {np p : Nat} {sh : List (Option (U32 × Usize))} {o : Option (U32 × Usize)}
    (hp : np ≤ p) (ho : sh[p - np]? = some o) :
    keepBits np sh (p + 1) = keepBits np sh p ++ [o.isNone] := by
  have h1 : min (p + 1) np = min p np := by omega
  have h2 : p + 1 - np = (p - np) + 1 := by omega
  simp [keepBits, h1, h2, List.take_add_one, ho]

theorem frameSub_exists {ζ : Sigs} {ℓ : Nat} (bs : List Bool) :
    ∃ (len n : Nat) (sub : Subst ζ ℓ len n), FrameSub bs sub := by
  induction bs using List.reverseRecOn with
  | nil => exact ⟨0, 0, Fin.elim0, .nil⟩
  | append_singleton bs b ih =>
    obtain ⟨len, n, sub, h⟩ := ih
    cases b
    · exact ⟨len + 1, n, _, .skip h⟩
    · exact ⟨len + 1, n + 1, _, .keep h⟩

theorem frameSub_len {ζ : Sigs} {ℓ : Nat} {bs : List Bool} {len n : Nat} {sub : Subst ζ ℓ len n}
    (h : FrameSub bs sub) : bs.length = len := by
  induction h with
  | nil => rfl
  | keep _ ih => simp [ih]
  | skip _ ih => simp [ih]

theorem localTele_exists {ζ : Sigs} {ℓ : Nat} : ∀ len : Nat, ∃ m, Nonempty (LocalTele ζ ℓ len m)
  | 0 => ⟨0, ⟨.nil⟩⟩
  | len + 1 => by
    obtain ⟨m, ⟨Ξ⟩⟩ := localTele_exists (ζ := ζ) (ℓ := ℓ) len
    exact ⟨m + 1, ⟨Ξ.snocVar (.sort .zero)⟩⟩

/-- The rigid readings of a physical constructor `ct` with field shapes `sh` correspond to the logical
constructor `(s, c)` of `I`: under any frame the walk over `ct`'s type reads its binders through
(`FrameSub` of the kept binders), the domain of the `p`-th parameter binder reads as `I`'s `p`-th parameter
type, the domain of the binder holding the `k`-th ordinary field reads as that field's type, and the target's
arguments read as the parameter variables followed by `I`'s target indices. -/
def CtorRigidMatch {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable E₀ pre)
    (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ) (ps : List U32)
    (hnd : ps.Nodup) {ι : IndSig} (I : Inductive ζ₀ ι) (hnl : ι.nlevels = ps.length) (np : Nat)
    (hnp : ι.nparams = np) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ct : inductive.Ctor)
    (sh : List (Option (U32 × Usize))) : Prop :=
  ∀ (rc : RawTerm), RawTermDenotes nodes ct.d.ty rc →
  (∀ (p : Nat) (hp : p < np) (ra rb : RawTerm), rawPiPeel rc p = some (.pi ra rb) →
    ∀ (x : U32), RawTermDenotes nodes x ra →
    ∀ {len n m : Nat} (Ξ : LocalTele ζ₀ ps.length len m) (sub : Subst ζ₀ ps.length len n),
      FrameSub (keepBits np sh p) sub → ∀ (hn : p = n),
      ∃ e' : Expr ζ₀ ps.length len, ExprDenotes E₀ .all B₀ nodes levels ps hnd Ξ (fun _ => none) x e' ∧
        e'.subst sub = exprRecast rfl hn (Metalean.Ctx.entry (ctxRecast hnl hnp I.params) (Nat.zero_le p) hp)) ∧
  (∀ (p : Nat) (ra rb : RawTerm) (k : Fin (ι.ctors s c).nfields), rawPiPeel rc p = some (.pi ra rb) →
    np ≤ p → sh[p - np]? = some none → (sh.take (p - np)).countP (·.isNone) = k.val →
    ∀ (x : U32), RawTermDenotes nodes x ra →
    ∀ {len n m : Nat} (Ξ : LocalTele ζ₀ ps.length len m) (sub : Subst ζ₀ ps.length len n),
      FrameSub (keepBits np sh p) sub → ∀ (hkf : ι.nparams + k.val = n),
      ∃ e' : Expr ζ₀ ps.length len, ExprDenotes E₀ .all B₀ nodes levels ps hnd Ξ (fun _ => none) x e' ∧
        e'.subst sub = exprRecast hnl hkf ((I.ctors s c).ordinary k).type) ∧
  (∀ (rbody : RawTerm), rawPiPeel rc (np + sh.length) = some rbody →
    (RawTerm.spine rbody).2.length = ι.nparams + ι.nindices s ∧
    ∀ (j : Nat) (hj : j < (RawTerm.spine rbody).2.length) (x : U32),
      RawTermDenotes nodes x ((RawTerm.spine rbody).2[j]) →
    ∀ {len n m : Nat} (Ξ : LocalTele ζ₀ ps.length len m) (sub : Subst ζ₀ ps.length len n),
      FrameSub (keepBits np sh (np + sh.length)) sub → ∀ (hn : ι.nparams + (ι.ctors s c).nfields = n),
      ∃ e' : Expr ζ₀ ps.length len, ExprDenotes E₀ .all B₀ nodes levels ps hnd Ξ (fun _ => none) x e' ∧
        (∀ hjn : j < n, j < np → e'.subst sub = .var ⟨j, hjn⟩) ∧
        (∀ i : Fin (ι.nindices s), j = np + i.val →
          e'.subst sub = exprRecast hnl hn ((I.ctors s c).targetIndices i)))

end Layered.Check
