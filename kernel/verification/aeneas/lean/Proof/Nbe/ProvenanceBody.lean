import Proof.Nbe.ProvenanceSlot

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Closure bodies that are not λs: the recursive typing coherence

When a closure's body is an application or a projection returning a closure,
the observed type of the β result is related to the generic body type through
two recursive obligations:
- `EvalCert`: a generic full inference of an occurrence and its actual
  evaluation to a closure give the closure's certificate, its own type joined
  to the inferred type;
- `BodyCoherence`: a generic full inference of a body, its actual evaluation
  and a value-type observation of the result give equal denotations across
  the source and actual valuations.

For an application `f x` (`app_body_runs`), the result closure comes from β
of the closure `F` that `f` evaluates to: `EvalCert` at `f`, then
`BodyCoherence` at `F`'s body with `F`'s captures and the argument designated
for `F`'s rigid variable, through the slot pattern (`slot_result_coherent`).
For a projection `s.i` (`proj_body_runs`), the closure is a field of the
constructor `s` evaluates to: a certificate of the structure's fields, then
the field closure's own-type coherence.

**The actual run decreases strictly at every recursive call**: `f`'s and `s`'s
evaluations and the body's evaluation under β are proper parts of the
parent's evaluation. **The additive rank does not**: when `F` comes from a
cell, its certificate is part of the cell's link evidence, and the argument's
designation is a `sameOcc` link whose rank includes the cells' rank again, so
the body call charges the cells' evidence twice (`app_rank_fails`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- **Certificates of evaluated closures below measure `N`**: a generic full
inference of an occurrence at `T` and its actual evaluation to a closure, under
environments linked within `n`, give the closure's certificate, its own type
joined to `T`, within `n` and both derivations. -/
def EvalCert (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (cert : CVal → Prop) (N : Nat) :
    Prop :=
  ∀ σg σa e T F n sg sa, CellsLinked W Δ arg (Mentions W e) σg σa n →
    DerivesS W Δ (.infer .full σg e T) sg → DerivesS W Δ (.eval σa e F) sa → IsLam F →
    n + sg + sa < N →
    ∃ d σ b σs Ds k bt sd sb C, F = .lam d σ b ∧ DerivesS W Δ (.eval σs d Ds) sd ∧ σs.Fresh k ∧
      Ds.Fresh k ∧ DerivesS W Δ (.infer .full (σs.push (.rigidVar k Ds)) b bt) sb ∧
      CellsLinked W Δ arg (ClosureMentions W d b) σs σ C ∧ sd + sb + C ≤ n + sg + sa ∧
      PiJoinB W Δ arg cert T (.lamType Ds σs b) (n + sg + sa)

/-- **Typing coherence of closure bodies below measure `N`**, across source and
actual valuations binding the designations: a generic full inference of a
body under captures that denote at the source valuation, its actual
evaluation under captures that denote at the actual valuation, linked within
`n`, and an infer-only value type of the result give equal denotations. -/
def BodyCoherence (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal)
    (θs θ : Valuation V) (N : Nat) : Prop :=
  ∀ M, Binds W R Δ arg M θs θ →
  ∀ σg σa b bt r τ n sb se sv, (∀ i c, σg.cell i = some c → ∃ X, ValDenotes W R Δ θs c X) →
    (∀ i c, σa.cell i = some c → ∃ X, ValDenotes W R Δ θ c X) →
    CellsLinked W Δ arg (Mentions W b) σg σa n →
    DerivesS W Δ (.infer .full σg b bt) sb → DerivesS W Δ (.eval σa b r) se →
    DerivesS W Δ (.vtype .io r τ) sv → n + sb + se + sv < N →
    ∀ X Y, ValDenotes W R Δ θs bt X → ValDenotes W R Δ θ τ Y → X = Y

/-- **The runs of an application body returning a closure.** The generic
inference infers the function at `T` (size `sf`) and checks the argument
(`sarg`: its inference, conversion and, when used, evaluation); the actual
evaluation evaluates the function to a closure `F` (`sF`), the argument to
`Xa` (`sX`) and `F`'s body under `Xa` (`sβ`). Both recursive calls' actual
runs are proper parts of the parent's. -/
theorem app_body_runs {W : World} {Δ σg σa e f x bt r sb se} (hn : W.node e = some (.App f x))
    (hg : DerivesS W Δ (.infer .full σg e bt) sb) (ha : DerivesS W Δ (.eval σa e r) se) (hr : IsLam r) :
    ∃ T F Xa sf sarg sF sX sβ dF σF bF, DerivesS W Δ (.infer .full σg f T) sf ∧
      DerivesS W Δ (.eval σa f F) sF ∧ F = .lam dF σF bF ∧ DerivesS W Δ (.eval σa x Xa) sX ∧
      DerivesS W Δ (.eval (σF.push Xa) bF r) sβ ∧ sf + sarg < sb ∧ sF + sX + sβ + 2 ≤ se := by
  have hgen : ∃ T sf sarg, DerivesS W Δ (.infer .full σg f T) sf ∧ sf + sarg < sb := by
    cases hg with
    | appFullUses hn' hf _ _ _ _ _ _ _ _ =>
      rw [hn] at hn'; cases hn'
      exact ⟨_, _, 0, hf, by omega⟩
    | appFullAvoids hn' hf _ _ _ _ _ _ _ =>
      rw [hn] at hn'; cases hn'
      exact ⟨_, _, 0, hf, by omega⟩
    | _ => simp_all
  obtain ⟨T, sf, _, hf, hlt⟩ := hgen
  cases ha with
  | app hn' hF hX hap =>
    rw [hn] at hn'; cases hn'
    cases hap with
    | beta hb => exact ⟨T, _, _, sf, 0, _, _, _, _, _, _, hf, hF, rfl, hX, hb, by omega, by omega⟩
    | succLit => exact hr.elim
    | neutralApp => exact hr.elim
  | _ => simp_all

/-- **The runs of a projection body returning a closure.** The generic
inference infers the structure (`s1`), evaluates it (`s2`) and types the
projection (`s3`); the actual evaluation evaluates the structure (`t1`) and
projects it (`t2`). The recursive call's actual run is a proper part of the
parent's. -/
theorem proj_body_runs {W : World} {Δ σg σa e n i s bt r sb se} (hn : W.node e = some (.Proj n i s))
    (hg : DerivesS W Δ (.infer .full σg e bt) sb) (ha : DerivesS W Δ (.eval σa e r) se) :
    ∃ st sv S s1 s2 s3 t1 t2, DerivesS W Δ (.infer .full σg s st) s1 ∧
      DerivesS W Δ (.eval σg s sv) s2 ∧ DerivesS W Δ (.projType .full sv st n i.val bt) s3 ∧
      DerivesS W Δ (.eval σa s S) t1 ∧ DerivesS W Δ (.project S n i.val r) t2 ∧
      s1 + s2 + s3 + 1 = sb ∧ t1 + t2 + 1 = se := by
  cases hg with
  | inferProj hn' h1 h2 h3 =>
    rw [hn] at hn'; cases hn'
    cases ha with
    | proj hn'' g1 g2 =>
      rw [hn] at hn''; cases hn''
      exact ⟨_, _, _, _, _, _, _, _, h1, h2, h3, g1, g2, rfl, rfl⟩
    | _ => simp_all
  | _ => simp_all

/-- **The additive rank fails at an application body**, for every size of the
runs. A cell holding the closure `F` carries `F`'s certificate (`cs`, with its
captures' rank `C`) within its link rank `n`; the argument's designation for
`F`'s rigid variable is a `sameOcc` link of rank `n` plus the argument's
generic and actual evaluations (`sxg`, `sX`). The body call's rank (the larger
of the captures' and the designation's, plus the certificate, the β run `sβ`
and the observation `sv`) is at least the parent's `n + sb + se + sv` once the
certificate is as large as the parent's runs. -/
theorem app_rank_fails (sb se sv sxg sX sβ : Nat) (hb : sxg + 1 ≤ sb) (he : sX + sβ + 2 ≤ se) :
    ∃ n C cs, C + cs ≤ n ∧ n + sb + se + sv ≤ max C (n + sxg + sX) + cs + sβ + sv :=
  ⟨sb + se, 0, sb + se, by omega, by omega⟩

end Kernel.Proof.Nbe
