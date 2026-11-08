import Proof.Nbe.CompatSound
import Proof.Nbe.Sized

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Provenance links and the Π-specific simulation

Two runs, A and B, of corresponding computations. `Prov W Δ arg c c' n` links
a code of run A to a code of run B by evidence of size `n`, the sizes of the
supplied derivations it points into. It never compares denotations:
- `rigidArg`: a fresh rigid variable and the actual argument designated for
  it, compatible with its type;
- `sameOcc`: two supplied evaluations of one source occurrence under
  environments whose mentioned cells are linked;
- `projField`: a projection of a major premise and the field of the
  constructor a supplied reduction of that major exposed;
- `tag`: one constant recorded with two classes, with linked spines;
- `appRel`: a delayed application and the result of a supplied application of
  linked function and argument.

`PiSim N` is the Π-specific simulation below measure `N`: two supplied weak
head reductions of linked codes that both end in Π-like codes expose
corresponding ones. Runs that end elsewhere are not constrained, and no
execution is constructed. -/

/-- **Provenance links** between codes of two runs, with evidence size. -/
inductive Prov (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) : CVal → CVal → Nat → Prop
  | refl {c} : Prov W Δ arg c c 0
  | rigidArg {k D a} : arg k D = some a → Compat W Δ a D → Prov W Δ arg (.rigidVar k D) a 0
  | sameOcc {σ σ' : CEnv} {e c c' s s' n} {sz : Nat → Nat} : σ.subst = σ'.subst →
      (∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
        Prov W Δ arg c₀ c₀' (sz i)) → (∀ i, sz i ≤ n) →
      DerivesS W Δ (.eval σ e c) s → DerivesS W Δ (.eval σ' e c') s' →
      Prov W Δ arg c c' (n + s + s')
  | projField {h es n i ctor cus ces d p f F s} :
      DerivesS W Δ (.whnf (.neutral h es) (.neutral (.const ctor cus .Constructor) ces)) s →
      W.decl ctor = some d → d.kind = .Constructor n p f → ces[p.val + i]? = some (CElim.app F) →
      Prov W Δ arg (.neutral h (es ++ [.proj n i])) F s
  | tag {n us c c' es es' m} {sz : Nat → Nat} : es.length = es'.length →
      (∀ (j : Nat) (e e' : CElim), es[j]? = some e → es'[j]? = some e' →
        (∃ p q, e = .proj p q ∧ e' = .proj p q) ∨ ∃ a a', e = .app a ∧ e' = .app a') →
      (∀ (j : Nat) (a a' : CVal), es[j]? = some (.app a) → es'[j]? = some (.app a') →
        Prov W Δ arg a a' (sz j)) → (∀ j, sz j ≤ m) →
      Prov W Δ arg (.neutral (.const n us c) es) (.neutral (.const n us c') es') m
  | appRel {f F x x' r' nf nx s} : Prov W Δ arg f F nf → Prov W Δ arg x x' nx →
      DerivesS W Δ (.apply F x' r') s → Prov W Δ arg (f.snoc (.app x)) r' (nf + nx + s)

/-- Two Π-like codes **correspond**: closures of one domain and body term with
linked mentioned cells, or lambda types with linked domains and one body term
with linked mentioned cells. -/
def PiCorr (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (P P' : CVal) : Prop :=
  (∃ d σ σ' b, P = .pi d σ b ∧ P' = .pi d σ' b ∧ σ.subst = σ'.subst ∧
    ∀ i c c', ClosureMentions W d b i → σ.cell i = some c → σ'.cell i = some c' →
      ∃ n, Prov W Δ arg c c' n) ∨
  (∃ D D' σ σ' b n, P = .lamType D σ b ∧ P' = .lamType D' σ' b ∧ Prov W Δ arg D D' n ∧
    σ.subst = σ'.subst ∧ ∀ i c c', Mentions W b (i + 1) → σ.cell i = some c → σ'.cell i = some c' →
      ∃ n, Prov W Δ arg c c' n)

/-- **The Π-specific simulation below measure `N`**: linked codes with supplied
weak head reductions ending in Π-like codes expose corresponding ones, when the
evidence and both runs together are smaller than `N`. -/
def PiSim (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ c c' P P' n s s', Prov W Δ arg c c' n → DerivesS W Δ (.whnf c P) s →
    DerivesS W Δ (.whnf c' P') s' → IsPi P → IsPi P' → n + s + s' < N → PiCorr W Δ arg P P'

end Kernel.Proof.Nbe
