import Proof.Nbe.CompatSound
import Proof.Nbe.Sized

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Provenance links and the simulation statements

Two runs, A and B, of corresponding computations. `Prov W Δ arg c c' n` links
a code of run A to a code of run B by evidence of size `n`: the sizes of the
supplied derivations it records, and of the links it builds on. Every link
records supplied executions; none compares denotations or asserts a
congruence:
- `rigidArg`: a fresh rigid variable and the actual argument designated for
  it by `arg`, with the argument's checking evidence (`ArgChecked`);
- `sameOcc`: two supplied evaluations of one source occurrence under
  environments with the same cells on what it mentions, those cells linked;
- `projRel`: the results of two supplied projections, at one field, of
  supplied weak head reductions of linked majors; a stuck projection leaves a
  suspended projection, and a successful one a field;
- `tag`: one constant recorded with two fitting classes, with linked spines;
- `appRel`: a suspended application of a neutral linked to a function, and the
  result of a supplied application of that function to a linked argument;
- `sameInfer`: two supplied infer-only inferences of one source occurrence under
  environments as for `sameOcc`, the instantiation of a lambda's type.

Evidence is a proof rank: a link's rank bounds the rank of each link it builds
on, combined by their maximum, plus the sizes of the supplied derivations it
records. Every recursive call of the simulation decreases this rank.

`ProvValid` is the validity the theorem interpreting `Prov` requires of the
argument map: designated arguments are fresh for their variable. Their
compatibility with the variable's type is the checking evidence `rigidArg`
records: a type the argument was checked at, converted with the variable's
type, as `check_argument` records it. It covers neutral arguments, which expose
no λ (`ProvenanceGap.lean`).

The simulation statements return **bounded** evidence: a correspondence of
two exposures found from linked codes with evidence `n` and supplied runs of
sizes `s`, `s'` links their parts by evidence at most `n + s + s'`, so a caller
can prove `new evidence + remaining runs < parent evidence + parent runs`. -/

/-- **A checked type of a value**, of size `s`: its full value type, or the full
inference of a source occurrence that evaluates to it. -/
def CheckedTyping (W : World) (Δ : Ctx) (a ta : CVal) (s : Nat) : Prop :=
  DerivesS W Δ (.vtype .full a ta) s ∨
    ∃ σ e se si, DerivesS W Δ (.eval σ e a) se ∧ DerivesS W Δ (.infer .full σ e ta) si ∧ s = se + si

/-- **Checking evidence of an argument at a domain**, of size `n`: a checked
type `ta` of the argument and the recorded conversion of the domain `D` with
`ta`. Checked applications record exactly this (`DerivesS.app_full_checked`,
`DerivesS.spine_full_checked`). -/
def ArgChecked (W : World) (Δ : Ctx) (D a : CVal) (n : Nat) : Prop :=
  ∃ ta s₁ s₂, CheckedTyping W Δ a ta s₁ ∧ DerivesS W Δ (.conv D ta) s₂ ∧ n = s₁ + s₂

/-- **Provenance links** between codes of two runs, with evidence size. -/
inductive Prov (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) : CVal → CVal → Nat → Prop
  | refl {c} : Prov W Δ arg c c 0
  | rigidArg {k D a n} : arg k D = some a → ArgChecked W Δ D a n → Prov W Δ arg (.rigidVar k D) a n
  | sameOcc {σ σ' : CEnv} {e c c' s s' n} {sz : Nat → Nat} : σ.subst = σ'.subst →
      (∀ i, Mentions W e i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome)) →
      (∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
        Prov W Δ arg c₀ c₀' (sz i)) → (∀ i, sz i ≤ n) →
      DerivesS W Δ (.eval σ e c) s → DerivesS W Δ (.eval σ' e c') s' →
      Prov W Δ arg c c' (n + s + s')
  | projRel {f f' K K' n i g g' nf sa sp sb sq} : Prov W Δ arg f f' nf →
      DerivesS W Δ (.whnf f K) sa → DerivesS W Δ (.project K n i g) sp →
      DerivesS W Δ (.whnf f' K') sb → DerivesS W Δ (.project K' n i g') sq →
      Prov W Δ arg g g' (nf + sa + sp + sb + sq)
  | tag {n us c c' es es' m} {sz : Nat → Nat} : W.ClassFits n c → W.ClassFits n c' →
      es.length = es'.length →
      (∀ (j : Nat) (e e' : CElim), es[j]? = some e → es'[j]? = some e' →
        (∃ p q, e = .proj p q ∧ e' = .proj p q) ∨ ∃ a a', e = .app a ∧ e' = .app a') →
      (∀ (j : Nat) (a a' : CVal), es[j]? = some (.app a) → es'[j]? = some (.app a') →
        Prov W Δ arg a a' (sz j)) → (∀ j, sz j ≤ m) →
      Prov W Δ arg (.neutral (.const n us c) es) (.neutral (.const n us c') es') m
  | appRel {h es F x x' r' nf nx s} : Prov W Δ arg (.neutral h es) F nf → Prov W Δ arg x x' nx →
      DerivesS W Δ (.apply F x' r') s → Prov W Δ arg (.neutral h (es ++ [.app x])) r' (max nf nx + s)
  | sameInfer {σ σ' : CEnv} {e c c' s s' n} {sz : Nat → Nat} : σ.subst = σ'.subst →
      (∀ i, Mentions W e i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome)) →
      (∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
        Prov W Δ arg c₀ c₀' (sz i)) → (∀ i, sz i ≤ n) →
      DerivesS W Δ (.infer .io σ e c) s → DerivesS W Δ (.infer .io σ' e c') s' →
      Prov W Δ arg c c' (n + s + s')

/-- **Validity of an argument map**: each designated argument and its
variable's type are fresh for the variable. -/
def ProvValid (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) : Prop :=
  ∀ k D a, arg k D = some a → a.Fresh k ∧ D.Fresh k

/-- Two environments have the same cells on what `m` selects, linked by
evidence at most `B`. -/
def CellsLinked (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (m : Nat → Prop)
    (σ σ' : CEnv) (B : Nat) : Prop :=
  σ.subst = σ'.subst ∧ (∀ i, m i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome)) ∧
    ∀ i c c', m i → σ.cell i = some c → σ'.cell i = some c' → ∃ k, k ≤ B ∧ Prov W Δ arg c c' k

/-- **Π correspondence within evidence `B`**: closures of one domain and body
term, or lambda types with linked domains and one body term, mentioned cells
linked. -/
def PiCorrB (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (P P' : CVal) (B : Nat) : Prop :=
  (∃ d σ σ' b, P = .pi d σ b ∧ P' = .pi d σ' b ∧ CellsLinked W Δ arg (ClosureMentions W d b) σ σ' B) ∨
  (∃ D D' σ σ' b k, P = .lamType D σ b ∧ P' = .lamType D' σ' b ∧ k ≤ B ∧ Prov W Δ arg D D' k ∧
    CellsLinked W Δ arg (fun i => Mentions W b (i + 1)) σ σ' B)

theorem CellsLinked.mono {W : World} {Δ arg m σ σ' B B'} (h : CellsLinked W Δ arg m σ σ' B)
    (hB : B ≤ B') : CellsLinked W Δ arg m σ σ' B' :=
  ⟨h.1, h.2.1, fun i c c' hm hc hc' => (h.2.2 i c c' hm hc hc').imp fun _ hk => ⟨Nat.le_trans hk.1 hB, hk.2⟩⟩

theorem PiCorrB.mono {W : World} {Δ arg P P' B B'} (h : PiCorrB W Δ arg P P' B) (hB : B ≤ B') :
    PiCorrB W Δ arg P P' B' := by
  rcases h with ⟨d, σ, σ', b, h₁, h₂, hc⟩ | ⟨D, D', σ, σ', b, k, h₁, h₂, hk, hD, hc⟩
  · exact Or.inl ⟨d, σ, σ', b, h₁, h₂, hc.mono hB⟩
  · exact Or.inr ⟨D, D', σ, σ', b, k, h₁, h₂, Nat.le_trans hk hB, hD, hc.mono hB⟩

/-- **Constructor correspondence within evidence `B`**: one constructor, with
spines of one length whose arguments are linked. -/
def CtorCorrB (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (c c' : CVal) (B : Nat) : Prop :=
  ∃ ctor cus cus' ces ces', c = .neutral (.const ctor cus .Constructor) ces ∧
    c' = .neutral (.const ctor cus' .Constructor) ces' ∧ ces.length = ces'.length ∧
    ∀ (j : Nat) (e e' : CElim), ces[j]? = some e → ces'[j]? = some e' →
      (∃ p q, e = .proj p q ∧ e' = .proj p q) ∨
      ∃ a a', e = .app a ∧ e' = .app a' ∧ ∃ k, k ≤ B ∧ Prov W Δ arg a a' k

/-- **λ correspondence within evidence `B`**: closures of one domain and body
term, mentioned cells linked. -/
def LamCorrB (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (F F' : CVal) (B : Nat) : Prop :=
  ∃ d σ σ' b, F = .lam d σ b ∧ F' = .lam d σ' b ∧ CellsLinked W Δ arg (ClosureMentions W d b) σ σ' B

/-- **Π exposures joined within evidence `B`**: corresponding Π-like codes
(`PiCorrB`), Π-like codes a recorded comparison relates (`PiLinked`, which
compares domains), and chains of both. A designated argument is related to its
variable's type by a recorded conversion, not by one domain term, so the
correspondence of Π types reached through it is a chain
(`ProvenanceGap.corr_too_strong`). -/
inductive PiJoinB (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) : CVal → CVal → Nat → Prop
  | corr {P P' B} : PiCorrB W Δ arg P P' B → PiJoinB W Δ arg P P' B
  | linked {P P' B} : PiLinked W Δ P P' ∨ PiLinked W Δ P' P → PiJoinB W Δ arg P P' B
  | trans {P Q P' B} : PiJoinB W Δ arg P Q B → PiJoinB W Δ arg Q P' B → PiJoinB W Δ arg P P' B

theorem PiJoinB.mono {W : World} {Δ arg P P' B B'} (h : PiJoinB W Δ arg P P' B) (hB : B ≤ B') :
    PiJoinB W Δ arg P P' B' := by
  induction h with
  | corr h => exact .corr (PiCorrB.mono h hB)
  | linked h => exact .linked h
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hB) (ih₂ hB)

/-- **The Π-specific simulation below measure `N`**: linked codes with
supplied weak head reductions ending in Π-like codes expose joined ones within
the evidence and runs consumed. -/
def PiSim (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ c c' P P' n s s', Prov W Δ arg c c' n → DerivesS W Δ (.whnf c P) s →
    DerivesS W Δ (.whnf c' P') s' → IsPi P → IsPi P' → n + s + s' < N →
    PiJoinB W Δ arg P P' (n + s + s')

/-- **Π reach through a recorded conversion below measure `N`**: when one side
of a supplied conversion reduces to a Π-like code, the other reduces, within
the conversion, to a Π-like code joined to it. -/
def ConvReach (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ x y P sc s, DerivesS W Δ (.conv x y) sc → DerivesS W Δ (.whnf x P) s → IsPi P → sc + s < N →
    ∃ y' sy, DerivesS W Δ (.whnf y y') sy ∧ IsPi y' ∧ sy ≤ sc ∧ PiJoinB W Δ arg P y' (sc + s)

/-- **Typing coherence below measure `N`**: a checked type and a value type of
one value, reduced to Π-like codes by supplied runs, are joined. -/
def TypeJoin (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ a ta τ Δ' g P P' s₁ sv s s', CheckedTyping W Δ a ta s₁ → DerivesS W Δ' (.vtype g a τ) sv →
    DerivesS W Δ (.whnf ta P) s → DerivesS W Δ (.whnf τ P') s' → IsPi P → IsPi P' →
    s₁ + sv + s + s' < N → PiJoinB W Δ arg P P' (s₁ + sv + s + s')

/-- **The constructor-exposure simulation below measure `N`**: as `PiSim`, for
supplied reductions ending in constructor-headed codes. -/
def CtorSim (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ c c' r r' n s s', Prov W Δ arg c c' n → DerivesS W Δ (.whnf c r) s →
    DerivesS W Δ (.whnf c' r') s' → IsCtorV r → IsCtorV r' → n + s + s' < N →
    CtorCorrB W Δ arg r r' (n + s + s')

/-- **λ correspondence below measure `N`**: a code linked to a closure of run A
is a closure of one domain and body term, with linked captures, within the
link's evidence. -/
def LamSim (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ F F' n, Prov W Δ arg F F' n → IsLam F → n < N → LamCorrB W Δ arg F F' n

/-- **No string literal against a constructor below measure `N`**: linked
codes with supplied weak head reductions do not end in a string literal in one
run and a constructor-headed code in the other. -/
def StrCtorExcl (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ c c' r r' n s s', Prov W Δ arg c c' n → DerivesS W Δ (.whnf c r) s →
    DerivesS W Δ (.whnf c' r') s' → ((∃ e, r = .str e) ∧ IsCtorV r' ∨ IsCtorV r ∧ ∃ e, r' = .str e) →
    n + s + s' < N → False

/-- A natural or string literal. -/
def IsLit : CVal → Prop
  | .nat _ | .str _ => True
  | _ => False

/-- **Literal exposure below measure `N`**: linked codes with supplied weak
head reductions ending in literals end in the same literal. -/
def LitSim (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ c c' l l' n s s', Prov W Δ arg c c' n → DerivesS W Δ (.whnf c l) s →
    DerivesS W Δ (.whnf c' l') s' → IsLit l → IsLit l' → n + s + s' < N → l = l'

/-- **Quotient exposure below measure `N`**: linked codes with supplied weak
head reductions ending in quotient constructions have representatives linked
within the evidence and runs consumed. -/
def QuotSim (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ c c' mc mus x0 x1 rep mc' mus' x0' x1' rep' n s s', Prov W Δ arg c c' n →
    DerivesS W Δ (.whnf c (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) s →
    DerivesS W Δ (.whnf c' (.neutral (.const mc' mus' .QuotMk) [.app x0', .app x1', .app rep'])) s' →
    n + s + s' < N → ∃ k, k ≤ n + s + s' ∧ Prov W Δ arg rep rep' k

/-- **World premises of the reduction cases**, which the declarations the
installer accepts satisfy: the Boolean constants native comparisons return
and the string constructor are constructors, and the character constructor is
not the successor; a K-like recursor has exactly one rule, whose constructor
has no fields; and every recursor rule's constructor is a constructor of the
recursor's inductive, recorded with that inductive as its parent. -/
structure ReductionWF (W : World) : Prop where
  boolCtor : ∀ k, W.Known W.known.bool_true k ∨ W.Known W.known.bool_false k →
    W.cls k = .Constructor
  stringCtor : ∀ k, W.Known W.known.string_of_list k → W.cls k = .Constructor
  charNotSucc : ∀ k, W.Known W.known.char_of_nat k → W.known.nat_succ ≠ some k
  kLike : ∀ n d np ni nm nmin rules induct, W.decl n = some d →
    d.kind = .Recursor np ni nm nmin rules true induct → ∃ rule, rules.val = [rule] ∧ rule.nfields.val = 0
  ruleCtor : ∀ n d np ni nm nmin rules k induct rule, W.decl n = some d →
    d.kind = .Recursor np ni nm nmin rules k induct → rule ∈ rules.val →
    ∃ id inp ini ctors recursive all cd cparams fields, W.decl induct = some id ∧
      id.kind = .Inductive inp ini ctors recursive all ∧ rule.ctor ∈ ctors.val ∧
      W.decl rule.ctor = some cd ∧ cd.kind = .Constructor induct cparams fields

end Kernel.Proof.Nbe
