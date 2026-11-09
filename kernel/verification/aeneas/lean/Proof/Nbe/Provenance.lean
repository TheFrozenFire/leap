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
- `refl`: one code in both runs, fresh for every designated variable, so the
  source and actual valuations agree on it (`DesigFresh`);
- `rigidArg`: a fresh rigid variable and the actual argument designated for
  it by `arg`, with the argument's checking evidence (`ArgChecked`);
- `sameOcc`: two supplied evaluations of one source occurrence, each in a
  rescoping of the frame (which keeps its locals), under environments with
  the same cells on what it mentions, those cells linked;
- `projRel`: the results of two supplied projections, at one field, of
  supplied weak head reductions of linked majors; a stuck projection leaves a
  suspended projection, and a successful one a field;
- `tag`: one constant recorded with two fitting classes, with linked spines;
- `variant`: a link extended by a tag variant of its target, without further
  evidence: a value-typing memo may type the variant (`vtypeVariant`);
- `appRel`: a suspended application of a neutral linked to a function, and the
  result of a supplied application of that function to a linked argument;
- `sameInfer`: two supplied infer-only inferences of one source occurrence under
  environments as for `sameOcc`, the instantiation of a lambda's type;
- `rigidInst`: a fresh rigid variable and the argument designated for it, by
  a checked instantiation: the generic run's full inference of a source
  occurrence, the recorded conversion of the variable's type with the inferred
  type, run B's supplied evaluation of the occurrence to the argument, and the
  occurrence's captures linked;
- `rigidVia`: a fresh rigid variable and the argument designated for it, by a
  finite compatibility chain: a link from the variable's type to a domain,
  recorded conversions from that domain to a type the argument was checked
  at, and that checked typing;
- `redLit`: the numeral a supplied reduction in run A gives a linked code;
- `natSucc`: the predecessor of a numeral linked to a code that run B reduces to
  the successor of a field, and that field.
The last two are the restricted numeral observations: their interpretation
uses the typed successor's injectivity, never equal denotations in general.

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

/-- A code is fresh for every rigid variable `arg` designates: its denotation
does not depend on the designations. -/
def DesigFresh (arg : Nat → CVal → Option CVal) (c : CVal) : Prop :=
  ∀ k D a, arg k D = some a → c.Fresh k

/-- A tag variant of a code free of designated variables is free of them. -/
theorem DesigFresh.tagVariant {W : World} {arg c c'} (h : DesigFresh arg c)
    (hv : TagVariant W.ClassFits c c') : DesigFresh arg c' :=
  fun k D a ha => (hv.fresh_iff k).mp (h k D a ha)

/-- **A recorded conversion in either orientation**, of size `s`. The
conversion cache replays an entry for either orientation of its pair, and
conversion has rules without a reverse derivation, so consumers of recorded
conversions accept both. -/
def ConvEither (W : World) (Δ : Ctx) (x y : CVal) (s : Nat) : Prop :=
  DerivesS W Δ (.conv x y) s ∨ DerivesS W Δ (.conv y x) s

/-- The conversion an argument-checking rule records in orientation `dir`. -/
theorem ConvEither.of_oriented {W Δ x y s₁ s₂} {dir : Bool} (h₁ : dir = true → DerivesS W Δ (.conv x y) s₁)
    (h₂ : dir = false → DerivesS W Δ (.conv y x) s₂) : ∃ s, ConvEither W Δ x y s ∧ s ≤ s₁ + s₂ := by
  cases dir
  · exact ⟨_, .inr (h₂ rfl), by omega⟩
  · exact ⟨_, .inl (h₁ rfl), by omega⟩

/-- **A chain of recorded conversions** through the codes `zs`, in either
orientation, of total size `n`. -/
inductive ConvChain (W : World) (Δ : Ctx) : CVal → CVal → List CVal → Nat → Prop
  | refl {x} : ConvChain W Δ x x [x] 0
  | step {x y z zs s n} : ConvEither W Δ x y s → ConvChain W Δ y z zs n → ConvChain W Δ x z (x :: zs) (s + n)

/-- **Checking evidence of an argument at a domain**, of size `n`: a checked
type `ta` of the argument and the recorded conversion of the domain `D` with
`ta`, in either orientation. Checked applications record exactly this (`DerivesS.app_full_checked`,
`DerivesS.spine_full_checked`). -/
def ArgChecked (W : World) (Δ : Ctx) (D a : CVal) (n : Nat) : Prop :=
  ∃ ta s₁ s₂, CheckedTyping W Δ a ta s₁ ∧ ConvEither W Δ D ta s₂ ∧ n = s₁ + s₂

/-- **Provenance links** between codes of two runs, with evidence size. -/
inductive Prov (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) : CVal → CVal → Nat → Prop
  | refl {c} : DesigFresh arg c → Prov W Δ arg c c 0
  | rigidArg {k D a n} : arg k D = some a → ArgChecked W Δ D a n → Prov W Δ arg (.rigidVar k D) a n
  | sameOcc {σ σ' : CEnv} {e c c' s s' n ps sc ps' sc'} {sz : Nat → Nat} : σ.subst = σ'.subst →
      (∀ i, Mentions W e i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome)) →
      (∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
        Prov W Δ arg c₀ c₀' (sz i)) → (∀ i, sz i ≤ n) →
      DerivesS W (Δ.rescope ps sc) (.eval σ e c) s → DerivesS W (Δ.rescope ps' sc') (.eval σ' e c') s' →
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
  | variant {c₀ c c' n} : Prov W Δ arg c₀ c n → TagVariant W.ClassFits c c' → Prov W Δ arg c₀ c' n
  | appRel {h es F x x' r' nf nx s} : Prov W Δ arg (.neutral h es) F nf → Prov W Δ arg x x' nx →
      DerivesS W Δ (.apply F x' r') s → Prov W Δ arg (.neutral h (es ++ [.app x])) r' (max nf nx + s)
  | sameInfer {σ σ' : CEnv} {e c c' s s' n} {sz : Nat → Nat} : σ.subst = σ'.subst →
      (∀ i, Mentions W e i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome)) →
      (∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
        Prov W Δ arg c₀ c₀' (sz i)) → (∀ i, sz i ≤ n) →
      DerivesS W Δ (.infer .io σ e c) s → DerivesS W Δ (.infer .io σ' e c') s' →
      Prov W Δ arg c c' (n + s + s')
  | rigidInst {k D a} {σg σa : CEnv} {e ta si sc se n} {sz : Nat → Nat} : arg k D = some a →
      DerivesS W Δ (.infer .full σg e ta) si → ConvEither W Δ D ta sc →
      DerivesS W Δ (.eval σa e a) se → σg.subst = σa.subst →
      (∀ i, Mentions W e i → ((σg.cell i).isSome ↔ (σa.cell i).isSome)) →
      (∀ i c₀ c₀', Mentions W e i → σg.cell i = some c₀ → σa.cell i = some c₀' →
        Prov W Δ arg c₀ c₀' (sz i)) → (∀ i, sz i ≤ n) →
      Prov W Δ arg (.rigidVar k D) a (n + si + sc + se)
  | rigidVia {k D a D' ta zs m n s₁} : arg k D = some a → Prov W Δ arg D D' m → ConvChain W Δ D' ta zs n →
      CheckedTyping W Δ a ta s₁ → Prov W Δ arg (.rigidVar k D) a (m + n + s₁)
  | redLit {c c' v n s} : Prov W Δ arg c c' n → DerivesS W Δ (.whnf c (.nat v)) s →
      Prov W Δ arg (.nat v) c' (n + s)
  | natSucc {j c' x n sw sc us'} : Prov W Δ arg (.nat (j + 1)) c' n → W.Known W.known.nat_succ sc →
      DerivesS W Δ (.whnf c' (.neutral (.const sc us' .Constructor) [.app x])) sw →
      Prov W Δ arg (.nat j) x (n + sw)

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

/-- **Type codes joined within evidence `B`**, between certified codes (`cert`:
the formation and denotation facts their interpretation uses): corresponding
Π-like codes (`PiCorrB`), a supplied conversion, a supplied weak head
reduction, each of size at most `B`, and finite chains of these in either
direction. A designated argument is related to its variable's type by a
recorded conversion, not by one domain term (`ProvenanceGap.corr_too_strong`),
so Π types reached through it are joined, not corresponding. Each edge records
the full comparison or reduction, so the interpretation of a join equates
whole denotations, codomains included (`PiJoinB.den_eq`); conversion edges
between Π-like codes give domain links (`PiJoinB.conv_linked`). -/
inductive PiJoinB (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (cert : CVal → Prop) :
    CVal → CVal → Nat → Prop
  | corr {P P' B} : cert P → cert P' → PiCorrB W Δ arg P P' B → PiJoinB W Δ arg cert P P' B
  | conv {x y s B} : cert x → cert y → DerivesS W Δ (.conv x y) s → s ≤ B → PiJoinB W Δ arg cert x y B
  | red {x y s B} : cert x → cert y → DerivesS W Δ (.whnf x y) s → s ≤ B → PiJoinB W Δ arg cert x y B
  | symm {x y B} : PiJoinB W Δ arg cert x y B → PiJoinB W Δ arg cert y x B
  | trans {x y z B} : PiJoinB W Δ arg cert x y B → PiJoinB W Δ arg cert y z B →
      PiJoinB W Δ arg cert x z B

theorem PiJoinB.mono {W : World} {Δ arg cert x y B B'} (h : PiJoinB W Δ arg cert x y B) (hB : B ≤ B') :
    PiJoinB W Δ arg cert x y B' := by
  induction h with
  | corr hc hc' h => exact .corr hc hc' (PiCorrB.mono h hB)
  | conv hc hc' h hs => exact .conv hc hc' h (Nat.le_trans hs hB)
  | red hc hc' h hs => exact .red hc hc' h (Nat.le_trans hs hB)
  | symm _ ih => exact .symm (ih hB)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hB) (ih₂ hB)

/-- The endpoints of a join are certified. -/
theorem PiJoinB.certified {W : World} {Δ arg cert x y B} (h : PiJoinB W Δ arg cert x y B) :
    cert x ∧ cert y := by
  induction h with
  | corr hc hc' => exact ⟨hc, hc'⟩
  | conv hc hc' => exact ⟨hc, hc'⟩
  | red hc hc' => exact ⟨hc, hc'⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- **The Π-specific simulation below measure `N`**: linked codes with
supplied weak head reductions ending in Π-like codes expose joined ones within
the evidence and runs consumed. -/
def PiSim (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (cert : CVal → Prop) (N : Nat) :
    Prop :=
  ∀ c c' P P' n s s', Prov W Δ arg c c' n → DerivesS W Δ (.whnf c P) s →
    DerivesS W Δ (.whnf c' P') s' → IsPi P → IsPi P' → n + s + s' < N →
    PiJoinB W Δ arg cert P P' (n + s + s')

/-- **A value type of a value in a frame**: infer-only in the frame, or full in
a rescoping of it, which keeps its locals (`ioOfFull`). -/
def ValueTyping (W : World) (Δ : Ctx) (a τ : CVal) (s : Nat) : Prop :=
  DerivesS W Δ (.vtype .io a τ) s ∨ ∃ ps sc, DerivesS W (Δ.rescope ps sc) (.vtype .full a τ) s

/-- **Typing coherence below measure `N`**: a checked type and a value type of
one value, both certified, are joined. -/
def TypeJoin (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (cert : CVal → Prop) (N : Nat) :
    Prop :=
  ∀ a ta τ s₁ sv, CheckedTyping W Δ a ta s₁ → ValueTyping W Δ a τ sv → cert ta → cert τ →
    s₁ + sv < N → PiJoinB W Δ arg cert ta τ (s₁ + sv)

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
    ∃ id inp ini ctors recursive reflexive nested all cd cparams fields, W.decl induct = some id ∧
      id.kind = .Inductive inp ini ctors recursive reflexive nested all ∧ rule.ctor ∈ ctors.val ∧
      W.decl rule.ctor = some cd ∧ cd.kind = .Constructor induct cparams fields

end Kernel.Proof.Nbe
