import Proof.Nbe.ProvenanceInfer
import Proof.Native.Semantics

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # A native step against a δ step: the Boolean observation

The judgments let either run take the native step or the δ step of an
authorized constant, so the two runs need not take one reduction path. When
run A computes a native comparison and run B unfolds the definition, the two
exposures are related by what they observe, not by provenance of one
occurrence: Boolean results expose the same constructor.

`ctor_native_bool` is the constructor-simulation case: A's native result is a
Boolean constructor; B's linked arguments represent A's numerals, and B's run
of the definition reaches a constructor of the Boolean type. B's run preserves
the denotation of the application (`RunSound`: the soundness conclusion for
B's supplied run, below an explicit bound on its size); the
authorization's correctness theorem (`AuthorizedMeaning`, the native package's
`Native.BinaryMeaning` for authorized constants) says the application denotes
the native result's constructor; and distinct Boolean constructors, which
take no fields, denote distinctly (`BoolObservation`).

Numeric results are observed in either representation. When the δ run reaches
a literal, it is the native result (`lit_native_nat`); when it reaches a
constructor of the natural numbers, it is `Nat.zero` with no fields for a zero
result, or `Nat.succ` applied to one field representing the predecessor
(`ctor_native_nat`). Typed injectivity of numerals and of the successor
(`NatObservation`) recovers these observations. Neither lemma names a run:
either run may be the native one.

Iota consumes the numeral observation explicitly (`iota_native_numeral`): run
A's major reduced to a literal, which iota converts to `Nat.zero` or
`Nat.succ` of a literal; run B's major exposed `Nat.zero`, or `Nat.succ x` with
`x` representing the predecessor (`NumeralObs`, the output of
`ctor_native_nat`). Both select one rule, their right-hand sides are linked,
and their argument lists correspond position by position: by provenance
links, or, at the predecessor, by the observation (`ArgsObs`). `x` is not
normalized. For zero the arguments are all linked and the results are linked
(`iota_native_zero`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- **Authorization correctness, in the native package's terms**: an
authorized constant with a native operation denotes, at universe arguments of
matching arity, the operation's meaning on numerals and on the declared
Boolean constructors. The native package establishes it from the pinned
packages' certificates; `Native.native_of_binaryMeaning` turns it into
`SemWorld.native`. -/
def AuthorizedMeaning (W : World) (R : Reading V) : Prop :=
  ∀ n d op (us : List Lvl) (φ : Assign) C, W.authorized n → W.natOp n = some op →
    W.decl n = some d → d.params.length = us.length → R.ConstDen n us φ C →
    Native.BinaryMeaning W R φ C op

/-- One interpretation of the native application and its two numeral
operands. All three denotations use the same selected operand values. -/
def NatAppDenotes (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V)
    (n : Std.U32) (us : List Lvl) (a b : CVal) (x y : Nat) (Z : V) : Prop :=
  ∃ C A B, R.ConstDen n us θ.φ C ∧ ValDenotes W R Δ θ a A ∧ R.NatDen θ.φ x A ∧
    ValDenotes W R Δ θ b B ∧ R.NatDen θ.φ y B ∧ Z = appN C [A, B]

/-- A constant is a known Boolean constructor. -/
def KnownBool (W : World) (k : Std.U32) : Prop :=
  W.Known W.known.bool_true k ∨ W.Known W.known.bool_false k

/-- A constructor of the Boolean type: a constructor recorded with the parent
of a known Boolean constructor. -/
def IsBoolCtor (W : World) (k' : Std.U32) : Prop :=
  ∃ kb cd i p f dk p' f', KnownBool W kb ∧ W.decl k' = some cd ∧ cd.kind = .Constructor i p f ∧
    W.decl kb = some dk ∧ dk.kind = .Constructor i p' f'

/-- A constructor exposure contains only applications, with exactly the
parameter count plus field count of the declaration at its head. The typed
run producing the exposure establishes this evidence alongside preservation
of its inductive result type. -/
def DeclaredCtorArity (W : World) (k : Std.U32) (es : List CElim) : Prop :=
  ∃ d parent np nf args, W.decl k = some d ∧ d.kind = .Constructor parent np nf ∧
    es = appElims args ∧ args.length = np.val + nf.val

/-- The supplied typed run's interpretation of a constructor exposure. Its
chosen argument denotations fit the constructor's declared telescope, and
their application to the constructor gives the supplied result. This evidence
does not claim that arbitrary codes have unique denotations. SEM3 derives it
alongside declared arity and inductive-result-type preservation. -/
def CtorExposureDenotes (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V)
    (k : Std.U32) (us : List Lvl) (es : List CElim) (Z : V) : Prop :=
  ∃ nm cv np nf args values C, Spec.CNameReads R.env k nm ∧
    R.image.find? nm = some (.ctorInfo cv np nf) ∧ es = appElims args ∧
    List.Forall₂ (ValDenotes W R Δ θ) args values ∧ R.ConstDen k us θ.φ C ∧
    ExprTele R (substOf cv.levelParams us θ.φ) (fun _ => pt) cv.type values ∧ Z = appN C values

/-- The Boolean observation under an authorized native comparison: the
pinned Boolean constructors denote, and a constructor of their Boolean type
with a graded exposure denotes one of those values only as the same
fieldless constructor at its declared arity. The model construction supplies the interpretation of the
authorized pinned Boolean package; unrelated known names impose no obligation. -/
structure BoolObservation (W : World) (R : Reading V) : Prop where
  denotes : ∀ n op, W.authorized n → W.natOp n = some op →
    (op = .Beq ∨ op = .Ble) → ∀ k φ, KnownBool W k → ∃ X, R.ConstDen k [] φ X
  distinct : ∀ n op, W.authorized n → W.natOp n = some op →
    (op = .Beq ∨ op = .Ble) → ∀ Δ θ k k' us' es' Z, KnownBool W k → IsBoolCtor W k' →
    DeclaredCtorArity W k' es' → R.ConstDen k [] θ.φ Z →
    ValGraded W R Δ θ (.neutral (.const k' us' .Constructor) es') →
    ValDenotes W R Δ θ (.neutral (.const k' us' .Constructor) es') Z → k' = k ∧ es' = []

/-- **Soundness of supplied reductions below size `N`**, at a valuation: a
supplied weak head reduction of size below `N` of a good code whose denotation
is not the proof point keeps its denotation. It is the conclusion of reduction
soundness (`WhnfSound`) for runs below `N`, which the mutual induction supplies
at smaller measure; the bound is on the run's size alone, so it fits a measure
led by the actual run as well as the provenance rank. -/
def RunSound (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (N : Nat) : Prop :=
  ∀ a b x s, DerivesS W Δ (.whnf a b) s → s < N → Good W R Δ θ a → ValDenotes W R Δ θ a x → x ≠ pt →
    ValDenotes W R Δ θ b x

/-- **A native comparison against a δ run: the same Boolean constructor.**
Run A's native step of the authorized constant `n` gave the constructor `rA`
on numerals `x`, `y`; run B's code applies `n` to arguments representing `x`
and `y` and reduces to a constructor of the Boolean type. The two
constructors correspond, with no fields. -/
theorem ctor_native_bool {W : World} {R : Reading V} {Δ θ arg B} {N : Nat}
    (hrun : RunSound W R Δ θ N) (hauth : AuthorizedMeaning W R)
    (hobs : BoolObservation W R) {n us c' d op x y rA a' b' Z k' us' es' sB}
    (ha : W.authorized n) (hop : W.natOp n = some op) (hd : W.decl n = some d)
    (hl : d.params.length = us.length) (hres : NativeResult W op x y rA) (hA : IsCtorV rA)
    (hgood : Good W R Δ θ (.neutral (.const n us c') [.app a', .app b']))
    (operands : NatAppDenotes W R Δ θ n us a' b' x y Z) (hpt : Z ≠ pt)
    (hB : DerivesS W Δ (.whnf (.neutral (.const n us c') [.app a', .app b'])
      (.neutral (.const k' us' .Constructor) es')) sB)
    (hsB : sB < N)
    (hsib : IsBoolCtor W k') (harity : DeclaredCtorArity W k' es')
    (graded : ValGraded W R Δ θ (.neutral (.const k' us' .Constructor) es')) :
    CtorCorrB W Δ arg rA (.neutral (.const k' us' .Constructor) es') B := by
  obtain ⟨C, A', B', hC, hA', hnA, hB', hnB, rfl⟩ := operands
  have hden : ValDenotes W R Δ θ (.neutral (.const n us c') [.app a', .app b'])
      (app (app C A') B') := .spineApp (.spineApp (.const hC) hA') hB'
  -- B's run keeps the application's chosen denotation.
  have hr' := hrun _ _ _ _ hB hsB hgood hden hpt
  have hm := hauth n d op us θ.φ C ha hop hd hl hC
  -- A's native result is a Boolean constructor named by the comparison.
  rcases hres.shape with ⟨_, rfl⟩ | ⟨k, cl, hcmp, hk, hcl, rfl⟩
  · exact hA.elim
  have hcl' : cl = .Constructor := by cases cl <;> simp_all [IsCtorV]
  subst hcl'
  obtain ⟨X, hX⟩ := hobs.denotes n op ha hop hcmp k θ.φ hk
  have hZ : app (app C A') B' = X := by
    cases op <;> simp only [NativeResult] at hres <;> (try (simp at hres; done))
    all_goals
      obtain ⟨k₀, hk₀, cl₀, -, he⟩ := hres
      cases he
      exact hm x y k A' B' X hk₀ hnA hnB hX
  rw [hZ] at hr'
  obtain ⟨rfl, rfl⟩ := hobs.distinct n op ha hop hcmp Δ θ k k' us' es' X hk hsib harity hX graded hr'
  exact ⟨_, [], us', [], [], rfl, rfl, rfl, fun j e e' he => by simp at he⟩

/-- A constructor of the natural numbers: a constructor recorded with the
parent of a known numeral constructor. -/
def IsNatCtor (W : World) (k' : Std.U32) : Prop :=
  ∃ kn cd i p f dk p' f', (W.Known W.known.nat_zero kn ∨ W.Known W.known.nat_succ kn) ∧
    W.decl k' = some cd ∧ cd.kind = .Constructor i p f ∧ W.decl kn = some dk ∧
    dk.kind = .Constructor i p' f'

/-- A supplied interpretation of the value represents the numeral `j`. The
argument `X` is the chosen denotation; other denotations of an arbitrary
code are not constrained. -/
def NatRep (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (x : CVal) (X : V) (j : Nat) : Prop :=
  ValDenotes W R Δ θ x X ∧ R.NatDen θ.φ j X

/-- The numeral observation under a dispatched authorized native operation:
numerals denote, and
injectively; a graded constructor exposure of the natural numbers denotes the
numeral `k` only as `Nat.zero` with no fields when `k = 0`, and as `Nat.succ`
applied at its declared arity to one field representing the predecessor otherwise.
The exposure's grading is independent of how its supplied run is certified. -/
structure NatObservation (W : World) (R : Reading V) : Prop where
  denotes : ∀ n op, W.authorized n → W.natOp n = some op →
    ∀ φ k, ∃ X, R.NatDen φ k X
  injective : ∀ n op, W.authorized n → W.natOp n = some op →
    ∀ φ k k' X, R.NatDen φ k X → R.NatDen φ k' X → k = k'
  ctor : ∀ n op, W.authorized n → W.natOp n = some op →
    ∀ Δ θ k k' us' es' Z, IsNatCtor W k' → DeclaredCtorArity W k' es' →
    ValGraded W R Δ θ (.neutral (.const k' us' .Constructor) es') →
    CtorExposureDenotes W R Δ θ k' us' es' Z →
    ValDenotes W R Δ θ (.neutral (.const k' us' .Constructor) es') Z → R.NatDen θ.φ k Z →
    (k = 0 ∧ W.Known W.known.nat_zero k' ∧ es' = []) ∨
    (∃ j x X, k = j + 1 ∧ W.Known W.known.nat_succ k' ∧ es' = [.app x] ∧ NatRep W R Δ θ x X j)

/-- A δ run of an authorized constant on arguments representing `x` and `y`
keeps the denotation of a native numeral result. -/
theorem native_delta_numeral {W : World} {R : Reading V} {Δ θ} {N : Nat}
    (hrun : RunSound W R Δ θ N) (hauth : AuthorizedMeaning W R)
    (hobs : NatObservation W R) {n us c' d op x y v a' b' Z r' sB}
    (ha : W.authorized n) (hop : W.natOp n = some op) (hd : W.decl n = some d)
    (hl : d.params.length = us.length) (hres : NativeResult W op x y (.nat v))
    (hgood : Good W R Δ θ (.neutral (.const n us c') [.app a', .app b']))
    (operands : NatAppDenotes W R Δ θ n us a' b' x y Z) (hpt : Z ≠ pt)
    (hB : DerivesS W Δ (.whnf (.neutral (.const n us c') [.app a', .app b']) r') sB) (hsB : sB < N) :
    ValDenotes W R Δ θ r' Z ∧ R.NatDen θ.φ v Z := by
  obtain ⟨C, A, B, hC, hA, hnA, hB', hnB, value⟩ := operands
  have hden : ValDenotes W R Δ θ (.neutral (.const n us c') [.app a', .app b']) Z := by
    rw [value]
    exact .spineApp (.spineApp (.const hC) hA) hB'
  have hr' := hrun _ _ Z _ hB hsB hgood hden hpt
  refine ⟨hr', ?_⟩
  have hm := hauth n d op us θ.φ C ha hop hd hl hC
  obtain ⟨X, hX⟩ := hobs.denotes n op ha hop θ.φ v
  have native := Native.binaryMeaning_nativeResult (Δ := Δ) (θ := θ) hm hres hnA hnB (.nat hX)
  rw [value, native]
  exact hX

/-- **A native numeral against a δ run reaching a literal: the same literal.** -/
theorem lit_native_nat {W : World} {R : Reading V} {Δ θ} {N : Nat}
    (hrun : RunSound W R Δ θ N) (hauth : AuthorizedMeaning W R)
    (hobs : NatObservation W R) {n us c' d op x y v v' a' b' Z sB}
    (ha : W.authorized n) (hop : W.natOp n = some op) (hd : W.decl n = some d)
    (hl : d.params.length = us.length) (hres : NativeResult W op x y (.nat v))
    (hgood : Good W R Δ θ (.neutral (.const n us c') [.app a', .app b']))
    (operands : NatAppDenotes W R Δ θ n us a' b' x y Z) (hpt : Z ≠ pt)
    (hB : DerivesS W Δ (.whnf (.neutral (.const n us c') [.app a', .app b']) (.nat v')) sB)
    (hsB : sB < N) : v' = v := by
  obtain ⟨hr', hv⟩ := native_delta_numeral hrun hauth hobs ha hop hd hl hres hgood operands hpt hB hsB
  exact hobs.injective n op ha hop _ _ _ _ hr'.nat_inv hv

/-- **A native numeral against a δ run reaching a constructor: zero with no
fields, or the successor of a field representing the predecessor.** -/
theorem ctor_native_nat {W : World} {R : Reading V} {Δ θ} {N : Nat}
    (hrun : RunSound W R Δ θ N) (hauth : AuthorizedMeaning W R)
    (hobs : NatObservation W R) {n us c' d op x y v a' b' Z k' us' es' sB}
    (ha : W.authorized n) (hop : W.natOp n = some op) (hd : W.decl n = some d)
    (hl : d.params.length = us.length) (hres : NativeResult W op x y (.nat v))
    (hgood : Good W R Δ θ (.neutral (.const n us c') [.app a', .app b']))
    (operands : NatAppDenotes W R Δ θ n us a' b' x y Z) (hpt : Z ≠ pt)
    (hB : DerivesS W Δ (.whnf (.neutral (.const n us c') [.app a', .app b'])
      (.neutral (.const k' us' .Constructor) es')) sB) (hsB : sB < N)
    (hnat : IsNatCtor W k') (harity : DeclaredCtorArity W k' es')
    (graded : ValGraded W R Δ θ (.neutral (.const k' us' .Constructor) es'))
    (typed : CtorExposureDenotes W R Δ θ k' us' es' Z) :
    (v = 0 ∧ W.Known W.known.nat_zero k' ∧ es' = []) ∨
      (∃ j x' X, v = j + 1 ∧ W.Known W.known.nat_succ k' ∧ es' = [.app x'] ∧ NatRep W R Δ θ x' X j) := by
  obtain ⟨hr', hv⟩ := native_delta_numeral hrun hauth hobs ha hop hd hl hres hgood operands hpt hB hsB
  exact hobs.ctor n op ha hop Δ θ v k' us' es' Z hnat harity graded typed hr' hv

/-- The numeral observation of an exposed constructor: `Nat.zero` with no
fields for zero, `Nat.succ` of a field representing the predecessor
otherwise. -/
def NumeralObs (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (k' : Std.U32)
    (es' : List CElim) (v : Nat) : Prop :=
  (v = 0 ∧ W.Known W.known.nat_zero k' ∧ es' = []) ∨
    (∃ j x X, v = j + 1 ∧ W.Known W.known.nat_succ k' ∧ es' = [.app x] ∧ NatRep W R Δ θ x X j)

/-- Argument lists of one length, corresponding position by position within
`B`: by a provenance link, or a numeral of run A that run B's argument
represents. -/
def ArgsObs (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (arg : Nat → CVal → Option CVal)
    (xs xs' : List CVal) (B : Nat) : Prop :=
  xs.length = xs'.length ∧ ∀ (j : Nat) a a', xs[j]? = some a → xs'[j]? = some a' →
    (∃ k, k ≤ B ∧ Prov W Δ arg a a' k) ∨ ∃ v X, a = .nat v ∧ NatRep W R Δ θ a' X v

theorem ArgsLinked.obs {W : World} {R : Reading V} {Δ θ arg xs xs' B}
    (h : ArgsLinked W Δ arg xs xs' B) : ArgsObs W R Δ θ arg xs xs' B :=
  ⟨h.1, fun j a a' ha ha' => Or.inl (h.2 j a a' ha ha')⟩

theorem ArgsObs.append {W : World} {R : Reading V} {Δ θ arg xs xs' ys ys' B}
    (h : ArgsObs W R Δ θ arg xs xs' B) (h' : ArgsObs W R Δ θ arg ys ys' B) :
    ArgsObs W R Δ θ arg (xs ++ ys) (xs' ++ ys') B :=
  ⟨by simp [h.1, h'.1], fun j a a' ha ha' => by
    rw [List.getElem?_append] at ha ha'
    rw [← h.1] at ha'
    split at ha
    · rw [if_pos ‹_›] at ha'; exact h.2 j a a' ha ha'
    · rw [if_neg ‹_›] at ha'; exact h'.2 _ a a' ha ha'⟩

/-- **Iota on a native literal major against an exposed numeral constructor.**
Run A's iota converts its literal major `v` to a constructor (`iotaLit`);
run B's exposed major constructor carries the numeral observation of `v`.
Both select one rule, their right-hand sides (one rule's, under one root
environment) are linked, and the argument lists the right-hand sides are
applied to correspond: linked parameters, motives, minors and extra
arguments, and at the field the observation. -/
theorem iota_native_numeral {W : World} {R : Reading V} {Δ θ arg} {xs xs' : List CVal}
    {m pre post : Nat} {ps : List ConLeche.Name} {us : List Lvl} {rules : List env.Rule}
    {v c cus ces c' ces' cargs cargs' rule rule' rhs rhs' s4 s6 s6'}
    (hl : ArgsLinked W Δ arg xs xs' m)
    (h4 : DerivesS W Δ (.iotaLit (.nat v) (.neutral (.const c cus .Constructor) ces)) s4)
    (hobs : NumeralObs W R Δ θ c' ces' v)
    (hc : appArgs ces = some cargs) (hc' : appArgs ces' = some cargs')
    (hr : rules.find? (·.ctor = c) = some rule) (hr' : rules.find? (·.ctor = c') = some rule')
    (h6 : DerivesS W Δ (.eval (CEnv.root ps us) rule.rhs rhs) s6)
    (h6' : DerivesS W Δ (.eval (CEnv.root ps us) rule'.rhs rhs') s6') :
    rule' = rule ∧ Prov W Δ arg rhs rhs' (s6 + s6') ∧
      ArgsObs W R Δ θ arg (xs.take pre ++ cargs.drop (cargs.length - rule.nfields.val) ++ xs.drop post)
        (xs'.take pre ++ cargs'.drop (cargs'.length - rule'.nfields.val) ++ xs'.drop post) m := by
  -- The two constructors and their arguments.
  obtain ⟨rfl, hfield⟩ : c' = c ∧ ArgsObs W R Δ θ arg cargs cargs' m := by
    cases h4 with
    | litNat hn =>
      rcases hobs with ⟨rfl, hz', rfl⟩ | ⟨j, x, X, rfl, hs', rfl, hx⟩
      · obtain ⟨z, hz, cl, -, he⟩ := hn
        cases he
        cases hz.unique hz'
        simp [appArgs] at hc hc'
        subst hc hc'
        exact ⟨rfl, ⟨rfl, fun j a a' ha => by simp at ha⟩⟩
      · obtain ⟨sc, cl, hs, -, he⟩ := hn
        cases he
        cases hs.unique hs'
        simp [appArgs] at hc hc'
        subst hc hc'
        refine ⟨rfl, rfl, fun i a a' ha ha' => ?_⟩
        cases i with
        | zero => simp at ha ha'; subst ha ha'; exact Or.inr ⟨j, X, rfl, hx⟩
        | succ i => simp at ha
  rw [hr] at hr'; cases hr'
  have hlen : cargs'.length = cargs.length := hfield.1.symm
  refine ⟨rfl, root_link h6 h6', ?_⟩
  rw [hlen]
  refine ((hl.take pre).obs.append ⟨by simp [hfield.1], fun j a a' ha ha' => ?_⟩).append (hl.drop post).obs
  rw [List.getElem?_drop] at ha ha'
  exact hfield.2 _ a a' ha ha'

/-- **For zero, the iota results are linked.** -/
theorem iota_native_zero {W : World} {Δ arg M} (hlam : LamSim W Δ arg M) {xs xs' : List CVal}
    {m pre post : Nat} {ps : List ConLeche.Name} {us : List Lvl} {rules : List env.Rule}
    {c cus ces c' ces' cargs cargs' rule rule' rhs rhs' r r' s4 s6 s6' s7 s7'}
    (hl : ArgsLinked W Δ arg xs xs' m)
    (h4 : DerivesS W Δ (.iotaLit (.nat 0) (.neutral (.const c cus .Constructor) ces)) s4)
    (hz' : W.Known W.known.nat_zero c') (hes' : ces' = [])
    (hc : appArgs ces = some cargs) (hc' : appArgs ces' = some cargs')
    (hr : rules.find? (·.ctor = c) = some rule) (hr' : rules.find? (·.ctor = c') = some rule')
    (h6 : DerivesS W Δ (.eval (CEnv.root ps us) rule.rhs rhs) s6)
    (h6' : DerivesS W Δ (.eval (CEnv.root ps us) rule'.rhs rhs') s6')
    (h7 : DerivesS W Δ (.applyElims rhs (appElims (xs.take pre ++
      cargs.drop (cargs.length - rule.nfields.val) ++ xs.drop post)) r) s7)
    (h7' : DerivesS W Δ (.applyElims rhs' (appElims (xs'.take pre ++
      cargs'.drop (cargs'.length - rule'.nfields.val) ++ xs'.drop post)) r') s7')
    (hM : m + s6 + s6' + s7 + s7' < M) :
    (∃ n', n' + 2 ≤ max (s6 + s6') m + s7 + s7' ∧ Prov W Δ arg r r' n') ∨ ∃ k, r = .nat k := by
  cases h4 with
  | litNat hn =>
    obtain ⟨z, hz, cl, -, he⟩ := hn
    cases he
    cases hz.unique hz'
    subst hes'
    simp [appArgs] at hc hc'
    subst hc hc'
    rw [hr] at hr'; cases hr'
    simp only [List.drop_nil, List.append_nil] at h7 h7'
    have hall := (hl.take pre).append (hl.drop post)
    rcases elims_sim_apps hlam hall (root_link (arg := arg) h6 h6') h7 h7' (by omega) with
      ⟨n', hle, hp⟩ | hnat
    · exact Or.inl ⟨n', by omega, hp⟩
    · exact Or.inr hnat

end Kernel.Proof.Nbe
