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
the denotation of the application (`WhnfSound`, for B's supplied run); the
authorization's correctness theorem (`AuthorizedMeaning`, the native package's
`Native.BinaryMeaning` for authorized constants) says the application denotes
the native result's constructor; and distinct Boolean constructors, which
take no fields, denote distinctly (`BoolObservation`). -/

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

/-- A constant is a known Boolean constructor. -/
def KnownBool (W : World) (k : Std.U32) : Prop :=
  W.Known W.known.bool_true k ∨ W.Known W.known.bool_false k

/-- A constructor of the Boolean type: a constructor recorded with the parent
of a known Boolean constructor. -/
def IsBoolCtor (W : World) (k' : Std.U32) : Prop :=
  ∃ kb cd i p f dk p' f', KnownBool W kb ∧ W.decl k' = some cd ∧ cd.kind = .Constructor i p f ∧
    W.decl kb = some dk ∧ dk.kind = .Constructor i p' f'

/-- The Boolean observation under an authorized native comparison: the
pinned Boolean constructors denote, and a constructor of their Boolean type
applied to fields denotes one of those values only as the same fieldless
constructor. The model construction supplies the interpretation of the
authorized pinned Boolean package; unrelated known names impose no obligation. -/
structure BoolObservation (W : World) (R : Reading V) : Prop where
  denotes : ∀ n op, W.authorized n → W.natOp n = some op →
    (op = .Beq ∨ op = .Ble) → ∀ k φ, KnownBool W k → ∃ X, R.ConstDen k [] φ X
  distinct : ∀ n op, W.authorized n → W.natOp n = some op →
    (op = .Beq ∨ op = .Ble) → ∀ Δ θ k k' us' es' Z, KnownBool W k → IsBoolCtor W k' → R.ConstDen k [] θ.φ Z →
    ValDenotes W R Δ θ (.neutral (.const k' us' .Constructor) es') Z → k' = k ∧ es' = []

/-- **A native comparison against a δ run: the same Boolean constructor.**
Run A's native step of the authorized constant `n` gave the constructor `rA`
on numerals `x`, `y`; run B's code applies `n` to arguments representing `x`
and `y` and reduces to a constructor of the Boolean type. The two
constructors correspond, with no fields. -/
theorem ctor_native_bool {W : World} {R : Reading V} {Δ θ arg B} (hsw : SemWorld W R)
    (hws : WhnfSound W R) (hfr : FrameSat W R Δ θ) (hauth : AuthorizedMeaning W R)
    (hobs : BoolObservation W R) {n us c' d op x y rA a' b' Z k' us' es'}
    (ha : W.authorized n) (hop : W.natOp n = some op) (hd : W.decl n = some d)
    (hl : d.params.length = us.length) (hres : NativeResult W op x y rA) (hA : IsCtorV rA)
    (hgood : Good W R Δ θ (.neutral (.const n us c') [.app a', .app b']))
    (hden : ValDenotes W R Δ θ (.neutral (.const n us c') [.app a', .app b']) Z) (hpt : Z ≠ pt)
    (hx : ∀ X, ValDenotes W R Δ θ a' X → R.NatDen θ.φ x X)
    (hy : ∀ X, ValDenotes W R Δ θ b' X → R.NatDen θ.φ y X)
    (hB : WhnfD W Δ (.neutral (.const n us c') [.app a', .app b']) (.neutral (.const k' us' .Constructor) es'))
    (hsib : IsBoolCtor W k') :
    CtorCorrB W Δ arg rA (.neutral (.const k' us' .Constructor) es') B := by
  -- B's run keeps the application's denotation.
  obtain ⟨-, hr'⟩ := hws Δ θ _ _ Z hsw hfr hgood hden hpt hB
  -- The application denotes `C A' B'`.
  obtain ⟨F, B', hF, hB', rfl⟩ := ValDenotes.app_inv (es := [.app a']) hden
  obtain ⟨C, A', hC, hA', rfl⟩ := ValDenotes.app_inv (es := []) hF
  have hm := hauth n d op us θ.φ C ha hop hd hl hC.const_inv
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
      exact hm x y k A' B' X hk₀ (hx _ hA') (hy _ hB') hX
  rw [hZ] at hr'
  obtain ⟨rfl, rfl⟩ := hobs.distinct n op ha hop hcmp Δ θ k k' us' es' X hk hsib hX hr'
  exact ⟨_, [], us', [], [], rfl, rfl, rfl, fun j e e' he => by simp at he⟩

end Kernel.Proof.Nbe
