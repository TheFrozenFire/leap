import Proof.Nbe.Realize

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The semantic theorems of the judgments

The statements the soundness package proves, one per judgment and grade, in the
shape of the delayed-type design: hypotheses on the captures and locals,
grading of infer-only subjects, an independent derivation, and the type view
the derived type realizes. They are stated here so that their form is fixed;
none is proved here. -/

universe v

variable {V : Type v} [SetTheory V]

/-- Iterated application of a semantic function. -/
noncomputable def appN (f : V) (xs : List V) : V := xs.foldl app f

/-- The semantic laws of the declarations of `W` in model `M`, in the form the
reduction rules use them: definitions denote their values; authorized native
operations compute their BigUint results; recursors compute by their rules,
quotient eliminators by their computation laws, and constructor projections by
their fields, on well-denoted redexes; and the elements of a non-recursive
structure type are their constructor applied to their projections.
The soundness package derives them from the installer invariant and the
con-leche model of the environment image. -/
structure SemWorld (W : World) (M : Model V) : Prop where
  delta : ∀ n d value hints (us : List Lvl) φ x, W.decl n = some d →
    d.kind = .Definition value hints → d.Safe → d.params.length = us.length →
    M.term (substOf d.params us φ) (fun _ => pt) (fun _ => pt) value x →
    M.const n (us.map (· φ)) = x
  native : ∀ n op a b r, W.authorized n → W.natOp n = some op → NativeResult W op a b r →
    ∀ Δ θ x, ValDenotes W M Δ θ r x → appN (M.const n []) [M.nat a, M.nat b] = x
  recursor : ∀ n d np ni nm nmin rules k induct rule cd cparent cparams fields
      (us cus : List Lvl) φ R (pre idx cps fs : List V), W.decl n = some d →
    d.kind = .Recursor np ni nm nmin rules k induct → rule ∈ rules.val →
    W.decl rule.ctor = some cd → cd.kind = .Constructor cparent cparams fields →
    pre.length = np.val + nm.val + nmin.val → idx.length = ni.val → cps.length = cparams.val →
    fs.length = fields.val → d.params.length = us.length →
    M.term (substOf d.params us φ) (fun _ => pt) (fun _ => pt) rule.rhs R →
    let major := appN (M.const rule.ctor (cus.map (· φ))) (cps ++ fs)
    M.graded (appN (M.const n (us.map (· φ))) (pre ++ idx ++ [major])) →
    appN (M.const n (us.map (· φ))) (pre ++ idx ++ [major]) = appN R (pre ++ fs)
  quotLift : ∀ n mk (us mus : List Lvl) φ (α r β f h x0 x1 a : V), W.ClassIs n .QuotLift →
    W.ClassIs mk .QuotMk →
    let major := appN (M.const mk (mus.map (· φ))) [x0, x1, a]
    M.graded (appN (M.const n (us.map (· φ))) [α, r, β, f, h, major]) →
    appN (M.const n (us.map (· φ))) [α, r, β, f, h, major] = app f a
  quotInd : ∀ n mk (us mus : List Lvl) φ (α r β h x0 x1 a : V), W.ClassIs n .QuotInd →
    W.ClassIs mk .QuotMk →
    let major := appN (M.const mk (mus.map (· φ))) [x0, x1, a]
    M.graded (appN (M.const n (us.map (· φ))) [α, r, β, h, major]) →
    appN (M.const n (us.map (· φ))) [α, r, β, h, major] = app h a
  projCtor : ∀ c d induct p f (us : List Lvl) φ (args : List V) (i : Nat) (x : V),
    W.decl c = some d →
    d.kind = .Constructor induct p f → args[p.val + i]? = some x →
    M.graded (appN (M.const c (us.map (· φ))) args) →
    M.proj induct i (appN (M.const c (us.map (· φ))) args) = x
  structEta : ∀ induct d np ctors all ctor cd cparent cparams fields (us : List Lvl) φ
      (ps : List V) (s : V), W.decl induct = some d →
    d.kind = .Inductive np 0#usize ctors false all → ctors.val = [ctor] → W.decl ctor = some cd →
    cd.kind = .Constructor cparent cparams fields → ps.length = np.val →
    s ∈ˢ appN (M.const induct (us.map (· φ))) ps →
    s = appN (M.const ctor (us.map (· φ)))
      (ps ++ (List.range fields.val).map fun i => M.proj induct i s)

/-- The term-level locals of the frame are satisfied: each local's value lies
in its type, and a let-local equals its defining term's denotation. -/
def FrameSat (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) : Prop :=
  ∀ i l, Δ.locals i = some l → ∃ T, TypeRealizes W Δ M θ l.ty T ∧ IOMem T (θ.loc l.id) ∧
    ∀ t, l.value = some t → M.term θ.φ (fun _ => pt) (θ.free Δ) t (θ.loc l.id)

/-- The cells a term mentions denote the corresponding values of `ρ` and carry
typing evidence of grade `g`. -/
def CapturesSat (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) (g : Grade) (σ : CEnv)
    (e : Std.U32) (ρ : Nat → V) : Prop :=
  CellsDenote (ValDenotes W M Δ θ) σ ρ ∧ EnvSat W M Δ θ g σ (Mentions W e)

/-- The subject of a term is neutral: its evaluation under the captures is a
neutral value. A bound variable holding a lambda is not a neutral subject. -/
def SubjectNeutral (W : World) (Δ : Ctx) (σ : CEnv) (e : Std.U32) : Prop :=
  ∃ v, EvalD W Δ σ e v ∧ v.IsNeutral

/-- **Full inference.** A fully checked term is graded and belongs to the type
view its inferred type realizes; that view is graded. -/
def InferSoundFull (W : World) (M : Model V) : Prop :=
  ∀ Δ θ σ e τ ρ y T, SemWorld W M → FrameSat W M Δ θ → CapturesSat W M Δ θ .full σ e ρ →
    InferD W Δ .full σ e τ → M.term (σ.subst θ.φ) ρ (θ.free Δ) e y →
    TypeRealizes W Δ M θ τ T → M.graded y ∧ T.Graded ∧ IOMem T y

/-- **Infer-only inference.** A graded subject satisfies the hereditary
infer-only relation of the type view its inferred type realizes, with the
membership clause when its subject is neutral. -/
def InferSoundIO (W : World) (M : Model V) : Prop :=
  ∀ Δ θ σ e τ ρ y T, SemWorld W M → FrameSat W M Δ θ → CapturesSat W M Δ θ .io σ e ρ →
    InferD W Δ .io σ e τ → M.term (σ.subst θ.φ) ρ (θ.free Δ) e y → M.graded y →
    TypeRealizes W Δ M θ τ T → IORelN (SubjectNeutral W Δ σ e) T y

/-- **Evaluation**, at grade `g`: a term with a derivation of grade `g` evaluates
to a value denoting the term. -/
def EvalSound (W : World) (M : Model V) (g : Grade) : Prop :=
  ∀ Δ θ σ e v τ ρ y, SemWorld W M → FrameSat W M Δ θ → CapturesSat W M Δ θ g σ e ρ →
    InferD W Δ g σ e τ → M.term (σ.subst θ.φ) ρ (θ.free Δ) e y → (g = .io → M.graded y) →
    EvalD W Δ σ e v → ValDenotes W M Δ θ v y

/-- **Value typing**, at grade `g`: a value's derived type realizes a type view
its denotation belongs to (full) or satisfies hereditarily (infer-only, for a
graded denotation). -/
def VTypeSound (W : World) (M : Model V) (g : Grade) : Prop :=
  ∀ Δ θ a τ x T, SemWorld W M → FrameSat W M Δ θ → VTypeD W Δ g a τ → ValDenotes W M Δ θ a x →
    (g = .io → M.graded x) → TypeRealizes W Δ M θ τ T →
    (g = .full → M.graded x ∧ IOMem T x) ∧ IORelN a.IsNeutral T x

/-- **Weak head reduction** preserves the denotation of a typed value. -/
def WhnfSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ a b τ x T, SemWorld W M → FrameSat W M Δ θ → VTypeD W Δ .io a τ →
    TypeRealizes W Δ M θ τ T → ValDenotes W M Δ θ a x → M.graded x → IORelN a.IsNeutral T x →
    WhnfD W Δ a b → ValDenotes W M Δ θ b x

/-- **Conversion**: two typed values the kernel identifies have equal
denotations unless one of them is the proof point; with proof irrelevance,
both denote the proof point. -/
def ConvSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ a b τa τb x y Ta Tb, SemWorld W M → FrameSat W M Δ θ → VTypeD W Δ .io a τa →
    VTypeD W Δ .io b τb → TypeRealizes W Δ M θ τa Ta → TypeRealizes W Δ M θ τb Tb →
    ValDenotes W M Δ θ a x → ValDenotes W M Δ θ b y → M.graded x → M.graded y →
    IORelN a.IsNeutral Ta x → IORelN b.IsNeutral Tb y → ConvD W Δ a b →
    x ≠ pt → y ≠ pt → x = y

/-- **Typed instantiation**: instantiating a realized Π view with a typed
argument in its domain yields a type realizing the view's fibre at the
argument, up to structural agreement. -/
def InstSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ p a τ code D B x ta Ta, SemWorld W M → FrameSat W M Δ θ →
    TypeRealizes W Δ M θ p (.pi code D B) → ValDenotes W M Δ θ a x → x ∈ˢ D →
    VTypeD W Δ .full a ta → TypeRealizes W Δ M θ ta Ta → IOMem Ta x → InstD W Δ p a τ →
    ∃ T, TypeRealizes W Δ M θ τ T ∧ T.Equivalent (B x)

/-- **Universe levels**: a type of level `u` belongs to the universe at `u`. -/
def LevelSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ T u S, SemWorld W M → FrameSat W M Δ θ → Derives W Δ (.level T u) →
    TypeRealizes W Δ M θ T S → S.Graded → S.meaning ∈ˢ univ (u θ.φ)

/-- **The proposition test**: a type the kernel finds to be a proposition is one. -/
def IsPropSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ T S, SemWorld W M → FrameSat W M Δ θ → Derives W Δ (.isProp T true) →
    TypeRealizes W Δ M θ T S → S.Graded → S.meaning ∈ˢ univ 0

/-- **Projection typing**, at grade `g`: the projection of a typed structure
value realizes the projected field's type. -/
def ProjTypeSound (W : World) (M : Model V) (g : Grade) : Prop :=
  ∀ Δ θ s st n i τ x Ts T, SemWorld W M → FrameSat W M Δ θ → ProjTypeD W Δ g s st n i τ →
    ValDenotes W M Δ θ s x → TypeRealizes W Δ M θ st Ts → IOMem Ts x →
    TypeRealizes W Δ M θ τ T → (g = .full → IOMem T (M.proj n i x)) ∧
      IORel T (M.proj n i x)

end Kernel.Proof.Nbe
