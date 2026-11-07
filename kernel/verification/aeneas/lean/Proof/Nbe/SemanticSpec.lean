import Proof.Nbe.Realize
import Proof.Nbe.Use
import ConLeche.Denotes

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The semantic theorems of the judgments

The statements the soundness package proves, one per judgment and grade. Each
speaks about one valuation: the frame's locals and the subject's rigid and
local leaves are satisfied, the subject is structurally graded (con-leche's
well-denotedness, read on terms by `TermWD` and on codes by `ValGraded`), and
an independent derivation fixes the result. Reduction and conversion follow
con-leche's `RedSem`/`DefEqSem` motives: they equate readings only away from
the proof point and take no typing premise. Typed corollaries are derived from
them afterwards. The statements are fixed here; the soundness package proves
them. -/

universe v

variable {V : Type v} [SetTheory V]

/-- Iterated application of a semantic function. -/
noncomputable def appN (f : V) (xs : List V) : V := xs.foldl app f

/-- The firing premises of a recursor's computation rule, which the kernel's
iota checks establish (`iotaCheck`, `majorPremise`, `sameFamily`): the major
premise belongs to the recursor's inductive family at the recursor's
parameters, its universe levels and the indices; a non-K major is the rule's
constructor of that inductive at the same levels and parameters, applied to
fields; a K-like major is any member of the family, which is a proposition, and
the rule's constructor has no fields. -/
structure RecFires (W : World) (M : Model V) (induct : Std.U32) (np : Nat) (indUs : List Nat)
    (k : Bool) (ctor : Std.U32) (cparent : Std.U32) (cus : List Nat) (pre idx cps fs : List V)
    (major : V) : Prop where
  family : major ∈ˢ appN (M.const induct indUs) (pre.take np ++ idx)
  parent : cparent = induct
  ctor : k = false → major = appN (M.const ctor cus) (cps ++ fs) ∧ cus = indUs ∧ cps = pre.take np
  kLike : k = true → fs = []

/-- The semantic laws of the declarations of `W` in model `M`, in the form the
evaluation, reduction and typing rules use them, each with the premises the
kernel's checks establish before the rule fires: declared constants belong to
their types; numerals and string literals denote their constructor forms;
definitions denote their values; authorized native operations compute their
BigUint results at every universe arguments of matching arity; recursors and
quotient eliminators compute on redexes meeting their firing premises;
constructor projections select fields; and the elements of a non-recursive
structure type are their constructor applied to their projections. The
soundness package derives them from the installer invariant and the con-leche
model of the environment image. -/
structure SemWorld (W : World) (M : Model V) : Prop where
  constTyped : ∀ n d (us : List Lvl) φ T, W.decl n = some d → d.params.length = us.length →
    TermDen W M (substOf d.params us φ) (fun _ => pt) (fun _ => pt) d.ty T →
    M.const n (us.map (· φ)) ∈ˢ T
  natCtor : ∀ k c Δ θ x, NatCtor W k c → ValDenotes W M Δ θ c x → M.nat k = x
  strCtor : ∀ e r Δ θ x, Derives W Δ (.strCtor (.str e) r) → ValDenotes W M Δ θ r x → M.str e = x
  delta : ∀ n d value hints (us : List Lvl) φ x, W.decl n = some d →
    d.kind = .Definition value hints → d.Safe → d.params.length = us.length →
    TermDen W M (substOf d.params us φ) (fun _ => pt) (fun _ => pt) value x →
    M.const n (us.map (· φ)) = x
  native : ∀ n d op a b r (us : List Lvl), W.authorized n → W.natOp n = some op →
    W.decl n = some d → d.params.length = us.length → NativeResult W op a b r →
    ∀ Δ θ x, ValDenotes W M Δ θ r x → appN (M.const n (us.map (· θ.φ))) [M.nat a, M.nat b] = x
  recursor : ∀ n d np ni nm nmin rules k induct rule cd cparent cparams fields id
      (us : List Lvl) φ R (pre idx cps fs : List V) (cus : List Nat) (major : V),
    W.decl n = some d → d.kind = .Recursor np ni nm nmin rules k induct → rule ∈ rules.val →
    W.decl rule.ctor = some cd → cd.kind = .Constructor cparent cparams fields →
    W.decl induct = some id →
    pre.length = np.val + nm.val + nmin.val → idx.length = ni.val → cps.length = cparams.val →
    fs.length = fields.val → d.params.length = us.length →
    TermDen W M (substOf d.params us φ) (fun _ => pt) (fun _ => pt) rule.rhs R →
    RecFires W M induct np.val ((us.drop (us.length - id.params.length)).map (· φ)) k
      rule.ctor cparent cus pre idx cps fs major →
    appN (M.const n (us.map (· φ))) (pre ++ idx ++ [major]) = appN R (pre ++ fs)
  quotLift : ∀ n mk (us mus : List Lvl) φ (α r β f h a : V), W.ClassIs n .QuotLift →
    W.ClassIs mk .QuotMk → a ∈ˢ α → mus.map (· φ) = (us.take 1).map (· φ) →
    appN (M.const n (us.map (· φ))) [α, r, β, f, h, appN (M.const mk (mus.map (· φ))) [α, r, a]] =
      app f a
  quotInd : ∀ n mk (us mus : List Lvl) φ (α r β h a : V), W.ClassIs n .QuotInd →
    W.ClassIs mk .QuotMk → a ∈ˢ α → mus.map (· φ) = (us.take 1).map (· φ) →
    appN (M.const n (us.map (· φ))) [α, r, β, h, appN (M.const mk (mus.map (· φ))) [α, r, a]] =
      app h a
  projCtor : ∀ c d induct p f (us : List Lvl) φ (args : List V) (i : Nat) (x : V),
    W.decl c = some d → d.kind = .Constructor induct p f → args.length = p.val + f.val →
    i < f.val → args[p.val + i]? = some x →
    M.proj induct i (appN (M.const c (us.map (· φ))) args) = x
  structEta : ∀ induct d np ctors all ctor cd cparent cparams fields (us : List Lvl) φ
      (ps : List V) (s : V), W.decl induct = some d →
    d.kind = .Inductive np 0#usize ctors false all → ctors.val = [ctor] → W.decl ctor = some cd →
    cd.kind = .Constructor cparent cparams fields → ps.length = np.val →
    s ∈ˢ appN (M.const induct (us.map (· φ))) ps →
    s = appN (M.const ctor (us.map (· φ)))
      (ps ++ (List.range fields.val).map fun i => M.proj induct i s)

/-- **The reading of terms is con-leche's.** A stored term without locals,
read as a con-leche expression, denotes under `TermDen` exactly what
con-leche's `Denotes` assigns it in the environment image, with the model's
constants as the image's constant valuation. This ties `TermDen`, and with it
`TermWD`, `ValDenotes` and `TypeRealizes`, to the public statement's reading,
including projections and literals. -/
def ReadingAgrees (W : World) (M : Model V) (t : term.Terms) (e : env.Environment)
    (image : ConLeche.Env) (cval : ConLeche.Name → (ConLeche.Name → Nat) → V) : Prop :=
  ∀ φ loc ρ i E x, ¬ HasFree W i → Spec.ExprReads t e Spec.noLocals i E →
    (TermDen W M φ loc ρ i x ↔ ConLeche.Denotes cval image φ ρ E x)

/-- The term-level locals of the frame are satisfied: each local's value lies
in every type view its type realizes, and a let-local equals its defining
term's denotation. -/
def FrameSat (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) : Prop :=
  ∀ i l, Δ.locals i = some l → (∀ T, TypeRealizes W Δ M θ l.ty T → IOMem T (θ.loc l.id)) ∧
    ∀ t, l.value = some t → TermDen W M θ.φ (θ.free Δ) (fun _ => pt) t (θ.loc l.id)

/-- The cells a term mentions denote the corresponding values of `ρ` and carry
typing evidence of grade `g`; every captured cell's leaves are satisfied. -/
def CapturesSat (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) (g : Grade) (σ : CEnv)
    (e : Std.U32) (ρ : Nat → V) : Prop :=
  CellsDenote (ValDenotes W M Δ θ) σ ρ ∧ EnvSat W M Δ θ g σ (Mentions W e) ∧
    ∀ i a, σ.cell i = some a → LeafSat W M Δ θ a

/-- The subject of a term is neutral: its evaluation under the captures is a
neutral value. A bound variable holding a lambda is not a neutral subject. -/
def SubjectNeutral (W : World) (Δ : Ctx) (σ : CEnv) (e : Std.U32) : Prop :=
  ∃ v, EvalD W Δ σ e v ∧ v.IsNeutral

/-- **Full inference.** A fully checked term is well-denoted and belongs to the
type view its inferred type realizes; that view is graded. -/
def InferSoundFull (W : World) (M : Model V) : Prop :=
  ∀ Δ θ σ e τ ρ y T, SemWorld W M → FrameSat W M Δ θ → CapturesSat W M Δ θ .full σ e ρ →
    InferD W Δ .full σ e τ → TermDen W M (σ.subst θ.φ) (θ.free Δ) ρ e y →
    TypeRealizes W Δ M θ τ T →
    TermWD W M (σ.subst θ.φ) (θ.free Δ) ρ e ∧ T.Graded ∧ IOMem T y

/-- **Full-grade realization.** The type a full check infers has a graded,
usable type view, and the checked term has a denotation. Infer-only
realization stays delayed: an unchecked lambda's type is a suspended inference. -/
def RealizeFull (W : World) (M : Model V) : Prop :=
  ∀ Δ θ σ e τ ρ, SemWorld W M → FrameSat W M Δ θ → CapturesSat W M Δ θ .full σ e ρ →
    InferD W Δ .full σ e τ →
    (∃ T, TypeRealizes W Δ M θ τ T ∧ T.Graded ∧ LeafSat W M Δ θ τ) ∧
      ∃ y, TermDen W M (σ.subst θ.φ) (θ.free Δ) ρ e y

/-- **Infer-only inference.** A well-denoted subject satisfies the hereditary
infer-only relation of the type view its inferred type realizes, with the
membership clause when its subject is neutral. -/
def InferSoundIO (W : World) (M : Model V) : Prop :=
  ∀ Δ θ σ e τ ρ y T, SemWorld W M → FrameSat W M Δ θ → CapturesSat W M Δ θ .io σ e ρ →
    InferD W Δ .io σ e τ → TermDen W M (σ.subst θ.φ) (θ.free Δ) ρ e y →
    TermWD W M (σ.subst θ.φ) (θ.free Δ) ρ e →
    TypeRealizes W Δ M θ τ T → IORelN (SubjectNeutral W Δ σ e) T y

/-- **Evaluation**, at grade `g`: a term with a derivation of grade `g`
evaluates to a graded value, with satisfied leaves, denoting the term. -/
def EvalSound (W : World) (M : Model V) (g : Grade) : Prop :=
  ∀ Δ θ σ e v τ ρ y, SemWorld W M → FrameSat W M Δ θ → CapturesSat W M Δ θ g σ e ρ →
    InferD W Δ g σ e τ → TermDen W M (σ.subst θ.φ) (θ.free Δ) ρ e y →
    (g = .io → TermWD W M (σ.subst θ.φ) (θ.free Δ) ρ e) →
    EvalD W Δ σ e v → ValDenotes W M Δ θ v y ∧ ValGraded W M Δ θ v ∧ LeafSat W M Δ θ v

/-- **Value typing**, at grade `g`: a value with satisfied leaves belongs to
every type view its derived type realizes (full) or satisfies it hereditarily
(infer-only, for a graded value). -/
def VTypeSound (W : World) (M : Model V) (g : Grade) : Prop :=
  ∀ Δ θ a τ x T, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ a → VTypeD W Δ g a τ →
    ValDenotes W M Δ θ a x → (g = .io → ValGraded W M Δ θ a) → TypeRealizes W Δ M θ τ T →
    (g = .full → ValGraded W M Δ θ a ∧ IOMem T x) ∧ IORelN a.IsNeutral T x

/-- **Weak head reduction**, con-leche's `RedSem`: at a valuation where a
graded subject with satisfied leaves is not the proof point, its reduct is
graded, has satisfied leaves and the same denotation. -/
def WhnfSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ a b x, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ a → ValGraded W M Δ θ a →
    ValDenotes W M Δ θ a x → x ≠ pt → WhnfD W Δ a b →
    ValGraded W M Δ θ b ∧ LeafSat W M Δ θ b ∧ ValDenotes W M Δ θ b x

/-- **Conversion**, con-leche's `DefEqSem`: two graded values with satisfied
leaves the kernel identifies have equal denotations unless one of them is the
proof point. -/
def ConvSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ a b x y, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ a → LeafSat W M Δ θ b →
    ValGraded W M Δ θ a → ValGraded W M Δ θ b → ValDenotes W M Δ θ a x →
    ValDenotes W M Δ θ b y → ConvD W Δ a b → x ≠ pt → y ≠ pt → x = y

/-- The evidence that an instantiation is checked and domain-compatible: the
argument's checked type converts to the binder's evaluated domain, and the
binder's body has its derivations under the actual argument and under a fresh
variable of the domain. For a lambda's type the closure was checked: its body
has a full inference under the fresh variable. -/
def InstCompatible (W : World) (Δ : Ctx) : CVal → CVal → Prop
  | .pi d σ b, a => ∃ dc ta τa, EvalD W Δ σ d dc ∧ VTypeD W Δ .full a ta ∧ ConvD W Δ ta dc ∧
      InferD W Δ .io (σ.push a) b τa ∧
      ∀ k, σ.Fresh k → dc.Fresh k → ∃ τz, InferD W Δ .io (σ.push (.rigidVar k dc)) b τz
  | .lamType d σ b, a => ∃ ta, VTypeD W Δ .full a ta ∧ ConvD W Δ ta d ∧
      ∀ k, σ.Fresh k → d.Fresh k → ∃ β, InferD W Δ .full (σ.push (.rigidVar k d)) b β
  | _, _ => False

/-- **Typed instantiation**: instantiating a realized Π view with a checked,
domain-compatible argument in its domain yields a type whose view means the
view's fibre at the argument. The views themselves may differ: a variable
fibre is an atom while the instantiated type may be a Π
(`SemanticCases.inst_views_differ`). -/
def InstSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ p a τ code D B x T, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ p →
    LeafSat W M Δ θ a → TypeRealizes W Δ M θ p (.pi code D B) → ValDenotes W M Δ θ a x →
    x ∈ˢ D → InstCompatible W Δ p a → InstD W Δ p a τ → TypeRealizes W Δ M θ τ T →
    T.meaning = (B x).meaning

/-- **Directional view refinement** for infer-only transport: under the
premises of `InstSound`, whatever satisfies the fibre's view hereditarily
satisfies the instantiated type's view. -/
def InstRefines (W : World) (M : Model V) : Prop :=
  ∀ Δ θ p a τ code D B x T, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ p →
    LeafSat W M Δ θ a → TypeRealizes W Δ M θ p (.pi code D B) → ValDenotes W M Δ θ a x →
    x ∈ˢ D → InstCompatible W Δ p a → InstD W Δ p a τ → TypeRealizes W Δ M θ τ T →
    ∀ y, IORel (B x) y → IORel T y

/-- **Realization meets denotation**: a type view's meaning is every
denotation of its code, for a graded code with satisfied leaves. -/
def RealizesDenote (W : World) (M : Model V) : Prop :=
  ∀ Δ θ τ T y, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ τ → ValGraded W M Δ θ τ →
    TypeRealizes W Δ M θ τ T → ValDenotes W M Δ θ τ y → T.meaning = y

/-- **Fresh variables are invisible**: binding a rigid variable a code is fresh
for changes none of its denotations, realizations, grading or leaf
satisfaction. -/
def FreshInvariant (W : World) (M : Model V) : Prop :=
  ∀ Δ θ k d x a, a.Fresh k →
    (∀ y, ValDenotes W M Δ θ a y ↔ ValDenotes W M Δ (θ.bind k d x) a y) ∧
    (∀ T, TypeRealizes W Δ M θ a T ↔ TypeRealizes W Δ M (θ.bind k d x) a T) ∧
    (ValGraded W M Δ θ a ↔ ValGraded W M Δ (θ.bind k d x) a) ∧
    (LeafSat W M Δ θ a ↔ LeafSat W M Δ (θ.bind k d x) a)

/-- **Binder extension of satisfaction**: binding a variable fresh for the
frame's local types to a member of its domain's every view keeps the frame
satisfied, and the variable itself is a satisfied, graded capture with its
domain as its type. -/
def BinderSat (W : World) (M : Model V) : Prop :=
  ∀ Δ θ k d x, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ d → d.Fresh k →
    (∀ i l, Δ.locals i = some l → l.ty.Fresh k) →
    (∀ D, TypeRealizes W Δ M θ d D → IOMem D x) →
    FrameSat W M Δ (θ.bind k d x) ∧ LeafSat W M Δ (θ.bind k d x) (.rigidVar k d) ∧
      ∀ g : Grade, ∃ c : CaptureCert W Δ M (θ.bind k d x) (.rigidVar k d),
        g = .full → IOMem c.shape c.meaning

/-- **Universe levels**: a type of level `u` belongs to the universe at `u`. -/
def LevelSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ T u S, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ T → Derives W Δ (.level T u) →
    TypeRealizes W Δ M θ T S → S.Graded → S.meaning ∈ˢ univ (u θ.φ)

/-- **The proposition test**: a type the kernel finds to be a proposition is one. -/
def IsPropSound (W : World) (M : Model V) : Prop :=
  ∀ Δ θ T S, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ T →
    Derives W Δ (.isProp T true) → TypeRealizes W Δ M θ T S → S.Graded → S.meaning ∈ˢ univ 0

/-- **Projection typing**, at grade `g`: the projection of a typed structure
value realizes the projected field's type. -/
def ProjTypeSound (W : World) (M : Model V) (g : Grade) : Prop :=
  ∀ Δ θ s st n i τ x Ts T, SemWorld W M → FrameSat W M Δ θ → LeafSat W M Δ θ s →
    LeafSat W M Δ θ st → ProjTypeD W Δ g s st n i τ →
    ValDenotes W M Δ θ s x → TypeRealizes W Δ M θ st Ts → IOMem Ts x →
    TypeRealizes W Δ M θ τ T → (g = .full → IOMem T (M.proj n i x)) ∧
      IORel T (M.proj n i x)

end Kernel.Proof.Nbe
