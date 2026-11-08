import Proof.Nbe.SemanticReady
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

/-- The firing premises of a recursor's computation rule at assignment `φ`,
which the kernel's iota checks establish (`iotaCheck`, `majorPremise`,
`sameFamily`): the major premise belongs to the recursor's inductive family at
the recursor's parameters, its universe levels and the indices; a non-K major is
the rule's constructor of that inductive at the same levels and parameters,
applied to fields; a K-like major is any member of the family, which is a
proposition, and the rule's constructor has no fields. -/
structure RecFires (R : Reading V) (induct : Std.U32) (np : Nat) (indUs : List Lvl) (k : Bool)
    (ctor : Std.U32) (cparent : Std.U32) (cus : List Lvl) (φ : Assign) (pre idx cps fs : List V)
    (major : V) : Prop where
  family : ∃ I, R.ConstDen induct indUs φ I ∧ major ∈ˢ appN I (pre.take np ++ idx)
  parent : cparent = induct
  ctor : k = false → (∃ C, R.ConstDen ctor cus φ C ∧ major = appN C (cps ++ fs)) ∧
    cus.map (· φ) = indUs.map (· φ) ∧ cps = pre.take np
  kLike : k = true → fs = []

/-- `args` instantiate the Π telescope of an expression: each lies in its
binder's domain, read under the arguments before it. -/
def ExprTele (R : Reading V) (φ : Assign) : (Nat → V) → ConLeche.Expr → List V → Prop
  | _, _, [] => True
  | ρ, .forallE t b, x :: xs =>
      ∃ A, Denotes R.cval R.image φ ρ t A ∧ x ∈ˢ A ∧ ExprTele R φ (push x ρ) b xs
  | _, _, _ :: _ => False

/-- `args` instantiate the Π telescope of the closed type term `ty`. -/
def Reading.TypeTele (R : Reading V) (φ : Assign) (ty : Std.U32) (args : List V) : Prop :=
  ∃ E, Spec.ExprReads R.t R.env Spec.noLocals ty E ∧ ExprTele R φ (fun _ => pt) E args

/-- The semantic laws of the declarations of `W` under reading `R`, in the form
the evaluation, reduction and typing rules use them, each with the premises the
kernel's checks establish before the rule fires: the reading is the world's;
declared constants belong to their types; definitions denote their values;
authorized native operations compute their BigUint results at every universe
arguments of matching arity; recursors and quotient eliminators compute on
redexes meeting their firing premises; constructor projections select fields;
and the elements of a non-recursive structure type are their constructor
applied to their projections. The equations of quotient eliminators and
constructor projections hold for arguments in the declared types' telescopes.
At a positive universe, where the kernel compares no parameters, recursors and
quotient eliminators fire by membership of the major premise in the family, and
the fields and representative they use fit their telescopes.
The soundness package derives them from the installer invariant and the
con-leche model of the environment image. -/
structure SemWorld (W : World) (R : Reading V) : Prop where
  reads : ReadingMatches W R
  constTyped : ∀ n d (us : List Lvl) φ C T, W.decl n = some d → d.params.length = us.length →
    R.ConstDen n us φ C → TermDen R (substOf d.params us φ) (fun _ => pt) (fun _ => pt) d.ty T →
    C ∈ˢ T
  delta : ∀ n d value hints (us : List Lvl) φ C x, W.decl n = some d →
    d.kind = .Definition value hints → d.Safe → d.params.length = us.length → R.ConstDen n us φ C →
    TermDen R (substOf d.params us φ) (fun _ => pt) (fun _ => pt) value x → C = x
  native : ∀ n d op a b r (us : List Lvl), W.authorized n → W.natOp n = some op →
    W.decl n = some d → d.params.length = us.length → NativeResult W op a b r →
    ∀ Δ θ C A B x, R.ConstDen n us θ.φ C → R.NatDen θ.φ a A → R.NatDen θ.φ b B →
      ValDenotes W R Δ θ r x → appN C [A, B] = x
  recursor : ∀ n d np ni nm nmin rules k induct rule cd cparent cparams fields id
      (us : List Lvl) φ Rc Rr (pre idx cps fs : List V) (cus : List Lvl) (major : V),
    W.decl n = some d → d.kind = .Recursor np ni nm nmin rules k induct → rule ∈ rules.val →
    W.decl rule.ctor = some cd → cd.kind = .Constructor cparent cparams fields →
    W.decl induct = some id →
    pre.length = np.val + nm.val + nmin.val → idx.length = ni.val → cps.length = cparams.val →
    fs.length = fields.val → d.params.length = us.length → R.ConstDen n us φ Rc →
    TermDen R (substOf d.params us φ) (fun _ => pt) (fun _ => pt) rule.rhs Rr →
    RecFires R induct np.val (us.drop (us.length - id.params.length)) k rule.ctor cparent cus φ
      pre idx cps fs major →
    appN Rc (pre ++ idx ++ [major]) = appN Rr (pre ++ fs)
  quotLift : ∀ n mk dn dmk (us mus : List Lvl) φ L Mk (α r β f h a : V), W.ClassIs n .QuotLift →
    W.ClassIs mk .QuotMk → W.decl n = some dn → W.decl mk = some dmk → R.ConstDen n us φ L →
    R.ConstDen mk mus φ Mk → mus.map (· φ) = (us.take 1).map (· φ) →
    R.TypeTele (substOf dmk.params mus φ) dmk.ty [α, r, a] →
    R.TypeTele (substOf dn.params us φ) dn.ty [α, r, β, f, h, appN Mk [α, r, a]] →
    appN L [α, r, β, f, h, appN Mk [α, r, a]] = app f a
  quotInd : ∀ n mk dn dmk (us mus : List Lvl) φ L Mk (α r β h a : V), W.ClassIs n .QuotInd →
    W.ClassIs mk .QuotMk → W.decl n = some dn → W.decl mk = some dmk → R.ConstDen n us φ L →
    R.ConstDen mk mus φ Mk → mus.map (· φ) = (us.take 1).map (· φ) →
    R.TypeTele (substOf dmk.params mus φ) dmk.ty [α, r, a] →
    R.TypeTele (substOf dn.params us φ) dn.ty [α, r, β, h, appN Mk [α, r, a]] →
    appN L [α, r, β, h, appN Mk [α, r, a]] = app h a
  /-- **Iota at a positive universe, by membership.** When the major
  premise's family lives in a positive universe, the kernel does not compare
  the constructor application's parameters or levels with the recursor's
  (`same_family_instance` runs only in `Prop`): a member of the family at the
  recursor's parameters and indices that is the rule's constructor applied to
  parameters `cps` and fields `fs` fires the rule with those fields, and the
  fields fit the constructor's telescope at the recursor's parameters.
  Justification: in the fixed-point model of an inductive, a member of
  `I(params)` is a tagged tuple whose fields lie in the field types at those
  parameters, and the constructor's interpretation reads neither the family's
  levels nor its parameters. This is an obligation of the model construction,
  not a consequence of a kernel check. -/
  recursorPositive : ∀ n d np ni nm nmin rules induct rule cd cparent cparams fields id
      (us : List Lvl) φ Rc Rr (pre idx cps fs : List V) (cus : List Lvl) (major I C : V) t j l,
    W.decl n = some d → d.kind = .Recursor np ni nm nmin rules false induct → rule ∈ rules.val →
    W.decl rule.ctor = some cd → cd.kind = .Constructor cparent cparams fields →
    cparent = induct → W.decl induct = some id → PisTo W id.ty (np.val + ni.val) t →
    W.node t = some (.Sort j) → W.level j = some l →
    0 < l (substOf id.params (us.drop (us.length - id.params.length)) φ) →
    pre.length = np.val + nm.val + nmin.val → idx.length = ni.val → cps.length = cparams.val →
    fs.length = fields.val → d.params.length = us.length → R.ConstDen n us φ Rc →
    TermDen R (substOf d.params us φ) (fun _ => pt) (fun _ => pt) rule.rhs Rr →
    R.ConstDen induct (us.drop (us.length - id.params.length)) φ I →
    major ∈ˢ appN I (pre.take np.val ++ idx) → R.ConstDen rule.ctor cus φ C →
    major = appN C (cps ++ fs) →
    appN Rc (pre ++ idx ++ [major]) = appN Rr (pre ++ fs) ∧
      R.TypeTele (substOf cd.params (us.drop (us.length - id.params.length)) φ) cd.ty
        (pre.take np.val ++ fs)
  /-- **`Quot.lift` at a positive level, by membership.** At a positive
  universe the kernel does not compare the `Quot.mk` application's type
  arguments `x0 x1` with the lift's (`same_family_instance` runs only at a
  level that may be zero): a major premise `Quot.mk x0 x1 a` that is a member of
  the lift's `Quot α r` has its representative in `α`, and the lift computes.
  Justification: in a quotient model whose classes are subsets of `α`, the
  representative of a member class lies in `α`. This is an obligation of the
  model construction, not a consequence of a kernel check. -/
  quotLiftPositive : ∀ n mk dn (us mus : List Lvl) φ L Mk (α r β f h x0 x1 a : V) (u : Lvl),
    W.ClassIs n .QuotLift → W.ClassIs mk .QuotMk → W.decl n = some dn → R.ConstDen n us φ L →
    R.ConstDen mk mus φ Mk → us.head? = some u → 0 < u φ →
    R.TypeTele (substOf dn.params us φ) dn.ty [α, r, β, f, h, appN Mk [x0, x1, a]] →
    a ∈ˢ α ∧ appN L [α, r, β, f, h, appN Mk [x0, x1, a]] = app f a
  /-- **`Quot.ind` at a positive level, by membership**: as `quotLiftPositive`,
  for the induction principle, which the kernel reduces by the same code
  path. Justification and obligation as there. -/
  quotIndPositive : ∀ n mk dn (us mus : List Lvl) φ L Mk (α r β h x0 x1 a : V) (u : Lvl),
    W.ClassIs n .QuotInd → W.ClassIs mk .QuotMk → W.decl n = some dn → R.ConstDen n us φ L →
    R.ConstDen mk mus φ Mk → us.head? = some u → 0 < u φ →
    R.TypeTele (substOf dn.params us φ) dn.ty [α, r, β, h, appN Mk [x0, x1, a]] →
    a ∈ˢ α ∧ appN L [α, r, β, h, appN Mk [x0, x1, a]] = app h a
  projCtor : ∀ c d induct p f (us : List Lvl) φ C (args : List V) (i : Nat) (x : V),
    W.decl c = some d → d.kind = .Constructor induct p f → R.ConstDen c us φ C →
    R.ProjAt induct i → args.length = p.val + f.val →
    R.TypeTele (substOf d.params us φ) d.ty args → i < f.val → args[p.val + i]? = some x →
    field (i + 1) (appN C args) = x
  structEta : ∀ induct d np ctors all ctor cd cparent cparams fields (us : List Lvl) φ I C
      (ps : List V) (s : V), W.decl induct = some d →
    d.kind = .Inductive np 0#usize ctors false all → ctors.val = [ctor] → W.decl ctor = some cd →
    cd.kind = .Constructor cparent cparams fields → ps.length = np.val →
    R.ConstDen induct us φ I → R.ConstDen ctor us φ C → s ∈ˢ appN I ps →
    s = appN C (ps ++ (List.range fields.val).map fun i => field (i + 1) s)

/-- The term-level locals of the frame are satisfied: each local's type
mentions no rigid variable (`FrameMatches.rigidFree`), has satisfied leaves and
is a graded type ready at a sort under no source variables, its value lies in the meaning of every type
view its type realizes, and a let-local equals its defining term's denotation. -/
def FrameSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : Prop :=
  ∀ i l, Δ.locals i = some l → l.ty.Below 0 ∧ LeafSat W R Δ θ l.ty ∧
    ((∃ u, ReadyVal W Δ l.ty ⟨.code (.sort u), []⟩) ∧ ValGraded W R Δ θ l.ty) ∧
    (∀ T, TypeRealizes W Δ R θ l.ty T → θ.loc l.id ∈ˢ T.meaning) ∧ ∀ t, l.value = some t → TermDen R θ.φ (θ.free Δ) (fun _ => pt) t (θ.loc l.id)

/-- The cells a term mentions denote the corresponding values of `ρ` and carry
typing evidence of grade `g`; every captured cell's leaves are satisfied. -/
def CapturesSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (g : Grade) (σ : CEnv)
    (e : Std.U32) (ρ : Nat → V) : Prop :=
  CellsDenote (ValDenotes W R Δ θ) σ ρ ∧ EnvSat W R Δ θ g σ (Mentions W e) ∧
    ∀ i a, σ.cell i = some a → LeafSat W R Δ θ a

/-- The subject of a term is neutral: its evaluation under the captures is a
neutral value. A bound variable holding a lambda is not a neutral subject. -/
def SubjectNeutral (W : World) (Δ : Ctx) (σ : CEnv) (e : Std.U32) : Prop :=
  ∃ v, EvalD W Δ σ e v ∧ v.IsNeutral

/-- **Full inference.** A fully checked term is well-denoted and belongs to the
type view its inferred type realizes; that view is graded. -/
def InferSoundFull (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ σ e τ ρ y T, SemWorld W R → FrameSat W R Δ θ → CapturesSat W R Δ θ .full σ e ρ →
    InferD W Δ .full σ e τ → TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
    TypeRealizes W Δ R θ τ T →
    TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ T.Graded ∧ IOMem T y

/-- **Full-grade realization.** The type a full check infers has a graded,
usable type view, and the checked term has a denotation. Infer-only
realization stays delayed: an unchecked lambda's type is a suspended inference. -/
def RealizeFull (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ σ e τ ρ, SemWorld W R → FrameSat W R Δ θ → CapturesSat W R Δ θ .full σ e ρ →
    InferD W Δ .full σ e τ →
    (∃ T, TypeRealizes W Δ R θ τ T ∧ T.Graded ∧ LeafSat W R Δ θ τ) ∧
      ∃ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y

/-- **Infer-only inference** of a ready subject: it satisfies the hereditary
infer-only relation of the type view its inferred type realizes, with the
membership clause when its subject is neutral. -/
def InferSoundIO (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ σ e τ₀ ι τ ρ y T, SemWorld W R → FrameSat W R Δ θ → TypedCaptures W R Δ θ σ e ρ →
    ReadyTerm W Δ σ e τ₀ ι → InferD W Δ .io σ e τ → TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
    TypeRealizes W Δ R θ τ T → IORelN (SubjectNeutral W Δ σ e) T y

/-- **Evaluation** of a ready term with good captures: the term evaluates to a
good value, denoting the term and ready at the term's type. -/
def EvalSound (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ σ e τ ι v ρ y, SemWorld W R → FrameSat W R Δ θ → TypedCaptures W R Δ θ σ e ρ →
    ReadyTerm W Δ σ e τ ι → TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y → EvalD W Δ σ e v →
    ValDenotes W R Δ θ v y ∧ ReadyVal W Δ v ⟨.code τ, ι⟩ ∧ ValGraded W R Δ θ v ∧
      LeafSat W R Δ θ v ∧ Good W R Δ θ v

/-- **The typed fundamental lemma**: a satisfied-ready value with satisfied
leaves denotes, is in the typed relation at its descriptor, and is good. -/
def ReadySound (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ v A, SemWorld W R → FrameSat W R Δ θ → ReadySat W R Δ θ v A → LeafSat W R Δ θ v →
    (∃ x, ValDenotes W R Δ θ v x) ∧ (∀ x, ValDenotes W R Δ θ v x → TypedRel W R Δ θ A v x) ∧
      Good W R Δ θ v

/-- **Ready terms denote and are well-denoted**: con-leche's grading is a
consequence of typed provenance. -/
def ReadyWellDenoted (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ σ e τ ι ρ, SemWorld W R → FrameSat W R Δ θ → TypedCaptures W R Δ θ σ e ρ →
    ReadyTerm W Δ σ e τ ι → TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧
      ∃ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y

/-- **Value typing**, at grade `g`: a value with satisfied leaves belongs to
every type view its derived, ready type realizes (full) or, ready, satisfies it
hereditarily (infer-only). -/
def VTypeSound (W : World) (R : Reading V) (g : Grade) : Prop :=
  ∀ Δ θ a τ x T, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ a → VTypeD W Δ g a τ →
    ValDenotes W R Δ θ a x → (g = .io → ∃ A, ReadyVal W Δ a A) → ReadyTypeSat W R Δ θ τ →
    TypeRealizes W Δ R θ τ T →
    (g = .full → ValGraded W R Δ θ a ∧ IOMem T x) ∧ IORelN a.IsNeutral T x

/-- **Weak head reduction**, con-leche's `RedSem`: at a valuation where a good
subject is not the proof point, its reduct is good with the same denotation. -/
def WhnfSound (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ a b x, SemWorld W R → FrameSat W R Δ θ → Good W R Δ θ a →
    ValDenotes W R Δ θ a x → x ≠ pt → WhnfD W Δ a b →
    Good W R Δ θ b ∧ ValDenotes W R Δ θ b x

/-- **Conversion**, con-leche's `DefEqSem`: two graded values with satisfied
leaves the kernel identifies have equal denotations unless one of them is the
proof point. -/
def ConvSound (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ a b x y, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ a → LeafSat W R Δ θ b →
    ValGraded W R Δ θ a → ValGraded W R Δ θ b → ValDenotes W R Δ θ a x →
    ValDenotes W R Δ θ b y → ConvD W Δ a b → x ≠ pt → y ≠ pt → x = y

/-- The evidence that an instantiation is checked and domain-compatible: the
binder is a checked Π (`PiChecked`) and the argument is ready at its domain. -/
def InstCompatible (W : World) (Δ : Ctx) : CVal → CVal → Prop
  | .pi d σ b, a => PiChecked W Δ [] (.pi d σ b) (.term σ d) ∧ ReadyVal W Δ a ⟨.term σ d, []⟩
  | .lamType d σ b, a => PiChecked W Δ [] (.lamType d σ b) (.code d) ∧
      ReadyVal W Δ a ⟨.code d, []⟩
  | _, _ => False

/-- The typed captures of a Π: its captured cells are satisfied-ready. -/
def PiCapturesSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : CVal → Prop
  | .pi _ σ _ | .lamType _ σ _ => ∀ i c, σ.cell i = some c → ∃ A, ReadySat W R Δ θ c A
  | _ => False

/-- **Typed instantiation**: instantiating a realized Π view with typed
captures by a checked, domain-compatible argument in its domain yields a type whose view means the
view's fibre at the argument. The views themselves may differ: a variable
fibre is an atom while the instantiated type may be a Π
(`SemanticCases.inst_views_differ`). -/
def InstSound (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ p a τ code D B x T, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ p →
    LeafSat W R Δ θ a → TypeRealizes W Δ R θ p (.pi code D B) → ValDenotes W R Δ θ a x →
    x ∈ˢ D → PiCapturesSat W R Δ θ p → InstCompatible W Δ p a → InstD W Δ p a τ → TypeRealizes W Δ R θ τ T →
    T.meaning = (B x).meaning

/-- **Directional view refinement** for infer-only transport: under the
premises of `InstSound`, whatever satisfies the fibre's view hereditarily
satisfies the instantiated type's view. -/
def InstRefines (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ p a τ code D B x T, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ p →
    LeafSat W R Δ θ a → TypeRealizes W Δ R θ p (.pi code D B) → ValDenotes W R Δ θ a x →
    x ∈ˢ D → PiCapturesSat W R Δ θ p → InstCompatible W Δ p a → InstD W Δ p a τ → TypeRealizes W Δ R θ τ T →
    ∀ y, IORel (B x) y → IORel T y

/-- **Realization meets denotation**: a type view's meaning is every
denotation of its code, for a ready, graded type code with satisfied leaves. -/
def RealizesDenote (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ τ T y, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ τ → ValGraded W R Δ θ τ →
    ReadyTypeSat W R Δ θ τ → TypeRealizes W Δ R θ τ T → ValDenotes W R Δ θ τ y → T.meaning = y

/-- **Ready types have views**: a satisfied, graded type ready at a sort, with
satisfied leaves, realizes some type view. Full-grade result realization
(`RealizeFull`) is its instance at inferred types. -/
def ReadyRealizes (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ τ, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ τ → ValGraded W R Δ θ τ →
    ReadyTypeSat W R Δ θ τ → ∃ T, TypeRealizes W Δ R θ τ T

/-- **The views of a ready type are graded.** -/
def ReadyViewsGraded (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ τ T, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ τ → ReadyTypeSat W R Δ θ τ →
    TypeRealizes W Δ R θ τ T → T.Graded

/-- **Ready Π types have ready parts**: the domain of a Π type ready at a sort,
and its body under a fresh variable of the domain, evaluate to types ready at
sorts; a lambda's type's domain and inferred body likewise. The parts'
instantiations are the Π's, the body's extended only by entries whose value is
the binder variable, so satisfaction propagates. The provenance rules owe this
where they construct Π types. -/
def ReadyPiParts (W : World) : Prop :=
  (∀ Δ d σ b u ι, ReadyVal W Δ (.pi d σ b) ⟨.code (.sort u), ι⟩ →
    ∀ dc, EvalD W Δ σ d dc → (∃ u', ReadyVal W Δ dc ⟨.code (.sort u'), ι⟩) ∧
      ∀ k β, σ.Fresh k → dc.Fresh k → EvalD W Δ (σ.push (.rigidVar k dc)) b β →
        ∃ u' ι', ReadyVal W Δ β ⟨.code (.sort u'), ι'⟩ ∧
          ∀ e ∈ ι', e ∈ ι ∨ e.val = .rigidVar k dc) ∧
  ∀ Δ D σ b u ι, ReadyVal W Δ (.lamType D σ b) ⟨.code (.sort u), ι⟩ →
    (∃ u', ReadyVal W Δ D ⟨.code (.sort u'), ι⟩) ∧
    ∀ k β, σ.Fresh k → D.Fresh k → InferD W Δ .io (σ.push (.rigidVar k D)) b β →
      ∃ u' ι', ReadyVal W Δ β ⟨.code (.sort u'), ι'⟩ ∧ ∀ e ∈ ι', e ∈ ι ∨ e.val = .rigidVar k D

/-- **Evaluation and inference keep leaves satisfied**: the value and
infer-only type of a term whose mentioned cells have satisfied leaves, in a
satisfied frame, have satisfied leaves. Their heads are the cells', the frame
locals' and constants'. Cells the term does not mention may be anything
(`EvalObstruction.not_leafSatPreserved`). -/
def LeafSatPreserved (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ σ e, FrameSat W R Δ θ → (∀ i c, Mentions W e i → σ.cell i = some c → LeafSat W R Δ θ c) →
    (∀ v, EvalD W Δ σ e v → LeafSat W R Δ θ v) ∧
      ∀ τ, InferD W Δ .io σ e τ → LeafSat W R Δ θ τ

/-- **Fresh variables are invisible**: in a frame whose local types mention no
rigid variable, binding a rigid variable a code is fresh for changes none of its denotations, realizations, grading or leaf
satisfaction. -/
def FreshInvariant (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ k d x a, (∀ i l, Δ.locals i = some l → l.ty.Below 0) → a.Fresh k →
    (∀ y, ValDenotes W R Δ θ a y ↔ ValDenotes W R Δ (θ.bind k d x) a y) ∧
    (∀ T, TypeRealizes W Δ R θ a T ↔ TypeRealizes W Δ R (θ.bind k d x) a T) ∧
    (ValGraded W R Δ θ a ↔ ValGraded W R Δ (θ.bind k d x) a) ∧
    (LeafSat W R Δ θ a ↔ LeafSat W R Δ (θ.bind k d x) a)

/-- **Binder extension of satisfaction**: binding a variable fresh for the
frame's local types to a member of the meaning of its domain's every view keeps
the frame
satisfied, and the variable itself is a satisfied, graded capture with its
domain as its type. -/
def BinderSat (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ k d x, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ d → d.Fresh k →
    (∀ i l, Δ.locals i = some l → l.ty.Fresh k) →
    (∀ D, TypeRealizes W Δ R θ d D → x ∈ˢ D.meaning) →
    FrameSat W R Δ (θ.bind k d x) ∧ LeafSat W R Δ (θ.bind k d x) (.rigidVar k d) ∧
      ∀ g : Grade, ∃ c : CaptureCert W Δ R (θ.bind k d x) (.rigidVar k d),
        g = .full → IOMem c.shape c.meaning

/-- **Universe levels**: a type of level `u` belongs to the universe at `u`. -/
def LevelSound (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ T u S, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ T → Derives W Δ (.level T u) →
    TypeRealizes W Δ R θ T S → S.Graded → S.meaning ∈ˢ univ (u θ.φ)

/-- **The proposition test**: a type the kernel finds to be a proposition is one. -/
def IsPropSound (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ T S, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ T →
    Derives W Δ (.isProp T true) → TypeRealizes W Δ R θ T S → S.Graded → S.meaning ∈ˢ univ 0

/-- **Projection typing**, at grade `g`: the projection of a typed structure
value realizes the projected field's type. -/
def ProjTypeSound (W : World) (R : Reading V) (g : Grade) : Prop :=
  ∀ Δ θ s st n i τ x Ts T, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ s →
    LeafSat W R Δ θ st → ProjTypeD W Δ g s st n i τ →
    ValDenotes W R Δ θ s x → TypeRealizes W Δ R θ st Ts → IOMem Ts x →
    TypeRealizes W Δ R θ τ T → R.ProjAt n i → (g = .full → IOMem T (field (i + 1) x)) ∧
      IORel T (field (i + 1) x)

/-- **The fundamental theorem**, proved by one structural induction: evaluation,
the typed fundamental lemma, realization existence and meaning, the readiness
of ready terms' denotations and of Π types' parts, and weak head reduction,
given conversion soundness. -/
def Fundamental (W : World) (R : Reading V) : Prop :=
  ConvSound W R → EvalSound W R ∧ ReadySound W R ∧ RealizesDenote W R ∧ ReadyRealizes W R ∧
    ReadyWellDenoted W R ∧ ReadyPiParts W ∧ WhnfSound W R

end Kernel.Proof.Nbe
