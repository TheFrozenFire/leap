import Proof.Spec.History
import Proof.Nbe.SemanticReading
import Proof.Native.PackageReading
import Proof.Native.CertificateReading
import ConLeche.Model.Inductives.BlockRep

open Aeneas Aeneas.Std Result
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

open Model Semantics Verify ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

/-- Every structural constant occurrence is clean, including projection names,
annotations and the recursive constructor expansion of literals. -/
def ExprClean (history : Spec.DeclHistory) (e : Expr) : Prop :=
  ∀ n, Spec.ExprUses e n → Spec.Clean history n

/-- Every constant in an expression is installed and reachable from the
checked declaration through original or installed declaration dependencies. -/
def ExprDependencies (history : Spec.DeclHistory) (root : Name) (e : Expr) : Prop :=
  ∀ n, Spec.ExprUses e n → Spec.Installed history n ∧ Spec.DependsOn history root n

/-- Dependency closure is the bridge from checked-declaration provenance to
clean semantic inputs. Expression support includes all literal expansions. -/
theorem ExprDependencies.clean {history root e} (h : ExprDependencies history root e)
    (hc : Spec.Clean history root) : ExprClean history e :=
  fun n hn => hc.dependency (h n hn).1 (h n hn).2

/-- Original declaration syntax contributes a direct dependency. -/
theorem original_dependency {history root n d} (hd : d ∈ Spec.DeclHistory.originals history)
    (hn : d.name = root) (hu : Spec.SourceDeclUses d n) : Spec.DependsOn history root n :=
  .step (Or.inl ⟨d, hd, hn, hu⟩) .refl

/-- Installed syntax contributes a direct dependency, including definition
values, generated recursor right-hand sides and mutual-package metadata. -/
theorem installed_dependency {history root n d} (hd : d ∈ Spec.DeclHistory.installed history)
    (hn : d.declaration.name = root) (hu : Spec.SourceDeclUses d.declaration n) :
    Spec.DependsOn history root n :=
  .step (Or.inr ⟨d, hd, hn, hu⟩) .refl

/-- Reading another declaration's syntax after delta/iota unfolding preserves
reachability from the checked root. -/
theorem dependencies_unfold {history root owner n d}
    (path : Spec.DependsOn history root owner)
    (hd : d ∈ Spec.DeclHistory.installed history) (hn : d.declaration.name = owner)
    (hu : Spec.SourceDeclUses d.declaration n) : Spec.DependsOn history root n :=
  path.trans (installed_dependency hd hn hu)

/-- The clean-gated constant-membership field of the semantic world. The clean
premise is about the structural name read by the same semantic reading. -/
def CleanConstTyped (history : Spec.DeclHistory) (W : Nbe.World) (R : Nbe.Reading V) : Prop :=
  ∀ n d (us : List Nbe.Lvl) φ C T, W.decl n = some d →
    (∃ nm, Spec.CNameReads R.env n nm ∧ Spec.Clean history nm) →
    d.params.length = us.length → R.ConstDen n us φ C →
    Nbe.TermDen R (Nbe.substOf d.params us φ) (fun _ => pt) (fun _ => pt) d.ty T → C ∈ˢ T

/-- The structural pin law licensed by successful native authorization. Only
members of the matched defining package are pinned; universe binders compare
positionally through `BoundReadingEq`. -/
def AuthorizedBasisPinned (t : term.Terms) (env : env.Environment) (image : Env)
    (pins : ∀ version, Native.VersionReading version) : Prop :=
  ∀ handle, native.authorized t env handle = ok true →
    ∃ version text root ids,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.names
        (UScalar.cast .Usize handle) = ok text ∧
      Reader.displayLookup (pins version).reference.input.env text = ok (some root) ∧ root ∈ ids ∧
      Native.CheckedPackage t env (pins version).reference ids ∧
      Native.PackageReading image (pins version).image
        (Native.packageNames (pins version).reference (pins version).image ids) ∧
      (∀ n ∈ ids, ∃ nm ∈ Native.packageNames (pins version).reference (pins version).image ids,
        Spec.CNameReads (pins version).reference.input.env n nm)

/-- The actual authorization code supplies conditional structural pins. No
membership or shape statement is made for an unauthorized declaration. -/
theorem authorizedBasisPinned {t env image}
    (hr : Spec.EnvironmentReads t env image) (hw : Spec.LookupCoherent t env image)
    (pins : ∀ version, Native.VersionReading version)
    (hi : ∀ version a b nm, Spec.CNameReads (pins version).reference.input.env a nm →
      Spec.CNameReads (pins version).reference.input.env b nm → a = b) :
    AuthorizedBasisPinned t env image pins :=
  fun _ h => Native.authorized_package_reading h hr hw pins hi

/-- The constructor reading uses only an explicit leaf assignment, not a
whole-image model with unconditional reserved-name pins. -/
structure CtorReading {env : Env} (acval : Name → (Name → Nat) → ConLeche.Term.Term) (T : Name) (lps : List Name)
    (cvC : ConstantVal) (nP nF nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (idxArgs : List Expr)
    (ds : (Name → Nat) → List Term) (Es : (Name → Nat) → List Term)
    (srcs : List (Option Nat)) : Prop where
  resid : ∃ (cbs : List Expr) (es : List Expr),
    cvC.type.stripPis (nP + nF)
      = some (cbs, Expr.mkAppN (.const T (lps.map .param)) (ConLeche.structPsAt nF nP ++ es)) ∧
    es.length = nIdx
  read : ∀ ψ : Name → Nat, denote acval env ψ 0 cvC.type
    = some (mkPisAV (ds ψ) ((ConLeche.Term.Term.mkAppN (acval T ψ) (Model.paramBvars nP nF ++ Es ψ))))
  len : ∀ ψ : Name → Nat, (ds ψ).length = nP + nF
  lenE : ∀ ψ : Name → Nat, (Es ψ).length = nIdx
  idxLen : idxArgs.length = nIdx
  idxRead : ∀ ψ : Name → Nat, DenoteSpine acval env ψ (nP + nF) idxArgs (Es ψ)
  okTy : ∀ (ψ : Name → Nat) (ρ : Nat → V),
    WellDenotedTy V ρ (mkPisAV (ds ψ) ((ConLeche.Term.Term.mkAppN (acval T ψ) (Model.paramBvars nP nF ++ Es ψ))))
  below : ∀ ψ : Name → Nat, DomsBelow 0 (ds ψ)
  belowE : ∀ ψ : Name → Nat, ∀ E ∈ Es ψ, Term.bvarsBelow (nP + nF) E
  params : ∀ ψ₁ ψ₂ : Name → Nat, (∀ q ∈ cvC.levelParams, ψ₁ q = ψ₂ q) →
    ds ψ₁ = ds ψ₂ ∧ Es ψ₁ = Es ψ₂
  srcLen : srcs.length = nF
  srcBnd : ∀ s ∈ srcs, ∀ l, s = some l → l < nIdx
  srcIdx : ∀ j l, srcs[j]? = some (some l) → ∀ ψ : Name → Nat,
    (Es ψ)[l]? = some (Term.bvar (nF - 1 - j))
  srcProp : large = true → ∀ ψ : Name → Nat, resSort.eval ψ = 0 → ∀ ρ : Nat → V,
    Sat V (((ds ψ).take nP)).reverse ρ →
    FieldsBoundSrc ρ (((ds ψ).drop nP)) srcs

/-- Opened constructor fields and residual, with the same explicit leaves. -/
structure BlockCtorReading {env : Env} (acval : Name → (Name → Nat) → ConLeche.Term.Term) (T : Name)
    (lps : List Name) (cvC : ConstantVal) (nP nF nIdx : Nat) (resSort : Level)
    (isProp large : Bool) (idxArgs : List Expr)
    (ds : (Name → Nat) → List Term) (Es : (Name → Nat) → List Term)
    (srcs : List (Option Nat)) (fvsP xFvs : List Expr) (xrest : Expr) : Prop
    extends CtorReading (V := V) (env := env) acval T lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs where
  opens : ∃ crest, openPisAtFvars nP cvC.type 0 = some (fvsP, crest) ∧
    openPisAtFvars nF crest nP = some (xFvs, xrest)
  xLen : xFvs.length = nF
  pLen : fvsP.length = nP
  xIdx : ∀ k x, xFvs[k]? = some x → ∃ ty, x = Expr.fvar (nP + k) ty
  pIdx : ∀ k x, fvsP[k]? = some x → ∃ ty, x = Expr.fvar k ty
  idxEq : idxArgs = xrest.getAppArgs.drop nP
  domRead : ∀ ψ i x, xFvs[i]? = some x →
    denote acval env ψ (nP + i) x.fvarTypeD = some ((ds ψ).getD (nP + i) default)
  /-- the opened residual is the member at the parameter variables and the
  index arguments (the result the hole reading abstracts) -/
  resShape : xrest = Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs)


/-- A block is keyed by the actual declaration skeleton and constructor
readings. Evaluator metadata may be enriched without requiring global pins. -/
structure BlockDeclarationKey {image checked : Env}
    (acval : Name → (Name → Nat) → ConLeche.Term.Term) (data : Model.BlockData V) : Prop where
  members : data.k = data.memberNames.length
  formers : ∀ i, i < data.k → ∃ cv caps,
    image.find? (data.memberName i) = some (.indInfo cv caps) ∧
    caps.all = data.memberNames ∧ caps.nparams = data.nP ∧
    (data.ctorsM i).map (fun ctor => ctor.1.name) = caps.ctors ∧
    (∃ domains, cv.type.stripPis (data.nP + data.nIdxAt i) = some (domains, .sort data.resSort)) ∧
    ∀ φ, Verify.denote acval checked φ 0 cv.type =
      some (Semantics.mkPisAV (data.ppsM i φ) (.sort (data.w φ)))
  constructors : ∀ i, i < data.N → ∀ j (ctor : ConstantVal × Nat), (data.ctorsM i)[j]? = some ctor →
    checked.find? ctor.1.name = some (.ctorInfo ctor.1 data.nP ctor.2) ∧
    BlockCtorReading (V := V) (env := checked) acval (data.memberName i) ctor.1.levelParams ctor.1
      data.nP ctor.2 (data.nIdxAt i) data.resSort data.isProp data.large
      (data.idxF i j) (data.dsF i j) (data.esF i j) (data.srcsF i j)
      (data.fvsPF i j) (data.xFvsF i j) (data.xrestF i j)

/-- The eleven least-fixed-point block laws over the constructed valuation.
Only the leaf/constructor equations mention that valuation; no global
reserved-name pin or membership law for unclean constants is assumed. -/
structure BlockModelAtValuation (cval : Name → (Name → Nat) → V) (names : List Name) (d : BlockData V) : Prop where
  /-- the data's members are the block's -/
  names : d.memberNames = names
  /-- at every parameter frame every component's index telescope is graded -/
  idxOk : ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
    ∀ c, c < d.N → IdxOk (d.uM c ψ) ρp (d.IdsM c ψ)
  /-- **`Φ` maps the tuple space** over the components' index-tuple sets
  into itself -/
  maps : ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
    MapsTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)
  /-- **the hole fit is accessible**, with a bound of the level at a
  `Type`-valued block (task #327) -/
  fitAcc : ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
    ∃ A, (d.w ψ ≠ 0 → A ∈ˢ (tg (d.w ψ) : V)) ∧ d.toLfp.FitAcc ψ ρp A
  /-- **the container functor**: component `c`'s fibre at `(X, t)` is
  the set of injections of the spines fitting one of component `c`'s
  constructors' fields WITH HOLES at the hole frame of `X` (charter
  item 2) -/
  fibre : ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
    ∀ X, InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X → ∀ c, c < d.N →
    ∀ t, t ∈ˢ d.idx ψ ρp c → ∀ x,
      x ∈ˢ app (d.Φ ψ ρp X c) t ↔ ∃ j fs, d.toLfp.HFits ψ ρp X t c j fs ∧ x = d.inj ψ c j fs
  /-- **the leaf**: a MEMBER's former at fitting parameters and its own
  indices is the least pre-fixed TUPLE's component at the index tuple -/
  leaf : ∀ mm, mm < d.k → ∀ (ψ : Name → Nat) (ρ : Nat → V) (args is : List V),
    SpineFit ρ (d.params ψ) args → SpineFit (consList args ρ) (d.IdsM mm ψ) is →
    (args ++ is).foldl app (cval (d.memberName mm) ψ)
      = app (lfpTuple (d.w ψ) d.N (d.idx ψ (consList args ρ)) (d.Φ ψ (consList args ρ)) mm)
          (d.tup ψ mm is)
  /-- **the constructors**: component `c`'s constructor `j` at fitting
  parameters and fields is its injection -/
  ctor : ∀ c, c < d.N → ∀ j cA, (d.ctorsM c)[j]? = some cA →
    ∀ (ψ : Name → Nat) (ρ : Nat → V) (args fs : List V),
      SpineFit ρ (d.params ψ) args → SpineFit (consList args ρ) ((d.Fss c ψ).getD j []) fs →
      (args ++ fs).foldl app (cval cA.1.name ψ) = d.inj ψ c j fs
  /-- **the constructors' RESULT index fit**: at a fitting parameter
  frame, a field spine fitting the constructor's own field domains
  carries the constructor's result index readings into the COMPONENT's
  own index telescope.  This is a consequence of the constructor's
  TYPING — its type ends in `T p⃗ e⃗`, inferred at the opened
  telescope, so the arguments `e⃗` were certified against the
  member's index binders. -/
  resIdxFit : ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
    ∀ c, c < d.N → ∀ j, j < (d.ctorsM c).length →
    ∀ fs : List V, SpineFit ρp ((d.Fss c ψ).getD j []) fs →
    SpineFit ρp (d.IdsM c ψ) (((d.Ess c ψ).getD j []).map (interp V (consList fs ρp)))
  /-- **the carrier's fit is the STORED fit**: at the least tuple, a
  spine hole-fits a constructor exactly when it fits the constructor's
  stored field readings and its result index readings are the index
  tuple's components (the override law: a field with holes read where
  every hole holds its member's carrier is the stored field) -/
  carrier : ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
    ∀ c, c < d.N → ∀ t, t ∈ˢ d.idx ψ ρp c → ∀ (j : Nat) (fs : List V),
      d.toLfp.HFits ψ ρp (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)) t c j fs ↔
        d.StoredFit ψ ρp t c j fs
  /-- at a `Prop`-valued block every injection is the point -/
  mkZero : ∀ ψ : Name → Nat, d.w ψ = 0 → ∀ c j fs, d.inj ψ c j fs = pt
  /-- at a `Type`-valued block a component's injections are injective
  across its constructors and spines of the constructors' lengths -/
  mkInj : ∀ ψ : Name → Nat, d.w ψ ≠ 0 → ∀ c, c < d.N → ∀ j fs j' fs',
    j < (d.ctorsM c).length → j' < (d.ctorsM c).length →
    fs.length = ((d.Fss c ψ).getD j []).length → fs'.length = ((d.Fss c ψ).getD j' []).length →
    d.inj ψ c j fs = d.inj ψ c j' fs' → j = j' ∧ fs = fs'


/-- The installed clean blocks, independent of native authorization. The
leaf assignment is closed and agrees with the public valuation at every
frame. Conditional native pinning is a separate authorization theorem. -/
structure InstalledInductiveModel (image : Env) (clean : Name → Prop)
    (cval : Name → (Name → Nat) → V) where
  checked : Env
  enrichment : Native.CertificateEnrichment image checked
  acval : Name → (Name → Nat) → ConLeche.Term.Term
  closed : ∀ n φ, ConLeche.Term.Term.bvarsBelow 0 (acval n φ)
  agrees : ∀ n φ ρ, cval n φ = Semantics.interp V ρ (acval n φ)
  lfpBlocks : List (Model.LfpDatum V)
  coverage : ∀ n cv caps, image.find? n = some (.indInfo cv caps) → clean n →
    ∃ data : Model.BlockData V, data.toLfp ∈ lfpBlocks ∧
      n ∈ data.memberNames ∧ data.memberNames = caps.all ∧
      BlockDeclarationKey (image := image) (checked := checked) acval data ∧
      BlockModelAtValuation cval data.memberNames data

/-- A full con-leche block model exports all generic block laws when its
interpreted leaves agree with the chosen valuation at every frame. -/
theorem blockModelAtValuation_of {env : Env} {m : Model.EnvModel V env}
    {names : List Name} {data : Model.BlockData V} {cval : Name → (Name → Nat) → V}
    (block : Model.BlockModelAt m names data)
    (agrees : ∀ n φ ρ, cval n φ = Semantics.interp V ρ (m.acval n φ)) :
    BlockModelAtValuation cval names data where
  names := block.names
  idxOk := block.idxOk
  maps := block.maps
  fitAcc := block.fitAcc
  fibre := block.fibre
  leaf mm hm ψ ρ args indices ha hi := by
    rw [agrees (data.memberName mm) ψ ρ]
    exact block.leaf mm hm ψ ρ args indices ha hi
  ctor c hc j ctor hj ψ ρ args fields ha hf := by
    rw [agrees ctor.1.name ψ ρ]
    exact block.ctor c hc j ctor hj ψ ρ args fields ha hf
  resIdxFit := block.resIdxFit
  carrier := block.carrier
  mkZero := block.mkZero
  mkInj := block.mkInj

end Kernel.Proof.ModelConstruction
