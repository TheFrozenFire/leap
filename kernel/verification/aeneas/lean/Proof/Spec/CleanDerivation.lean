import Proof.Spec.CleanModelInterface

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v}

/-- Objects whose structural constant support matters to a semantic derivation.
A captured environment, local's stored value and a closure's suspended syntax
are included even when they are not the root expression. -/
inductive Subject where
  | expr (e : Expr)
  | term (e : U32)
  | name (n : U32)
  | value (v : CVal)
  | head (h : CHead)
  | elim (e : CElim)
  | capture (σ : CEnv)
  | local (l : LocalCode)
  | frame (Δ : Ctx)
  | form (J : Form)

/-- Immediate semantic subjects of a judgment. Literal constructors contribute
their full expression support through `Spec.ExprUses`. -/
def formSubjects : Form → List Subject
  | .eval σ e v => [.capture σ] ++ [.term e] ++ [.value v]
  | .apply f a r => [.value f] ++ [.value a] ++ [.value r]
  | .applyElims f es r => [.value f] ++ es.map Subject.elim ++ [.value r]
  | .project s n _ r => [.value s] ++ [.name n] ++ [.value r]
  | .strList _ chars r => [.value r] ++ [.expr (.lit (.strVal (String.ofList chars)))]
  | .strCtor s r => [.value s] ++ [.value r]
  | .stringType _ s τ => [.value s] ++ [.value τ]
  | .asNat v _ => [.value v]
  | .whnf v r => [.value v] ++ [.value r]
  | .step v r => [.value v] ++ [.value r]
  | .iotaK _ induct _ m m' => [.name induct] ++ [.value m] ++ [.value m']
  | .iotaEta induct m m' => [.name induct] ++ [.value m] ++ [.value m']
  | .iotaLit m m' => [.value m] ++ [.value m']
  | .iotaCheck _ n _ pre m => [.name n] ++ pre.map Subject.value ++ [.value m]
  | .quotCheck n _ pre m => [.name n] ++ pre.map Subject.value ++ [.value m]
  | .kCtor induct _ m c => [.name induct] ++ [.value m] ++ [.value c]
  | .structEta induct m r => [.name induct] ++ [.value m] ++ [.value r]
  | .etaProp ty induct _ targs => [.value ty] ++ [.name induct] ++ targs.map Subject.value
  | .etaFields m induct _ _ acc r => [.value m] ++ [.name induct] ++ [.value acc] ++ [.value r]
  | .proofOnly induct _ targs => [.name induct] ++ targs.map Subject.value
  | .fieldsProofs T => [.value T]
  | .instMany T args R => [.value T] ++ args.map Subject.value ++ [.value R]
  | .majorPremise n _ pre D => [.name n] ++ pre.map Subject.value ++ [.value D]
  | .sameFamily actual expected => [.value actual] ++ [.value expected]
  | .convArgs xs ys => xs.map Subject.value ++ ys.map Subject.value
  | .conv x y => [.value x] ++ [.value y]
  | .lamBodies x y v bx by' => [.value x] ++ [.value y] ++ [.value v] ++ [.value bx] ++ [.value by']
  | .cong x y => [.value x] ++ [.value y]
  | .congElims xs ys => xs.map Subject.elim ++ ys.map Subject.elim
  | .spines h xs ys => [.head h] ++ xs.map Subject.elim ++ ys.map Subject.elim
  | .sigArg n _ => [.name n]
  | .teleArg T _ _ => [.value T]
  | .etaConv x y => [.value x] ++ [.value y]
  | .etaConvFields x induct _ args => [.value x] ++ [.name induct] ++ args.map Subject.value
  | .dom v D => [.value v] ++ [.value D]
  | .constType n _ T => [.name n] ++ [.value T]
  | .headTy _ h τ => [.head h] ++ [.value τ]
  | .infer _ σ e τ => [.capture σ] ++ [.term e] ++ [.value τ]
  | .vtype _ v τ => [.value v] ++ [.value τ]
  | .inst p a τ => [.value p] ++ [.value a] ++ [.value τ]
  | .spine _ c T es τ => [.value c] ++ [.value T] ++ es.map Subject.elim ++ [.value τ]
  | .level T _ => [.value T]
  | .isProp T _ => [.value T]
  | .propGuard _ D => [.value D]
  | .projProp _ st _ => [.value st]
  | .projType _ s st n _ τ => [.value s] ++ [.value st] ++ [.name n] ++ [.value τ]
  | .projFields s n _ _ _ T R => [.value s] ++ [.name n] ++ [.value T] ++ [.value R]

/-- One layer of a code, captured environment or checking frame. -/
def subjectChildren : Subject → List Subject
  | .value (.neutral h es) => .head h :: es.map Subject.elim
  | .value (.lam d σ b) | .value (.pi d σ b) => [.term d, .capture σ, .term b]
  | .value (.lamType d σ b) => [.value d, .capture σ, .term b]
  | .value (.nat n) => [.expr (.lit (.natVal n))]
  | .value (.str e) => [.term e]
  | .head (.rigid _ ty) => [.value ty]
  | .head (.loc _ _ ty val) => .value ty :: val.toList.map Subject.term
  | .head (.const n _ _) => [.name n]
  | .elim (.app a) => [.value a]
  | .elim (.proj n _) => [.name n]
  | .capture (.mk _ cells) => cells.flatMap (fun cell => cell.toList.map Subject.value)
  | .local l => .value l.ty :: l.value.toList.map Subject.term
  | .frame Δ => Δ.termLocals.flatMap (fun pair => .term pair.1 :: pair.2.toList.map Subject.term)
  | .form J => formSubjects J
  | _ => []

/-- Constant support of every subject read along a derivation, including local
types, closure captures, projection names, and recursive literal expansion. -/
inductive SubjectUses (R : Reading V) : Subject → Name → Prop
  | expr {e n} : Spec.ExprUses e n → SubjectUses R (.expr e) n
  | term {e E n} : Spec.ExprReads R.t R.env R.locals e E →
      Spec.ExprUses E n → SubjectUses R (.term e) n
  | name {id n} : Spec.CNameReads R.env id n → SubjectUses R (.name id) n
  | child {parent child n} : child ∈ subjectChildren parent →
      SubjectUses R child n → SubjectUses R parent n
  | local {Δ i l n} : Δ.locals i = some l → SubjectUses R (.local l) n →
      SubjectUses R (.frame Δ) n

/-- Every structural constant of a semantic subject satisfies `allowed`. -/
def Supported (R : Reading V) (allowed : Name → Prop) (subject : Subject) : Prop :=
  ∀ n, SubjectUses R subject n → allowed n

/-- Support is monotone in the permitted names. -/
theorem Supported.mono {R : Reading V} {a b : Name → Prop} {subject}
    (h : Supported R a subject) (hab : ∀ n, a n → b n) : Supported R b subject :=
  fun n hn => hab n (h n hn)

/-- The evaluator judgments with constant support recorded at every rule,
including every intermediate result and every recursive checking scope.
Forgetting the two support premises recovers exactly `Nbe.Derives`.
Semantic soundness is relative to this judgment with `allowed = Clean history`;
checked-declaration provenance uses installed dependencies of the checked root. -/
inductive ScopedDerives (W : World) (Rd : Reading V) (allowed : Name → Prop) : Ctx → Form → Prop
  | bound {Δ σ e i v} : W.node e = some (.Bound i) → σ.cell i.val = some v →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e v)) →
      ScopedDerives W Rd allowed Δ (.eval σ e v)
  | free {Δ σ e i l} : W.node e = some (.Free i) → Δ.locals i.val = some l →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e (l.code i.val))) →
      ScopedDerives W Rd allowed Δ (.eval σ e (l.code i.val))
  | sort {Δ σ e j u v} : W.node e = some (.Sort j) → W.level j = some u →
      v = .sort (u.under σ) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e v)) →
      ScopedDerives W Rd allowed Δ (.eval σ e v)
  | const {Δ σ e n us ls c v} : W.node e = some (.Const n us) → W.args us = some ls →
      W.ClassFits n c → v = .neutral (.const n (ls.map (·.under σ)) c) [] →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e v)) →
      ScopedDerives W Rd allowed Δ (.eval σ e v)
  | nat {Δ σ e b k} : W.node e = some (.Nat b) → Spec.NatReads (alloc.sync.Arc.deref b) k →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e (.nat k))) →
      ScopedDerives W Rd allowed Δ (.eval σ e (.nat k))
  | str {Δ σ e s} : W.node e = some (.Str s) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e (.str e))) →
      ScopedDerives W Rd allowed Δ (.eval σ e (.str e))
  | lam {Δ σ σ' e d b} : W.node e = some (.Lam d b) → Agree W e σ σ' →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e (.lam d σ' b))) →
      ScopedDerives W Rd allowed Δ (.eval σ e (.lam d σ' b))
  | pi {Δ σ σ' e d b} : W.node e = some (.Pi d b) → Agree W e σ σ' →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e (.pi d σ' b))) →
      ScopedDerives W Rd allowed Δ (.eval σ e (.pi d σ' b))
  | app {Δ σ e f a F A R} : W.node e = some (.App f a) → ScopedDerives W Rd allowed Δ (.eval σ f F) →
      ScopedDerives W Rd allowed Δ (.eval σ a A) → ScopedDerives W Rd allowed Δ (.apply F A R) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e R)) →
      ScopedDerives W Rd allowed Δ (.eval σ e R)
  | letE {Δ σ e t v b x r} : W.node e = some (.Let t v b) → ScopedDerives W Rd allowed Δ (.eval σ v x) →
      ScopedDerives W Rd allowed Δ (.eval (σ.push x) b r) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e r)) →
      ScopedDerives W Rd allowed Δ (.eval σ e r)
  | proj {Δ σ e n i s S R} : W.node e = some (.Proj n i s) → ScopedDerives W Rd allowed Δ (.eval σ s S) →
      ScopedDerives W Rd allowed Δ (.project S n i.val R) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.eval σ e R)) →
      ScopedDerives W Rd allowed Δ (.eval σ e R)
  | beta {Δ d σ b a r} : ScopedDerives W Rd allowed Δ (.eval (σ.push a) b r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.apply (.lam d σ b) a r)) →
      ScopedDerives W Rd allowed Δ (.apply (.lam d σ b) a r)
  | succLit {Δ n us k} : W.known.nat_succ = some n →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.apply (.neutral (.const n us .Constructor) []) (.nat k) (.nat (k + 1)))) →
      ScopedDerives W Rd allowed Δ (.apply (.neutral (.const n us .Constructor) []) (.nat k) (.nat (k + 1)))
  | neutralApp {Δ h es a} : ¬ SuccLit W h es a →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.apply (.neutral h es) a (.neutral h (es ++ [.app a])))) →
      ScopedDerives W Rd allowed Δ (.apply (.neutral h es) a (.neutral h (es ++ [.app a])))
  | elimsNil {Δ f} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.applyElims f [] f)) →
      ScopedDerives W Rd allowed Δ (.applyElims f [] f)
  | elimsApp {Δ f a f' es r} : ScopedDerives W Rd allowed Δ (.apply f a f') → ScopedDerives W Rd allowed Δ (.applyElims f' es r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.applyElims f (.app a :: es) r)) →
      ScopedDerives W Rd allowed Δ (.applyElims f (.app a :: es) r)
  | elimsProjRed {Δ f f' n i g es r} : Reducible f → ScopedDerives W Rd allowed Δ (.whnf f f') →
      ScopedDerives W Rd allowed Δ (.project f' n i g) → ScopedDerives W Rd allowed Δ (.applyElims g es r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.applyElims f (.proj n i :: es) r)) →
      ScopedDerives W Rd allowed Δ (.applyElims f (.proj n i :: es) r)
  | elimsProj {Δ f n i g es r} : ¬ Reducible f → ScopedDerives W Rd allowed Δ (.project f n i g) →
      ScopedDerives W Rd allowed Δ (.applyElims g es r) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.applyElims f (.proj n i :: es) r)) →
      ScopedDerives W Rd allowed Δ (.applyElims f (.proj n i :: es) r)
  | ctorProj {Δ c us es n i d p f r} : W.decl c = some d → d.kind = .Constructor n p f →
      NoProj es → es[p.val + i]? = some (.app r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.project (.neutral (.const c us .Constructor) es) n i r)) →
      ScopedDerives W Rd allowed Δ (.project (.neutral (.const c us .Constructor) es) n i r)
  | neutralProj {Δ h es n i} : ProjStuck W h es n i →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i])))) →
      ScopedDerives W Rd allowed Δ (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i])))
  | strProj {Δ e c c' n i r} : ScopedDerives W Rd allowed Δ (.strCtor (.str e) c) → ScopedDerives W Rd allowed Δ (.whnf c c') →
      ScopedDerives W Rd allowed Δ (.project c' n i r) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.project (.str e) n i r)) →
      ScopedDerives W Rd allowed Δ (.project (.str e) n i r)
  | strNil {Δ check ch ni co cn ol chC niC r T} : W.Known W.known.char_ ch →
      W.Known W.known.list_nil ni → W.Known W.known.list_cons co →
      W.Known W.known.char_of_nat cn → W.Known W.known.string_of_list ol →
      W.Named ch [] chC → W.Named ni [Lvl.zero] niC → ScopedDerives W Rd allowed Δ (.apply niC chC r) →
      (check = true → ScopedDerives W Rd allowed Δ (.vtype .full r T)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.strList check [] r)) →
      ScopedDerives W Rd allowed Δ (.strList check [] r)
  | strCons {Δ check c cs ch co cn chC coC cnC L C1 Ch P r T} : ScopedDerives W Rd allowed Δ (.strList check cs L) →
      W.Known W.known.char_ ch → W.Known W.known.list_cons co → W.Known W.known.char_of_nat cn →
      W.Named ch [] chC → W.Named co [Lvl.zero] coC → W.Named cn [] cnC →
      ScopedDerives W Rd allowed Δ (.apply coC chC C1) → ScopedDerives W Rd allowed Δ (.apply cnC (.nat c.toNat) Ch) →
      ScopedDerives W Rd allowed Δ (.apply C1 Ch P) → ScopedDerives W Rd allowed Δ (.apply P L r) →
      (check = true → ScopedDerives W Rd allowed Δ (.vtype .full r T)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.strList check (c :: cs) r)) →
      ScopedDerives W Rd allowed Δ (.strList check (c :: cs) r)
  | strCtor {Δ e s L ol olC r} : W.node e = some (.Str s) →
      ScopedDerives W Rd allowed Δ (.strList false (alloc.sync.Arc.deref s).toList L) →
      W.Known W.known.string_of_list ol → W.Named ol [] olC → ScopedDerives W Rd allowed Δ (.apply olC L r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.strCtor (.str e) r)) →
      ScopedDerives W Rd allowed Δ (.strCtor (.str e) r)
  | stringIO {Δ e n τ} : W.Known W.known.string n → W.Named n [] τ →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.stringType .io (.str e) τ)) →
      ScopedDerives W Rd allowed Δ (.stringType .io (.str e) τ)
  | stringFull {Δ e s n τ τ' L ol olC C A dir} : W.Known W.known.string n → W.Named n [] τ →
      W.node e = some (.Str s) → ScopedDerives W Rd allowed Δ (.strList true (alloc.sync.Arc.deref s).toList L) →
      W.Known W.known.string_of_list ol → W.Named ol [] olC → ScopedDerives W Rd allowed Δ (.apply olC L C) →
      ScopedDerives W Rd allowed Δ (.vtype .full C A) → (dir = true → ScopedDerives W Rd allowed Δ (.conv A τ')) → (dir = false → ScopedDerives W Rd allowed Δ (.conv τ' A)) → W.Named n [] τ' →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.stringType .full (.str e) τ)) →
      ScopedDerives W Rd allowed Δ (.stringType .full (.str e) τ)
  | asLit {Δ v k} : ScopedDerives W Rd allowed Δ (.whnf v (.nat k)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.asNat v k)) →
      ScopedDerives W Rd allowed Δ (.asNat v k)
  | asZero {Δ v c us} : ScopedDerives W Rd allowed Δ (.whnf v (.neutral (.const c us .Constructor) [])) →
      W.known.nat_zero = some c → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.asNat v 0)) →
      ScopedDerives W Rd allowed Δ (.asNat v 0)
  | asSucc {Δ v c us a k} : ScopedDerives W Rd allowed Δ (.whnf v (.neutral (.const c us .Constructor) [.app a])) →
      W.known.nat_succ = some c → ScopedDerives W Rd allowed Δ (.asNat a k) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.asNat v (k + 1))) →
      ScopedDerives W Rd allowed Δ (.asNat v (k + 1))
  | whnfRefl {Δ v} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.whnf v v)) →
      ScopedDerives W Rd allowed Δ (.whnf v v)
  | whnfStep {Δ v v' r} : ScopedDerives W Rd allowed Δ (.step v v') → ScopedDerives W Rd allowed Δ (.whnf v' r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.whnf v r)) →
      ScopedDerives W Rd allowed Δ (.whnf v r)
  | stepLocal {Δ lid i ty value es h r} : ScopedDerives W Rd allowed Δ (.eval (.mk id []) value h) →
      ScopedDerives W Rd allowed Δ (.applyElims h es r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.step (.neutral (.loc lid i ty (some value)) es) r)) →
      ScopedDerives W Rd allowed Δ (.step (.neutral (.loc lid i ty (some value)) es) r)
  | stepNative {Δ n us a b op x y r} : W.ClassIs n .Definition → W.natOp n = some op →
      W.authorized n →
      ScopedDerives W Rd allowed Δ (.asNat a x) → ScopedDerives W Rd allowed Δ (.asNat b y) → NativeResult W op x y r →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.step (.neutral (.const n us .Definition) [.app a, .app b]) r)) →
      ScopedDerives W Rd allowed Δ (.step (.neutral (.const n us .Definition) [.app a, .app b]) r)
  | stepDelta {Δ n us es d value hints h r} : W.decl n = some d →
      d.kind = .Definition value hints → d.Safe → d.params.length = us.length →
      ScopedDerives W Rd allowed Δ (.eval (CEnv.root d.params us) value h) → ScopedDerives W Rd allowed Δ (.applyElims h es r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.step (.neutral (.const n us .Definition) es) r)) →
      ScopedDerives W Rd allowed Δ (.step (.neutral (.const n us .Definition) es) r)
  | stepIota {Δ n us es d np ni nm nmin rules k induct m0 m1 m2 m3 c cus ces cargs rule cd
      cparent cparams fields rhs r1 r} :
      W.decl n = some d → d.kind = .Recursor np ni nm nmin rules k induct →
      d.params.length = us.length →
      (leadingArgs es).1[np.val + nm.val + nmin.val + ni.val]? = some m0 →
      ScopedDerives W Rd allowed Δ (.iotaK k induct np.val m0 m1) → ScopedDerives W Rd allowed Δ (.iotaEta induct m1 m2) →
      ScopedDerives W Rd allowed Δ (.whnf m2 m3) → ScopedDerives W Rd allowed Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) ces)) →
      appArgs ces = some cargs → rules.val.find? (·.ctor = c) = some rule →
      W.decl c = some cd → cd.kind = .Constructor cparent cparams fields → fields = rule.nfields →
      cargs.length = cparams.val + fields.val →
      ScopedDerives W Rd allowed Δ (.iotaCheck k n us ((leadingArgs es).1.take (np.val + nm.val + nmin.val + ni.val))
        (.neutral (.const c cus .Constructor) ces)) →
      ScopedDerives W Rd allowed Δ (.eval (CEnv.root d.params us) rule.rhs rhs) →
      ScopedDerives W Rd allowed Δ (.applyElims rhs (appElims ((leadingArgs es).1.take (np.val + nm.val + nmin.val) ++
        cargs.drop (cargs.length - rule.nfields.val) ++
        (leadingArgs es).1.drop (np.val + nm.val + nmin.val + ni.val + 1))) r1) →
      ScopedDerives W Rd allowed Δ (.applyElims r1 (leadingArgs es).2 r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.step (.neutral (.const n us .Recursor) es) r)) →
      ScopedDerives W Rd allowed Δ (.step (.neutral (.const n us .Recursor) es) r)
  | stepQuot {Δ n us c es m0 mc mus x0 x1 rep f r1 r2 r} : (c = .QuotLift ∨ c = .QuotInd) →
      W.ClassIs n c →
      (leadingArgs es).1[quotMajor c]? = some m0 →
      ScopedDerives W Rd allowed Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) →
      ScopedDerives W Rd allowed Δ (.quotCheck n us ((leadingArgs es).1.take (quotMajor c))
        (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) →
      (leadingArgs es).1[3]? = some f → ScopedDerives W Rd allowed Δ (.apply f rep r1) →
      ScopedDerives W Rd allowed Δ (.applyElims r1
        (appElims ((leadingArgs es).1.drop (quotMajor c + 1))) r2) →
      ScopedDerives W Rd allowed Δ (.applyElims r2 (leadingArgs es).2 r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.step (.neutral (.const n us c) es) r)) →
      ScopedDerives W Rd allowed Δ (.step (.neutral (.const n us c) es) r)
  | iotaPlain {Δ induct np m} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaK false induct np m m)) →
      ScopedDerives W Rd allowed Δ (.iotaK false induct np m m)
  | iotaKLike {Δ induct np m c} : ScopedDerives W Rd allowed Δ (.kCtor induct np m c) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaK true induct np m c)) →
      ScopedDerives W Rd allowed Δ (.iotaK true induct np m c)
  | etaSame {Δ induct m} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaEta induct m m)) →
      ScopedDerives W Rd allowed Δ (.iotaEta induct m m)
  | etaExpand {Δ induct m r} : ¬ IsCtorV m → ScopedDerives W Rd allowed Δ (.structEta induct m r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaEta induct m r)) →
      ScopedDerives W Rd allowed Δ (.iotaEta induct m r)
  | litSame {Δ m} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaLit m m)) →
      ScopedDerives W Rd allowed Δ (.iotaLit m m)
  | litNat {Δ k c} : NatCtor W k c → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaLit (.nat k) c)) →
      ScopedDerives W Rd allowed Δ (.iotaLit (.nat k) c)
  | litStr {Δ e c c'} : ScopedDerives W Rd allowed Δ (.strCtor (.str e) c) → ScopedDerives W Rd allowed Δ (.whnf c c') →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaLit (.str e) c')) →
      ScopedDerives W Rd allowed Δ (.iotaLit (.str e) c')
  | checkK {Δ n us pre m} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaCheck true n us pre m)) →
      ScopedDerives W Rd allowed Δ (.iotaCheck true n us pre m)
  | checkPositive {Δ n us pre m E S l} : ScopedDerives W Rd allowed Δ (.majorPremise n us pre E) →
      ScopedDerives W Rd allowed Δ (.vtype .io E S) → ScopedDerives W Rd allowed Δ (.whnf S (.sort l)) → l.Positive →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaCheck false n us pre m)) →
      ScopedDerives W Rd allowed Δ (.iotaCheck false n us pre m)
  | checkFamily {Δ n us pre m E S l ps sc A} : ScopedDerives W Rd allowed Δ (.majorPremise n us pre E) →
      ScopedDerives W Rd allowed Δ (.vtype .io E S) → ScopedDerives W Rd allowed Δ (.whnf S (.sort l)) →
      ScopedDerives W Rd allowed (Δ.rescope ps sc) (.vtype .full m A) → ScopedDerives W Rd allowed Δ (.sameFamily A E) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.iotaCheck false n us pre m)) →
      ScopedDerives W Rd allowed Δ (.iotaCheck false n us pre m)
  | quotNoLevel {Δ n pre m} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.quotCheck n [] pre m)) →
      ScopedDerives W Rd allowed Δ (.quotCheck n [] pre m)
  | quotPositive {Δ n l us pre m} : l.Positive → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.quotCheck n (l :: us) pre m)) →
      ScopedDerives W Rd allowed Δ (.quotCheck n (l :: us) pre m)
  | quotFamily {Δ n l us pre m E ps sc A} : ScopedDerives W Rd allowed Δ (.majorPremise n (l :: us) pre E) →
      ScopedDerives W Rd allowed (Δ.rescope ps sc) (.vtype .full m A) → ScopedDerives W Rd allowed Δ (.sameFamily A E) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.quotCheck n (l :: us) pre m)) →
      ScopedDerives W Rd allowed Δ (.quotCheck n (l :: us) pre m)
  | kCtor {Δ induct np m ty i ls ci tes targs id inp ini ctors recursive reflexive nested all ctor cc c ct dir} :
      ScopedDerives W Rd allowed Δ (.vtype .io m ty) → ScopedDerives W Rd allowed Δ (.whnf ty (.neutral (.const i ls ci) tes)) →
      i = induct → appArgs tes = some targs → np ≤ targs.length → W.decl i = some id →
      id.kind = .Inductive inp ini ctors recursive reflexive nested all → ctors.val.head? = some ctor →
      W.Named ctor ls cc → ScopedDerives W Rd allowed Δ (.applyElims cc (appElims (targs.take np)) c) →
      ScopedDerives W Rd allowed Δ (.vtype .io c ct) → (dir = true → ScopedDerives W Rd allowed Δ (.conv ct (.neutral (.const i ls ci) tes))) → (dir = false → ScopedDerives W Rd allowed Δ (.conv (.neutral (.const i ls ci) tes) ct)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.kCtor induct np m c)) →
      ScopedDerives W Rd allowed Δ (.kCtor induct np m c)
  | structEta {Δ induct m ty ls ci tes targs d params ni ctors recursive reflexive nested all ctor cd cparent
      cparams fields cc r0 r} :
      NonrecStructure W induct → m.IsNeutral → ScopedDerives W Rd allowed Δ (.vtype .io m ty) →
      ScopedDerives W Rd allowed Δ (.whnf ty (.neutral (.const induct ls ci) tes)) → appArgs tes = some targs →
      ScopedDerives W Rd allowed Δ (.etaProp (.neutral (.const induct ls ci) tes) induct ls targs) →
      W.decl induct = some d → d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor → W.decl ctor = some cd →
      cd.kind = .Constructor cparent cparams fields → params.val ≤ targs.length →
      W.Named ctor ls cc → ScopedDerives W Rd allowed Δ (.applyElims cc (appElims (targs.take params.val)) r0) →
      ScopedDerives W Rd allowed Δ (.etaFields m induct 0 fields.val r0 r) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.structEta induct m r)) →
      ScopedDerives W Rd allowed Δ (.structEta induct m r)
  | etaNotProp {Δ ty induct us targs} : ScopedDerives W Rd allowed Δ (.isProp ty false) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.etaProp ty induct us targs)) →
      ScopedDerives W Rd allowed Δ (.etaProp ty induct us targs)
  | etaProofOnly {Δ ty induct us targs} : ScopedDerives W Rd allowed Δ (.isProp ty true) →
      ScopedDerives W Rd allowed Δ (.proofOnly induct us targs) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.etaProp ty induct us targs)) →
      ScopedDerives W Rd allowed Δ (.etaProp ty induct us targs)
  | etaFieldsDone {Δ m induct f acc} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.etaFields m induct f f acc acc)) →
      ScopedDerives W Rd allowed Δ (.etaFields m induct f f acc acc)
  | etaFieldsNext {Δ m induct f fields acc p acc' r} : f < fields →
      ScopedDerives W Rd allowed Δ (.project m induct f p) → ScopedDerives W Rd allowed Δ (.apply acc p acc') →
      ScopedDerives W Rd allowed Δ (.etaFields m induct (f + 1) fields acc' r) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.etaFields m induct f fields acc r)) →
      ScopedDerives W Rd allowed Δ (.etaFields m induct f fields acc r)
  | proofOnly {Δ induct us targs d params ni ctors recursive reflexive nested all ctor T0 T} :
      W.decl induct = some d → d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor → params.val ≤ targs.length →
      ScopedDerives W Rd allowed Δ (.constType ctor us T0) → ScopedDerives W Rd allowed Δ (.instMany T0 (targs.take params.val) T) →
      ScopedDerives W Rd allowed Δ (.fieldsProofs T) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.proofOnly induct us targs)) →
      ScopedDerives W Rd allowed Δ (.proofOnly induct us targs)
  | fieldsEnd {Δ T P} : ScopedDerives W Rd allowed Δ (.whnf T P) → ¬ IsPi P → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.fieldsProofs T)) →
      ScopedDerives W Rd allowed Δ (.fieldsProofs T)
  | fieldsNext {Δ T P D k B} : ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P → ScopedDerives W Rd allowed Δ (.dom P D) →
      ScopedDerives W Rd allowed Δ (.isProp D true) → P.Below k → D.Below k →
      ScopedDerives W Rd allowed Δ (.inst P (.rigidVar k D) B) → ScopedDerives W Rd allowed Δ (.fieldsProofs B) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.fieldsProofs T)) →
      ScopedDerives W Rd allowed Δ (.fieldsProofs T)
  | instNil {Δ T} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.instMany T [] T)) →
      ScopedDerives W Rd allowed Δ (.instMany T [] T)
  | instCons {Δ T P a args T' R} : ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P → ScopedDerives W Rd allowed Δ (.inst P a T') →
      ScopedDerives W Rd allowed Δ (.instMany T' args R) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.instMany T (a :: args) R)) →
      ScopedDerives W Rd allowed Δ (.instMany T (a :: args) R)
  | majorPremise {Δ n us pre T T' P D} : ScopedDerives W Rd allowed Δ (.constType n us T) →
      ScopedDerives W Rd allowed Δ (.instMany T pre T') → ScopedDerives W Rd allowed Δ (.whnf T' P) → IsPi P →
      ScopedDerives W Rd allowed Δ (.dom P D) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.majorPremise n us pre D)) →
      ScopedDerives W Rd allowed Δ (.majorPremise n us pre D)
  | sameFamily {Δ A E n ls ca aes ce ees aa ea} :
      ScopedDerives W Rd allowed Δ (.whnf A (.neutral (.const n ls ca) aes)) →
      ScopedDerives W Rd allowed Δ (.whnf E (.neutral (.const n ls ce) ees)) → appArgs aes = some aa →
      appArgs ees = some ea → aa.length = ea.length → ScopedDerives W Rd allowed Δ (.convArgs aa ea) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.sameFamily A E)) →
      ScopedDerives W Rd allowed Δ (.sameFamily A E)
  | convArgsNil {Δ} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.convArgs [] [])) →
      ScopedDerives W Rd allowed Δ (.convArgs [] [])
  | convArgsCons {Δ x xs y ys dir} : (dir = true → ScopedDerives W Rd allowed Δ (.conv x y)) → (dir = false → ScopedDerives W Rd allowed Δ (.conv y x)) → ScopedDerives W Rd allowed Δ (.convArgs xs ys) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.convArgs (x :: xs) (y :: ys))) →
      ScopedDerives W Rd allowed Δ (.convArgs (x :: xs) (y :: ys))
  | convRefl {Δ x} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x x)) →
      ScopedDerives W Rd allowed Δ (.conv x x)
  | convClosure {Δ x y} : SameClosure W x y → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convStr {Δ a b s} : W.node a = some (.Str s) → W.node b = some (.Str s) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv (.str a) (.str b))) →
      ScopedDerives W Rd allowed Δ (.conv (.str a) (.str b))
  | convLam {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB} :
      ScopedDerives W Rd allowed Δ (.dom (.lam d1 σ1 b1) dx) → ScopedDerives W Rd allowed Δ (.dom (.lam d2 σ2 b2) dy) →
      (dirD = true → ScopedDerives W Rd allowed Δ (.conv dx dy)) → (dirD = false → ScopedDerives W Rd allowed Δ (.conv dy dx)) → σ1.Below k → σ2.Below k → dx.Below k → dy.Below k →
      ScopedDerives W Rd allowed Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) →
      ScopedDerives W Rd allowed Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') →
      ScopedDerives W Rd allowed Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) (.rigidVar k dx) bx by') →
      (dirB = true → ScopedDerives W Rd allowed Δ (.conv bx by')) → (dirB = false → ScopedDerives W Rd allowed Δ (.conv by' bx)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv (.lam d1 σ1 b1) (.lam d2 σ2 b2))) →
      ScopedDerives W Rd allowed Δ (.conv (.lam d1 σ1 b1) (.lam d2 σ2 b2))
  | bodiesLam {Δ x y v bx by'} : IsLam bx → IsLam by' → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.lamBodies x y v bx by')) →
      ScopedDerives W Rd allowed Δ (.lamBodies x y v bx by')
  | bodiesTyped {Δ d1 σ1 b1 d2 σ2 b2 v bx by' ps sc tx ty dir} :
      ScopedDerives W Rd allowed (Δ.rescope ps sc) (.infer .full (σ1.push v) b1 tx) →
      ScopedDerives W Rd allowed (Δ.rescope ps sc) (.infer .full (σ2.push v) b2 ty) →
      (dir = true → ScopedDerives W Rd allowed Δ (.conv tx ty)) → (dir = false → ScopedDerives W Rd allowed Δ (.conv ty tx)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) v bx by')) →
      ScopedDerives W Rd allowed Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) v bx by')
  | convPi {Δ x y dx dy k bx by' dirD dirB} : IsPi x → IsPi y → ScopedDerives W Rd allowed Δ (.dom x dx) →
      ScopedDerives W Rd allowed Δ (.dom y dy) → (dirD = true → ScopedDerives W Rd allowed Δ (.conv dx dy)) → (dirD = false → ScopedDerives W Rd allowed Δ (.conv dy dx)) → x.Below k → y.Below k → dx.Below k →
      dy.Below k → ScopedDerives W Rd allowed Δ (.inst x (.rigidVar k dx) bx) →
      ScopedDerives W Rd allowed Δ (.inst y (.rigidVar k dx) by') → (dirB = true → ScopedDerives W Rd allowed Δ (.conv bx by')) → (dirB = false → ScopedDerives W Rd allowed Δ (.conv by' bx)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convNatSucc {Δ x y px py} : natPred W x = some px → natPred W y = some py →
      ScopedDerives W Rd allowed Δ (.conv px py) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convNatZero {Δ x y} : NatZero W x → NatZero W y → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convSpines {Δ hx ex hy ey} : SameHead hx hy → ScopedDerives W Rd allowed Δ (.spines hx ex ey) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv (.neutral hx ex) (.neutral hy ey))) →
      ScopedDerives W Rd allowed Δ (.conv (.neutral hx ex) (.neutral hy ey))
  | convStepL {Δ x x' y} : ScopedDerives W Rd allowed Δ (.step x x') → ScopedDerives W Rd allowed Δ (.conv x' y) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convStepR {Δ x y y'} : ScopedDerives W Rd allowed Δ (.step y y') → ScopedDerives W Rd allowed Δ (.conv x y') →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convCong {Δ x y} : ScopedDerives W Rd allowed Δ (.cong x y) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convProof {Δ x y tx ty dir} : ¬ IsTypeOrLit x → ¬ IsTypeOrLit y → ScopedDerives W Rd allowed Δ (.vtype .io x tx) →
      ScopedDerives W Rd allowed Δ (.isProp tx true) → ScopedDerives W Rd allowed Δ (.vtype .io y ty) → (dir = true → ScopedDerives W Rd allowed Δ (.conv tx ty)) → (dir = false → ScopedDerives W Rd allowed Δ (.conv ty tx)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convEta {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB} :
      ScopedDerives W Rd allowed Δ (.vtype .io (.neutral h es) t) → ScopedDerives W Rd allowed Δ (.whnf t P) → IsPi P →
      ScopedDerives W Rd allowed Δ (.dom (.lam d σ b) dl) → ScopedDerives W Rd allowed Δ (.dom P dt) → (dirD = true → ScopedDerives W Rd allowed Δ (.conv dl dt)) → (dirD = false → ScopedDerives W Rd allowed Δ (.conv dt dl)) →
      σ.Below k → (CVal.neutral h es).Below k → P.Below k → dl.Below k → dt.Below k →
      ScopedDerives W Rd allowed Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      ScopedDerives W Rd allowed Δ (.apply (.neutral h es) (.rigidVar k dl) bo) →
      ScopedDerives W Rd allowed (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      ScopedDerives W Rd allowed (Δ.rescope ps sc) (.vtype .full bo tb) →
      (dirT = true → ScopedDerives W Rd allowed Δ (.conv tl tb)) → (dirT = false → ScopedDerives W Rd allowed Δ (.conv tb tl)) → (dirB = true → ScopedDerives W Rd allowed Δ (.conv bl bo)) → (dirB = false → ScopedDerives W Rd allowed Δ (.conv bo bl)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv (.lam d σ b) (.neutral h es))) →
      ScopedDerives W Rd allowed Δ (.conv (.lam d σ b) (.neutral h es))
  | convEtaR {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB} :
      ScopedDerives W Rd allowed Δ (.vtype .io (.neutral h es) t) → ScopedDerives W Rd allowed Δ (.whnf t P) → IsPi P →
      ScopedDerives W Rd allowed Δ (.dom (.lam d σ b) dl) → ScopedDerives W Rd allowed Δ (.dom P dt) → (dirD = true → ScopedDerives W Rd allowed Δ (.conv dl dt)) → (dirD = false → ScopedDerives W Rd allowed Δ (.conv dt dl)) →
      σ.Below k → (CVal.neutral h es).Below k → P.Below k → dl.Below k → dt.Below k →
      ScopedDerives W Rd allowed Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      ScopedDerives W Rd allowed Δ (.apply (.neutral h es) (.rigidVar k dl) bo) →
      ScopedDerives W Rd allowed (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      ScopedDerives W Rd allowed (Δ.rescope ps sc) (.vtype .full bo tb) →
      (dirT = true → ScopedDerives W Rd allowed Δ (.conv tl tb)) → (dirT = false → ScopedDerives W Rd allowed Δ (.conv tb tl)) → (dirB = true → ScopedDerives W Rd allowed Δ (.conv bl bo)) → (dirB = false → ScopedDerives W Rd allowed Δ (.conv bo bl)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv (.neutral h es) (.lam d σ b))) →
      ScopedDerives W Rd allowed Δ (.conv (.neutral h es) (.lam d σ b))
  | convNatL {Δ k c h es} : NatCtor W k c → ScopedDerives W Rd allowed Δ (.conv c (.neutral h es)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv (.nat k) (.neutral h es))) →
      ScopedDerives W Rd allowed Δ (.conv (.nat k) (.neutral h es))
  | convNatR {Δ k c h es} : NatCtor W k c → ScopedDerives W Rd allowed Δ (.conv (.neutral h es) c) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv (.neutral h es) (.nat k))) →
      ScopedDerives W Rd allowed Δ (.conv (.neutral h es) (.nat k))
  | convStrL {Δ e c c' h es} : ScopedDerives W Rd allowed Δ (.strCtor (.str e) c) → ScopedDerives W Rd allowed Δ (.whnf c c') →
      ScopedDerives W Rd allowed Δ (.conv c' (.neutral h es)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv (.str e) (.neutral h es))) →
      ScopedDerives W Rd allowed Δ (.conv (.str e) (.neutral h es))
  | convStrR {Δ e c c' h es} : ScopedDerives W Rd allowed Δ (.strCtor (.str e) c) → ScopedDerives W Rd allowed Δ (.whnf c c') →
      ScopedDerives W Rd allowed Δ (.conv (.neutral h es) c') → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv (.neutral h es) (.str e))) →
      ScopedDerives W Rd allowed Δ (.conv (.neutral h es) (.str e))
  | convStructEta {Δ x y} : ScopedDerives W Rd allowed Δ (.etaConv x y) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convStructEtaR {Δ x y} : ScopedDerives W Rd allowed Δ (.etaConv y x) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | convUnit {Δ x y t i is tes d np ni ctors recursive reflexive nested all ctor cd cparent cparams ty dir} :
      ¬ IsTypeV x → ¬ IsTypeV y → ScopedDerives W Rd allowed Δ (.vtype .io x t) →
      ScopedDerives W Rd allowed Δ (.whnf t (.neutral (.const i is .Inductive) tes)) → NonrecStructure W i →
      W.decl i = some d → d.kind = .Inductive np ni ctors recursive reflexive nested all → ctors.val[0]? = some ctor →
      W.decl ctor = some cd → cd.kind = .Constructor cparent cparams 0#usize →
      ScopedDerives W Rd allowed Δ (.vtype .io y ty) → (dir = true → ScopedDerives W Rd allowed Δ (.conv (.neutral (.const i is .Inductive) tes) ty)) →
      (dir = false → ScopedDerives W Rd allowed Δ (.conv ty (.neutral (.const i is .Inductive) tes))) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.conv x y)) →
      ScopedDerives W Rd allowed Δ (.conv x y)
  | etaConv {Δ x c cus yes yargs cd induct params fields tx ty dir} : ¬ IsTypeV x →
      appArgs yes = some yargs → W.decl c = some cd → cd.kind = .Constructor induct params fields →
      NonrecStructure W induct → yargs.length = params.val + fields.val →
      ScopedDerives W Rd allowed Δ (.vtype .io x tx) →
      ScopedDerives W Rd allowed Δ (.vtype .io (.neutral (.const c cus .Constructor) yes) ty) →
      (dir = true → ScopedDerives W Rd allowed Δ (.conv tx ty)) → (dir = false → ScopedDerives W Rd allowed Δ (.conv ty tx)) → ScopedDerives W Rd allowed Δ (.etaConvFields x induct 0 (yargs.drop params.val)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.etaConv x (.neutral (.const c cus .Constructor) yes))) →
      ScopedDerives W Rd allowed Δ (.etaConv x (.neutral (.const c cus .Constructor) yes))
  | etaConvNil {Δ x induct f} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.etaConvFields x induct f [])) →
      ScopedDerives W Rd allowed Δ (.etaConvFields x induct f [])
  | etaConvCons {Δ x induct f a args p dir} : ScopedDerives W Rd allowed Δ (.project x induct f p) →
      (dir = true → ScopedDerives W Rd allowed Δ (.conv p a)) → (dir = false → ScopedDerives W Rd allowed Δ (.conv a p)) → ScopedDerives W Rd allowed Δ (.etaConvFields x induct (f + 1) args) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.etaConvFields x induct f (a :: args))) →
      ScopedDerives W Rd allowed Δ (.etaConvFields x induct f (a :: args))
  | congConv {Δ x y} : ScopedDerives W Rd allowed Δ (.conv x y) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.cong x y)) →
      ScopedDerives W Rd allowed Δ (.cong x y)
  | congClosure {Δ x y} : SameClosure W x y → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.cong x y)) →
      ScopedDerives W Rd allowed Δ (.cong x y)
  | congNeutral {Δ hx ex hy ey} : SameHead hx hy → ScopedDerives W Rd allowed Δ (.congElims ex ey) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.cong (.neutral hx ex) (.neutral hy ey))) →
      ScopedDerives W Rd allowed Δ (.cong (.neutral hx ex) (.neutral hy ey))
  | congLam {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB} :
      ScopedDerives W Rd allowed Δ (.dom (.lam d1 σ1 b1) dx) → ScopedDerives W Rd allowed Δ (.dom (.lam d2 σ2 b2) dy) →
      (dirD = true → ScopedDerives W Rd allowed Δ (.cong dx dy)) → (dirD = false → ScopedDerives W Rd allowed Δ (.cong dy dx)) → σ1.Below k → σ2.Below k → dx.Below k → dy.Below k →
      ScopedDerives W Rd allowed Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) →
      ScopedDerives W Rd allowed Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') →
      (dirB = true → ScopedDerives W Rd allowed Δ (.cong bx by')) → (dirB = false → ScopedDerives W Rd allowed Δ (.cong by' bx)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.cong (.lam d1 σ1 b1) (.lam d2 σ2 b2))) →
      ScopedDerives W Rd allowed Δ (.cong (.lam d1 σ1 b1) (.lam d2 σ2 b2))
  | congPi {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB} :
      ScopedDerives W Rd allowed Δ (.dom (.pi d1 σ1 b1) dx) → ScopedDerives W Rd allowed Δ (.dom (.pi d2 σ2 b2) dy) →
      (dirD = true → ScopedDerives W Rd allowed Δ (.cong dx dy)) → (dirD = false → ScopedDerives W Rd allowed Δ (.cong dy dx)) → σ1.Below k → σ2.Below k → dx.Below k → dy.Below k →
      ScopedDerives W Rd allowed Δ (.inst (.pi d1 σ1 b1) (.rigidVar k dx) bx) →
      ScopedDerives W Rd allowed Δ (.inst (.pi d2 σ2 b2) (.rigidVar k dx) by') →
      (dirB = true → ScopedDerives W Rd allowed Δ (.cong bx by')) → (dirB = false → ScopedDerives W Rd allowed Δ (.cong by' bx)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.cong (.pi d1 σ1 b1) (.pi d2 σ2 b2))) →
      ScopedDerives W Rd allowed Δ (.cong (.pi d1 σ1 b1) (.pi d2 σ2 b2))
  | congElimsNil {Δ} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.congElims [] [])) →
      ScopedDerives W Rd allowed Δ (.congElims [] [])
  | congElimsApp {Δ a b xs ys dir} : (dir = true → ScopedDerives W Rd allowed Δ (.cong a b)) → (dir = false → ScopedDerives W Rd allowed Δ (.cong b a)) → ScopedDerives W Rd allowed Δ (.congElims xs ys) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.congElims (.app a :: xs) (.app b :: ys))) →
      ScopedDerives W Rd allowed Δ (.congElims (.app a :: xs) (.app b :: ys))
  | congElimsProj {Δ n i xs ys} : ScopedDerives W Rd allowed Δ (.congElims xs ys) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.congElims (.proj n i :: xs) (.proj n i :: ys))) →
      ScopedDerives W Rd allowed Δ (.congElims (.proj n i :: xs) (.proj n i :: ys))
  | spinesNil {Δ h} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.spines h [] [])) →
      ScopedDerives W Rd allowed Δ (.spines h [] [])
  | spinesApp {Δ h xs ys a b dir} : ScopedDerives W Rd allowed Δ (.spines h xs ys) → (dir = true → ScopedDerives W Rd allowed Δ (.conv a b)) → (dir = false → ScopedDerives W Rd allowed Δ (.conv b a)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.spines h (xs ++ [.app a]) (ys ++ [.app b]))) →
      ScopedDerives W Rd allowed Δ (.spines h (xs ++ [.app a]) (ys ++ [.app b]))
  | spinesProj {Δ h xs ys n i} : ScopedDerives W Rd allowed Δ (.spines h xs ys) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.spines h (xs ++ [.proj n i]) (ys ++ [.proj n i]))) →
      ScopedDerives W Rd allowed Δ (.spines h (xs ++ [.proj n i]) (ys ++ [.proj n i]))
  | spinesProof {Δ n us c xs ys a b} : ScopedDerives W Rd allowed Δ (.spines (.const n us c) xs ys) →
      xs.length < 64 → NoProj xs → ScopedDerives W Rd allowed Δ (.sigArg n xs.length) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b]))) →
      ScopedDerives W Rd allowed Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b]))
  | spinesAbsent {Δ n us c xs ys a b} : ScopedDerives W Rd allowed Δ (.spines (.const n us c) xs ys) →
      xs.length < 64 → NoProj xs → AbsentArg W n xs.length →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b]))) →
      ScopedDerives W Rd allowed Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b]))
  | sigArg {Δ n k d T} : W.decl n = some d → ScopedDerives W Rd allowed Δ (.constType n (paramLevels d.params) T) →
      ScopedDerives W Rd allowed Δ (.teleArg T 0 k) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.sigArg n k)) →
      ScopedDerives W Rd allowed Δ (.sigArg n k)
  | teleHere {Δ T k P D u} : ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P → ScopedDerives W Rd allowed Δ (.dom P D) →
      ScopedDerives W Rd allowed Δ (.level D u) → u = Lvl.zero → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.teleArg T k k)) →
      ScopedDerives W Rd allowed Δ (.teleArg T k k)
  | teleNext {Δ T j k P D x B} : ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P → ScopedDerives W Rd allowed Δ (.dom P D) →
      P.Below x → D.Below x → ScopedDerives W Rd allowed Δ (.inst P (.rigidVar x D) B) →
      ScopedDerives W Rd allowed Δ (.teleArg B (j + 1) k) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.teleArg T j k)) →
      ScopedDerives W Rd allowed Δ (.teleArg T j k)
  | domLam {Δ d σ b D} : ScopedDerives W Rd allowed Δ (.eval σ d D) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.dom (.lam d σ b) D)) →
      ScopedDerives W Rd allowed Δ (.dom (.lam d σ b) D)
  | domPi {Δ d σ b D} : ScopedDerives W Rd allowed Δ (.eval σ d D) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.dom (.pi d σ b) D)) →
      ScopedDerives W Rd allowed Δ (.dom (.pi d σ b) D)
  | domLamType {Δ d σ b} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.dom (.lamType d σ b) d)) →
      ScopedDerives W Rd allowed Δ (.dom (.lamType d σ b) d)
  | constType {Δ n us d T} : W.decl n = some d → d.params.length = us.length →
      ScopedDerives W Rd allowed Δ (.eval (CEnv.root d.params us) d.ty T) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.constType n us T)) →
      ScopedDerives W Rd allowed Δ (.constType n us T)
  | headRigid {Δ g k ty} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.headTy g (.rigid k ty) ty)) →
      ScopedDerives W Rd allowed Δ (.headTy g (.rigid k ty) ty)
  | headLoc {Δ g id i ty v} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.headTy g (.loc id i ty v) ty)) →
      ScopedDerives W Rd allowed Δ (.headTy g (.loc id i ty v) ty)
  | headConst {Δ g n us c d τ} : W.decl n = some d → d.params.length = us.length →
      (g = .full → d.Safe ∧ ∀ u ∈ us, Δ.Allows u) → ScopedDerives W Rd allowed Δ (.constType n us τ) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.headTy g (.const n us c) τ)) →
      ScopedDerives W Rd allowed Δ (.headTy g (.const n us c) τ)
  | inferBound {Δ g σ e i a τ} : W.node e = some (.Bound i) → σ.cell i.val = some a →
      ScopedDerives W Rd allowed Δ (.vtype g a τ) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer g σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer g σ e τ)
  | inferFree {Δ g σ e i l τ} : W.node e = some (.Free i) → Δ.locals i.val = some l →
      ScopedDerives W Rd allowed Δ (.vtype .io (l.code i.val) τ) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer g σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer g σ e τ)
  | inferSort {Δ g σ e j u τ} : W.node e = some (.Sort j) → W.level j = some u →
      (g = .full → Δ.Allows (u.under σ)) → τ = .sort (u.under σ).succ →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer g σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer g σ e τ)
  | inferConst {Δ g σ e n us ls c τ} : W.node e = some (.Const n us) → W.args us = some ls →
      ScopedDerives W Rd allowed Δ (.headTy g (.const n (ls.map (·.under σ)) c) τ) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer g σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer g σ e τ)
  | inferNat {Δ g σ e b n τ} : W.node e = some (.Nat b) → W.Known W.known.nat n → W.Named n [] τ →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer g σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer g σ e τ)
  | inferStr {Δ g σ e s τ} : W.node e = some (.Str s) → ScopedDerives W Rd allowed Δ (.stringType g (.str e) τ) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer g σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer g σ e τ)
  | appIOUses {Δ σ e f a T P A τ} : W.node e = some (.App f a) →
      ScopedDerives W Rd allowed Δ (.infer .io σ f T) → ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P → PiUses W P →
      ScopedDerives W Rd allowed Δ (.eval σ a A) → ScopedDerives W Rd allowed Δ (.inst P A τ) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer .io σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer .io σ e τ)
  | appIOAvoids {Δ σ e f a T P τ} : W.node e = some (.App f a) →
      ScopedDerives W Rd allowed Δ (.infer .io σ f T) → ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P → PiAvoids W P →
      ScopedDerives W Rd allowed Δ (.inst P .unused τ) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer .io σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer .io σ e τ)
  | appFullUses {Δ σ e f a T P D ta dir A τ} :
      W.node e = some (.App f a) →
      ScopedDerives W Rd allowed Δ (.infer .full σ f T) →
      ScopedDerives W Rd allowed Δ (.whnf T P) →
      IsPi P →
      ScopedDerives W Rd allowed Δ (.dom P D) →
      ScopedDerives W Rd allowed Δ (.infer .full σ a ta) →
      (dir = true → ScopedDerives W Rd allowed Δ (.conv D ta)) →
      (dir = false → ScopedDerives W Rd allowed Δ (.conv ta D)) →
      PiUses W P →
      ScopedDerives W Rd allowed Δ (.eval σ a A) →
      ScopedDerives W Rd allowed Δ (.inst P A τ) →
      Supported Rd allowed (.frame Δ) →
      Supported Rd allowed (.form (.infer .full σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer .full σ e τ)
  | appFullAvoids {Δ σ e f a T P D ta dir τ} :
      W.node e = some (.App f a) →
      ScopedDerives W Rd allowed Δ (.infer .full σ f T) →
      ScopedDerives W Rd allowed Δ (.whnf T P) →
      IsPi P →
      ScopedDerives W Rd allowed Δ (.dom P D) →
      ScopedDerives W Rd allowed Δ (.infer .full σ a ta) →
      (dir = true → ScopedDerives W Rd allowed Δ (.conv D ta)) →
      (dir = false → ScopedDerives W Rd allowed Δ (.conv ta D)) →
      PiAvoids W P →
      ScopedDerives W Rd allowed Δ (.inst P .unused τ) →
      Supported Rd allowed (.frame Δ) →
      Supported Rd allowed (.form (.infer .full σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer .full σ e τ)
  | lamIO {Δ σ σ' e dom body d} : W.node e = some (.Lam dom body) →
      ScopedDerives W Rd allowed Δ (.eval σ dom d) → Agree W e σ σ' →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer .io σ e (.lamType d σ' body))) →
      ScopedDerives W Rd allowed Δ (.infer .io σ e (.lamType d σ' body))
  | lamFull {Δ σ σ' e dom body dt u d k bt} : W.node e = some (.Lam dom body) →
      ScopedDerives W Rd allowed Δ (.infer .full σ dom dt) → ScopedDerives W Rd allowed Δ (.whnf dt (.sort u)) →
      ScopedDerives W Rd allowed Δ (.eval σ dom d) → σ.Below k → d.Below k →
      ScopedDerives W Rd allowed Δ (.infer .full (σ.push (.rigidVar k d)) body bt) → Agree W e σ σ' →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer .full σ e (.lamType d σ' body))) →
      ScopedDerives W Rd allowed Δ (.infer .full σ e (.lamType d σ' body))
  | inferPi {Δ g σ e dom body dt u1 d k bt u2} : W.node e = some (.Pi dom body) →
      ScopedDerives W Rd allowed Δ (.infer g σ dom dt) → ScopedDerives W Rd allowed Δ (.whnf dt (.sort u1)) →
      ScopedDerives W Rd allowed Δ (.eval σ dom d) → σ.Below k → d.Below k →
      ScopedDerives W Rd allowed Δ (.infer g (σ.push (.rigidVar k d)) body bt) → ScopedDerives W Rd allowed Δ (.whnf bt (.sort u2)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer g σ e (.sort (u1.imax u2)))) →
      ScopedDerives W Rd allowed Δ (.infer g σ e (.sort (u1.imax u2)))
  | letIO {Δ σ e t v b x τ} : W.node e = some (.Let t v b) → ScopedDerives W Rd allowed Δ (.eval σ v x) →
      ScopedDerives W Rd allowed Δ (.infer .io (σ.push x) b τ) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer .io σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer .io σ e τ)
  | letFull {Δ σ e t v b tt u vt tv dir x τ} :
      W.node e = some (.Let t v b) →
      ScopedDerives W Rd allowed Δ (.infer .full σ t tt) →
      ScopedDerives W Rd allowed Δ (.whnf tt (.sort u)) →
      ScopedDerives W Rd allowed Δ (.infer .full σ v vt) →
      ScopedDerives W Rd allowed Δ (.eval σ t tv) →
      (dir = true → ScopedDerives W Rd allowed Δ (.conv tv vt)) →
      (dir = false → ScopedDerives W Rd allowed Δ (.conv vt tv)) →
      ScopedDerives W Rd allowed Δ (.eval σ v x) →
      ScopedDerives W Rd allowed Δ (.infer .full (σ.push x) b τ) →
      Supported Rd allowed (.frame Δ) →
      Supported Rd allowed (.form (.infer .full σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer .full σ e τ)
  | inferProj {Δ g σ e n i s st sv τ} : W.node e = some (.Proj n i s) →
      ScopedDerives W Rd allowed Δ (.infer g σ s st) → ScopedDerives W Rd allowed Δ (.eval σ s sv) →
      ScopedDerives W Rd allowed Δ (.projType g sv st n i.val τ) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer g σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer g σ e τ)
  | ioOfFull {Δ σ e τ ps sc} : ScopedDerives W Rd allowed (Δ.rescope ps sc) (.infer .full σ e τ) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.infer .io σ e τ)) →
      ScopedDerives W Rd allowed Δ (.infer .io σ e τ)
  | vSortIO {Δ u} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype .io (.sort u) (.sort u.succ))) →
      ScopedDerives W Rd allowed Δ (.vtype .io (.sort u) (.sort u.succ))
  | vSortFull {Δ u} : Δ.Allows u → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype .full (.sort u) (.sort u.succ))) →
      ScopedDerives W Rd allowed Δ (.vtype .full (.sort u) (.sort u.succ))
  | vNat {Δ g k n τ} : W.Known W.known.nat n → W.Named n [] τ → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype g (.nat k) τ)) →
      ScopedDerives W Rd allowed Δ (.vtype g (.nat k) τ)
  | vStr {Δ g e τ} : ScopedDerives W Rd allowed Δ (.stringType g (.str e) τ) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype g (.str e) τ)) →
      ScopedDerives W Rd allowed Δ (.vtype g (.str e) τ)
  | vLamIO {Δ d σ b D} : ScopedDerives W Rd allowed Δ (.dom (.lam d σ b) D) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype .io (.lam d σ b) (.lamType D σ b))) →
      ScopedDerives W Rd allowed Δ (.vtype .io (.lam d σ b) (.lamType D σ b))
  | vLamFull {Δ d σ b dt u D k bt} : ScopedDerives W Rd allowed Δ (.infer .full σ d dt) →
      ScopedDerives W Rd allowed Δ (.whnf dt (.sort u)) → ScopedDerives W Rd allowed Δ (.dom (.lam d σ b) D) → σ.Below k → D.Below k →
      ScopedDerives W Rd allowed Δ (.infer .full (σ.push (.rigidVar k D)) b bt) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype .full (.lam d σ b) (.lamType D σ b))) →
      ScopedDerives W Rd allowed Δ (.vtype .full (.lam d σ b) (.lamType D σ b))
  | vPiIO {Δ v u} : IsPi v → ScopedDerives W Rd allowed Δ (.level v u) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype .io v (.sort u))) →
      ScopedDerives W Rd allowed Δ (.vtype .io v (.sort u))
  | vPiFull {Δ d σ b dt u1 D k bt u2} : ScopedDerives W Rd allowed Δ (.infer .full σ d dt) →
      ScopedDerives W Rd allowed Δ (.whnf dt (.sort u1)) → ScopedDerives W Rd allowed Δ (.dom (.pi d σ b) D) → σ.Below k → D.Below k →
      ScopedDerives W Rd allowed Δ (.infer .full (σ.push (.rigidVar k D)) b bt) → ScopedDerives W Rd allowed Δ (.whnf bt (.sort u2)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype .full (.pi d σ b) (.sort (u1.imax u2)))) →
      ScopedDerives W Rd allowed Δ (.vtype .full (.pi d σ b) (.sort (u1.imax u2)))
  | vLamTypeFull {Δ d σ b dt u1 k B bt u2} : ScopedDerives W Rd allowed Δ (.vtype .full d dt) →
      ScopedDerives W Rd allowed Δ (.whnf dt (.sort u1)) → d.Below k → σ.Below k →
      ScopedDerives W Rd allowed Δ (.inst (.lamType d σ b) (.rigidVar k d) B) →
      ScopedDerives W Rd allowed Δ (.vtype .full B bt) → ScopedDerives W Rd allowed Δ (.whnf bt (.sort u2)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype .full (.lamType d σ b) (.sort (u1.imax u2)))) →
      ScopedDerives W Rd allowed Δ (.vtype .full (.lamType d σ b) (.sort (u1.imax u2)))
  | vNeutral {Δ g h es T τ} : ScopedDerives W Rd allowed Δ (.headTy g h T) →
      ScopedDerives W Rd allowed Δ (.spine g (.neutral h []) T es τ) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.vtype g (.neutral h es) τ)) →
      ScopedDerives W Rd allowed Δ (.vtype g (.neutral h es) τ)
  | vtypeVariant {Δ g c c' τ} :
      TagVariant W.ClassFits c c' →
      ScopedDerives W Rd allowed Δ (.vtype g c' τ) →
      Supported Rd allowed (.frame Δ) →
      Supported Rd allowed (.form (.vtype g c τ)) →
      ScopedDerives W Rd allowed Δ (.vtype g c τ)
  | spineNil {Δ g c T} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.spine g c T [] T)) →
      ScopedDerives W Rd allowed Δ (.spine g c T [] T)
  | spineAppIO {Δ c T P a T' es τ} : ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P →
      ScopedDerives W Rd allowed Δ (.inst P a T') → ScopedDerives W Rd allowed Δ (.spine .io (c.snoc (.app a)) T' es τ) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.spine .io c T (.app a :: es) τ)) →
      ScopedDerives W Rd allowed Δ (.spine .io c T (.app a :: es) τ)
  | spineAppFull {Δ c T P D a ta dir T' es τ} :
      ScopedDerives W Rd allowed Δ (.whnf T P) →
      IsPi P →
      ScopedDerives W Rd allowed Δ (.dom P D) →
      ScopedDerives W Rd allowed Δ (.vtype .full a ta) →
      (dir = true → ScopedDerives W Rd allowed Δ (.conv D ta)) →
      (dir = false → ScopedDerives W Rd allowed Δ (.conv ta D)) →
      ScopedDerives W Rd allowed Δ (.inst P a T') →
      ScopedDerives W Rd allowed Δ (.spine .full (c.snoc (.app a)) T' es τ) →
      Supported Rd allowed (.frame Δ) →
      Supported Rd allowed (.form (.spine .full c T (.app a :: es) τ)) →
      ScopedDerives W Rd allowed Δ (.spine .full c T (.app a :: es) τ)
  | spineProj {Δ g c T n i T' es τ} : ScopedDerives W Rd allowed Δ (.projType g c T n i T') →
      ScopedDerives W Rd allowed Δ (.spine g (c.snoc (.proj n i)) T' es τ) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.spine g c T (.proj n i :: es) τ)) →
      ScopedDerives W Rd allowed Δ (.spine g c T (.proj n i :: es) τ)
  | instPi {Δ d σ b a τ} : ScopedDerives W Rd allowed Δ (.eval (σ.push a) b τ) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.inst (.pi d σ b) a τ)) →
      ScopedDerives W Rd allowed Δ (.inst (.pi d σ b) a τ)
  | instLamType {Δ d σ b a τ} : ScopedDerives W Rd allowed Δ (.infer .io (σ.push a) b τ) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.inst (.lamType d σ b) a τ)) →
      ScopedDerives W Rd allowed Δ (.inst (.lamType d σ b) a τ)
  | levelSort {Δ T u} : ScopedDerives W Rd allowed Δ (.whnf T (.sort u)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.level T u.succ)) →
      ScopedDerives W Rd allowed Δ (.level T u.succ)
  | levelPi {Δ T P D u1 k B u2} : ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P → ScopedDerives W Rd allowed Δ (.dom P D) →
      ScopedDerives W Rd allowed Δ (.level D u1) → P.Below k → D.Below k → ScopedDerives W Rd allowed Δ (.inst P (.rigidVar k D) B) →
      ScopedDerives W Rd allowed Δ (.level B u2) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.level T (u1.imax u2))) →
      ScopedDerives W Rd allowed Δ (.level T (u1.imax u2))
  | levelNeutral {Δ T h es S u} : ScopedDerives W Rd allowed Δ (.whnf T (.neutral h es)) →
      ScopedDerives W Rd allowed Δ (.vtype .io (.neutral h es) S) → ScopedDerives W Rd allowed Δ (.whnf S (.sort u)) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.level T u)) →
      ScopedDerives W Rd allowed Δ (.level T u)
  | propSort {Δ T u} : ScopedDerives W Rd allowed Δ (.whnf T (.sort u)) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.isProp T false)) →
      ScopedDerives W Rd allowed Δ (.isProp T false)
  | propPi {Δ T P D k B b} : ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P → ScopedDerives W Rd allowed Δ (.dom P D) →
      P.Below k → D.Below k → ScopedDerives W Rd allowed Δ (.inst P (.rigidVar k D) B) →
      ScopedDerives W Rd allowed Δ (.isProp B b) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.isProp T b)) →
      ScopedDerives W Rd allowed Δ (.isProp T b)
  | propYes {Δ T h es S l} : ScopedDerives W Rd allowed Δ (.whnf T (.neutral h es)) →
      ScopedDerives W Rd allowed Δ (.vtype .io (.neutral h es) S) → ScopedDerives W Rd allowed Δ (.whnf S (.sort l)) → l = Lvl.zero →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.isProp T true)) →
      ScopedDerives W Rd allowed Δ (.isProp T true)
  | propNo {Δ T h es S l} : ScopedDerives W Rd allowed Δ (.whnf T (.neutral h es)) →
      ScopedDerives W Rd allowed Δ (.vtype .io (.neutral h es) S) → ScopedDerives W Rd allowed Δ (.whnf S (.sort l)) → l ≠ Lvl.zero →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.isProp T false)) →
      ScopedDerives W Rd allowed Δ (.isProp T false)
  | guardData {Δ D} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.propGuard false D)) →
      ScopedDerives W Rd allowed Δ (.propGuard false D)
  | guardProp {Δ D} : ScopedDerives W Rd allowed Δ (.isProp D true) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.propGuard true D)) →
      ScopedDerives W Rd allowed Δ (.propGuard true D)
  | projPropIO {Δ st} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.projProp .io st false)) →
      ScopedDerives W Rd allowed Δ (.projProp .io st false)
  | projPropFull {Δ st b} : ScopedDerives W Rd allowed Δ (.isProp st b) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.projProp .full st b)) →
      ScopedDerives W Rd allowed Δ (.projProp .full st b)
  | projType {Δ g s st n i ls cs ses sargs d params indices ctors ctor recursive reflexive nested all prop T0 T1 T2 P τ} :
      ScopedDerives W Rd allowed Δ (.whnf st (.neutral (.const n ls cs) ses)) → appArgs ses = some sargs →
      W.decl n = some d → d.kind = .Inductive params indices ctors recursive reflexive nested all →
      ctors.val = [ctor] → sargs.length = params.val + indices.val →
      ScopedDerives W Rd allowed Δ (.projProp g (.neutral (.const n ls cs) ses) prop) →
      ScopedDerives W Rd allowed Δ (.constType ctor ls T0) → ScopedDerives W Rd allowed Δ (.instMany T0 (sargs.take params.val) T1) →
      ScopedDerives W Rd allowed Δ (.projFields s n prop 0 i T1 T2) → ScopedDerives W Rd allowed Δ (.whnf T2 P) → IsPi P →
      ScopedDerives W Rd allowed Δ (.dom P τ) → ScopedDerives W Rd allowed Δ (.propGuard prop τ) →
      Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.projType g s st n i τ)) →
      ScopedDerives W Rd allowed Δ (.projType g s st n i τ)
  | projFieldsDone {Δ s n prop i T} : Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.projFields s n prop i i T T)) →
      ScopedDerives W Rd allowed Δ (.projFields s n prop i i T T)
  | projFieldsUses {Δ s n prop f i T P D fv T' R} : f < i → ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P →
      PiUses W P → (prop = true → ScopedDerives W Rd allowed Δ (.dom P D)) →
      (prop = true → ScopedDerives W Rd allowed Δ (.propGuard prop D)) → ScopedDerives W Rd allowed Δ (.project s n f fv) → ScopedDerives W Rd allowed Δ (.inst P fv T') →
      ScopedDerives W Rd allowed Δ (.projFields s n prop (f + 1) i T' R) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.projFields s n prop f i T R)) →
      ScopedDerives W Rd allowed Δ (.projFields s n prop f i T R)
  | projFieldsAvoids {Δ s n prop f i T P T' R} : f < i → ScopedDerives W Rd allowed Δ (.whnf T P) → IsPi P →
      PiAvoids W P → ScopedDerives W Rd allowed Δ (.inst P .unused T') →
      ScopedDerives W Rd allowed Δ (.projFields s n prop (f + 1) i T' R) → Supported Rd allowed (.frame Δ) → Supported Rd allowed (.form (.projFields s n prop f i T R)) →
      ScopedDerives W Rd allowed Δ (.projFields s n prop f i T R)

/-- A supported derivation is an actual evaluator derivation. -/
theorem ScopedDerives.forget {W : World} {R : Reading V} {allowed Δ J}
    (h : ScopedDerives W R allowed Δ J) : Derives W Δ J := by
  induction h
  case bound => apply Derives.bound <;> assumption
  case free => apply Derives.free <;> assumption
  case sort => apply Derives.sort <;> assumption
  case const => apply Derives.const <;> assumption
  case nat => apply Derives.nat <;> assumption
  case str => apply Derives.str <;> assumption
  case lam => apply Derives.lam <;> assumption
  case pi => apply Derives.pi <;> assumption
  case app => apply Derives.app <;> assumption
  case letE => apply Derives.letE <;> assumption
  case proj => apply Derives.proj <;> assumption
  case beta => apply Derives.beta ; assumption
  case succLit => apply Derives.succLit ; assumption
  case neutralApp => apply Derives.neutralApp ; assumption
  case elimsNil => apply Derives.elimsNil
  case elimsApp => apply Derives.elimsApp <;> assumption
  case elimsProjRed => apply Derives.elimsProjRed <;> assumption
  case elimsProj => apply Derives.elimsProj <;> assumption
  case ctorProj => apply Derives.ctorProj <;> assumption
  case neutralProj => apply Derives.neutralProj ; assumption
  case strProj => apply Derives.strProj <;> assumption
  case strNil => apply Derives.strNil <;> assumption
  case strCons => apply Derives.strCons <;> assumption
  case strCtor => apply Derives.strCtor <;> assumption
  case stringIO => apply Derives.stringIO <;> assumption
  case stringFull => apply Derives.stringFull <;> assumption
  case asLit => apply Derives.asLit ; assumption
  case asZero => apply Derives.asZero <;> assumption
  case asSucc => apply Derives.asSucc <;> assumption
  case whnfRefl => apply Derives.whnfRefl
  case whnfStep => apply Derives.whnfStep <;> assumption
  case stepLocal => apply Derives.stepLocal <;> assumption
  case stepNative => apply Derives.stepNative <;> assumption
  case stepDelta => apply Derives.stepDelta <;> assumption
  case stepIota => apply Derives.stepIota <;> assumption
  case stepQuot => apply Derives.stepQuot <;> assumption
  case iotaPlain => apply Derives.iotaPlain
  case iotaKLike => apply Derives.iotaKLike ; assumption
  case etaSame => apply Derives.etaSame
  case etaExpand => apply Derives.etaExpand <;> assumption
  case litSame => apply Derives.litSame
  case litNat => apply Derives.litNat ; assumption
  case litStr => apply Derives.litStr <;> assumption
  case checkK => apply Derives.checkK
  case checkPositive => apply Derives.checkPositive <;> assumption
  case checkFamily => apply Derives.checkFamily <;> assumption
  case quotNoLevel => apply Derives.quotNoLevel
  case quotPositive => apply Derives.quotPositive ; assumption
  case quotFamily => apply Derives.quotFamily <;> assumption
  case kCtor => apply Derives.kCtor <;> assumption
  case structEta => apply Derives.structEta <;> assumption
  case etaNotProp => apply Derives.etaNotProp ; assumption
  case etaProofOnly => apply Derives.etaProofOnly <;> assumption
  case etaFieldsDone => apply Derives.etaFieldsDone
  case etaFieldsNext => apply Derives.etaFieldsNext <;> assumption
  case proofOnly => apply Derives.proofOnly <;> assumption
  case fieldsEnd => apply Derives.fieldsEnd <;> assumption
  case fieldsNext => apply Derives.fieldsNext <;> assumption
  case instNil => apply Derives.instNil
  case instCons => apply Derives.instCons <;> assumption
  case majorPremise => apply Derives.majorPremise <;> assumption
  case sameFamily => apply Derives.sameFamily <;> assumption
  case convArgsNil => apply Derives.convArgsNil
  case convArgsCons => apply Derives.convArgsCons <;> assumption
  case convRefl => apply Derives.convRefl
  case convClosure => apply Derives.convClosure ; assumption
  case convStr => apply Derives.convStr <;> assumption
  case convLam => apply Derives.convLam <;> assumption
  case bodiesLam => apply Derives.bodiesLam <;> assumption
  case bodiesTyped => apply Derives.bodiesTyped <;> assumption
  case convPi => apply Derives.convPi <;> assumption
  case convNatSucc => apply Derives.convNatSucc <;> assumption
  case convNatZero => apply Derives.convNatZero <;> assumption
  case convSpines => apply Derives.convSpines <;> assumption
  case convStepL => apply Derives.convStepL <;> assumption
  case convStepR => apply Derives.convStepR <;> assumption
  case convCong => apply Derives.convCong ; assumption
  case convProof => apply Derives.convProof <;> assumption
  case convEta => apply Derives.convEta <;> assumption
  case convEtaR => apply Derives.convEtaR <;> assumption
  case convNatL => apply Derives.convNatL <;> assumption
  case convNatR => apply Derives.convNatR <;> assumption
  case convStrL => apply Derives.convStrL <;> assumption
  case convStrR => apply Derives.convStrR <;> assumption
  case convStructEta => apply Derives.convStructEta ; assumption
  case convStructEtaR => apply Derives.convStructEtaR ; assumption
  case convUnit => apply Derives.convUnit <;> assumption
  case etaConv => apply Derives.etaConv <;> assumption
  case etaConvNil => apply Derives.etaConvNil
  case etaConvCons => apply Derives.etaConvCons <;> assumption
  case congConv => apply Derives.congConv ; assumption
  case congClosure => apply Derives.congClosure ; assumption
  case congNeutral => apply Derives.congNeutral <;> assumption
  case congLam => apply Derives.congLam <;> assumption
  case congPi => apply Derives.congPi <;> assumption
  case congElimsNil => apply Derives.congElimsNil
  case congElimsApp => apply Derives.congElimsApp <;> assumption
  case congElimsProj => apply Derives.congElimsProj ; assumption
  case spinesNil => apply Derives.spinesNil
  case spinesApp => apply Derives.spinesApp <;> assumption
  case spinesProj => apply Derives.spinesProj ; assumption
  case spinesProof => apply Derives.spinesProof <;> assumption
  case spinesAbsent => apply Derives.spinesAbsent <;> assumption
  case sigArg => apply Derives.sigArg <;> assumption
  case teleHere => apply Derives.teleHere <;> assumption
  case teleNext => apply Derives.teleNext <;> assumption
  case domLam => apply Derives.domLam ; assumption
  case domPi => apply Derives.domPi ; assumption
  case domLamType => apply Derives.domLamType
  case constType => apply Derives.constType <;> assumption
  case headRigid => apply Derives.headRigid
  case headLoc => apply Derives.headLoc
  case headConst => apply Derives.headConst <;> assumption
  case inferBound => apply Derives.inferBound <;> assumption
  case inferFree => apply Derives.inferFree <;> assumption
  case inferSort => apply Derives.inferSort <;> assumption
  case inferConst => apply Derives.inferConst <;> assumption
  case inferNat => apply Derives.inferNat <;> assumption
  case inferStr => apply Derives.inferStr <;> assumption
  case appIOUses => apply Derives.appIOUses <;> assumption
  case appIOAvoids => apply Derives.appIOAvoids <;> assumption
  case appFullUses => apply Derives.appFullUses <;> assumption
  case appFullAvoids => apply Derives.appFullAvoids <;> assumption
  case lamIO => apply Derives.lamIO <;> assumption
  case lamFull => apply Derives.lamFull <;> assumption
  case inferPi => apply Derives.inferPi <;> assumption
  case letIO => apply Derives.letIO <;> assumption
  case letFull => apply Derives.letFull <;> assumption
  case inferProj => apply Derives.inferProj <;> assumption
  case ioOfFull => apply Derives.ioOfFull <;> assumption
  case vSortIO => apply Derives.vSortIO
  case vSortFull => apply Derives.vSortFull ; assumption
  case vNat => apply Derives.vNat <;> assumption
  case vStr => apply Derives.vStr ; assumption
  case vLamIO => apply Derives.vLamIO ; assumption
  case vLamFull => apply Derives.vLamFull <;> assumption
  case vPiIO => apply Derives.vPiIO <;> assumption
  case vPiFull => apply Derives.vPiFull <;> assumption
  case vLamTypeFull => apply Derives.vLamTypeFull <;> assumption
  case vNeutral => apply Derives.vNeutral <;> assumption
  case vtypeVariant => apply Derives.vtypeVariant <;> assumption
  case spineNil => apply Derives.spineNil
  case spineAppIO => apply Derives.spineAppIO <;> assumption
  case spineAppFull => apply Derives.spineAppFull <;> assumption
  case spineProj => apply Derives.spineProj <;> assumption
  case instPi => apply Derives.instPi ; assumption
  case instLamType => apply Derives.instLamType ; assumption
  case levelSort => apply Derives.levelSort ; assumption
  case levelPi => apply Derives.levelPi <;> assumption
  case levelNeutral => apply Derives.levelNeutral <;> assumption
  case propSort => apply Derives.propSort <;> assumption
  case propPi => apply Derives.propPi <;> assumption
  case propYes => apply Derives.propYes <;> assumption
  case propNo => apply Derives.propNo <;> assumption
  case guardData => apply Derives.guardData
  case guardProp => apply Derives.guardProp ; assumption
  case projPropIO => apply Derives.projPropIO
  case projPropFull => apply Derives.projPropFull ; assumption
  case projType => apply Derives.projType <;> assumption
  case projFieldsDone => apply Derives.projFieldsDone
  case projFieldsUses => apply Derives.projFieldsUses <;> assumption
  case projFieldsAvoids => apply Derives.projFieldsAvoids <;> assumption

/-- Restricting a derivation to a larger permitted set preserves its rule tree. -/
theorem ScopedDerives.mono {W : World} {R : Reading V} {a b : Name → Prop} {Δ J}
    (h : ScopedDerives W R a Δ J) (hab : ∀ n, a n → b n) : ScopedDerives W R b Δ J := by
  induction h
  case bound => apply ScopedDerives.bound <;> first | assumption | exact Supported.mono ‹_› hab
  case free => apply ScopedDerives.free <;> first | assumption | exact Supported.mono ‹_› hab
  case sort => apply ScopedDerives.sort <;> first | assumption | exact Supported.mono ‹_› hab
  case const => apply ScopedDerives.const <;> first | assumption | exact Supported.mono ‹_› hab
  case nat => apply ScopedDerives.nat <;> first | assumption | exact Supported.mono ‹_› hab
  case str => apply ScopedDerives.str <;> first | assumption | exact Supported.mono ‹_› hab
  case lam => apply ScopedDerives.lam <;> first | assumption | exact Supported.mono ‹_› hab
  case pi => apply ScopedDerives.pi <;> first | assumption | exact Supported.mono ‹_› hab
  case app => apply ScopedDerives.app <;> first | assumption | exact Supported.mono ‹_› hab
  case letE => apply ScopedDerives.letE <;> first | assumption | exact Supported.mono ‹_› hab
  case proj => apply ScopedDerives.proj <;> first | assumption | exact Supported.mono ‹_› hab
  case beta => apply ScopedDerives.beta <;> first | assumption | exact Supported.mono ‹_› hab
  case succLit => apply ScopedDerives.succLit <;> first | assumption | exact Supported.mono ‹_› hab
  case neutralApp => apply ScopedDerives.neutralApp <;> first | assumption | exact Supported.mono ‹_› hab
  case elimsNil => apply ScopedDerives.elimsNil <;> exact Supported.mono ‹_› hab
  case elimsApp => apply ScopedDerives.elimsApp <;> first | assumption | exact Supported.mono ‹_› hab
  case elimsProjRed => apply ScopedDerives.elimsProjRed <;> first | assumption | exact Supported.mono ‹_› hab
  case elimsProj => apply ScopedDerives.elimsProj <;> first | assumption | exact Supported.mono ‹_› hab
  case ctorProj => apply ScopedDerives.ctorProj <;> first | assumption | exact Supported.mono ‹_› hab
  case neutralProj => apply ScopedDerives.neutralProj <;> first | assumption | exact Supported.mono ‹_› hab
  case strProj => apply ScopedDerives.strProj <;> first | assumption | exact Supported.mono ‹_› hab
  case strNil => apply ScopedDerives.strNil <;> first | assumption | exact Supported.mono ‹_› hab
  case strCons => apply ScopedDerives.strCons <;> first | assumption | exact Supported.mono ‹_› hab
  case strCtor => apply ScopedDerives.strCtor <;> first | assumption | exact Supported.mono ‹_› hab
  case stringIO => apply ScopedDerives.stringIO <;> first | assumption | exact Supported.mono ‹_› hab
  case stringFull => apply ScopedDerives.stringFull <;> first | assumption | exact Supported.mono ‹_› hab
  case asLit => apply ScopedDerives.asLit <;> first | assumption | exact Supported.mono ‹_› hab
  case asZero => apply ScopedDerives.asZero <;> first | assumption | exact Supported.mono ‹_› hab
  case asSucc => apply ScopedDerives.asSucc <;> first | assumption | exact Supported.mono ‹_› hab
  case whnfRefl => apply ScopedDerives.whnfRefl <;> exact Supported.mono ‹_› hab
  case whnfStep => apply ScopedDerives.whnfStep <;> first | assumption | exact Supported.mono ‹_› hab
  case stepLocal => apply ScopedDerives.stepLocal <;> first | assumption | exact Supported.mono ‹_› hab
  case stepNative => apply ScopedDerives.stepNative <;> first | assumption | exact Supported.mono ‹_› hab
  case stepDelta => apply ScopedDerives.stepDelta <;> first | assumption | exact Supported.mono ‹_› hab
  case stepIota => apply ScopedDerives.stepIota <;> first | assumption | exact Supported.mono ‹_› hab
  case stepQuot => apply ScopedDerives.stepQuot <;> first | assumption | exact Supported.mono ‹_› hab
  case iotaPlain => apply ScopedDerives.iotaPlain <;> exact Supported.mono ‹_› hab
  case iotaKLike => apply ScopedDerives.iotaKLike <;> first | assumption | exact Supported.mono ‹_› hab
  case etaSame => apply ScopedDerives.etaSame <;> exact Supported.mono ‹_› hab
  case etaExpand => apply ScopedDerives.etaExpand <;> first | assumption | exact Supported.mono ‹_› hab
  case litSame => apply ScopedDerives.litSame <;> exact Supported.mono ‹_› hab
  case litNat => apply ScopedDerives.litNat <;> first | assumption | exact Supported.mono ‹_› hab
  case litStr => apply ScopedDerives.litStr <;> first | assumption | exact Supported.mono ‹_› hab
  case checkK => apply ScopedDerives.checkK <;> exact Supported.mono ‹_› hab
  case checkPositive => apply ScopedDerives.checkPositive <;> first | assumption | exact Supported.mono ‹_› hab
  case checkFamily => apply ScopedDerives.checkFamily <;> first | assumption | exact Supported.mono ‹_› hab
  case quotNoLevel => apply ScopedDerives.quotNoLevel <;> exact Supported.mono ‹_› hab
  case quotPositive => apply ScopedDerives.quotPositive <;> first | assumption | exact Supported.mono ‹_› hab
  case quotFamily => apply ScopedDerives.quotFamily <;> first | assumption | exact Supported.mono ‹_› hab
  case kCtor => apply ScopedDerives.kCtor <;> first | assumption | exact Supported.mono ‹_› hab
  case structEta => apply ScopedDerives.structEta <;> first | assumption | exact Supported.mono ‹_› hab
  case etaNotProp => apply ScopedDerives.etaNotProp <;> first | assumption | exact Supported.mono ‹_› hab
  case etaProofOnly => apply ScopedDerives.etaProofOnly <;> first | assumption | exact Supported.mono ‹_› hab
  case etaFieldsDone => apply ScopedDerives.etaFieldsDone <;> exact Supported.mono ‹_› hab
  case etaFieldsNext => apply ScopedDerives.etaFieldsNext <;> first | assumption | exact Supported.mono ‹_› hab
  case proofOnly => apply ScopedDerives.proofOnly <;> first | assumption | exact Supported.mono ‹_› hab
  case fieldsEnd => apply ScopedDerives.fieldsEnd <;> first | assumption | exact Supported.mono ‹_› hab
  case fieldsNext => apply ScopedDerives.fieldsNext <;> first | assumption | exact Supported.mono ‹_› hab
  case instNil => apply ScopedDerives.instNil <;> exact Supported.mono ‹_› hab
  case instCons => apply ScopedDerives.instCons <;> first | assumption | exact Supported.mono ‹_› hab
  case majorPremise => apply ScopedDerives.majorPremise <;> first | assumption | exact Supported.mono ‹_› hab
  case sameFamily => apply ScopedDerives.sameFamily <;> first | assumption | exact Supported.mono ‹_› hab
  case convArgsNil => apply ScopedDerives.convArgsNil <;> exact Supported.mono ‹_› hab
  case convArgsCons => apply ScopedDerives.convArgsCons <;> first | assumption | exact Supported.mono ‹_› hab
  case convRefl => apply ScopedDerives.convRefl <;> exact Supported.mono ‹_› hab
  case convClosure => apply ScopedDerives.convClosure <;> first | assumption | exact Supported.mono ‹_› hab
  case convStr => apply ScopedDerives.convStr <;> first | assumption | exact Supported.mono ‹_› hab
  case convLam => apply ScopedDerives.convLam <;> first | assumption | exact Supported.mono ‹_› hab
  case bodiesLam => apply ScopedDerives.bodiesLam <;> first | assumption | exact Supported.mono ‹_› hab
  case bodiesTyped => apply ScopedDerives.bodiesTyped <;> first | assumption | exact Supported.mono ‹_› hab
  case convPi => apply ScopedDerives.convPi <;> first | assumption | exact Supported.mono ‹_› hab
  case convNatSucc => apply ScopedDerives.convNatSucc <;> first | assumption | exact Supported.mono ‹_› hab
  case convNatZero => apply ScopedDerives.convNatZero <;> first | assumption | exact Supported.mono ‹_› hab
  case convSpines => apply ScopedDerives.convSpines <;> first | assumption | exact Supported.mono ‹_› hab
  case convStepL => apply ScopedDerives.convStepL <;> first | assumption | exact Supported.mono ‹_› hab
  case convStepR => apply ScopedDerives.convStepR <;> first | assumption | exact Supported.mono ‹_› hab
  case convCong => apply ScopedDerives.convCong <;> first | assumption | exact Supported.mono ‹_› hab
  case convProof => apply ScopedDerives.convProof <;> first | assumption | exact Supported.mono ‹_› hab
  case convEta => apply ScopedDerives.convEta <;> first | assumption | exact Supported.mono ‹_› hab
  case convEtaR => apply ScopedDerives.convEtaR <;> first | assumption | exact Supported.mono ‹_› hab
  case convNatL => apply ScopedDerives.convNatL <;> first | assumption | exact Supported.mono ‹_› hab
  case convNatR => apply ScopedDerives.convNatR <;> first | assumption | exact Supported.mono ‹_› hab
  case convStrL => apply ScopedDerives.convStrL <;> first | assumption | exact Supported.mono ‹_› hab
  case convStrR => apply ScopedDerives.convStrR <;> first | assumption | exact Supported.mono ‹_› hab
  case convStructEta => apply ScopedDerives.convStructEta <;> first | assumption | exact Supported.mono ‹_› hab
  case convStructEtaR => apply ScopedDerives.convStructEtaR <;> first | assumption | exact Supported.mono ‹_› hab
  case convUnit => apply ScopedDerives.convUnit <;> first | assumption | exact Supported.mono ‹_› hab
  case etaConv => apply ScopedDerives.etaConv <;> first | assumption | exact Supported.mono ‹_› hab
  case etaConvNil => apply ScopedDerives.etaConvNil <;> exact Supported.mono ‹_› hab
  case etaConvCons => apply ScopedDerives.etaConvCons <;> first | assumption | exact Supported.mono ‹_› hab
  case congConv => apply ScopedDerives.congConv <;> first | assumption | exact Supported.mono ‹_› hab
  case congClosure => apply ScopedDerives.congClosure <;> first | assumption | exact Supported.mono ‹_› hab
  case congNeutral => apply ScopedDerives.congNeutral <;> first | assumption | exact Supported.mono ‹_› hab
  case congLam => apply ScopedDerives.congLam <;> first | assumption | exact Supported.mono ‹_› hab
  case congPi => apply ScopedDerives.congPi <;> first | assumption | exact Supported.mono ‹_› hab
  case congElimsNil => apply ScopedDerives.congElimsNil <;> exact Supported.mono ‹_› hab
  case congElimsApp => apply ScopedDerives.congElimsApp <;> first | assumption | exact Supported.mono ‹_› hab
  case congElimsProj => apply ScopedDerives.congElimsProj <;> first | assumption | exact Supported.mono ‹_› hab
  case spinesNil => apply ScopedDerives.spinesNil <;> exact Supported.mono ‹_› hab
  case spinesApp => apply ScopedDerives.spinesApp <;> first | assumption | exact Supported.mono ‹_› hab
  case spinesProj => apply ScopedDerives.spinesProj <;> first | assumption | exact Supported.mono ‹_› hab
  case spinesProof => apply ScopedDerives.spinesProof <;> first | assumption | exact Supported.mono ‹_› hab
  case spinesAbsent => apply ScopedDerives.spinesAbsent <;> first | assumption | exact Supported.mono ‹_› hab
  case sigArg => apply ScopedDerives.sigArg <;> first | assumption | exact Supported.mono ‹_› hab
  case teleHere => apply ScopedDerives.teleHere <;> first | assumption | exact Supported.mono ‹_› hab
  case teleNext => apply ScopedDerives.teleNext <;> first | assumption | exact Supported.mono ‹_› hab
  case domLam => apply ScopedDerives.domLam <;> first | assumption | exact Supported.mono ‹_› hab
  case domPi => apply ScopedDerives.domPi <;> first | assumption | exact Supported.mono ‹_› hab
  case domLamType => apply ScopedDerives.domLamType <;> exact Supported.mono ‹_› hab
  case constType => apply ScopedDerives.constType <;> first | assumption | exact Supported.mono ‹_› hab
  case headRigid => apply ScopedDerives.headRigid <;> exact Supported.mono ‹_› hab
  case headLoc => apply ScopedDerives.headLoc <;> exact Supported.mono ‹_› hab
  case headConst => apply ScopedDerives.headConst <;> first | assumption | exact Supported.mono ‹_› hab
  case inferBound => apply ScopedDerives.inferBound <;> first | assumption | exact Supported.mono ‹_› hab
  case inferFree => apply ScopedDerives.inferFree <;> first | assumption | exact Supported.mono ‹_› hab
  case inferSort => apply ScopedDerives.inferSort <;> first | assumption | exact Supported.mono ‹_› hab
  case inferConst => apply ScopedDerives.inferConst <;> first | assumption | exact Supported.mono ‹_› hab
  case inferNat => apply ScopedDerives.inferNat <;> first | assumption | exact Supported.mono ‹_› hab
  case inferStr => apply ScopedDerives.inferStr <;> first | assumption | exact Supported.mono ‹_› hab
  case appIOUses => apply ScopedDerives.appIOUses <;> first | assumption | exact Supported.mono ‹_› hab
  case appIOAvoids => apply ScopedDerives.appIOAvoids <;> first | assumption | exact Supported.mono ‹_› hab
  case appFullUses => apply ScopedDerives.appFullUses <;> first | assumption | exact Supported.mono ‹_› hab
  case appFullAvoids => apply ScopedDerives.appFullAvoids <;> first | assumption | exact Supported.mono ‹_› hab
  case lamIO => apply ScopedDerives.lamIO <;> first | assumption | exact Supported.mono ‹_› hab
  case lamFull => apply ScopedDerives.lamFull <;> first | assumption | exact Supported.mono ‹_› hab
  case inferPi => apply ScopedDerives.inferPi <;> first | assumption | exact Supported.mono ‹_› hab
  case letIO => apply ScopedDerives.letIO <;> first | assumption | exact Supported.mono ‹_› hab
  case letFull => apply ScopedDerives.letFull <;> first | assumption | exact Supported.mono ‹_› hab
  case inferProj => apply ScopedDerives.inferProj <;> first | assumption | exact Supported.mono ‹_› hab
  case ioOfFull => apply ScopedDerives.ioOfFull <;> first | assumption | exact Supported.mono ‹_› hab
  case vSortIO => apply ScopedDerives.vSortIO <;> exact Supported.mono ‹_› hab
  case vSortFull => apply ScopedDerives.vSortFull <;> first | assumption | exact Supported.mono ‹_› hab
  case vNat => apply ScopedDerives.vNat <;> first | assumption | exact Supported.mono ‹_› hab
  case vStr => apply ScopedDerives.vStr <;> first | assumption | exact Supported.mono ‹_› hab
  case vLamIO => apply ScopedDerives.vLamIO <;> first | assumption | exact Supported.mono ‹_› hab
  case vLamFull => apply ScopedDerives.vLamFull <;> first | assumption | exact Supported.mono ‹_› hab
  case vPiIO => apply ScopedDerives.vPiIO <;> first | assumption | exact Supported.mono ‹_› hab
  case vPiFull => apply ScopedDerives.vPiFull <;> first | assumption | exact Supported.mono ‹_› hab
  case vLamTypeFull => apply ScopedDerives.vLamTypeFull <;> first | assumption | exact Supported.mono ‹_› hab
  case vNeutral => apply ScopedDerives.vNeutral <;> first | assumption | exact Supported.mono ‹_› hab
  case vtypeVariant => apply ScopedDerives.vtypeVariant <;> first | assumption | exact Supported.mono ‹_› hab
  case spineNil => apply ScopedDerives.spineNil <;> exact Supported.mono ‹_› hab
  case spineAppIO => apply ScopedDerives.spineAppIO <;> first | assumption | exact Supported.mono ‹_› hab
  case spineAppFull => apply ScopedDerives.spineAppFull <;> first | assumption | exact Supported.mono ‹_› hab
  case spineProj => apply ScopedDerives.spineProj <;> first | assumption | exact Supported.mono ‹_› hab
  case instPi => apply ScopedDerives.instPi <;> first | assumption | exact Supported.mono ‹_› hab
  case instLamType => apply ScopedDerives.instLamType <;> first | assumption | exact Supported.mono ‹_› hab
  case levelSort => apply ScopedDerives.levelSort <;> first | assumption | exact Supported.mono ‹_› hab
  case levelPi => apply ScopedDerives.levelPi <;> first | assumption | exact Supported.mono ‹_› hab
  case levelNeutral => apply ScopedDerives.levelNeutral <;> first | assumption | exact Supported.mono ‹_› hab
  case propSort => apply ScopedDerives.propSort <;> first | assumption | exact Supported.mono ‹_› hab
  case propPi => apply ScopedDerives.propPi <;> first | assumption | exact Supported.mono ‹_› hab
  case propYes => apply ScopedDerives.propYes <;> first | assumption | exact Supported.mono ‹_› hab
  case propNo => apply ScopedDerives.propNo <;> first | assumption | exact Supported.mono ‹_› hab
  case guardData => apply ScopedDerives.guardData <;> exact Supported.mono ‹_› hab
  case guardProp => apply ScopedDerives.guardProp <;> first | assumption | exact Supported.mono ‹_› hab
  case projPropIO => apply ScopedDerives.projPropIO <;> exact Supported.mono ‹_› hab
  case projPropFull => apply ScopedDerives.projPropFull <;> first | assumption | exact Supported.mono ‹_› hab
  case projType => apply ScopedDerives.projType <;> first | assumption | exact Supported.mono ‹_› hab
  case projFieldsDone => apply ScopedDerives.projFieldsDone <;> exact Supported.mono ‹_› hab
  case projFieldsUses => apply ScopedDerives.projFieldsUses <;> first | assumption | exact Supported.mono ‹_› hab
  case projFieldsAvoids => apply ScopedDerives.projFieldsAvoids <;> first | assumption | exact Supported.mono ‹_› hab

/-- The derivation-cleanliness premise for semantic soundness. -/
abbrev CleanDerives (history : Spec.DeclHistory) (W : World) (R : Reading V) (Δ : Ctx) (J : Form) :=
  ScopedDerives W R (Spec.Clean history) Δ J

/-- Checked-derivation provenance: every constant used at every rule is an
installed dependency of the declaration being checked. This is the exact
handoff required from checked-source provenance; ordinary `Derives` alone
does not establish it for arbitrary caller-supplied closures or local frames. -/
abbrev DependencyDerives (history : Spec.DeclHistory) (root : Name)
    (W : World) (R : Reading V) (Δ : Ctx) (J : Form) :=
  ScopedDerives W R (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) Δ J

/-- A clean declaration's dependency-scoped checked derivations use only clean
constants, including delta/iota unfoldings and recursive literal expansions. -/
theorem checked_derivation_clean {history root W} {R : Reading V} {Δ J}
    (hc : Spec.Clean history root) (h : DependencyDerives history root W R Δ J) :
    CleanDerives history W R Δ J :=
  h.mono fun _ hn => hc.dependency hn.1 hn.2

end Kernel.Proof.ModelConstruction
