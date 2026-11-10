import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # The induction skeleton over `Derives`

`DerivesCases W M` has one field per rule of `Derives`: from the rule's
premises, each derivation premise together with its motive, the motive holds
at the conclusion. `Derives.induction` is the induction. The skeleton is generic in
the motive, so the joint semantic motive can be refined without touching it.
The file is generated from `Judgments.lean` by `gen-cases.py`. -/

/-- One induction step per rule of `Derives`, for the motive `M`. -/
structure DerivesCases (W : World) (M : Ctx → Form → Prop) : Prop where
  bound : ∀ {Δ σ e i v},
      W.node e = some (.Bound i) →
      σ.cell i.val = some v →
      M Δ (.eval σ e v)
  free : ∀ {Δ σ e i l},
      W.node e = some (.Free i) →
      Δ.locals i.val = some l →
      M Δ (.eval σ e (l.code i.val))
  sort : ∀ {Δ σ e j u v},
      W.node e = some (.Sort j) →
      W.level j = some u →
      v = .sort (u.under σ) →
      M Δ (.eval σ e v)
  const : ∀ {Δ σ e n us ls c v},
      W.node e = some (.Const n us) →
      W.args us = some ls →
      W.ClassFits n c →
      v = .neutral (.const n (ls.map (·.under σ)) c) [] →
      M Δ (.eval σ e v)
  nat : ∀ {Δ σ e b k},
      W.node e = some (.Nat b) →
      Spec.NatReads (alloc.sync.Arc.deref b) k →
      M Δ (.eval σ e (.nat k))
  str : ∀ {Δ σ e s},
      W.node e = some (.Str s) →
      M Δ (.eval σ e (.str e))
  lam : ∀ {Δ σ σ' e d b},
      W.node e = some (.Lam d b) →
      Agree W e σ σ' →
      M Δ (.eval σ e (.lam d σ' b))
  pi : ∀ {Δ σ σ' e d b},
      W.node e = some (.Pi d b) →
      Agree W e σ σ' →
      M Δ (.eval σ e (.pi d σ' b))
  app : ∀ {Δ σ e f a F A R},
      W.node e = some (.App f a) →
      Derives W Δ (.eval σ f F) →
      M Δ (.eval σ f F) →
      Derives W Δ (.eval σ a A) →
      M Δ (.eval σ a A) →
      Derives W Δ (.apply F A R) →
      M Δ (.apply F A R) →
      M Δ (.eval σ e R)
  letE : ∀ {Δ σ e t v b x r},
      W.node e = some (.Let t v b) →
      Derives W Δ (.eval σ v x) →
      M Δ (.eval σ v x) →
      Derives W Δ (.eval (σ.push x) b r) →
      M Δ (.eval (σ.push x) b r) →
      M Δ (.eval σ e r)
  proj : ∀ {Δ σ e n i s S R},
      W.node e = some (.Proj n i s) →
      Derives W Δ (.eval σ s S) →
      M Δ (.eval σ s S) →
      Derives W Δ (.project S n i.val R) →
      M Δ (.project S n i.val R) →
      M Δ (.eval σ e R)
  beta : ∀ {Δ d σ b a r},
      Derives W Δ (.eval (σ.push a) b r) →
      M Δ (.eval (σ.push a) b r) →
      M Δ (.apply (.lam d σ b) a r)
  succLit : ∀ {Δ n us k},
      W.known.nat_succ = some n →
      M Δ (.apply (.neutral (.const n us .Constructor) []) (.nat k) (.nat (k + 1)))
  neutralApp : ∀ {Δ h es a},
      ¬ SuccLit W h es a →
      M Δ (.apply (.neutral h es) a (.neutral h (es ++ [.app a])))
  elimsNil : ∀ {Δ f},
      M Δ (.applyElims f [] f)
  elimsApp : ∀ {Δ f a f' es r},
      Derives W Δ (.apply f a f') →
      M Δ (.apply f a f') →
      Derives W Δ (.applyElims f' es r) →
      M Δ (.applyElims f' es r) →
      M Δ (.applyElims f (.app a :: es) r)
  elimsProjRed : ∀ {Δ f f' n i g es r},
      Reducible f →
      Derives W Δ (.whnf f f') →
      M Δ (.whnf f f') →
      Derives W Δ (.project f' n i g) →
      M Δ (.project f' n i g) →
      Derives W Δ (.applyElims g es r) →
      M Δ (.applyElims g es r) →
      M Δ (.applyElims f (.proj n i :: es) r)
  elimsProj : ∀ {Δ f n i g es r},
      ¬ Reducible f →
      Derives W Δ (.project f n i g) →
      M Δ (.project f n i g) →
      Derives W Δ (.applyElims g es r) →
      M Δ (.applyElims g es r) →
      M Δ (.applyElims f (.proj n i :: es) r)
  ctorProj : ∀ {Δ c us es n i d p f r},
      W.decl c = some d →
      d.kind = .Constructor n p f →
      NoProj es →
      es[p.val + i]? = some (.app r) →
      M Δ (.project (.neutral (.const c us .Constructor) es) n i r)
  neutralProj : ∀ {Δ h es n i},
      ProjStuck W h es n i →
      M Δ (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i])))
  strProj : ∀ {Δ e c c' n i r},
      Derives W Δ (.strCtor (.str e) c) →
      M Δ (.strCtor (.str e) c) →
      Derives W Δ (.whnf c c') →
      M Δ (.whnf c c') →
      Derives W Δ (.project c' n i r) →
      M Δ (.project c' n i r) →
      M Δ (.project (.str e) n i r)
  strNil : ∀ {Δ check ch ni co cn ol chC niC r T},
      W.Known W.known.char_ ch →
      W.Known W.known.list_nil ni →
      W.Known W.known.list_cons co →
      W.Known W.known.char_of_nat cn →
      W.Known W.known.string_of_list ol →
      W.Named ch [] chC →
      W.Named ni [Lvl.zero] niC →
      Derives W Δ (.apply niC chC r) →
      M Δ (.apply niC chC r) →
      (check = true → Derives W Δ (.vtype .full r T)) →
      (check = true → M Δ (.vtype .full r T)) →
      M Δ (.strList check [] r)
  strCons : ∀ {Δ check c cs ch co cn chC coC cnC L C1 Ch P r T},
      Derives W Δ (.strList check cs L) →
      M Δ (.strList check cs L) →
      W.Known W.known.char_ ch →
      W.Known W.known.list_cons co →
      W.Known W.known.char_of_nat cn →
      W.Named ch [] chC →
      W.Named co [Lvl.zero] coC →
      W.Named cn [] cnC →
      Derives W Δ (.apply coC chC C1) →
      M Δ (.apply coC chC C1) →
      Derives W Δ (.apply cnC (.nat c.toNat) Ch) →
      M Δ (.apply cnC (.nat c.toNat) Ch) →
      Derives W Δ (.apply C1 Ch P) →
      M Δ (.apply C1 Ch P) →
      Derives W Δ (.apply P L r) →
      M Δ (.apply P L r) →
      (check = true → Derives W Δ (.vtype .full r T)) →
      (check = true → M Δ (.vtype .full r T)) →
      M Δ (.strList check (c :: cs) r)
  strCtor : ∀ {Δ e s L ol olC r},
      W.node e = some (.Str s) →
      Derives W Δ (.strList false (alloc.sync.Arc.deref s).toList L) →
      M Δ (.strList false (alloc.sync.Arc.deref s).toList L) →
      W.Known W.known.string_of_list ol →
      W.Named ol [] olC →
      Derives W Δ (.apply olC L r) →
      M Δ (.apply olC L r) →
      M Δ (.strCtor (.str e) r)
  stringIO : ∀ {Δ e n τ},
      W.Known W.known.string n →
      W.Named n [] τ →
      M Δ (.stringType .io (.str e) τ)
  stringFull : ∀ {Δ e s n τ τ' L ol olC C A dir},
      W.Known W.known.string n →
      W.Named n [] τ →
      W.node e = some (.Str s) →
      Derives W Δ (.strList true (alloc.sync.Arc.deref s).toList L) →
      M Δ (.strList true (alloc.sync.Arc.deref s).toList L) →
      W.Known W.known.string_of_list ol →
      W.Named ol [] olC →
      Derives W Δ (.apply olC L C) →
      M Δ (.apply olC L C) →
      Derives W Δ (.vtype .full C A) →
      M Δ (.vtype .full C A) →
      (dir = true → Derives W Δ (.conv A τ')) →
      (dir = true → M Δ (.conv A τ')) →
      (dir = false → Derives W Δ (.conv τ' A)) →
      (dir = false → M Δ (.conv τ' A)) →
      W.Named n [] τ' →
      M Δ (.stringType .full (.str e) τ)
  asLit : ∀ {Δ v k},
      Derives W Δ (.whnf v (.nat k)) →
      M Δ (.whnf v (.nat k)) →
      M Δ (.asNat v k)
  asZero : ∀ {Δ v c us},
      Derives W Δ (.whnf v (.neutral (.const c us .Constructor) [])) →
      M Δ (.whnf v (.neutral (.const c us .Constructor) [])) →
      W.known.nat_zero = some c →
      M Δ (.asNat v 0)
  asSucc : ∀ {Δ v c us a k},
      Derives W Δ (.whnf v (.neutral (.const c us .Constructor) [.app a])) →
      M Δ (.whnf v (.neutral (.const c us .Constructor) [.app a])) →
      W.known.nat_succ = some c →
      Derives W Δ (.asNat a k) →
      M Δ (.asNat a k) →
      M Δ (.asNat v (k + 1))
  whnfRefl : ∀ {Δ v},
      M Δ (.whnf v v)
  whnfStep : ∀ {Δ v v' r},
      Derives W Δ (.step v v') →
      M Δ (.step v v') →
      Derives W Δ (.whnf v' r) →
      M Δ (.whnf v' r) →
      M Δ (.whnf v r)
  stepLocal : ∀ {Δ lid i ty value es h r},
      Derives W Δ (.eval (.mk id []) value h) →
      M Δ (.eval (.mk id []) value h) →
      Derives W Δ (.applyElims h es r) →
      M Δ (.applyElims h es r) →
      M Δ (.step (.neutral (.loc lid i ty (some value)) es) r)
  stepNative : ∀ {Δ n us a b op x y r},
      W.ClassIs n .Definition →
      W.natOp n = some op →
      W.authorized n →
      Derives W Δ (.asNat a x) →
      M Δ (.asNat a x) →
      Derives W Δ (.asNat b y) →
      M Δ (.asNat b y) →
      NativeResult W op x y r →
      M Δ (.step (.neutral (.const n us .Definition) [.app a, .app b]) r)
  stepDelta : ∀ {Δ n us es d value hints h r},
      W.decl n = some d →
      d.kind = .Definition value hints →
      d.Safe →
      d.params.length = us.length →
      Derives W Δ (.eval (CEnv.root d.params us) value h) →
      M Δ (.eval (CEnv.root d.params us) value h) →
      Derives W Δ (.applyElims h es r) →
      M Δ (.applyElims h es r) →
      M Δ (.step (.neutral (.const n us .Definition) es) r)
  stepIota : ∀ {Δ n us es d np ni nm nmin rules k induct m0 m1 m2 m3 c cus ces cargs rule cd cparent cparams fields rhs r1 r},
      W.decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k induct →
      d.params.length = us.length →
      (leadingArgs es).1[np.val + nm.val + nmin.val + ni.val]? = some m0 →
      Derives W Δ (.iotaK k induct np.val m0 m1) →
      M Δ (.iotaK k induct np.val m0 m1) →
      Derives W Δ (.iotaEta induct m1 m2) →
      M Δ (.iotaEta induct m1 m2) →
      Derives W Δ (.whnf m2 m3) →
      M Δ (.whnf m2 m3) →
      Derives W Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) ces)) →
      M Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) ces)) →
      appArgs ces = some cargs →
      rules.val.find? (·.ctor = c) = some rule →
      W.decl c = some cd →
      cd.kind = .Constructor cparent cparams fields →
      fields = rule.nfields →
      cargs.length = cparams.val + fields.val →
      Derives W Δ (.iotaCheck k n us ((leadingArgs es).1.take (np.val + nm.val + nmin.val + ni.val)) (.neutral (.const c cus .Constructor) ces)) →
      M Δ (.iotaCheck k n us ((leadingArgs es).1.take (np.val + nm.val + nmin.val + ni.val)) (.neutral (.const c cus .Constructor) ces)) →
      Derives W Δ (.eval (CEnv.root d.params us) rule.rhs rhs) →
      M Δ (.eval (CEnv.root d.params us) rule.rhs rhs) →
      Derives W Δ (.applyElims rhs (appElims ((leadingArgs es).1.take (np.val + nm.val + nmin.val) ++ cargs.drop (cargs.length - rule.nfields.val) ++ (leadingArgs es).1.drop (np.val + nm.val + nmin.val + ni.val + 1))) r1) →
      M Δ (.applyElims rhs (appElims ((leadingArgs es).1.take (np.val + nm.val + nmin.val) ++ cargs.drop (cargs.length - rule.nfields.val) ++ (leadingArgs es).1.drop (np.val + nm.val + nmin.val + ni.val + 1))) r1) →
      Derives W Δ (.applyElims r1 (leadingArgs es).2 r) →
      M Δ (.applyElims r1 (leadingArgs es).2 r) →
      M Δ (.step (.neutral (.const n us .Recursor) es) r)
  stepQuot : ∀ {Δ n us c es m0 mc mus x0 x1 rep f r1 r2 r},
      (c = .QuotLift ∨ c = .QuotInd) →
      W.ClassIs n c →
      (leadingArgs es).1[quotMajor c]? = some m0 →
      Derives W Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) →
      M Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) →
      Derives W Δ (.quotCheck n us ((leadingArgs es).1.take (quotMajor c)) (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) →
      M Δ (.quotCheck n us ((leadingArgs es).1.take (quotMajor c)) (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) →
      (leadingArgs es).1[3]? = some f →
      Derives W Δ (.apply f rep r1) →
      M Δ (.apply f rep r1) →
      Derives W Δ (.applyElims r1 (appElims ((leadingArgs es).1.drop (quotMajor c + 1))) r2) →
      M Δ (.applyElims r1 (appElims ((leadingArgs es).1.drop (quotMajor c + 1))) r2) →
      Derives W Δ (.applyElims r2 (leadingArgs es).2 r) →
      M Δ (.applyElims r2 (leadingArgs es).2 r) →
      M Δ (.step (.neutral (.const n us c) es) r)
  iotaPlain : ∀ {Δ induct np m},
      M Δ (.iotaK false induct np m m)
  iotaKLike : ∀ {Δ induct np m c},
      Derives W Δ (.kCtor induct np m c) →
      M Δ (.kCtor induct np m c) →
      M Δ (.iotaK true induct np m c)
  etaSame : ∀ {Δ induct m},
      M Δ (.iotaEta induct m m)
  etaExpand : ∀ {Δ induct m r},
      ¬ IsCtorV m →
      Derives W Δ (.structEta induct m r) →
      M Δ (.structEta induct m r) →
      M Δ (.iotaEta induct m r)
  litSame : ∀ {Δ m},
      M Δ (.iotaLit m m)
  litNat : ∀ {Δ k c},
      NatCtor W k c →
      M Δ (.iotaLit (.nat k) c)
  litStr : ∀ {Δ e c c'},
      Derives W Δ (.strCtor (.str e) c) →
      M Δ (.strCtor (.str e) c) →
      Derives W Δ (.whnf c c') →
      M Δ (.whnf c c') →
      M Δ (.iotaLit (.str e) c')
  checkK : ∀ {Δ n us pre m},
      M Δ (.iotaCheck true n us pre m)
  checkPositive : ∀ {Δ n us pre m E S l},
      Derives W Δ (.majorPremise n us pre E) →
      M Δ (.majorPremise n us pre E) →
      Derives W Δ (.vtype .io E S) →
      M Δ (.vtype .io E S) →
      Derives W Δ (.whnf S (.sort l)) →
      M Δ (.whnf S (.sort l)) →
      l.Positive →
      M Δ (.iotaCheck false n us pre m)
  checkFamily : ∀ {Δ n us pre m E S l ps sc A},
      Derives W Δ (.majorPremise n us pre E) →
      M Δ (.majorPremise n us pre E) →
      Derives W Δ (.vtype .io E S) →
      M Δ (.vtype .io E S) →
      Derives W Δ (.whnf S (.sort l)) →
      M Δ (.whnf S (.sort l)) →
      Derives W (Δ.rescope ps sc) (.vtype .full m A) →
      M (Δ.rescope ps sc) (.vtype .full m A) →
      Derives W Δ (.sameFamily A E) →
      M Δ (.sameFamily A E) →
      M Δ (.iotaCheck false n us pre m)
  quotNoLevel : ∀ {Δ n pre m},
      M Δ (.quotCheck n [] pre m)
  quotPositive : ∀ {Δ n l us pre m},
      l.Positive →
      M Δ (.quotCheck n (l :: us) pre m)
  quotFamily : ∀ {Δ n l us pre m E ps sc A},
      Derives W Δ (.majorPremise n (l :: us) pre E) →
      M Δ (.majorPremise n (l :: us) pre E) →
      Derives W (Δ.rescope ps sc) (.vtype .full m A) →
      M (Δ.rescope ps sc) (.vtype .full m A) →
      Derives W Δ (.sameFamily A E) →
      M Δ (.sameFamily A E) →
      M Δ (.quotCheck n (l :: us) pre m)
  kCtor : ∀ {Δ induct np m ty i ls ci tes targs id inp ini ctors recursive reflexive nested all ctor cc c ct dir},
      Derives W Δ (.vtype .io m ty) →
      M Δ (.vtype .io m ty) →
      Derives W Δ (.whnf ty (.neutral (.const i ls ci) tes)) →
      M Δ (.whnf ty (.neutral (.const i ls ci) tes)) →
      i = induct →
      appArgs tes = some targs →
      np ≤ targs.length →
      W.decl i = some id →
      id.kind = .Inductive inp ini ctors recursive reflexive nested all →
      ctors.val.head? = some ctor →
      W.Named ctor ls cc →
      Derives W Δ (.applyElims cc (appElims (targs.take np)) c) →
      M Δ (.applyElims cc (appElims (targs.take np)) c) →
      Derives W Δ (.vtype .io c ct) →
      M Δ (.vtype .io c ct) →
      (dir = true → Derives W Δ (.conv ct (.neutral (.const i ls ci) tes))) →
      (dir = true → M Δ (.conv ct (.neutral (.const i ls ci) tes))) →
      (dir = false → Derives W Δ (.conv (.neutral (.const i ls ci) tes) ct)) →
      (dir = false → M Δ (.conv (.neutral (.const i ls ci) tes) ct)) →
      M Δ (.kCtor induct np m c)
  structEta : ∀ {Δ induct m ty ls ci tes targs d params ni ctors recursive reflexive nested all ctor cd cparent cparams fields cc r0 r},
      NonrecStructure W induct →
      m.IsNeutral →
      Derives W Δ (.vtype .io m ty) →
      M Δ (.vtype .io m ty) →
      Derives W Δ (.whnf ty (.neutral (.const induct ls ci) tes)) →
      M Δ (.whnf ty (.neutral (.const induct ls ci) tes)) →
      appArgs tes = some targs →
      Derives W Δ (.etaProp (.neutral (.const induct ls ci) tes) induct ls targs) →
      M Δ (.etaProp (.neutral (.const induct ls ci) tes) induct ls targs) →
      W.decl induct = some d →
      d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor →
      W.decl ctor = some cd →
      cd.kind = .Constructor cparent cparams fields →
      params.val ≤ targs.length →
      W.Named ctor ls cc →
      Derives W Δ (.applyElims cc (appElims (targs.take params.val)) r0) →
      M Δ (.applyElims cc (appElims (targs.take params.val)) r0) →
      Derives W Δ (.etaFields m induct 0 fields.val r0 r) →
      M Δ (.etaFields m induct 0 fields.val r0 r) →
      M Δ (.structEta induct m r)
  etaNotProp : ∀ {Δ ty induct us targs},
      Derives W Δ (.isProp ty false) →
      M Δ (.isProp ty false) →
      M Δ (.etaProp ty induct us targs)
  etaProofOnly : ∀ {Δ ty induct us targs},
      Derives W Δ (.isProp ty true) →
      M Δ (.isProp ty true) →
      Derives W Δ (.proofOnly induct us targs) →
      M Δ (.proofOnly induct us targs) →
      M Δ (.etaProp ty induct us targs)
  etaFieldsDone : ∀ {Δ m induct f acc},
      M Δ (.etaFields m induct f f acc acc)
  etaFieldsNext : ∀ {Δ m induct f fields acc p acc' r},
      f < fields →
      Derives W Δ (.project m induct f p) →
      M Δ (.project m induct f p) →
      Derives W Δ (.apply acc p acc') →
      M Δ (.apply acc p acc') →
      Derives W Δ (.etaFields m induct (f + 1) fields acc' r) →
      M Δ (.etaFields m induct (f + 1) fields acc' r) →
      M Δ (.etaFields m induct f fields acc r)
  proofOnly : ∀ {Δ induct us targs d params ni ctors recursive reflexive nested all ctor T0 T},
      W.decl induct = some d →
      d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor →
      params.val ≤ targs.length →
      Derives W Δ (.constType ctor us T0) →
      M Δ (.constType ctor us T0) →
      Derives W Δ (.instMany T0 (targs.take params.val) T) →
      M Δ (.instMany T0 (targs.take params.val) T) →
      Derives W Δ (.fieldsProofs T) →
      M Δ (.fieldsProofs T) →
      M Δ (.proofOnly induct us targs)
  fieldsEnd : ∀ {Δ T P},
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      ¬ IsPi P →
      M Δ (.fieldsProofs T)
  fieldsNext : ∀ {Δ T P D k B},
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.dom P D) →
      M Δ (.dom P D) →
      Derives W Δ (.isProp D true) →
      M Δ (.isProp D true) →
      P.Below k →
      D.Below k →
      Derives W Δ (.inst P (.rigidVar k D) B) →
      M Δ (.inst P (.rigidVar k D) B) →
      Derives W Δ (.fieldsProofs B) →
      M Δ (.fieldsProofs B) →
      M Δ (.fieldsProofs T)
  instNil : ∀ {Δ T},
      M Δ (.instMany T [] T)
  instCons : ∀ {Δ T P a args T' R},
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.inst P a T') →
      M Δ (.inst P a T') →
      Derives W Δ (.instMany T' args R) →
      M Δ (.instMany T' args R) →
      M Δ (.instMany T (a :: args) R)
  majorPremise : ∀ {Δ n us pre T T' P D},
      Derives W Δ (.constType n us T) →
      M Δ (.constType n us T) →
      Derives W Δ (.instMany T pre T') →
      M Δ (.instMany T pre T') →
      Derives W Δ (.whnf T' P) →
      M Δ (.whnf T' P) →
      IsPi P →
      Derives W Δ (.dom P D) →
      M Δ (.dom P D) →
      M Δ (.majorPremise n us pre D)
  sameFamily : ∀ {Δ A E n ls ca aes ce ees aa ea},
      Derives W Δ (.whnf A (.neutral (.const n ls ca) aes)) →
      M Δ (.whnf A (.neutral (.const n ls ca) aes)) →
      Derives W Δ (.whnf E (.neutral (.const n ls ce) ees)) →
      M Δ (.whnf E (.neutral (.const n ls ce) ees)) →
      appArgs aes = some aa →
      appArgs ees = some ea →
      aa.length = ea.length →
      Derives W Δ (.convArgs aa ea) →
      M Δ (.convArgs aa ea) →
      M Δ (.sameFamily A E)
  convArgsNil : ∀ {Δ},
      M Δ (.convArgs [] [])
  convArgsCons : ∀ {Δ x xs y ys dir},
      (dir = true → Derives W Δ (.conv x y)) →
      (dir = true → M Δ (.conv x y)) →
      (dir = false → Derives W Δ (.conv y x)) →
      (dir = false → M Δ (.conv y x)) →
      Derives W Δ (.convArgs xs ys) →
      M Δ (.convArgs xs ys) →
      M Δ (.convArgs (x :: xs) (y :: ys))
  convRefl : ∀ {Δ x},
      M Δ (.conv x x)
  convClosure : ∀ {Δ x y},
      SameClosure W x y →
      M Δ (.conv x y)
  convStr : ∀ {Δ a b s},
      W.node a = some (.Str s) →
      W.node b = some (.Str s) →
      M Δ (.conv (.str a) (.str b))
  convLam : ∀ {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB},
      Derives W Δ (.dom (.lam d1 σ1 b1) dx) →
      M Δ (.dom (.lam d1 σ1 b1) dx) →
      Derives W Δ (.dom (.lam d2 σ2 b2) dy) →
      M Δ (.dom (.lam d2 σ2 b2) dy) →
      (dirD = true → Derives W Δ (.conv dx dy)) →
      (dirD = true → M Δ (.conv dx dy)) →
      (dirD = false → Derives W Δ (.conv dy dx)) →
      (dirD = false → M Δ (.conv dy dx)) →
      σ1.Below k →
      σ2.Below k →
      dx.Below k →
      dy.Below k →
      Derives W Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) →
      M Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) →
      Derives W Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') →
      M Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') →
      Derives W Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) (.rigidVar k dx) bx by') →
      M Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) (.rigidVar k dx) bx by') →
      (dirB = true → Derives W Δ (.conv bx by')) →
      (dirB = true → M Δ (.conv bx by')) →
      (dirB = false → Derives W Δ (.conv by' bx)) →
      (dirB = false → M Δ (.conv by' bx)) →
      M Δ (.conv (.lam d1 σ1 b1) (.lam d2 σ2 b2))
  bodiesLam : ∀ {Δ x y v bx by'},
      IsLam bx →
      IsLam by' →
      M Δ (.lamBodies x y v bx by')
  bodiesTyped : ∀ {Δ d1 σ1 b1 d2 σ2 b2 v bx by' ps sc tx ty dir},
      Derives W (Δ.rescope ps sc) (.infer .full (σ1.push v) b1 tx) →
      M (Δ.rescope ps sc) (.infer .full (σ1.push v) b1 tx) →
      Derives W (Δ.rescope ps sc) (.infer .full (σ2.push v) b2 ty) →
      M (Δ.rescope ps sc) (.infer .full (σ2.push v) b2 ty) →
      (dir = true → Derives W Δ (.conv tx ty)) →
      (dir = true → M Δ (.conv tx ty)) →
      (dir = false → Derives W Δ (.conv ty tx)) →
      (dir = false → M Δ (.conv ty tx)) →
      M Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) v bx by')
  convPi : ∀ {Δ x y dx dy k bx by' dirD dirB},
      IsPi x →
      IsPi y →
      Derives W Δ (.dom x dx) →
      M Δ (.dom x dx) →
      Derives W Δ (.dom y dy) →
      M Δ (.dom y dy) →
      (dirD = true → Derives W Δ (.conv dx dy)) →
      (dirD = true → M Δ (.conv dx dy)) →
      (dirD = false → Derives W Δ (.conv dy dx)) →
      (dirD = false → M Δ (.conv dy dx)) →
      x.Below k →
      y.Below k →
      dx.Below k →
      dy.Below k →
      Derives W Δ (.inst x (.rigidVar k dx) bx) →
      M Δ (.inst x (.rigidVar k dx) bx) →
      Derives W Δ (.inst y (.rigidVar k dx) by') →
      M Δ (.inst y (.rigidVar k dx) by') →
      (dirB = true → Derives W Δ (.conv bx by')) →
      (dirB = true → M Δ (.conv bx by')) →
      (dirB = false → Derives W Δ (.conv by' bx)) →
      (dirB = false → M Δ (.conv by' bx)) →
      M Δ (.conv x y)
  convNatSucc : ∀ {Δ x y px py},
      natPred W x = some px →
      natPred W y = some py →
      Derives W Δ (.conv px py) →
      M Δ (.conv px py) →
      M Δ (.conv x y)
  convNatZero : ∀ {Δ x y},
      NatZero W x →
      NatZero W y →
      M Δ (.conv x y)
  convSpines : ∀ {Δ hx ex hy ey},
      SameHead hx hy →
      Derives W Δ (.spines hx ex ey) →
      M Δ (.spines hx ex ey) →
      M Δ (.conv (.neutral hx ex) (.neutral hy ey))
  convStepL : ∀ {Δ x x' y},
      Derives W Δ (.step x x') →
      M Δ (.step x x') →
      Derives W Δ (.conv x' y) →
      M Δ (.conv x' y) →
      M Δ (.conv x y)
  convStepR : ∀ {Δ x y y'},
      Derives W Δ (.step y y') →
      M Δ (.step y y') →
      Derives W Δ (.conv x y') →
      M Δ (.conv x y') →
      M Δ (.conv x y)
  convCong : ∀ {Δ x y},
      Derives W Δ (.cong x y) →
      M Δ (.cong x y) →
      M Δ (.conv x y)
  convProof : ∀ {Δ x y tx ty dir},
      ¬ IsTypeOrLit x →
      ¬ IsTypeOrLit y →
      Derives W Δ (.vtype .io x tx) →
      M Δ (.vtype .io x tx) →
      Derives W Δ (.isProp tx true) →
      M Δ (.isProp tx true) →
      Derives W Δ (.vtype .io y ty) →
      M Δ (.vtype .io y ty) →
      (dir = true → Derives W Δ (.conv tx ty)) →
      (dir = true → M Δ (.conv tx ty)) →
      (dir = false → Derives W Δ (.conv ty tx)) →
      (dir = false → M Δ (.conv ty tx)) →
      M Δ (.conv x y)
  convEta : ∀ {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB},
      Derives W Δ (.vtype .io (.neutral h es) t) →
      M Δ (.vtype .io (.neutral h es) t) →
      Derives W Δ (.whnf t P) →
      M Δ (.whnf t P) →
      IsPi P →
      Derives W Δ (.dom (.lam d σ b) dl) →
      M Δ (.dom (.lam d σ b) dl) →
      Derives W Δ (.dom P dt) →
      M Δ (.dom P dt) →
      (dirD = true → Derives W Δ (.conv dl dt)) →
      (dirD = true → M Δ (.conv dl dt)) →
      (dirD = false → Derives W Δ (.conv dt dl)) →
      (dirD = false → M Δ (.conv dt dl)) →
      σ.Below k →
      (CVal.neutral h es).Below k →
      P.Below k →
      dl.Below k →
      dt.Below k →
      Derives W Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      M Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      Derives W Δ (.apply (.neutral h es) (.rigidVar k dl) bo) →
      M Δ (.apply (.neutral h es) (.rigidVar k dl) bo) →
      Derives W (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      M (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      Derives W (Δ.rescope ps sc) (.vtype .full bo tb) →
      M (Δ.rescope ps sc) (.vtype .full bo tb) →
      (dirT = true → Derives W Δ (.conv tl tb)) →
      (dirT = true → M Δ (.conv tl tb)) →
      (dirT = false → Derives W Δ (.conv tb tl)) →
      (dirT = false → M Δ (.conv tb tl)) →
      (dirB = true → Derives W Δ (.conv bl bo)) →
      (dirB = true → M Δ (.conv bl bo)) →
      (dirB = false → Derives W Δ (.conv bo bl)) →
      (dirB = false → M Δ (.conv bo bl)) →
      M Δ (.conv (.lam d σ b) (.neutral h es))
  convEtaR : ∀ {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB},
      Derives W Δ (.vtype .io (.neutral h es) t) →
      M Δ (.vtype .io (.neutral h es) t) →
      Derives W Δ (.whnf t P) →
      M Δ (.whnf t P) →
      IsPi P →
      Derives W Δ (.dom (.lam d σ b) dl) →
      M Δ (.dom (.lam d σ b) dl) →
      Derives W Δ (.dom P dt) →
      M Δ (.dom P dt) →
      (dirD = true → Derives W Δ (.conv dl dt)) →
      (dirD = true → M Δ (.conv dl dt)) →
      (dirD = false → Derives W Δ (.conv dt dl)) →
      (dirD = false → M Δ (.conv dt dl)) →
      σ.Below k →
      (CVal.neutral h es).Below k →
      P.Below k →
      dl.Below k →
      dt.Below k →
      Derives W Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      M Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      Derives W Δ (.apply (.neutral h es) (.rigidVar k dl) bo) →
      M Δ (.apply (.neutral h es) (.rigidVar k dl) bo) →
      Derives W (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      M (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      Derives W (Δ.rescope ps sc) (.vtype .full bo tb) →
      M (Δ.rescope ps sc) (.vtype .full bo tb) →
      (dirT = true → Derives W Δ (.conv tl tb)) →
      (dirT = true → M Δ (.conv tl tb)) →
      (dirT = false → Derives W Δ (.conv tb tl)) →
      (dirT = false → M Δ (.conv tb tl)) →
      (dirB = true → Derives W Δ (.conv bl bo)) →
      (dirB = true → M Δ (.conv bl bo)) →
      (dirB = false → Derives W Δ (.conv bo bl)) →
      (dirB = false → M Δ (.conv bo bl)) →
      M Δ (.conv (.neutral h es) (.lam d σ b))
  convNatL : ∀ {Δ k c h es},
      NatCtor W k c →
      Derives W Δ (.conv c (.neutral h es)) →
      M Δ (.conv c (.neutral h es)) →
      M Δ (.conv (.nat k) (.neutral h es))
  convNatR : ∀ {Δ k c h es},
      NatCtor W k c →
      Derives W Δ (.conv (.neutral h es) c) →
      M Δ (.conv (.neutral h es) c) →
      M Δ (.conv (.neutral h es) (.nat k))
  convStrL : ∀ {Δ e c c' h es},
      Derives W Δ (.strCtor (.str e) c) →
      M Δ (.strCtor (.str e) c) →
      Derives W Δ (.whnf c c') →
      M Δ (.whnf c c') →
      Derives W Δ (.conv c' (.neutral h es)) →
      M Δ (.conv c' (.neutral h es)) →
      M Δ (.conv (.str e) (.neutral h es))
  convStrR : ∀ {Δ e c c' h es},
      Derives W Δ (.strCtor (.str e) c) →
      M Δ (.strCtor (.str e) c) →
      Derives W Δ (.whnf c c') →
      M Δ (.whnf c c') →
      Derives W Δ (.conv (.neutral h es) c') →
      M Δ (.conv (.neutral h es) c') →
      M Δ (.conv (.neutral h es) (.str e))
  convStructEta : ∀ {Δ x y},
      Derives W Δ (.etaConv x y) →
      M Δ (.etaConv x y) →
      M Δ (.conv x y)
  convStructEtaR : ∀ {Δ x y},
      Derives W Δ (.etaConv y x) →
      M Δ (.etaConv y x) →
      M Δ (.conv x y)
  convUnit : ∀ {Δ x y t i is tes d np ni ctors recursive reflexive nested all ctor cd cparent cparams ty dir},
      ¬ IsTypeV x →
      ¬ IsTypeV y →
      Derives W Δ (.vtype .io x t) →
      M Δ (.vtype .io x t) →
      Derives W Δ (.whnf t (.neutral (.const i is .Inductive) tes)) →
      M Δ (.whnf t (.neutral (.const i is .Inductive) tes)) →
      NonrecStructure W i →
      W.decl i = some d →
      d.kind = .Inductive np ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor →
      W.decl ctor = some cd →
      cd.kind = .Constructor cparent cparams 0#usize →
      Derives W Δ (.vtype .io y ty) →
      M Δ (.vtype .io y ty) →
      (dir = true → Derives W Δ (.conv (.neutral (.const i is .Inductive) tes) ty)) →
      (dir = true → M Δ (.conv (.neutral (.const i is .Inductive) tes) ty)) →
      (dir = false → Derives W Δ (.conv ty (.neutral (.const i is .Inductive) tes))) →
      (dir = false → M Δ (.conv ty (.neutral (.const i is .Inductive) tes))) →
      M Δ (.conv x y)
  etaConv : ∀ {Δ x c cus yes yargs cd induct params fields tx ty dir},
      ¬ IsTypeV x →
      appArgs yes = some yargs →
      W.decl c = some cd →
      cd.kind = .Constructor induct params fields →
      NonrecStructure W induct →
      yargs.length = params.val + fields.val →
      Derives W Δ (.vtype .io x tx) →
      M Δ (.vtype .io x tx) →
      Derives W Δ (.vtype .io (.neutral (.const c cus .Constructor) yes) ty) →
      M Δ (.vtype .io (.neutral (.const c cus .Constructor) yes) ty) →
      (dir = true → Derives W Δ (.conv tx ty)) →
      (dir = true → M Δ (.conv tx ty)) →
      (dir = false → Derives W Δ (.conv ty tx)) →
      (dir = false → M Δ (.conv ty tx)) →
      Derives W Δ (.etaConvFields x induct 0 (yargs.drop params.val)) →
      M Δ (.etaConvFields x induct 0 (yargs.drop params.val)) →
      M Δ (.etaConv x (.neutral (.const c cus .Constructor) yes))
  etaConvNil : ∀ {Δ x induct f},
      M Δ (.etaConvFields x induct f [])
  etaConvCons : ∀ {Δ x induct f a args p dir},
      Derives W Δ (.project x induct f p) →
      M Δ (.project x induct f p) →
      (dir = true → Derives W Δ (.conv p a)) →
      (dir = true → M Δ (.conv p a)) →
      (dir = false → Derives W Δ (.conv a p)) →
      (dir = false → M Δ (.conv a p)) →
      Derives W Δ (.etaConvFields x induct (f + 1) args) →
      M Δ (.etaConvFields x induct (f + 1) args) →
      M Δ (.etaConvFields x induct f (a :: args))
  congConv : ∀ {Δ x y},
      Derives W Δ (.conv x y) →
      M Δ (.conv x y) →
      M Δ (.cong x y)
  congClosure : ∀ {Δ x y},
      SameClosure W x y →
      M Δ (.cong x y)
  congNeutral : ∀ {Δ hx ex hy ey},
      SameHead hx hy →
      Derives W Δ (.congElims ex ey) →
      M Δ (.congElims ex ey) →
      M Δ (.cong (.neutral hx ex) (.neutral hy ey))
  congLam : ∀ {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB},
      Derives W Δ (.dom (.lam d1 σ1 b1) dx) →
      M Δ (.dom (.lam d1 σ1 b1) dx) →
      Derives W Δ (.dom (.lam d2 σ2 b2) dy) →
      M Δ (.dom (.lam d2 σ2 b2) dy) →
      (dirD = true → Derives W Δ (.cong dx dy)) →
      (dirD = true → M Δ (.cong dx dy)) →
      (dirD = false → Derives W Δ (.cong dy dx)) →
      (dirD = false → M Δ (.cong dy dx)) →
      σ1.Below k →
      σ2.Below k →
      dx.Below k →
      dy.Below k →
      Derives W Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) →
      M Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) →
      Derives W Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') →
      M Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') →
      (dirB = true → Derives W Δ (.cong bx by')) →
      (dirB = true → M Δ (.cong bx by')) →
      (dirB = false → Derives W Δ (.cong by' bx)) →
      (dirB = false → M Δ (.cong by' bx)) →
      M Δ (.cong (.lam d1 σ1 b1) (.lam d2 σ2 b2))
  congPi : ∀ {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB},
      Derives W Δ (.dom (.pi d1 σ1 b1) dx) →
      M Δ (.dom (.pi d1 σ1 b1) dx) →
      Derives W Δ (.dom (.pi d2 σ2 b2) dy) →
      M Δ (.dom (.pi d2 σ2 b2) dy) →
      (dirD = true → Derives W Δ (.cong dx dy)) →
      (dirD = true → M Δ (.cong dx dy)) →
      (dirD = false → Derives W Δ (.cong dy dx)) →
      (dirD = false → M Δ (.cong dy dx)) →
      σ1.Below k →
      σ2.Below k →
      dx.Below k →
      dy.Below k →
      Derives W Δ (.inst (.pi d1 σ1 b1) (.rigidVar k dx) bx) →
      M Δ (.inst (.pi d1 σ1 b1) (.rigidVar k dx) bx) →
      Derives W Δ (.inst (.pi d2 σ2 b2) (.rigidVar k dx) by') →
      M Δ (.inst (.pi d2 σ2 b2) (.rigidVar k dx) by') →
      (dirB = true → Derives W Δ (.cong bx by')) →
      (dirB = true → M Δ (.cong bx by')) →
      (dirB = false → Derives W Δ (.cong by' bx)) →
      (dirB = false → M Δ (.cong by' bx)) →
      M Δ (.cong (.pi d1 σ1 b1) (.pi d2 σ2 b2))
  congElimsNil : ∀ {Δ},
      M Δ (.congElims [] [])
  congElimsApp : ∀ {Δ a b xs ys dir},
      (dir = true → Derives W Δ (.cong a b)) →
      (dir = true → M Δ (.cong a b)) →
      (dir = false → Derives W Δ (.cong b a)) →
      (dir = false → M Δ (.cong b a)) →
      Derives W Δ (.congElims xs ys) →
      M Δ (.congElims xs ys) →
      M Δ (.congElims (.app a :: xs) (.app b :: ys))
  congElimsProj : ∀ {Δ n i xs ys},
      Derives W Δ (.congElims xs ys) →
      M Δ (.congElims xs ys) →
      M Δ (.congElims (.proj n i :: xs) (.proj n i :: ys))
  spinesNil : ∀ {Δ h},
      M Δ (.spines h [] [])
  spinesApp : ∀ {Δ h xs ys a b dir},
      Derives W Δ (.spines h xs ys) →
      M Δ (.spines h xs ys) →
      (dir = true → Derives W Δ (.conv a b)) →
      (dir = true → M Δ (.conv a b)) →
      (dir = false → Derives W Δ (.conv b a)) →
      (dir = false → M Δ (.conv b a)) →
      M Δ (.spines h (xs ++ [.app a]) (ys ++ [.app b]))
  spinesProj : ∀ {Δ h xs ys n i},
      Derives W Δ (.spines h xs ys) →
      M Δ (.spines h xs ys) →
      M Δ (.spines h (xs ++ [.proj n i]) (ys ++ [.proj n i]))
  spinesProof : ∀ {Δ n us c xs ys a b},
      Derives W Δ (.spines (.const n us c) xs ys) →
      M Δ (.spines (.const n us c) xs ys) →
      xs.length < 64 →
      NoProj xs →
      Derives W Δ (.sigArg n xs.length) →
      M Δ (.sigArg n xs.length) →
      M Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b]))
  spinesAbsent : ∀ {Δ n us c xs ys a b},
      Derives W Δ (.spines (.const n us c) xs ys) →
      M Δ (.spines (.const n us c) xs ys) →
      xs.length < 64 →
      NoProj xs →
      AbsentArg W n xs.length →
      M Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b]))
  sigArg : ∀ {Δ n k d T},
      W.decl n = some d →
      Derives W Δ (.constType n (paramLevels d.params) T) →
      M Δ (.constType n (paramLevels d.params) T) →
      Derives W Δ (.teleArg T 0 k) →
      M Δ (.teleArg T 0 k) →
      M Δ (.sigArg n k)
  teleHere : ∀ {Δ T k P D u},
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.dom P D) →
      M Δ (.dom P D) →
      Derives W Δ (.level D u) →
      M Δ (.level D u) →
      u = Lvl.zero →
      M Δ (.teleArg T k k)
  teleNext : ∀ {Δ T j k P D x B},
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.dom P D) →
      M Δ (.dom P D) →
      P.Below x →
      D.Below x →
      Derives W Δ (.inst P (.rigidVar x D) B) →
      M Δ (.inst P (.rigidVar x D) B) →
      Derives W Δ (.teleArg B (j + 1) k) →
      M Δ (.teleArg B (j + 1) k) →
      M Δ (.teleArg T j k)
  domLam : ∀ {Δ d σ b D},
      Derives W Δ (.eval σ d D) →
      M Δ (.eval σ d D) →
      M Δ (.dom (.lam d σ b) D)
  domPi : ∀ {Δ d σ b D},
      Derives W Δ (.eval σ d D) →
      M Δ (.eval σ d D) →
      M Δ (.dom (.pi d σ b) D)
  domLamType : ∀ {Δ d σ b},
      M Δ (.dom (.lamType d σ b) d)
  constType : ∀ {Δ n us d T},
      W.decl n = some d →
      d.params.length = us.length →
      Derives W Δ (.eval (CEnv.root d.params us) d.ty T) →
      M Δ (.eval (CEnv.root d.params us) d.ty T) →
      M Δ (.constType n us T)
  headRigid : ∀ {Δ g k ty},
      M Δ (.headTy g (.rigid k ty) ty)
  headLoc : ∀ {Δ g id i ty v},
      M Δ (.headTy g (.loc id i ty v) ty)
  headConst : ∀ {Δ g n us c d τ},
      W.decl n = some d →
      d.params.length = us.length →
      (g = .full → d.Safe ∧ ∀ u ∈ us, Δ.Allows u) →
      Derives W Δ (.constType n us τ) →
      M Δ (.constType n us τ) →
      M Δ (.headTy g (.const n us c) τ)
  inferBound : ∀ {Δ g σ e i a τ},
      W.node e = some (.Bound i) →
      σ.cell i.val = some a →
      Derives W Δ (.vtype g a τ) →
      M Δ (.vtype g a τ) →
      M Δ (.infer g σ e τ)
  inferFree : ∀ {Δ g σ e i l τ},
      W.node e = some (.Free i) →
      Δ.locals i.val = some l →
      Derives W Δ (.vtype .io (l.code i.val) τ) →
      M Δ (.vtype .io (l.code i.val) τ) →
      M Δ (.infer g σ e τ)
  inferSort : ∀ {Δ g σ e j u τ},
      W.node e = some (.Sort j) →
      W.level j = some u →
      (g = .full → Δ.Allows (u.under σ)) →
      τ = .sort (u.under σ).succ →
      M Δ (.infer g σ e τ)
  inferConst : ∀ {Δ g σ e n us ls c τ},
      W.node e = some (.Const n us) →
      W.args us = some ls →
      Derives W Δ (.headTy g (.const n (ls.map (·.under σ)) c) τ) →
      M Δ (.headTy g (.const n (ls.map (·.under σ)) c) τ) →
      M Δ (.infer g σ e τ)
  inferNat : ∀ {Δ g σ e b n τ},
      W.node e = some (.Nat b) →
      W.Known W.known.nat n →
      W.Named n [] τ →
      M Δ (.infer g σ e τ)
  inferStr : ∀ {Δ g σ e s τ},
      W.node e = some (.Str s) →
      Derives W Δ (.stringType g (.str e) τ) →
      M Δ (.stringType g (.str e) τ) →
      M Δ (.infer g σ e τ)
  appIOUses : ∀ {Δ σ e f a T P A τ},
      W.node e = some (.App f a) →
      Derives W Δ (.infer .io σ f T) →
      M Δ (.infer .io σ f T) →
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      PiUses W P →
      Derives W Δ (.eval σ a A) →
      M Δ (.eval σ a A) →
      Derives W Δ (.inst P A τ) →
      M Δ (.inst P A τ) →
      M Δ (.infer .io σ e τ)
  appIOAvoids : ∀ {Δ σ e f a T P τ},
      W.node e = some (.App f a) →
      Derives W Δ (.infer .io σ f T) →
      M Δ (.infer .io σ f T) →
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      PiAvoids W P →
      Derives W Δ (.inst P .unused τ) →
      M Δ (.inst P .unused τ) →
      M Δ (.infer .io σ e τ)
  appFullUses : ∀ {Δ σ e f a T P D ta dir A τ},
      W.node e = some (.App f a) →
      Derives W Δ (.infer .full σ f T) →
      M Δ (.infer .full σ f T) →
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.dom P D) →
      M Δ (.dom P D) →
      Derives W Δ (.infer .full σ a ta) →
      M Δ (.infer .full σ a ta) →
      (dir = true → Derives W Δ (.conv D ta)) →
      (dir = true → M Δ (.conv D ta)) →
      (dir = false → Derives W Δ (.conv ta D)) →
      (dir = false → M Δ (.conv ta D)) →
      PiUses W P →
      Derives W Δ (.eval σ a A) →
      M Δ (.eval σ a A) →
      Derives W Δ (.inst P A τ) →
      M Δ (.inst P A τ) →
      M Δ (.infer .full σ e τ)
  appFullAvoids : ∀ {Δ σ e f a T P D ta dir τ},
      W.node e = some (.App f a) →
      Derives W Δ (.infer .full σ f T) →
      M Δ (.infer .full σ f T) →
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.dom P D) →
      M Δ (.dom P D) →
      Derives W Δ (.infer .full σ a ta) →
      M Δ (.infer .full σ a ta) →
      (dir = true → Derives W Δ (.conv D ta)) →
      (dir = true → M Δ (.conv D ta)) →
      (dir = false → Derives W Δ (.conv ta D)) →
      (dir = false → M Δ (.conv ta D)) →
      PiAvoids W P →
      Derives W Δ (.inst P .unused τ) →
      M Δ (.inst P .unused τ) →
      M Δ (.infer .full σ e τ)
  lamIO : ∀ {Δ σ σ' e dom body d},
      W.node e = some (.Lam dom body) →
      Derives W Δ (.eval σ dom d) →
      M Δ (.eval σ dom d) →
      Agree W e σ σ' →
      M Δ (.infer .io σ e (.lamType d σ' body))
  lamFull : ∀ {Δ σ σ' e dom body dt u d k bt},
      W.node e = some (.Lam dom body) →
      Derives W Δ (.infer .full σ dom dt) →
      M Δ (.infer .full σ dom dt) →
      Derives W Δ (.whnf dt (.sort u)) →
      M Δ (.whnf dt (.sort u)) →
      Derives W Δ (.eval σ dom d) →
      M Δ (.eval σ dom d) →
      σ.Below k →
      d.Below k →
      Derives W Δ (.infer .full (σ.push (.rigidVar k d)) body bt) →
      M Δ (.infer .full (σ.push (.rigidVar k d)) body bt) →
      Agree W e σ σ' →
      M Δ (.infer .full σ e (.lamType d σ' body))
  inferPi : ∀ {Δ g σ e dom body dt u1 d k bt u2},
      W.node e = some (.Pi dom body) →
      Derives W Δ (.infer g σ dom dt) →
      M Δ (.infer g σ dom dt) →
      Derives W Δ (.whnf dt (.sort u1)) →
      M Δ (.whnf dt (.sort u1)) →
      Derives W Δ (.eval σ dom d) →
      M Δ (.eval σ dom d) →
      σ.Below k →
      d.Below k →
      Derives W Δ (.infer g (σ.push (.rigidVar k d)) body bt) →
      M Δ (.infer g (σ.push (.rigidVar k d)) body bt) →
      Derives W Δ (.whnf bt (.sort u2)) →
      M Δ (.whnf bt (.sort u2)) →
      M Δ (.infer g σ e (.sort (u1.imax u2)))
  letIO : ∀ {Δ σ e t v b x τ},
      W.node e = some (.Let t v b) →
      Derives W Δ (.eval σ v x) →
      M Δ (.eval σ v x) →
      Derives W Δ (.infer .io (σ.push x) b τ) →
      M Δ (.infer .io (σ.push x) b τ) →
      M Δ (.infer .io σ e τ)
  letFull : ∀ {Δ σ e t v b tt u vt tv dir x τ},
      W.node e = some (.Let t v b) →
      Derives W Δ (.infer .full σ t tt) →
      M Δ (.infer .full σ t tt) →
      Derives W Δ (.whnf tt (.sort u)) →
      M Δ (.whnf tt (.sort u)) →
      Derives W Δ (.infer .full σ v vt) →
      M Δ (.infer .full σ v vt) →
      Derives W Δ (.eval σ t tv) →
      M Δ (.eval σ t tv) →
      (dir = true → Derives W Δ (.conv tv vt)) →
      (dir = true → M Δ (.conv tv vt)) →
      (dir = false → Derives W Δ (.conv vt tv)) →
      (dir = false → M Δ (.conv vt tv)) →
      Derives W Δ (.eval σ v x) →
      M Δ (.eval σ v x) →
      Derives W Δ (.infer .full (σ.push x) b τ) →
      M Δ (.infer .full (σ.push x) b τ) →
      M Δ (.infer .full σ e τ)
  inferProj : ∀ {Δ g σ e n i s st sv τ},
      W.node e = some (.Proj n i s) →
      Derives W Δ (.infer g σ s st) →
      M Δ (.infer g σ s st) →
      Derives W Δ (.eval σ s sv) →
      M Δ (.eval σ s sv) →
      Derives W Δ (.projType g sv st n i.val τ) →
      M Δ (.projType g sv st n i.val τ) →
      M Δ (.infer g σ e τ)
  ioOfFull : ∀ {Δ σ e τ ps sc},
      Derives W (Δ.rescope ps sc) (.infer .full σ e τ) →
      M (Δ.rescope ps sc) (.infer .full σ e τ) →
      M Δ (.infer .io σ e τ)
  vSortIO : ∀ {Δ u},
      M Δ (.vtype .io (.sort u) (.sort u.succ))
  vSortFull : ∀ {Δ u},
      Δ.Allows u →
      M Δ (.vtype .full (.sort u) (.sort u.succ))
  vNat : ∀ {Δ g k n τ},
      W.Known W.known.nat n →
      W.Named n [] τ →
      M Δ (.vtype g (.nat k) τ)
  vStr : ∀ {Δ g e τ},
      Derives W Δ (.stringType g (.str e) τ) →
      M Δ (.stringType g (.str e) τ) →
      M Δ (.vtype g (.str e) τ)
  vLamIO : ∀ {Δ d σ b D},
      Derives W Δ (.dom (.lam d σ b) D) →
      M Δ (.dom (.lam d σ b) D) →
      M Δ (.vtype .io (.lam d σ b) (.lamType D σ b))
  vLamFull : ∀ {Δ d σ b dt u D k bt},
      Derives W Δ (.infer .full σ d dt) →
      M Δ (.infer .full σ d dt) →
      Derives W Δ (.whnf dt (.sort u)) →
      M Δ (.whnf dt (.sort u)) →
      Derives W Δ (.dom (.lam d σ b) D) →
      M Δ (.dom (.lam d σ b) D) →
      σ.Below k →
      D.Below k →
      Derives W Δ (.infer .full (σ.push (.rigidVar k D)) b bt) →
      M Δ (.infer .full (σ.push (.rigidVar k D)) b bt) →
      M Δ (.vtype .full (.lam d σ b) (.lamType D σ b))
  vPiIO : ∀ {Δ v u},
      IsPi v →
      Derives W Δ (.level v u) →
      M Δ (.level v u) →
      M Δ (.vtype .io v (.sort u))
  vPiFull : ∀ {Δ d σ b dt u1 D k bt u2},
      Derives W Δ (.infer .full σ d dt) →
      M Δ (.infer .full σ d dt) →
      Derives W Δ (.whnf dt (.sort u1)) →
      M Δ (.whnf dt (.sort u1)) →
      Derives W Δ (.dom (.pi d σ b) D) →
      M Δ (.dom (.pi d σ b) D) →
      σ.Below k →
      D.Below k →
      Derives W Δ (.infer .full (σ.push (.rigidVar k D)) b bt) →
      M Δ (.infer .full (σ.push (.rigidVar k D)) b bt) →
      Derives W Δ (.whnf bt (.sort u2)) →
      M Δ (.whnf bt (.sort u2)) →
      M Δ (.vtype .full (.pi d σ b) (.sort (u1.imax u2)))
  vLamTypeFull : ∀ {Δ d σ b dt u1 k B bt u2},
      Derives W Δ (.vtype .full d dt) →
      M Δ (.vtype .full d dt) →
      Derives W Δ (.whnf dt (.sort u1)) →
      M Δ (.whnf dt (.sort u1)) →
      d.Below k →
      σ.Below k →
      Derives W Δ (.inst (.lamType d σ b) (.rigidVar k d) B) →
      M Δ (.inst (.lamType d σ b) (.rigidVar k d) B) →
      Derives W Δ (.vtype .full B bt) →
      M Δ (.vtype .full B bt) →
      Derives W Δ (.whnf bt (.sort u2)) →
      M Δ (.whnf bt (.sort u2)) →
      M Δ (.vtype .full (.lamType d σ b) (.sort (u1.imax u2)))
  vNeutral : ∀ {Δ g h es T τ},
      Derives W Δ (.headTy g h T) →
      M Δ (.headTy g h T) →
      Derives W Δ (.spine g (.neutral h []) T es τ) →
      M Δ (.spine g (.neutral h []) T es τ) →
      M Δ (.vtype g (.neutral h es) τ)
  vtypeVariant : ∀ {Δ g c c' τ},
      TagVariant W.ClassFits c c' →
      Derives W Δ (.vtype g c' τ) →
      M Δ (.vtype g c' τ) →
      M Δ (.vtype g c τ)
  spineNil : ∀ {Δ g c T},
      M Δ (.spine g c T [] T)
  spineAppIO : ∀ {Δ c T P a T' es τ},
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.inst P a T') →
      M Δ (.inst P a T') →
      Derives W Δ (.spine .io (c.snoc (.app a)) T' es τ) →
      M Δ (.spine .io (c.snoc (.app a)) T' es τ) →
      M Δ (.spine .io c T (.app a :: es) τ)
  spineAppFull : ∀ {Δ c T P D a ta dir T' es τ},
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.dom P D) →
      M Δ (.dom P D) →
      Derives W Δ (.vtype .full a ta) →
      M Δ (.vtype .full a ta) →
      (dir = true → Derives W Δ (.conv D ta)) →
      (dir = true → M Δ (.conv D ta)) →
      (dir = false → Derives W Δ (.conv ta D)) →
      (dir = false → M Δ (.conv ta D)) →
      Derives W Δ (.inst P a T') →
      M Δ (.inst P a T') →
      Derives W Δ (.spine .full (c.snoc (.app a)) T' es τ) →
      M Δ (.spine .full (c.snoc (.app a)) T' es τ) →
      M Δ (.spine .full c T (.app a :: es) τ)
  spineProj : ∀ {Δ g c T n i T' es τ},
      Derives W Δ (.projType g c T n i T') →
      M Δ (.projType g c T n i T') →
      Derives W Δ (.spine g (c.snoc (.proj n i)) T' es τ) →
      M Δ (.spine g (c.snoc (.proj n i)) T' es τ) →
      M Δ (.spine g c T (.proj n i :: es) τ)
  instPi : ∀ {Δ d σ b a τ},
      Derives W Δ (.eval (σ.push a) b τ) →
      M Δ (.eval (σ.push a) b τ) →
      M Δ (.inst (.pi d σ b) a τ)
  instLamType : ∀ {Δ d σ b a τ},
      Derives W Δ (.infer .io (σ.push a) b τ) →
      M Δ (.infer .io (σ.push a) b τ) →
      M Δ (.inst (.lamType d σ b) a τ)
  levelSort : ∀ {Δ T u},
      Derives W Δ (.whnf T (.sort u)) →
      M Δ (.whnf T (.sort u)) →
      M Δ (.level T u.succ)
  levelPi : ∀ {Δ T P D u1 k B u2},
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.dom P D) →
      M Δ (.dom P D) →
      Derives W Δ (.level D u1) →
      M Δ (.level D u1) →
      P.Below k →
      D.Below k →
      Derives W Δ (.inst P (.rigidVar k D) B) →
      M Δ (.inst P (.rigidVar k D) B) →
      Derives W Δ (.level B u2) →
      M Δ (.level B u2) →
      M Δ (.level T (u1.imax u2))
  levelNeutral : ∀ {Δ T h es S u},
      Derives W Δ (.whnf T (.neutral h es)) →
      M Δ (.whnf T (.neutral h es)) →
      Derives W Δ (.vtype .io (.neutral h es) S) →
      M Δ (.vtype .io (.neutral h es) S) →
      Derives W Δ (.whnf S (.sort u)) →
      M Δ (.whnf S (.sort u)) →
      M Δ (.level T u)
  propSort : ∀ {Δ T u},
      Derives W Δ (.whnf T (.sort u)) →
      M Δ (.whnf T (.sort u)) →
      M Δ (.isProp T false)
  propPi : ∀ {Δ T P D k B b},
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      Derives W Δ (.dom P D) →
      M Δ (.dom P D) →
      P.Below k →
      D.Below k →
      Derives W Δ (.inst P (.rigidVar k D) B) →
      M Δ (.inst P (.rigidVar k D) B) →
      Derives W Δ (.isProp B b) →
      M Δ (.isProp B b) →
      M Δ (.isProp T b)
  propYes : ∀ {Δ T h es S l},
      Derives W Δ (.whnf T (.neutral h es)) →
      M Δ (.whnf T (.neutral h es)) →
      Derives W Δ (.vtype .io (.neutral h es) S) →
      M Δ (.vtype .io (.neutral h es) S) →
      Derives W Δ (.whnf S (.sort l)) →
      M Δ (.whnf S (.sort l)) →
      l = Lvl.zero →
      M Δ (.isProp T true)
  propNo : ∀ {Δ T h es S l},
      Derives W Δ (.whnf T (.neutral h es)) →
      M Δ (.whnf T (.neutral h es)) →
      Derives W Δ (.vtype .io (.neutral h es) S) →
      M Δ (.vtype .io (.neutral h es) S) →
      Derives W Δ (.whnf S (.sort l)) →
      M Δ (.whnf S (.sort l)) →
      l ≠ Lvl.zero →
      M Δ (.isProp T false)
  guardData : ∀ {Δ D},
      M Δ (.propGuard false D)
  guardProp : ∀ {Δ D},
      Derives W Δ (.isProp D true) →
      M Δ (.isProp D true) →
      M Δ (.propGuard true D)
  projPropIO : ∀ {Δ st},
      M Δ (.projProp .io st false)
  projPropFull : ∀ {Δ st b},
      Derives W Δ (.isProp st b) →
      M Δ (.isProp st b) →
      M Δ (.projProp .full st b)
  projType : ∀ {Δ g s st n i ls cs ses sargs d params indices ctors ctor recursive reflexive nested all prop T0 T1 T2 P τ},
      Derives W Δ (.whnf st (.neutral (.const n ls cs) ses)) →
      M Δ (.whnf st (.neutral (.const n ls cs) ses)) →
      appArgs ses = some sargs →
      W.decl n = some d →
      d.kind = .Inductive params indices ctors recursive reflexive nested all →
      ctors.val = [ctor] →
      sargs.length = params.val + indices.val →
      Derives W Δ (.projProp g (.neutral (.const n ls cs) ses) prop) →
      M Δ (.projProp g (.neutral (.const n ls cs) ses) prop) →
      Derives W Δ (.constType ctor ls T0) →
      M Δ (.constType ctor ls T0) →
      Derives W Δ (.instMany T0 (sargs.take params.val) T1) →
      M Δ (.instMany T0 (sargs.take params.val) T1) →
      Derives W Δ (.projFields s n prop 0 i T1 T2) →
      M Δ (.projFields s n prop 0 i T1 T2) →
      Derives W Δ (.whnf T2 P) →
      M Δ (.whnf T2 P) →
      IsPi P →
      Derives W Δ (.dom P τ) →
      M Δ (.dom P τ) →
      Derives W Δ (.propGuard prop τ) →
      M Δ (.propGuard prop τ) →
      M Δ (.projType g s st n i τ)
  projFieldsDone : ∀ {Δ s n prop i T},
      M Δ (.projFields s n prop i i T T)
  projFieldsUses : ∀ {Δ s n prop f i T P D fv T' R},
      f < i →
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      PiUses W P →
      (prop = true → Derives W Δ (.dom P D)) →
      (prop = true → M Δ (.dom P D)) →
      (prop = true → Derives W Δ (.propGuard prop D)) →
      (prop = true → M Δ (.propGuard prop D)) →
      Derives W Δ (.project s n f fv) →
      M Δ (.project s n f fv) →
      Derives W Δ (.inst P fv T') →
      M Δ (.inst P fv T') →
      Derives W Δ (.projFields s n prop (f + 1) i T' R) →
      M Δ (.projFields s n prop (f + 1) i T' R) →
      M Δ (.projFields s n prop f i T R)
  projFieldsAvoids : ∀ {Δ s n prop f i T P T' R},
      f < i →
      Derives W Δ (.whnf T P) →
      M Δ (.whnf T P) →
      IsPi P →
      PiAvoids W P →
      Derives W Δ (.inst P .unused T') →
      M Δ (.inst P .unused T') →
      Derives W Δ (.projFields s n prop (f + 1) i T' R) →
      M Δ (.projFields s n prop (f + 1) i T' R) →
      M Δ (.projFields s n prop f i T R)

/-- **The induction**: a motive with every case holds at every derivation. -/
theorem Derives.induction {W : World} {M : Ctx → Form → Prop} (hc : DerivesCases W M) {Δ f}
    (h : Derives W Δ f) : M Δ f := by
  induction h with
  | bound h0 h1 => exact hc.bound h0 h1
  | free h0 h1 => exact hc.free h0 h1
  | sort h0 h1 h2 => exact hc.sort h0 h1 h2
  | const h0 h1 h2 h3 => exact hc.const h0 h1 h2 h3
  | nat h0 h1 => exact hc.nat h0 h1
  | str h0 => exact hc.str h0
  | lam h0 h1 => exact hc.lam h0 h1
  | pi h0 h1 => exact hc.pi h0 h1
  | app h0 h1 h2 h3 ih1 ih2 ih3 => exact hc.app h0 h1 ih1 h2 ih2 h3 ih3
  | letE h0 h1 h2 ih1 ih2 => exact hc.letE h0 h1 ih1 h2 ih2
  | proj h0 h1 h2 ih1 ih2 => exact hc.proj h0 h1 ih1 h2 ih2
  | beta h0 ih0 => exact hc.beta h0 ih0
  | succLit h0 => exact hc.succLit h0
  | neutralApp h0 => exact hc.neutralApp h0
  | elimsNil  => exact hc.elimsNil 
  | elimsApp h0 h1 ih0 ih1 => exact hc.elimsApp h0 ih0 h1 ih1
  | elimsProjRed h0 h1 h2 h3 ih1 ih2 ih3 => exact hc.elimsProjRed h0 h1 ih1 h2 ih2 h3 ih3
  | elimsProj h0 h1 h2 ih1 ih2 => exact hc.elimsProj h0 h1 ih1 h2 ih2
  | ctorProj h0 h1 h2 h3 => exact hc.ctorProj h0 h1 h2 h3
  | neutralProj h0 => exact hc.neutralProj h0
  | strProj h0 h1 h2 ih0 ih1 ih2 => exact hc.strProj h0 ih0 h1 ih1 h2 ih2
  | strNil h0 h1 h2 h3 h4 h5 h6 h7 h8 ih7 ih8 => exact hc.strNil h0 h1 h2 h3 h4 h5 h6 h7 ih7 h8 ih8
  | strCons h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih7 ih8 ih9 ih10 ih11 => exact hc.strCons h0 ih0 h1 h2 h3 h4 h5 h6 h7 ih7 h8 ih8 h9 ih9 h10 ih10 h11 ih11
  | strCtor h0 h1 h2 h3 h4 ih1 ih4 => exact hc.strCtor h0 h1 ih1 h2 h3 h4 ih4
  | stringIO h0 h1 => exact hc.stringIO h0 h1
  | stringFull h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih3 ih6 ih7 ih8 ih9 => exact hc.stringFull h0 h1 h2 h3 ih3 h4 h5 h6 ih6 h7 ih7 h8 ih8 h9 ih9 h10
  | asLit h0 ih0 => exact hc.asLit h0 ih0
  | asZero h0 h1 ih0 => exact hc.asZero h0 ih0 h1
  | asSucc h0 h1 h2 ih0 ih2 => exact hc.asSucc h0 ih0 h1 h2 ih2
  | whnfRefl  => exact hc.whnfRefl 
  | whnfStep h0 h1 ih0 ih1 => exact hc.whnfStep h0 ih0 h1 ih1
  | stepLocal h0 h1 ih0 ih1 => exact hc.stepLocal h0 ih0 h1 ih1
  | stepNative h0 h1 h2 h3 h4 h5 ih3 ih4 => exact hc.stepNative h0 h1 h2 h3 ih3 h4 ih4 h5
  | stepDelta h0 h1 h2 h3 h4 h5 ih4 ih5 => exact hc.stepDelta h0 h1 h2 h3 h4 ih4 h5 ih5
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ih4 ih5 ih6 ih7 ih14 ih15 ih16 ih17 => exact hc.stepIota h0 h1 h2 h3 h4 ih4 h5 ih5 h6 ih6 h7 ih7 h8 h9 h10 h11 h12 h13 h14 ih14 h15 ih15 h16 ih16 h17 ih17
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 ih3 ih4 ih6 ih7 ih8 => exact hc.stepQuot h0 h1 h2 h3 ih3 h4 ih4 h5 h6 ih6 h7 ih7 h8 ih8
  | iotaPlain  => exact hc.iotaPlain 
  | iotaKLike h0 ih0 => exact hc.iotaKLike h0 ih0
  | etaSame  => exact hc.etaSame 
  | etaExpand h0 h1 ih1 => exact hc.etaExpand h0 h1 ih1
  | litSame  => exact hc.litSame 
  | litNat h0 => exact hc.litNat h0
  | litStr h0 h1 ih0 ih1 => exact hc.litStr h0 ih0 h1 ih1
  | checkK  => exact hc.checkK 
  | checkPositive h0 h1 h2 h3 ih0 ih1 ih2 => exact hc.checkPositive h0 ih0 h1 ih1 h2 ih2 h3
  | checkFamily h0 h1 h2 h3 h4 ih0 ih1 ih2 ih3 ih4 => exact hc.checkFamily h0 ih0 h1 ih1 h2 ih2 h3 ih3 h4 ih4
  | quotNoLevel  => exact hc.quotNoLevel 
  | quotPositive h0 => exact hc.quotPositive h0
  | quotFamily h0 h1 h2 ih0 ih1 ih2 => exact hc.quotFamily h0 ih0 h1 ih1 h2 ih2
  | kCtor h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih0 ih1 ih9 ih10 ih11 ih12 => exact hc.kCtor h0 ih0 h1 ih1 h2 h3 h4 h5 h6 h7 h8 h9 ih9 h10 ih10 h11 ih11 h12 ih12
  | structEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih2 ih3 ih5 ih13 ih14 => exact hc.structEta h0 h1 h2 ih2 h3 ih3 h4 h5 ih5 h6 h7 h8 h9 h10 h11 h12 h13 ih13 h14 ih14
  | etaNotProp h0 ih0 => exact hc.etaNotProp h0 ih0
  | etaProofOnly h0 h1 ih0 ih1 => exact hc.etaProofOnly h0 ih0 h1 ih1
  | etaFieldsDone  => exact hc.etaFieldsDone 
  | etaFieldsNext h0 h1 h2 h3 ih1 ih2 ih3 => exact hc.etaFieldsNext h0 h1 ih1 h2 ih2 h3 ih3
  | proofOnly h0 h1 h2 h3 h4 h5 h6 ih4 ih5 ih6 => exact hc.proofOnly h0 h1 h2 h3 h4 ih4 h5 ih5 h6 ih6
  | fieldsEnd h0 h1 ih0 => exact hc.fieldsEnd h0 ih0 h1
  | fieldsNext h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 => exact hc.fieldsNext h0 ih0 h1 h2 ih2 h3 ih3 h4 h5 h6 ih6 h7 ih7
  | instNil  => exact hc.instNil 
  | instCons h0 h1 h2 h3 ih0 ih2 ih3 => exact hc.instCons h0 ih0 h1 h2 ih2 h3 ih3
  | majorPremise h0 h1 h2 h3 h4 ih0 ih1 ih2 ih4 => exact hc.majorPremise h0 ih0 h1 ih1 h2 ih2 h3 h4 ih4
  | sameFamily h0 h1 h2 h3 h4 h5 ih0 ih1 ih5 => exact hc.sameFamily h0 ih0 h1 ih1 h2 h3 h4 h5 ih5
  | convArgsNil  => exact hc.convArgsNil 
  | convArgsCons h0 h1 h2 ih0 ih1 ih2 => exact hc.convArgsCons h0 ih0 h1 ih1 h2 ih2
  | convRefl  => exact hc.convRefl 
  | convClosure h0 => exact hc.convClosure h0
  | convStr h0 h1 => exact hc.convStr h0 h1
  | convLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 ih12 => exact hc.convLam h0 ih0 h1 ih1 h2 ih2 h3 ih3 h4 h5 h6 h7 h8 ih8 h9 ih9 h10 ih10 h11 ih11 h12 ih12
  | bodiesLam h0 h1 => exact hc.bodiesLam h0 h1
  | bodiesTyped h0 h1 h2 h3 ih0 ih1 ih2 ih3 => exact hc.bodiesTyped h0 ih0 h1 ih1 h2 ih2 h3 ih3
  | convPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih2 ih3 ih4 ih5 ih10 ih11 ih12 ih13 => exact hc.convPi h0 h1 h2 ih2 h3 ih3 h4 ih4 h5 ih5 h6 h7 h8 h9 h10 ih10 h11 ih11 h12 ih12 h13 ih13
  | convNatSucc h0 h1 h2 ih2 => exact hc.convNatSucc h0 h1 h2 ih2
  | convNatZero h0 h1 => exact hc.convNatZero h0 h1
  | convSpines h0 h1 ih1 => exact hc.convSpines h0 h1 ih1
  | convStepL h0 h1 ih0 ih1 => exact hc.convStepL h0 ih0 h1 ih1
  | convStepR h0 h1 ih0 ih1 => exact hc.convStepR h0 ih0 h1 ih1
  | convCong h0 ih0 => exact hc.convCong h0 ih0
  | convProof h0 h1 h2 h3 h4 h5 h6 ih2 ih3 ih4 ih5 ih6 => exact hc.convProof h0 h1 h2 ih2 h3 ih3 h4 ih4 h5 ih5 h6 ih6
  | convEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 => exact hc.convEta h0 ih0 h1 ih1 h2 h3 ih3 h4 ih4 h5 ih5 h6 ih6 h7 h8 h9 h10 h11 h12 ih12 h13 ih13 h14 ih14 h15 ih15 h16 ih16 h17 ih17 h18 ih18 h19 ih19
  | convEtaR h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 => exact hc.convEtaR h0 ih0 h1 ih1 h2 h3 ih3 h4 ih4 h5 ih5 h6 ih6 h7 h8 h9 h10 h11 h12 ih12 h13 ih13 h14 ih14 h15 ih15 h16 ih16 h17 ih17 h18 ih18 h19 ih19
  | convNatL h0 h1 ih1 => exact hc.convNatL h0 h1 ih1
  | convNatR h0 h1 ih1 => exact hc.convNatR h0 h1 ih1
  | convStrL h0 h1 h2 ih0 ih1 ih2 => exact hc.convStrL h0 ih0 h1 ih1 h2 ih2
  | convStrR h0 h1 h2 ih0 ih1 ih2 => exact hc.convStrR h0 ih0 h1 ih1 h2 ih2
  | convStructEta h0 ih0 => exact hc.convStructEta h0 ih0
  | convStructEtaR h0 ih0 => exact hc.convStructEtaR h0 ih0
  | convUnit h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih2 ih3 ih10 ih11 ih12 => exact hc.convUnit h0 h1 h2 ih2 h3 ih3 h4 h5 h6 h7 h8 h9 h10 ih10 h11 ih11 h12 ih12
  | etaConv h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih6 ih7 ih8 ih9 ih10 => exact hc.etaConv h0 h1 h2 h3 h4 h5 h6 ih6 h7 ih7 h8 ih8 h9 ih9 h10 ih10
  | etaConvNil  => exact hc.etaConvNil 
  | etaConvCons h0 h1 h2 h3 ih0 ih1 ih2 ih3 => exact hc.etaConvCons h0 ih0 h1 ih1 h2 ih2 h3 ih3
  | congConv h0 ih0 => exact hc.congConv h0 ih0
  | congClosure h0 => exact hc.congClosure h0
  | congNeutral h0 h1 ih1 => exact hc.congNeutral h0 h1 ih1
  | congLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 => exact hc.congLam h0 ih0 h1 ih1 h2 ih2 h3 ih3 h4 h5 h6 h7 h8 ih8 h9 ih9 h10 ih10 h11 ih11
  | congPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 => exact hc.congPi h0 ih0 h1 ih1 h2 ih2 h3 ih3 h4 h5 h6 h7 h8 ih8 h9 ih9 h10 ih10 h11 ih11
  | congElimsNil  => exact hc.congElimsNil 
  | congElimsApp h0 h1 h2 ih0 ih1 ih2 => exact hc.congElimsApp h0 ih0 h1 ih1 h2 ih2
  | congElimsProj h0 ih0 => exact hc.congElimsProj h0 ih0
  | spinesNil  => exact hc.spinesNil 
  | spinesApp h0 h1 h2 ih0 ih1 ih2 => exact hc.spinesApp h0 ih0 h1 ih1 h2 ih2
  | spinesProj h0 ih0 => exact hc.spinesProj h0 ih0
  | spinesProof h0 h1 h2 h3 ih0 ih3 => exact hc.spinesProof h0 ih0 h1 h2 h3 ih3
  | spinesAbsent h0 h1 h2 h3 ih0 => exact hc.spinesAbsent h0 ih0 h1 h2 h3
  | sigArg h0 h1 h2 ih1 ih2 => exact hc.sigArg h0 h1 ih1 h2 ih2
  | teleHere h0 h1 h2 h3 h4 ih0 ih2 ih3 => exact hc.teleHere h0 ih0 h1 h2 ih2 h3 ih3 h4
  | teleNext h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 => exact hc.teleNext h0 ih0 h1 h2 ih2 h3 h4 h5 ih5 h6 ih6
  | domLam h0 ih0 => exact hc.domLam h0 ih0
  | domPi h0 ih0 => exact hc.domPi h0 ih0
  | domLamType  => exact hc.domLamType 
  | constType h0 h1 h2 ih2 => exact hc.constType h0 h1 h2 ih2
  | headRigid  => exact hc.headRigid 
  | headLoc  => exact hc.headLoc 
  | headConst h0 h1 h2 h3 ih3 => exact hc.headConst h0 h1 h2 h3 ih3
  | inferBound h0 h1 h2 ih2 => exact hc.inferBound h0 h1 h2 ih2
  | inferFree h0 h1 h2 ih2 => exact hc.inferFree h0 h1 h2 ih2
  | inferSort h0 h1 h2 h3 => exact hc.inferSort h0 h1 h2 h3
  | inferConst h0 h1 h2 ih2 => exact hc.inferConst h0 h1 h2 ih2
  | inferNat h0 h1 h2 => exact hc.inferNat h0 h1 h2
  | inferStr h0 h1 ih1 => exact hc.inferStr h0 h1 ih1
  | appIOUses h0 h1 h2 h3 h4 h5 h6 ih1 ih2 ih5 ih6 => exact hc.appIOUses h0 h1 ih1 h2 ih2 h3 h4 h5 ih5 h6 ih6
  | appIOAvoids h0 h1 h2 h3 h4 h5 ih1 ih2 ih5 => exact hc.appIOAvoids h0 h1 ih1 h2 ih2 h3 h4 h5 ih5
  | appFullUses h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih1 ih2 ih4 ih5 ih6 ih7 ih9 ih10 => exact hc.appFullUses h0 h1 ih1 h2 ih2 h3 h4 ih4 h5 ih5 h6 ih6 h7 ih7 h8 h9 ih9 h10 ih10
  | appFullAvoids h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih1 ih2 ih4 ih5 ih6 ih7 ih9 => exact hc.appFullAvoids h0 h1 ih1 h2 ih2 h3 h4 ih4 h5 ih5 h6 ih6 h7 ih7 h8 h9 ih9
  | lamIO h0 h1 h2 ih1 => exact hc.lamIO h0 h1 ih1 h2
  | lamFull h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 => exact hc.lamFull h0 h1 ih1 h2 ih2 h3 ih3 h4 h5 h6 ih6 h7
  | inferPi h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 ih7 => exact hc.inferPi h0 h1 ih1 h2 ih2 h3 ih3 h4 h5 h6 ih6 h7 ih7
  | letIO h0 h1 h2 ih1 ih2 => exact hc.letIO h0 h1 ih1 h2 ih2
  | letFull h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact hc.letFull h0 h1 ih1 h2 ih2 h3 ih3 h4 ih4 h5 ih5 h6 ih6 h7 ih7 h8 ih8
  | inferProj h0 h1 h2 h3 ih1 ih2 ih3 => exact hc.inferProj h0 h1 ih1 h2 ih2 h3 ih3
  | ioOfFull h0 ih0 => exact hc.ioOfFull h0 ih0
  | vSortIO  => exact hc.vSortIO 
  | vSortFull h0 => exact hc.vSortFull h0
  | vNat h0 h1 => exact hc.vNat h0 h1
  | vStr h0 ih0 => exact hc.vStr h0 ih0
  | vLamIO h0 ih0 => exact hc.vLamIO h0 ih0
  | vLamFull h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 ih5 => exact hc.vLamFull h0 ih0 h1 ih1 h2 ih2 h3 h4 h5 ih5
  | vPiIO h0 h1 ih1 => exact hc.vPiIO h0 h1 ih1
  | vPiFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih2 ih5 ih6 => exact hc.vPiFull h0 ih0 h1 ih1 h2 ih2 h3 h4 h5 ih5 h6 ih6
  | vLamTypeFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih4 ih5 ih6 => exact hc.vLamTypeFull h0 ih0 h1 ih1 h2 h3 h4 ih4 h5 ih5 h6 ih6
  | vNeutral h0 h1 ih0 ih1 => exact hc.vNeutral h0 ih0 h1 ih1
  | vtypeVariant h0 h1 ih1 => exact hc.vtypeVariant h0 h1 ih1
  | spineNil  => exact hc.spineNil 
  | spineAppIO h0 h1 h2 h3 ih0 ih2 ih3 => exact hc.spineAppIO h0 ih0 h1 h2 ih2 h3 ih3
  | spineAppFull h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih4 ih5 ih6 ih7 => exact hc.spineAppFull h0 ih0 h1 h2 ih2 h3 ih3 h4 ih4 h5 ih5 h6 ih6 h7 ih7
  | spineProj h0 h1 ih0 ih1 => exact hc.spineProj h0 ih0 h1 ih1
  | instPi h0 ih0 => exact hc.instPi h0 ih0
  | instLamType h0 ih0 => exact hc.instLamType h0 ih0
  | levelSort h0 ih0 => exact hc.levelSort h0 ih0
  | levelPi h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 => exact hc.levelPi h0 ih0 h1 h2 ih2 h3 ih3 h4 h5 h6 ih6 h7 ih7
  | levelNeutral h0 h1 h2 ih0 ih1 ih2 => exact hc.levelNeutral h0 ih0 h1 ih1 h2 ih2
  | propSort h0 ih0 => exact hc.propSort h0 ih0
  | propPi h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 => exact hc.propPi h0 ih0 h1 h2 ih2 h3 h4 h5 ih5 h6 ih6
  | propYes h0 h1 h2 h3 ih0 ih1 ih2 => exact hc.propYes h0 ih0 h1 ih1 h2 ih2 h3
  | propNo h0 h1 h2 h3 ih0 ih1 ih2 => exact hc.propNo h0 ih0 h1 ih1 h2 ih2 h3
  | guardData  => exact hc.guardData 
  | guardProp h0 ih0 => exact hc.guardProp h0 ih0
  | projPropIO  => exact hc.projPropIO 
  | projPropFull h0 ih0 => exact hc.projPropFull h0 ih0
  | projType h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih0 ih6 ih7 ih8 ih9 ih10 ih12 ih13 => exact hc.projType h0 ih0 h1 h2 h3 h4 h5 h6 ih6 h7 ih7 h8 ih8 h9 ih9 h10 ih10 h11 h12 ih12 h13 ih13
  | projFieldsDone  => exact hc.projFieldsDone 
  | projFieldsUses h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih4 ih5 ih6 ih7 ih8 => exact hc.projFieldsUses h0 h1 ih1 h2 h3 h4 ih4 h5 ih5 h6 ih6 h7 ih7 h8 ih8
  | projFieldsAvoids h0 h1 h2 h3 h4 h5 ih1 ih4 ih5 => exact hc.projFieldsAvoids h0 h1 ih1 h2 h3 h4 ih4 h5 ih5

end Kernel.Proof.Nbe
