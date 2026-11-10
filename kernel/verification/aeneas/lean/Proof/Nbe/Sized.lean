import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Executions with costs

`DerivesS W Δ f s` is `Derives W Δ f` with the size `s` of its derivation: rule
by rule the same branches and checks, the conclusion's size one more than the
sum of its premises' sizes. Sizes are positive. They are the costs the
step-indexed logical relation consumes; `DerivesS.derives` and
`Derives.sized` show the two judgments have the same instances. The file is
generated from `Judgments.lean` by `gen-sized.py`. -/

/-- Successful computations of the evaluator with the sizes of their derivations. -/
inductive DerivesS (W : World) : Ctx → Form → Nat → Prop
  | bound {Δ σ e i v} :
      W.node e = some (.Bound i) →
      σ.cell i.val = some v →
      DerivesS W Δ (.eval σ e v) (1)
  | free {Δ σ e i l} :
      W.node e = some (.Free i) →
      Δ.locals i.val = some l →
      DerivesS W Δ (.eval σ e (l.code i.val)) (1)
  | sort {Δ σ e j u v} :
      W.node e = some (.Sort j) →
      W.level j = some u →
      v = .sort (u.under σ) →
      DerivesS W Δ (.eval σ e v) (1)
  | const {Δ σ e n us ls c v} :
      W.node e = some (.Const n us) →
      W.args us = some ls →
      W.ClassFits n c →
      v = .neutral (.const n (ls.map (·.under σ)) c) [] →
      DerivesS W Δ (.eval σ e v) (1)
  | nat {Δ σ e b k} :
      W.node e = some (.Nat b) →
      Spec.NatReads (alloc.sync.Arc.deref b) k →
      DerivesS W Δ (.eval σ e (.nat k)) (1)
  | str {Δ σ e s} :
      W.node e = some (.Str s) →
      DerivesS W Δ (.eval σ e (.str e)) (1)
  | lam {Δ σ σ' e d b} :
      W.node e = some (.Lam d b) →
      Agree W e σ σ' →
      DerivesS W Δ (.eval σ e (.lam d σ' b)) (1)
  | pi {Δ σ σ' e d b} :
      W.node e = some (.Pi d b) →
      Agree W e σ σ' →
      DerivesS W Δ (.eval σ e (.pi d σ' b)) (1)
  | app {Δ σ e f a F A R s1 s2 s3} :
      W.node e = some (.App f a) →
      DerivesS W Δ (.eval σ f F) s1 →
      DerivesS W Δ (.eval σ a A) s2 →
      DerivesS W Δ (.apply F A R) s3 →
      DerivesS W Δ (.eval σ e R) (s1 + s2 + s3 + 1)
  | letE {Δ σ e t v b x r s1 s2} :
      W.node e = some (.Let t v b) →
      DerivesS W Δ (.eval σ v x) s1 →
      DerivesS W Δ (.eval (σ.push x) b r) s2 →
      DerivesS W Δ (.eval σ e r) (s1 + s2 + 1)
  | proj {Δ σ e n i s S R s1 s2} :
      W.node e = some (.Proj n i s) →
      DerivesS W Δ (.eval σ s S) s1 →
      DerivesS W Δ (.project S n i.val R) s2 →
      DerivesS W Δ (.eval σ e R) (s1 + s2 + 1)
  | beta {Δ d σ b a r s1} :
      DerivesS W Δ (.eval (σ.push a) b r) s1 →
      DerivesS W Δ (.apply (.lam d σ b) a r) (s1 + 1)
  | succLit {Δ n us k} :
      W.known.nat_succ = some n →
      DerivesS W Δ (.apply (.neutral (.const n us .Constructor) []) (.nat k) (.nat (k + 1))) (1)
  | neutralApp {Δ h es a} :
      ¬ SuccLit W h es a →
      DerivesS W Δ (.apply (.neutral h es) a (.neutral h (es ++ [.app a]))) (1)
  | elimsNil {Δ f} :
      DerivesS W Δ (.applyElims f [] f) (1)
  | elimsApp {Δ f a f' es r s1 s2} :
      DerivesS W Δ (.apply f a f') s1 →
      DerivesS W Δ (.applyElims f' es r) s2 →
      DerivesS W Δ (.applyElims f (.app a :: es) r) (s1 + s2 + 1)
  | elimsProjRed {Δ f f' n i g es r s1 s2 s3} :
      Reducible f →
      DerivesS W Δ (.whnf f f') s1 →
      DerivesS W Δ (.project f' n i g) s2 →
      DerivesS W Δ (.applyElims g es r) s3 →
      DerivesS W Δ (.applyElims f (.proj n i :: es) r) (s1 + s2 + s3 + 1)
  | elimsProj {Δ f n i g es r s1 s2} :
      ¬ Reducible f →
      DerivesS W Δ (.project f n i g) s1 →
      DerivesS W Δ (.applyElims g es r) s2 →
      DerivesS W Δ (.applyElims f (.proj n i :: es) r) (s1 + s2 + 1)
  | ctorProj {Δ c us es n i d p f r} :
      W.decl c = some d →
      d.kind = .Constructor n p f →
      NoProj es →
      es[p.val + i]? = some (.app r) →
      DerivesS W Δ (.project (.neutral (.const c us .Constructor) es) n i r) (1)
  | neutralProj {Δ h es n i} :
      ProjStuck W h es n i →
      DerivesS W Δ (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i]))) (1)
  | strProj {Δ e c c' n i r s1 s2 s3} :
      DerivesS W Δ (.strCtor (.str e) c) s1 →
      DerivesS W Δ (.whnf c c') s2 →
      DerivesS W Δ (.project c' n i r) s3 →
      DerivesS W Δ (.project (.str e) n i r) (s1 + s2 + s3 + 1)
  | strNil {Δ check ch ni co cn ol chC niC r T s1 s2} :
      W.Known W.known.char_ ch →
      W.Known W.known.list_nil ni →
      W.Known W.known.list_cons co →
      W.Known W.known.char_of_nat cn →
      W.Known W.known.string_of_list ol →
      W.Named ch [] chC →
      W.Named ni [Lvl.zero] niC →
      DerivesS W Δ (.apply niC chC r) s1 →
      (check = true → DerivesS W Δ (.vtype .full r T) s2) →
      DerivesS W Δ (.strList check [] r) (s1 + s2 + 1)
  | strCons {Δ check c cs ch co cn chC coC cnC L C1 Ch P r T s1 s2 s3 s4 s5 s6} :
      DerivesS W Δ (.strList check cs L) s1 →
      W.Known W.known.char_ ch →
      W.Known W.known.list_cons co →
      W.Known W.known.char_of_nat cn →
      W.Named ch [] chC →
      W.Named co [Lvl.zero] coC →
      W.Named cn [] cnC →
      DerivesS W Δ (.apply coC chC C1) s2 →
      DerivesS W Δ (.apply cnC (.nat c.toNat) Ch) s3 →
      DerivesS W Δ (.apply C1 Ch P) s4 →
      DerivesS W Δ (.apply P L r) s5 →
      (check = true → DerivesS W Δ (.vtype .full r T) s6) →
      DerivesS W Δ (.strList check (c :: cs) r) (s1 + s2 + s3 + s4 + s5 + s6 + 1)
  | strCtor {Δ e s L ol olC r s1 s2} :
      W.node e = some (.Str s) →
      DerivesS W Δ (.strList false (alloc.sync.Arc.deref s).toList L) s1 →
      W.Known W.known.string_of_list ol →
      W.Named ol [] olC →
      DerivesS W Δ (.apply olC L r) s2 →
      DerivesS W Δ (.strCtor (.str e) r) (s1 + s2 + 1)
  | stringIO {Δ e n τ} :
      W.Known W.known.string n →
      W.Named n [] τ →
      DerivesS W Δ (.stringType .io (.str e) τ) (1)
  | stringFull {Δ e s n τ τ' L ol olC C A dir s1 s2 s3 s4 s5} :
      W.Known W.known.string n →
      W.Named n [] τ →
      W.node e = some (.Str s) →
      DerivesS W Δ (.strList true (alloc.sync.Arc.deref s).toList L) s1 →
      W.Known W.known.string_of_list ol →
      W.Named ol [] olC →
      DerivesS W Δ (.apply olC L C) s2 →
      DerivesS W Δ (.vtype .full C A) s3 →
      (dir = true → DerivesS W Δ (.conv A τ') s4) →
      (dir = false → DerivesS W Δ (.conv τ' A) s5) →
      W.Named n [] τ' →
      DerivesS W Δ (.stringType .full (.str e) τ) (s1 + s2 + s3 + s4 + s5 + 1)
  | asLit {Δ v k s1} :
      DerivesS W Δ (.whnf v (.nat k)) s1 →
      DerivesS W Δ (.asNat v k) (s1 + 1)
  | asZero {Δ v c us s1} :
      DerivesS W Δ (.whnf v (.neutral (.const c us .Constructor) [])) s1 →
      W.known.nat_zero = some c →
      DerivesS W Δ (.asNat v 0) (s1 + 1)
  | asSucc {Δ v c us a k s1 s2} :
      DerivesS W Δ (.whnf v (.neutral (.const c us .Constructor) [.app a])) s1 →
      W.known.nat_succ = some c →
      DerivesS W Δ (.asNat a k) s2 →
      DerivesS W Δ (.asNat v (k + 1)) (s1 + s2 + 1)
  | whnfRefl {Δ v} :
      DerivesS W Δ (.whnf v v) (1)
  | whnfStep {Δ v v' r s1 s2} :
      DerivesS W Δ (.step v v') s1 →
      DerivesS W Δ (.whnf v' r) s2 →
      DerivesS W Δ (.whnf v r) (s1 + s2 + 1)
  | stepLocal {Δ lid i ty value es h r s1 s2} :
      DerivesS W Δ (.eval (.mk id []) value h) s1 →
      DerivesS W Δ (.applyElims h es r) s2 →
      DerivesS W Δ (.step (.neutral (.loc lid i ty (some value)) es) r) (s1 + s2 + 1)
  | stepNative {Δ n us a b op x y r s1 s2} :
      W.ClassIs n .Definition →
      W.natOp n = some op →
      W.authorized n →
      DerivesS W Δ (.asNat a x) s1 →
      DerivesS W Δ (.asNat b y) s2 →
      NativeResult W op x y r →
      DerivesS W Δ (.step (.neutral (.const n us .Definition) [.app a, .app b]) r) (s1 + s2 + 1)
  | stepDelta {Δ n us es d value hints h r s1 s2} :
      W.decl n = some d →
      d.kind = .Definition value hints →
      d.Safe →
      d.params.length = us.length →
      DerivesS W Δ (.eval (CEnv.root d.params us) value h) s1 →
      DerivesS W Δ (.applyElims h es r) s2 →
      DerivesS W Δ (.step (.neutral (.const n us .Definition) es) r) (s1 + s2 + 1)
  | stepIota {Δ n us es d np ni nm nmin rules k induct m0 m1 m2 m3 c cus ces cargs rule cd cparent cparams fields rhs r1 r s1 s2 s3 s4 s5 s6 s7 s8} :
      W.decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k induct →
      d.params.length = us.length →
      (leadingArgs es).1[np.val + nm.val + nmin.val + ni.val]? = some m0 →
      DerivesS W Δ (.iotaK k induct np.val m0 m1) s1 →
      DerivesS W Δ (.iotaEta induct m1 m2) s2 →
      DerivesS W Δ (.whnf m2 m3) s3 →
      DerivesS W Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) ces)) s4 →
      appArgs ces = some cargs →
      rules.val.find? (·.ctor = c) = some rule →
      W.decl c = some cd →
      cd.kind = .Constructor cparent cparams fields →
      fields = rule.nfields →
      cargs.length = cparams.val + fields.val →
      DerivesS W Δ (.iotaCheck k n us ((leadingArgs es).1.take (np.val + nm.val + nmin.val + ni.val)) (.neutral (.const c cus .Constructor) ces)) s5 →
      DerivesS W Δ (.eval (CEnv.root d.params us) rule.rhs rhs) s6 →
      DerivesS W Δ (.applyElims rhs (appElims ((leadingArgs es).1.take (np.val + nm.val + nmin.val) ++ cargs.drop (cargs.length - rule.nfields.val) ++ (leadingArgs es).1.drop (np.val + nm.val + nmin.val + ni.val + 1))) r1) s7 →
      DerivesS W Δ (.applyElims r1 (leadingArgs es).2 r) s8 →
      DerivesS W Δ (.step (.neutral (.const n us .Recursor) es) r) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + 1)
  | stepQuot {Δ n us c es m0 mc mus x0 x1 rep f r1 r2 r s1 s2 s3 s4 s5} :
      (c = .QuotLift ∨ c = .QuotInd) →
      W.ClassIs n c →
      (leadingArgs es).1[quotMajor c]? = some m0 →
      DerivesS W Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) s1 →
      DerivesS W Δ (.quotCheck n us ((leadingArgs es).1.take (quotMajor c)) (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) s2 →
      (leadingArgs es).1[3]? = some f →
      DerivesS W Δ (.apply f rep r1) s3 →
      DerivesS W Δ (.applyElims r1 (appElims ((leadingArgs es).1.drop (quotMajor c + 1))) r2) s4 →
      DerivesS W Δ (.applyElims r2 (leadingArgs es).2 r) s5 →
      DerivesS W Δ (.step (.neutral (.const n us c) es) r) (s1 + s2 + s3 + s4 + s5 + 1)
  | iotaPlain {Δ induct np m} :
      DerivesS W Δ (.iotaK false induct np m m) (1)
  | iotaKLike {Δ induct np m c s1} :
      DerivesS W Δ (.kCtor induct np m c) s1 →
      DerivesS W Δ (.iotaK true induct np m c) (s1 + 1)
  | etaSame {Δ induct m} :
      DerivesS W Δ (.iotaEta induct m m) (1)
  | etaExpand {Δ induct m r s1} :
      ¬ IsCtorV m →
      DerivesS W Δ (.structEta induct m r) s1 →
      DerivesS W Δ (.iotaEta induct m r) (s1 + 1)
  | litSame {Δ m} :
      DerivesS W Δ (.iotaLit m m) (1)
  | litNat {Δ k c} :
      NatCtor W k c →
      DerivesS W Δ (.iotaLit (.nat k) c) (1)
  | litStr {Δ e c c' s1 s2} :
      DerivesS W Δ (.strCtor (.str e) c) s1 →
      DerivesS W Δ (.whnf c c') s2 →
      DerivesS W Δ (.iotaLit (.str e) c') (s1 + s2 + 1)
  | checkK {Δ n us pre m} :
      DerivesS W Δ (.iotaCheck true n us pre m) (1)
  | checkPositive {Δ n us pre m E S l s1 s2 s3} :
      DerivesS W Δ (.majorPremise n us pre E) s1 →
      DerivesS W Δ (.vtype .io E S) s2 →
      DerivesS W Δ (.whnf S (.sort l)) s3 →
      l.Positive →
      DerivesS W Δ (.iotaCheck false n us pre m) (s1 + s2 + s3 + 1)
  | checkFamily {Δ n us pre m E S l ps sc A s1 s2 s3 s4 s5} :
      DerivesS W Δ (.majorPremise n us pre E) s1 →
      DerivesS W Δ (.vtype .io E S) s2 →
      DerivesS W Δ (.whnf S (.sort l)) s3 →
      DerivesS W (Δ.rescope ps sc) (.vtype .full m A) s4 →
      DerivesS W Δ (.sameFamily A E) s5 →
      DerivesS W Δ (.iotaCheck false n us pre m) (s1 + s2 + s3 + s4 + s5 + 1)
  | quotNoLevel {Δ n pre m} :
      DerivesS W Δ (.quotCheck n [] pre m) (1)
  | quotPositive {Δ n l us pre m} :
      l.Positive →
      DerivesS W Δ (.quotCheck n (l :: us) pre m) (1)
  | quotFamily {Δ n l us pre m E ps sc A s1 s2 s3} :
      DerivesS W Δ (.majorPremise n (l :: us) pre E) s1 →
      DerivesS W (Δ.rescope ps sc) (.vtype .full m A) s2 →
      DerivesS W Δ (.sameFamily A E) s3 →
      DerivesS W Δ (.quotCheck n (l :: us) pre m) (s1 + s2 + s3 + 1)
  | kCtor {Δ induct np m ty i ls ci tes targs id inp ini ctors recursive reflexive nested all ctor cc c ct dir s1 s2 s3 s4 s5 s6} :
      DerivesS W Δ (.vtype .io m ty) s1 →
      DerivesS W Δ (.whnf ty (.neutral (.const i ls ci) tes)) s2 →
      i = induct →
      appArgs tes = some targs →
      np ≤ targs.length →
      W.decl i = some id →
      id.kind = .Inductive inp ini ctors recursive reflexive nested all →
      ctors.val.head? = some ctor →
      W.Named ctor ls cc →
      DerivesS W Δ (.applyElims cc (appElims (targs.take np)) c) s3 →
      DerivesS W Δ (.vtype .io c ct) s4 →
      (dir = true → DerivesS W Δ (.conv ct (.neutral (.const i ls ci) tes)) s5) →
      (dir = false → DerivesS W Δ (.conv (.neutral (.const i ls ci) tes) ct) s6) →
      DerivesS W Δ (.kCtor induct np m c) (s1 + s2 + s3 + s4 + s5 + s6 + 1)
  | structEta {Δ induct m ty ls ci tes targs d params ni ctors recursive reflexive nested all ctor cd cparent cparams fields cc r0 r s1 s2 s3 s4 s5} :
      NonrecStructure W induct →
      m.IsNeutral →
      DerivesS W Δ (.vtype .io m ty) s1 →
      DerivesS W Δ (.whnf ty (.neutral (.const induct ls ci) tes)) s2 →
      appArgs tes = some targs →
      DerivesS W Δ (.etaProp (.neutral (.const induct ls ci) tes) induct ls targs) s3 →
      W.decl induct = some d →
      d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor →
      W.decl ctor = some cd →
      cd.kind = .Constructor cparent cparams fields →
      params.val ≤ targs.length →
      W.Named ctor ls cc →
      DerivesS W Δ (.applyElims cc (appElims (targs.take params.val)) r0) s4 →
      DerivesS W Δ (.etaFields m induct 0 fields.val r0 r) s5 →
      DerivesS W Δ (.structEta induct m r) (s1 + s2 + s3 + s4 + s5 + 1)
  | etaNotProp {Δ ty induct us targs s1} :
      DerivesS W Δ (.isProp ty false) s1 →
      DerivesS W Δ (.etaProp ty induct us targs) (s1 + 1)
  | etaProofOnly {Δ ty induct us targs s1 s2} :
      DerivesS W Δ (.isProp ty true) s1 →
      DerivesS W Δ (.proofOnly induct us targs) s2 →
      DerivesS W Δ (.etaProp ty induct us targs) (s1 + s2 + 1)
  | etaFieldsDone {Δ m induct f acc} :
      DerivesS W Δ (.etaFields m induct f f acc acc) (1)
  | etaFieldsNext {Δ m induct f fields acc p acc' r s1 s2 s3} :
      f < fields →
      DerivesS W Δ (.project m induct f p) s1 →
      DerivesS W Δ (.apply acc p acc') s2 →
      DerivesS W Δ (.etaFields m induct (f + 1) fields acc' r) s3 →
      DerivesS W Δ (.etaFields m induct f fields acc r) (s1 + s2 + s3 + 1)
  | proofOnly {Δ induct us targs d params ni ctors recursive reflexive nested all ctor T0 T s1 s2 s3} :
      W.decl induct = some d →
      d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor →
      params.val ≤ targs.length →
      DerivesS W Δ (.constType ctor us T0) s1 →
      DerivesS W Δ (.instMany T0 (targs.take params.val) T) s2 →
      DerivesS W Δ (.fieldsProofs T) s3 →
      DerivesS W Δ (.proofOnly induct us targs) (s1 + s2 + s3 + 1)
  | fieldsEnd {Δ T P s1} :
      DerivesS W Δ (.whnf T P) s1 →
      ¬ IsPi P →
      DerivesS W Δ (.fieldsProofs T) (s1 + 1)
  | fieldsNext {Δ T P D k B s1 s2 s3 s4 s5} :
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      DerivesS W Δ (.dom P D) s2 →
      DerivesS W Δ (.isProp D true) s3 →
      P.Below k →
      D.Below k →
      DerivesS W Δ (.inst P (.rigidVar k D) B) s4 →
      DerivesS W Δ (.fieldsProofs B) s5 →
      DerivesS W Δ (.fieldsProofs T) (s1 + s2 + s3 + s4 + s5 + 1)
  | instNil {Δ T} :
      DerivesS W Δ (.instMany T [] T) (1)
  | instCons {Δ T P a args T' R s1 s2 s3} :
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      DerivesS W Δ (.inst P a T') s2 →
      DerivesS W Δ (.instMany T' args R) s3 →
      DerivesS W Δ (.instMany T (a :: args) R) (s1 + s2 + s3 + 1)
  | majorPremise {Δ n us pre T T' P D s1 s2 s3 s4} :
      DerivesS W Δ (.constType n us T) s1 →
      DerivesS W Δ (.instMany T pre T') s2 →
      DerivesS W Δ (.whnf T' P) s3 →
      IsPi P →
      DerivesS W Δ (.dom P D) s4 →
      DerivesS W Δ (.majorPremise n us pre D) (s1 + s2 + s3 + s4 + 1)
  | sameFamily {Δ A E n ls ca aes ce ees aa ea s1 s2 s3} :
      DerivesS W Δ (.whnf A (.neutral (.const n ls ca) aes)) s1 →
      DerivesS W Δ (.whnf E (.neutral (.const n ls ce) ees)) s2 →
      appArgs aes = some aa →
      appArgs ees = some ea →
      aa.length = ea.length →
      DerivesS W Δ (.convArgs aa ea) s3 →
      DerivesS W Δ (.sameFamily A E) (s1 + s2 + s3 + 1)
  | convArgsNil {Δ} :
      DerivesS W Δ (.convArgs [] []) (1)
  | convArgsCons {Δ x xs y ys dir s1 s2 s3} :
      (dir = true → DerivesS W Δ (.conv x y) s1) →
      (dir = false → DerivesS W Δ (.conv y x) s2) →
      DerivesS W Δ (.convArgs xs ys) s3 →
      DerivesS W Δ (.convArgs (x :: xs) (y :: ys)) (s1 + s2 + s3 + 1)
  | convRefl {Δ x} :
      DerivesS W Δ (.conv x x) (1)
  | convClosure {Δ x y} :
      SameClosure W x y →
      DerivesS W Δ (.conv x y) (1)
  | convStr {Δ a b s} :
      W.node a = some (.Str s) →
      W.node b = some (.Str s) →
      DerivesS W Δ (.conv (.str a) (.str b)) (1)
  | convLam {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB s1 s2 s3 s4 s5 s6 s7 s8 s9} :
      DerivesS W Δ (.dom (.lam d1 σ1 b1) dx) s1 →
      DerivesS W Δ (.dom (.lam d2 σ2 b2) dy) s2 →
      (dirD = true → DerivesS W Δ (.conv dx dy) s3) →
      (dirD = false → DerivesS W Δ (.conv dy dx) s4) →
      σ1.Below k →
      σ2.Below k →
      dx.Below k →
      dy.Below k →
      DerivesS W Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) s5 →
      DerivesS W Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') s6 →
      DerivesS W Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) (.rigidVar k dx) bx by') s7 →
      (dirB = true → DerivesS W Δ (.conv bx by') s8) →
      (dirB = false → DerivesS W Δ (.conv by' bx) s9) →
      DerivesS W Δ (.conv (.lam d1 σ1 b1) (.lam d2 σ2 b2)) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + 1)
  | bodiesLam {Δ x y v bx by'} :
      IsLam bx →
      IsLam by' →
      DerivesS W Δ (.lamBodies x y v bx by') (1)
  | bodiesTyped {Δ d1 σ1 b1 d2 σ2 b2 v bx by' ps sc tx ty dir s1 s2 s3 s4} :
      DerivesS W (Δ.rescope ps sc) (.infer .full (σ1.push v) b1 tx) s1 →
      DerivesS W (Δ.rescope ps sc) (.infer .full (σ2.push v) b2 ty) s2 →
      (dir = true → DerivesS W Δ (.conv tx ty) s3) →
      (dir = false → DerivesS W Δ (.conv ty tx) s4) →
      DerivesS W Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) v bx by') (s1 + s2 + s3 + s4 + 1)
  | convPi {Δ x y dx dy k bx by' dirD dirB s1 s2 s3 s4 s5 s6 s7 s8} :
      IsPi x →
      IsPi y →
      DerivesS W Δ (.dom x dx) s1 →
      DerivesS W Δ (.dom y dy) s2 →
      (dirD = true → DerivesS W Δ (.conv dx dy) s3) →
      (dirD = false → DerivesS W Δ (.conv dy dx) s4) →
      x.Below k →
      y.Below k →
      dx.Below k →
      dy.Below k →
      DerivesS W Δ (.inst x (.rigidVar k dx) bx) s5 →
      DerivesS W Δ (.inst y (.rigidVar k dx) by') s6 →
      (dirB = true → DerivesS W Δ (.conv bx by') s7) →
      (dirB = false → DerivesS W Δ (.conv by' bx) s8) →
      DerivesS W Δ (.conv x y) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + 1)
  | convNatSucc {Δ x y px py s1} :
      natPred W x = some px →
      natPred W y = some py →
      DerivesS W Δ (.conv px py) s1 →
      DerivesS W Δ (.conv x y) (s1 + 1)
  | convNatZero {Δ x y} :
      NatZero W x →
      NatZero W y →
      DerivesS W Δ (.conv x y) (1)
  | convSpines {Δ hx ex hy ey s1} :
      SameHead hx hy →
      DerivesS W Δ (.spines hx ex ey) s1 →
      DerivesS W Δ (.conv (.neutral hx ex) (.neutral hy ey)) (s1 + 1)
  | convStepL {Δ x x' y s1 s2} :
      DerivesS W Δ (.step x x') s1 →
      DerivesS W Δ (.conv x' y) s2 →
      DerivesS W Δ (.conv x y) (s1 + s2 + 1)
  | convStepR {Δ x y y' s1 s2} :
      DerivesS W Δ (.step y y') s1 →
      DerivesS W Δ (.conv x y') s2 →
      DerivesS W Δ (.conv x y) (s1 + s2 + 1)
  | convCong {Δ x y s1} :
      DerivesS W Δ (.cong x y) s1 →
      DerivesS W Δ (.conv x y) (s1 + 1)
  | convProof {Δ x y tx ty dir s1 s2 s3 s4 s5} :
      ¬ IsTypeOrLit x →
      ¬ IsTypeOrLit y →
      DerivesS W Δ (.vtype .io x tx) s1 →
      DerivesS W Δ (.isProp tx true) s2 →
      DerivesS W Δ (.vtype .io y ty) s3 →
      (dir = true → DerivesS W Δ (.conv tx ty) s4) →
      (dir = false → DerivesS W Δ (.conv ty tx) s5) →
      DerivesS W Δ (.conv x y) (s1 + s2 + s3 + s4 + s5 + 1)
  | convEta {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14} :
      DerivesS W Δ (.vtype .io (.neutral h es) t) s1 →
      DerivesS W Δ (.whnf t P) s2 →
      IsPi P →
      DerivesS W Δ (.dom (.lam d σ b) dl) s3 →
      DerivesS W Δ (.dom P dt) s4 →
      (dirD = true → DerivesS W Δ (.conv dl dt) s5) →
      (dirD = false → DerivesS W Δ (.conv dt dl) s6) →
      σ.Below k →
      (CVal.neutral h es).Below k →
      P.Below k →
      dl.Below k →
      dt.Below k →
      DerivesS W Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) s7 →
      DerivesS W Δ (.apply (.neutral h es) (.rigidVar k dl) bo) s8 →
      DerivesS W (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) s9 →
      DerivesS W (Δ.rescope ps sc) (.vtype .full bo tb) s10 →
      (dirT = true → DerivesS W Δ (.conv tl tb) s11) →
      (dirT = false → DerivesS W Δ (.conv tb tl) s12) →
      (dirB = true → DerivesS W Δ (.conv bl bo) s13) →
      (dirB = false → DerivesS W Δ (.conv bo bl) s14) →
      DerivesS W Δ (.conv (.lam d σ b) (.neutral h es)) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + 1)
  | convEtaR {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14} :
      DerivesS W Δ (.vtype .io (.neutral h es) t) s1 →
      DerivesS W Δ (.whnf t P) s2 →
      IsPi P →
      DerivesS W Δ (.dom (.lam d σ b) dl) s3 →
      DerivesS W Δ (.dom P dt) s4 →
      (dirD = true → DerivesS W Δ (.conv dl dt) s5) →
      (dirD = false → DerivesS W Δ (.conv dt dl) s6) →
      σ.Below k →
      (CVal.neutral h es).Below k →
      P.Below k →
      dl.Below k →
      dt.Below k →
      DerivesS W Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) s7 →
      DerivesS W Δ (.apply (.neutral h es) (.rigidVar k dl) bo) s8 →
      DerivesS W (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) s9 →
      DerivesS W (Δ.rescope ps sc) (.vtype .full bo tb) s10 →
      (dirT = true → DerivesS W Δ (.conv tl tb) s11) →
      (dirT = false → DerivesS W Δ (.conv tb tl) s12) →
      (dirB = true → DerivesS W Δ (.conv bl bo) s13) →
      (dirB = false → DerivesS W Δ (.conv bo bl) s14) →
      DerivesS W Δ (.conv (.neutral h es) (.lam d σ b)) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + 1)
  | convNatL {Δ k c h es s1} :
      NatCtor W k c →
      DerivesS W Δ (.conv c (.neutral h es)) s1 →
      DerivesS W Δ (.conv (.nat k) (.neutral h es)) (s1 + 1)
  | convNatR {Δ k c h es s1} :
      NatCtor W k c →
      DerivesS W Δ (.conv (.neutral h es) c) s1 →
      DerivesS W Δ (.conv (.neutral h es) (.nat k)) (s1 + 1)
  | convStrL {Δ e c c' h es s1 s2 s3} :
      DerivesS W Δ (.strCtor (.str e) c) s1 →
      DerivesS W Δ (.whnf c c') s2 →
      DerivesS W Δ (.conv c' (.neutral h es)) s3 →
      DerivesS W Δ (.conv (.str e) (.neutral h es)) (s1 + s2 + s3 + 1)
  | convStrR {Δ e c c' h es s1 s2 s3} :
      DerivesS W Δ (.strCtor (.str e) c) s1 →
      DerivesS W Δ (.whnf c c') s2 →
      DerivesS W Δ (.conv (.neutral h es) c') s3 →
      DerivesS W Δ (.conv (.neutral h es) (.str e)) (s1 + s2 + s3 + 1)
  | convStructEta {Δ x y s1} :
      DerivesS W Δ (.etaConv x y) s1 →
      DerivesS W Δ (.conv x y) (s1 + 1)
  | convStructEtaR {Δ x y s1} :
      DerivesS W Δ (.etaConv y x) s1 →
      DerivesS W Δ (.conv x y) (s1 + 1)
  | convUnit {Δ x y t i is tes d np ni ctors recursive reflexive nested all ctor cd cparent cparams ty dir s1 s2 s3 s4 s5} :
      ¬ IsTypeV x →
      ¬ IsTypeV y →
      DerivesS W Δ (.vtype .io x t) s1 →
      DerivesS W Δ (.whnf t (.neutral (.const i is .Inductive) tes)) s2 →
      NonrecStructure W i →
      W.decl i = some d →
      d.kind = .Inductive np ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor →
      W.decl ctor = some cd →
      cd.kind = .Constructor cparent cparams 0#usize →
      DerivesS W Δ (.vtype .io y ty) s3 →
      (dir = true → DerivesS W Δ (.conv (.neutral (.const i is .Inductive) tes) ty) s4) →
      (dir = false → DerivesS W Δ (.conv ty (.neutral (.const i is .Inductive) tes)) s5) →
      DerivesS W Δ (.conv x y) (s1 + s2 + s3 + s4 + s5 + 1)
  | etaConv {Δ x c cus yes yargs cd induct params fields tx ty dir s1 s2 s3 s4 s5} :
      ¬ IsTypeV x →
      appArgs yes = some yargs →
      W.decl c = some cd →
      cd.kind = .Constructor induct params fields →
      NonrecStructure W induct →
      yargs.length = params.val + fields.val →
      DerivesS W Δ (.vtype .io x tx) s1 →
      DerivesS W Δ (.vtype .io (.neutral (.const c cus .Constructor) yes) ty) s2 →
      (dir = true → DerivesS W Δ (.conv tx ty) s3) →
      (dir = false → DerivesS W Δ (.conv ty tx) s4) →
      DerivesS W Δ (.etaConvFields x induct 0 (yargs.drop params.val)) s5 →
      DerivesS W Δ (.etaConv x (.neutral (.const c cus .Constructor) yes)) (s1 + s2 + s3 + s4 + s5 + 1)
  | etaConvNil {Δ x induct f} :
      DerivesS W Δ (.etaConvFields x induct f []) (1)
  | etaConvCons {Δ x induct f a args p dir s1 s2 s3 s4} :
      DerivesS W Δ (.project x induct f p) s1 →
      (dir = true → DerivesS W Δ (.conv p a) s2) →
      (dir = false → DerivesS W Δ (.conv a p) s3) →
      DerivesS W Δ (.etaConvFields x induct (f + 1) args) s4 →
      DerivesS W Δ (.etaConvFields x induct f (a :: args)) (s1 + s2 + s3 + s4 + 1)
  | congConv {Δ x y s1} :
      DerivesS W Δ (.conv x y) s1 →
      DerivesS W Δ (.cong x y) (s1 + 1)
  | congClosure {Δ x y} :
      SameClosure W x y →
      DerivesS W Δ (.cong x y) (1)
  | congNeutral {Δ hx ex hy ey s1} :
      SameHead hx hy →
      DerivesS W Δ (.congElims ex ey) s1 →
      DerivesS W Δ (.cong (.neutral hx ex) (.neutral hy ey)) (s1 + 1)
  | congLam {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB s1 s2 s3 s4 s5 s6 s7 s8} :
      DerivesS W Δ (.dom (.lam d1 σ1 b1) dx) s1 →
      DerivesS W Δ (.dom (.lam d2 σ2 b2) dy) s2 →
      (dirD = true → DerivesS W Δ (.cong dx dy) s3) →
      (dirD = false → DerivesS W Δ (.cong dy dx) s4) →
      σ1.Below k →
      σ2.Below k →
      dx.Below k →
      dy.Below k →
      DerivesS W Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) s5 →
      DerivesS W Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') s6 →
      (dirB = true → DerivesS W Δ (.cong bx by') s7) →
      (dirB = false → DerivesS W Δ (.cong by' bx) s8) →
      DerivesS W Δ (.cong (.lam d1 σ1 b1) (.lam d2 σ2 b2)) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + 1)
  | congPi {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB s1 s2 s3 s4 s5 s6 s7 s8} :
      DerivesS W Δ (.dom (.pi d1 σ1 b1) dx) s1 →
      DerivesS W Δ (.dom (.pi d2 σ2 b2) dy) s2 →
      (dirD = true → DerivesS W Δ (.cong dx dy) s3) →
      (dirD = false → DerivesS W Δ (.cong dy dx) s4) →
      σ1.Below k →
      σ2.Below k →
      dx.Below k →
      dy.Below k →
      DerivesS W Δ (.inst (.pi d1 σ1 b1) (.rigidVar k dx) bx) s5 →
      DerivesS W Δ (.inst (.pi d2 σ2 b2) (.rigidVar k dx) by') s6 →
      (dirB = true → DerivesS W Δ (.cong bx by') s7) →
      (dirB = false → DerivesS W Δ (.cong by' bx) s8) →
      DerivesS W Δ (.cong (.pi d1 σ1 b1) (.pi d2 σ2 b2)) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + 1)
  | congElimsNil {Δ} :
      DerivesS W Δ (.congElims [] []) (1)
  | congElimsApp {Δ a b xs ys dir s1 s2 s3} :
      (dir = true → DerivesS W Δ (.cong a b) s1) →
      (dir = false → DerivesS W Δ (.cong b a) s2) →
      DerivesS W Δ (.congElims xs ys) s3 →
      DerivesS W Δ (.congElims (.app a :: xs) (.app b :: ys)) (s1 + s2 + s3 + 1)
  | congElimsProj {Δ n i xs ys s1} :
      DerivesS W Δ (.congElims xs ys) s1 →
      DerivesS W Δ (.congElims (.proj n i :: xs) (.proj n i :: ys)) (s1 + 1)
  | spinesNil {Δ h} :
      DerivesS W Δ (.spines h [] []) (1)
  | spinesApp {Δ h xs ys a b dir s1 s2 s3} :
      DerivesS W Δ (.spines h xs ys) s1 →
      (dir = true → DerivesS W Δ (.conv a b) s2) →
      (dir = false → DerivesS W Δ (.conv b a) s3) →
      DerivesS W Δ (.spines h (xs ++ [.app a]) (ys ++ [.app b])) (s1 + s2 + s3 + 1)
  | spinesProj {Δ h xs ys n i s1} :
      DerivesS W Δ (.spines h xs ys) s1 →
      DerivesS W Δ (.spines h (xs ++ [.proj n i]) (ys ++ [.proj n i])) (s1 + 1)
  | spinesProof {Δ n us c xs ys a b s1 s2} :
      DerivesS W Δ (.spines (.const n us c) xs ys) s1 →
      xs.length < 64 →
      NoProj xs →
      DerivesS W Δ (.sigArg n xs.length) s2 →
      DerivesS W Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b])) (s1 + s2 + 1)
  | spinesAbsent {Δ n us c xs ys a b s1} :
      DerivesS W Δ (.spines (.const n us c) xs ys) s1 →
      xs.length < 64 →
      NoProj xs →
      AbsentArg W n xs.length →
      DerivesS W Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b])) (s1 + 1)
  | sigArg {Δ n k d T s1 s2} :
      W.decl n = some d →
      DerivesS W Δ (.constType n (paramLevels d.params) T) s1 →
      DerivesS W Δ (.teleArg T 0 k) s2 →
      DerivesS W Δ (.sigArg n k) (s1 + s2 + 1)
  | teleHere {Δ T k P D u s1 s2 s3} :
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      DerivesS W Δ (.dom P D) s2 →
      DerivesS W Δ (.level D u) s3 →
      u = Lvl.zero →
      DerivesS W Δ (.teleArg T k k) (s1 + s2 + s3 + 1)
  | teleNext {Δ T j k P D x B s1 s2 s3 s4} :
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      DerivesS W Δ (.dom P D) s2 →
      P.Below x →
      D.Below x →
      DerivesS W Δ (.inst P (.rigidVar x D) B) s3 →
      DerivesS W Δ (.teleArg B (j + 1) k) s4 →
      DerivesS W Δ (.teleArg T j k) (s1 + s2 + s3 + s4 + 1)
  | domLam {Δ d σ b D s1} :
      DerivesS W Δ (.eval σ d D) s1 →
      DerivesS W Δ (.dom (.lam d σ b) D) (s1 + 1)
  | domPi {Δ d σ b D s1} :
      DerivesS W Δ (.eval σ d D) s1 →
      DerivesS W Δ (.dom (.pi d σ b) D) (s1 + 1)
  | domLamType {Δ d σ b} :
      DerivesS W Δ (.dom (.lamType d σ b) d) (1)
  | constType {Δ n us d T s1} :
      W.decl n = some d →
      d.params.length = us.length →
      DerivesS W Δ (.eval (CEnv.root d.params us) d.ty T) s1 →
      DerivesS W Δ (.constType n us T) (s1 + 1)
  | headRigid {Δ g k ty} :
      DerivesS W Δ (.headTy g (.rigid k ty) ty) (1)
  | headLoc {Δ g id i ty v} :
      DerivesS W Δ (.headTy g (.loc id i ty v) ty) (1)
  | headConst {Δ g n us c d τ s1} :
      W.decl n = some d →
      d.params.length = us.length →
      (g = .full → d.Safe ∧ ∀ u ∈ us, Δ.Allows u) →
      DerivesS W Δ (.constType n us τ) s1 →
      DerivesS W Δ (.headTy g (.const n us c) τ) (s1 + 1)
  | inferBound {Δ g σ e i a τ s1} :
      W.node e = some (.Bound i) →
      σ.cell i.val = some a →
      DerivesS W Δ (.vtype g a τ) s1 →
      DerivesS W Δ (.infer g σ e τ) (s1 + 1)
  | inferFree {Δ g σ e i l τ s1} :
      W.node e = some (.Free i) →
      Δ.locals i.val = some l →
      DerivesS W Δ (.vtype .io (l.code i.val) τ) s1 →
      DerivesS W Δ (.infer g σ e τ) (s1 + 1)
  | inferSort {Δ g σ e j u τ} :
      W.node e = some (.Sort j) →
      W.level j = some u →
      (g = .full → Δ.Allows (u.under σ)) →
      τ = .sort (u.under σ).succ →
      DerivesS W Δ (.infer g σ e τ) (1)
  | inferConst {Δ g σ e n us ls c τ s1} :
      W.node e = some (.Const n us) →
      W.args us = some ls →
      DerivesS W Δ (.headTy g (.const n (ls.map (·.under σ)) c) τ) s1 →
      DerivesS W Δ (.infer g σ e τ) (s1 + 1)
  | inferNat {Δ g σ e b n τ} :
      W.node e = some (.Nat b) →
      W.Known W.known.nat n →
      W.Named n [] τ →
      DerivesS W Δ (.infer g σ e τ) (1)
  | inferStr {Δ g σ e s τ s1} :
      W.node e = some (.Str s) →
      DerivesS W Δ (.stringType g (.str e) τ) s1 →
      DerivesS W Δ (.infer g σ e τ) (s1 + 1)
  | appIOUses {Δ σ e f a T P A τ s1 s2 s3 s4} :
      W.node e = some (.App f a) →
      DerivesS W Δ (.infer .io σ f T) s1 →
      DerivesS W Δ (.whnf T P) s2 →
      IsPi P →
      PiUses W P →
      DerivesS W Δ (.eval σ a A) s3 →
      DerivesS W Δ (.inst P A τ) s4 →
      DerivesS W Δ (.infer .io σ e τ) (s1 + s2 + s3 + s4 + 1)
  | appIOAvoids {Δ σ e f a T P τ s1 s2 s3} :
      W.node e = some (.App f a) →
      DerivesS W Δ (.infer .io σ f T) s1 →
      DerivesS W Δ (.whnf T P) s2 →
      IsPi P →
      PiAvoids W P →
      DerivesS W Δ (.inst P .unused τ) s3 →
      DerivesS W Δ (.infer .io σ e τ) (s1 + s2 + s3 + 1)
  | appFullUses {Δ σ e f a T P D ta dir A τ s1 s2 s3 s4 s5 s6 s7 s8} :
      W.node e = some (.App f a) →
      DerivesS W Δ (.infer .full σ f T) s1 →
      DerivesS W Δ (.whnf T P) s2 →
      IsPi P →
      DerivesS W Δ (.dom P D) s3 →
      DerivesS W Δ (.infer .full σ a ta) s4 →
      (dir = true → DerivesS W Δ (.conv D ta) s5) →
      (dir = false → DerivesS W Δ (.conv ta D) s6) →
      PiUses W P →
      DerivesS W Δ (.eval σ a A) s7 →
      DerivesS W Δ (.inst P A τ) s8 →
      DerivesS W Δ (.infer .full σ e τ) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + 1)
  | appFullAvoids {Δ σ e f a T P D ta dir τ s1 s2 s3 s4 s5 s6 s7} :
      W.node e = some (.App f a) →
      DerivesS W Δ (.infer .full σ f T) s1 →
      DerivesS W Δ (.whnf T P) s2 →
      IsPi P →
      DerivesS W Δ (.dom P D) s3 →
      DerivesS W Δ (.infer .full σ a ta) s4 →
      (dir = true → DerivesS W Δ (.conv D ta) s5) →
      (dir = false → DerivesS W Δ (.conv ta D) s6) →
      PiAvoids W P →
      DerivesS W Δ (.inst P .unused τ) s7 →
      DerivesS W Δ (.infer .full σ e τ) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + 1)
  | lamIO {Δ σ σ' e dom body d s1} :
      W.node e = some (.Lam dom body) →
      DerivesS W Δ (.eval σ dom d) s1 →
      Agree W e σ σ' →
      DerivesS W Δ (.infer .io σ e (.lamType d σ' body)) (s1 + 1)
  | lamFull {Δ σ σ' e dom body dt u d k bt s1 s2 s3 s4} :
      W.node e = some (.Lam dom body) →
      DerivesS W Δ (.infer .full σ dom dt) s1 →
      DerivesS W Δ (.whnf dt (.sort u)) s2 →
      DerivesS W Δ (.eval σ dom d) s3 →
      σ.Below k →
      d.Below k →
      DerivesS W Δ (.infer .full (σ.push (.rigidVar k d)) body bt) s4 →
      Agree W e σ σ' →
      DerivesS W Δ (.infer .full σ e (.lamType d σ' body)) (s1 + s2 + s3 + s4 + 1)
  | inferPi {Δ g σ e dom body dt u1 d k bt u2 s1 s2 s3 s4 s5} :
      W.node e = some (.Pi dom body) →
      DerivesS W Δ (.infer g σ dom dt) s1 →
      DerivesS W Δ (.whnf dt (.sort u1)) s2 →
      DerivesS W Δ (.eval σ dom d) s3 →
      σ.Below k →
      d.Below k →
      DerivesS W Δ (.infer g (σ.push (.rigidVar k d)) body bt) s4 →
      DerivesS W Δ (.whnf bt (.sort u2)) s5 →
      DerivesS W Δ (.infer g σ e (.sort (u1.imax u2))) (s1 + s2 + s3 + s4 + s5 + 1)
  | letIO {Δ σ e t v b x τ s1 s2} :
      W.node e = some (.Let t v b) →
      DerivesS W Δ (.eval σ v x) s1 →
      DerivesS W Δ (.infer .io (σ.push x) b τ) s2 →
      DerivesS W Δ (.infer .io σ e τ) (s1 + s2 + 1)
  | letFull {Δ σ e t v b tt u vt tv dir x τ s1 s2 s3 s4 s5 s6 s7 s8} :
      W.node e = some (.Let t v b) →
      DerivesS W Δ (.infer .full σ t tt) s1 →
      DerivesS W Δ (.whnf tt (.sort u)) s2 →
      DerivesS W Δ (.infer .full σ v vt) s3 →
      DerivesS W Δ (.eval σ t tv) s4 →
      (dir = true → DerivesS W Δ (.conv tv vt) s5) →
      (dir = false → DerivesS W Δ (.conv vt tv) s6) →
      DerivesS W Δ (.eval σ v x) s7 →
      DerivesS W Δ (.infer .full (σ.push x) b τ) s8 →
      DerivesS W Δ (.infer .full σ e τ) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + 1)
  | inferProj {Δ g σ e n i s st sv τ s1 s2 s3} :
      W.node e = some (.Proj n i s) →
      DerivesS W Δ (.infer g σ s st) s1 →
      DerivesS W Δ (.eval σ s sv) s2 →
      DerivesS W Δ (.projType g sv st n i.val τ) s3 →
      DerivesS W Δ (.infer g σ e τ) (s1 + s2 + s3 + 1)
  | ioOfFull {Δ σ e τ ps sc s1} :
      DerivesS W (Δ.rescope ps sc) (.infer .full σ e τ) s1 →
      DerivesS W Δ (.infer .io σ e τ) (s1 + 1)
  | vSortIO {Δ u} :
      DerivesS W Δ (.vtype .io (.sort u) (.sort u.succ)) (1)
  | vSortFull {Δ u} :
      Δ.Allows u →
      DerivesS W Δ (.vtype .full (.sort u) (.sort u.succ)) (1)
  | vNat {Δ g k n τ} :
      W.Known W.known.nat n →
      W.Named n [] τ →
      DerivesS W Δ (.vtype g (.nat k) τ) (1)
  | vStr {Δ g e τ s1} :
      DerivesS W Δ (.stringType g (.str e) τ) s1 →
      DerivesS W Δ (.vtype g (.str e) τ) (s1 + 1)
  | vLamIO {Δ d σ b D s1} :
      DerivesS W Δ (.dom (.lam d σ b) D) s1 →
      DerivesS W Δ (.vtype .io (.lam d σ b) (.lamType D σ b)) (s1 + 1)
  | vLamFull {Δ d σ b dt u D k bt s1 s2 s3 s4} :
      DerivesS W Δ (.infer .full σ d dt) s1 →
      DerivesS W Δ (.whnf dt (.sort u)) s2 →
      DerivesS W Δ (.dom (.lam d σ b) D) s3 →
      σ.Below k →
      D.Below k →
      DerivesS W Δ (.infer .full (σ.push (.rigidVar k D)) b bt) s4 →
      DerivesS W Δ (.vtype .full (.lam d σ b) (.lamType D σ b)) (s1 + s2 + s3 + s4 + 1)
  | vPiIO {Δ v u s1} :
      IsPi v →
      DerivesS W Δ (.level v u) s1 →
      DerivesS W Δ (.vtype .io v (.sort u)) (s1 + 1)
  | vPiFull {Δ d σ b dt u1 D k bt u2 s1 s2 s3 s4 s5} :
      DerivesS W Δ (.infer .full σ d dt) s1 →
      DerivesS W Δ (.whnf dt (.sort u1)) s2 →
      DerivesS W Δ (.dom (.pi d σ b) D) s3 →
      σ.Below k →
      D.Below k →
      DerivesS W Δ (.infer .full (σ.push (.rigidVar k D)) b bt) s4 →
      DerivesS W Δ (.whnf bt (.sort u2)) s5 →
      DerivesS W Δ (.vtype .full (.pi d σ b) (.sort (u1.imax u2))) (s1 + s2 + s3 + s4 + s5 + 1)
  | vLamTypeFull {Δ d σ b dt u1 k B bt u2 s1 s2 s3 s4 s5} :
      DerivesS W Δ (.vtype .full d dt) s1 →
      DerivesS W Δ (.whnf dt (.sort u1)) s2 →
      d.Below k →
      σ.Below k →
      DerivesS W Δ (.inst (.lamType d σ b) (.rigidVar k d) B) s3 →
      DerivesS W Δ (.vtype .full B bt) s4 →
      DerivesS W Δ (.whnf bt (.sort u2)) s5 →
      DerivesS W Δ (.vtype .full (.lamType d σ b) (.sort (u1.imax u2))) (s1 + s2 + s3 + s4 + s5 + 1)
  | vNeutral {Δ g h es T τ s1 s2} :
      DerivesS W Δ (.headTy g h T) s1 →
      DerivesS W Δ (.spine g (.neutral h []) T es τ) s2 →
      DerivesS W Δ (.vtype g (.neutral h es) τ) (s1 + s2 + 1)
  | vtypeVariant {Δ g c c' τ s1} :
      TagVariant W.ClassFits c c' →
      DerivesS W Δ (.vtype g c' τ) s1 →
      DerivesS W Δ (.vtype g c τ) (s1 + 1)
  | spineNil {Δ g c T} :
      DerivesS W Δ (.spine g c T [] T) (1)
  | spineAppIO {Δ c T P a T' es τ s1 s2 s3} :
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      DerivesS W Δ (.inst P a T') s2 →
      DerivesS W Δ (.spine .io (c.snoc (.app a)) T' es τ) s3 →
      DerivesS W Δ (.spine .io c T (.app a :: es) τ) (s1 + s2 + s3 + 1)
  | spineAppFull {Δ c T P D a ta dir T' es τ s1 s2 s3 s4 s5 s6 s7} :
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      DerivesS W Δ (.dom P D) s2 →
      DerivesS W Δ (.vtype .full a ta) s3 →
      (dir = true → DerivesS W Δ (.conv D ta) s4) →
      (dir = false → DerivesS W Δ (.conv ta D) s5) →
      DerivesS W Δ (.inst P a T') s6 →
      DerivesS W Δ (.spine .full (c.snoc (.app a)) T' es τ) s7 →
      DerivesS W Δ (.spine .full c T (.app a :: es) τ) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + 1)
  | spineProj {Δ g c T n i T' es τ s1 s2} :
      DerivesS W Δ (.projType g c T n i T') s1 →
      DerivesS W Δ (.spine g (c.snoc (.proj n i)) T' es τ) s2 →
      DerivesS W Δ (.spine g c T (.proj n i :: es) τ) (s1 + s2 + 1)
  | instPi {Δ d σ b a τ s1} :
      DerivesS W Δ (.eval (σ.push a) b τ) s1 →
      DerivesS W Δ (.inst (.pi d σ b) a τ) (s1 + 1)
  | instLamType {Δ d σ b a τ s1} :
      DerivesS W Δ (.infer .io (σ.push a) b τ) s1 →
      DerivesS W Δ (.inst (.lamType d σ b) a τ) (s1 + 1)
  | levelSort {Δ T u s1} :
      DerivesS W Δ (.whnf T (.sort u)) s1 →
      DerivesS W Δ (.level T u.succ) (s1 + 1)
  | levelPi {Δ T P D u1 k B u2 s1 s2 s3 s4 s5} :
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      DerivesS W Δ (.dom P D) s2 →
      DerivesS W Δ (.level D u1) s3 →
      P.Below k →
      D.Below k →
      DerivesS W Δ (.inst P (.rigidVar k D) B) s4 →
      DerivesS W Δ (.level B u2) s5 →
      DerivesS W Δ (.level T (u1.imax u2)) (s1 + s2 + s3 + s4 + s5 + 1)
  | levelNeutral {Δ T h es S u s1 s2 s3} :
      DerivesS W Δ (.whnf T (.neutral h es)) s1 →
      DerivesS W Δ (.vtype .io (.neutral h es) S) s2 →
      DerivesS W Δ (.whnf S (.sort u)) s3 →
      DerivesS W Δ (.level T u) (s1 + s2 + s3 + 1)
  | propSort {Δ T u s1} :
      DerivesS W Δ (.whnf T (.sort u)) s1 →
      DerivesS W Δ (.isProp T false) (s1 + 1)
  | propPi {Δ T P D k B b s1 s2 s3 s4} :
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      DerivesS W Δ (.dom P D) s2 →
      P.Below k →
      D.Below k →
      DerivesS W Δ (.inst P (.rigidVar k D) B) s3 →
      DerivesS W Δ (.isProp B b) s4 →
      DerivesS W Δ (.isProp T b) (s1 + s2 + s3 + s4 + 1)
  | propYes {Δ T h es S l s1 s2 s3} :
      DerivesS W Δ (.whnf T (.neutral h es)) s1 →
      DerivesS W Δ (.vtype .io (.neutral h es) S) s2 →
      DerivesS W Δ (.whnf S (.sort l)) s3 →
      l = Lvl.zero →
      DerivesS W Δ (.isProp T true) (s1 + s2 + s3 + 1)
  | propNo {Δ T h es S l s1 s2 s3} :
      DerivesS W Δ (.whnf T (.neutral h es)) s1 →
      DerivesS W Δ (.vtype .io (.neutral h es) S) s2 →
      DerivesS W Δ (.whnf S (.sort l)) s3 →
      l ≠ Lvl.zero →
      DerivesS W Δ (.isProp T false) (s1 + s2 + s3 + 1)
  | guardData {Δ D} :
      DerivesS W Δ (.propGuard false D) (1)
  | guardProp {Δ D s1} :
      DerivesS W Δ (.isProp D true) s1 →
      DerivesS W Δ (.propGuard true D) (s1 + 1)
  | projPropIO {Δ st} :
      DerivesS W Δ (.projProp .io st false) (1)
  | projPropFull {Δ st b s1} :
      DerivesS W Δ (.isProp st b) s1 →
      DerivesS W Δ (.projProp .full st b) (s1 + 1)
  | projType {Δ g s st n i ls cs ses sargs d params indices ctors ctor recursive reflexive nested all prop T0 T1 T2 P τ s1 s2 s3 s4 s5 s6 s7 s8} :
      DerivesS W Δ (.whnf st (.neutral (.const n ls cs) ses)) s1 →
      appArgs ses = some sargs →
      W.decl n = some d →
      d.kind = .Inductive params indices ctors recursive reflexive nested all →
      ctors.val = [ctor] →
      sargs.length = params.val + indices.val →
      DerivesS W Δ (.projProp g (.neutral (.const n ls cs) ses) prop) s2 →
      DerivesS W Δ (.constType ctor ls T0) s3 →
      DerivesS W Δ (.instMany T0 (sargs.take params.val) T1) s4 →
      DerivesS W Δ (.projFields s n prop 0 i T1 T2) s5 →
      DerivesS W Δ (.whnf T2 P) s6 →
      IsPi P →
      DerivesS W Δ (.dom P τ) s7 →
      DerivesS W Δ (.propGuard prop τ) s8 →
      DerivesS W Δ (.projType g s st n i τ) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + 1)
  | projFieldsDone {Δ s n prop i T} :
      DerivesS W Δ (.projFields s n prop i i T T) (1)
  | projFieldsUses {Δ s n prop f i T P D fv T' R s1 s2 s3 s4 s5 s6} :
      f < i →
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      PiUses W P →
      (prop = true → DerivesS W Δ (.dom P D) s2) →
      (prop = true → DerivesS W Δ (.propGuard prop D) s3) →
      DerivesS W Δ (.project s n f fv) s4 →
      DerivesS W Δ (.inst P fv T') s5 →
      DerivesS W Δ (.projFields s n prop (f + 1) i T' R) s6 →
      DerivesS W Δ (.projFields s n prop f i T R) (s1 + s2 + s3 + s4 + s5 + s6 + 1)
  | projFieldsAvoids {Δ s n prop f i T P T' R s1 s2 s3} :
      f < i →
      DerivesS W Δ (.whnf T P) s1 →
      IsPi P →
      PiAvoids W P →
      DerivesS W Δ (.inst P .unused T') s2 →
      DerivesS W Δ (.projFields s n prop (f + 1) i T' R) s3 →
      DerivesS W Δ (.projFields s n prop f i T R) (s1 + s2 + s3 + 1)

/-- A sized derivation is a derivation. -/
theorem DerivesS.derives {W : World} {Δ f s} (h : DerivesS W Δ f s) : Derives W Δ f := by
  induction h with
  | bound h0 h1 => exact .bound h0 h1
  | free h0 h1 => exact .free h0 h1
  | sort h0 h1 h2 => exact .sort h0 h1 h2
  | const h0 h1 h2 h3 => exact .const h0 h1 h2 h3
  | nat h0 h1 => exact .nat h0 h1
  | str h0 => exact .str h0
  | lam h0 h1 => exact .lam h0 h1
  | pi h0 h1 => exact .pi h0 h1
  | app h0 h1 h2 h3 ih1 ih2 ih3 => exact .app h0 ih1 ih2 ih3
  | letE h0 h1 h2 ih1 ih2 => exact .letE h0 ih1 ih2
  | proj h0 h1 h2 ih1 ih2 => exact .proj h0 ih1 ih2
  | beta h0 ih0 => exact .beta ih0
  | succLit h0 => exact .succLit h0
  | neutralApp h0 => exact .neutralApp h0
  | elimsNil  => exact .elimsNil 
  | elimsApp h0 h1 ih0 ih1 => exact .elimsApp ih0 ih1
  | elimsProjRed h0 h1 h2 h3 ih1 ih2 ih3 => exact .elimsProjRed h0 ih1 ih2 ih3
  | elimsProj h0 h1 h2 ih1 ih2 => exact .elimsProj h0 ih1 ih2
  | ctorProj h0 h1 h2 h3 => exact .ctorProj h0 h1 h2 h3
  | neutralProj h0 => exact .neutralProj h0
  | strProj h0 h1 h2 ih0 ih1 ih2 => exact .strProj ih0 ih1 ih2
  | strNil h0 h1 h2 h3 h4 h5 h6 h7 h8 ih7 ih8 => exact .strNil h0 h1 h2 h3 h4 h5 h6 ih7 ih8
  | strCons h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih7 ih8 ih9 ih10 ih11 => exact .strCons ih0 h1 h2 h3 h4 h5 h6 ih7 ih8 ih9 ih10 ih11
  | strCtor h0 h1 h2 h3 h4 ih1 ih4 => exact .strCtor h0 ih1 h2 h3 ih4
  | stringIO h0 h1 => exact .stringIO h0 h1
  | stringFull h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih3 ih6 ih7 ih8 ih9 => exact .stringFull h0 h1 h2 ih3 h4 h5 ih6 ih7 ih8 ih9 h10
  | asLit h0 ih0 => exact .asLit ih0
  | asZero h0 h1 ih0 => exact .asZero ih0 h1
  | asSucc h0 h1 h2 ih0 ih2 => exact .asSucc ih0 h1 ih2
  | whnfRefl  => exact .whnfRefl 
  | whnfStep h0 h1 ih0 ih1 => exact .whnfStep ih0 ih1
  | stepLocal h0 h1 ih0 ih1 => exact .stepLocal ih0 ih1
  | stepNative h0 h1 h2 h3 h4 h5 ih3 ih4 => exact .stepNative h0 h1 h2 ih3 ih4 h5
  | stepDelta h0 h1 h2 h3 h4 h5 ih4 ih5 => exact .stepDelta h0 h1 h2 h3 ih4 ih5
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ih4 ih5 ih6 ih7 ih14 ih15 ih16 ih17 => exact .stepIota h0 h1 h2 h3 ih4 ih5 ih6 ih7 h8 h9 h10 h11 h12 h13 ih14 ih15 ih16 ih17
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 ih3 ih4 ih6 ih7 ih8 => exact .stepQuot h0 h1 h2 ih3 ih4 h5 ih6 ih7 ih8
  | iotaPlain  => exact .iotaPlain 
  | iotaKLike h0 ih0 => exact .iotaKLike ih0
  | etaSame  => exact .etaSame 
  | etaExpand h0 h1 ih1 => exact .etaExpand h0 ih1
  | litSame  => exact .litSame 
  | litNat h0 => exact .litNat h0
  | litStr h0 h1 ih0 ih1 => exact .litStr ih0 ih1
  | checkK  => exact .checkK 
  | checkPositive h0 h1 h2 h3 ih0 ih1 ih2 => exact .checkPositive ih0 ih1 ih2 h3
  | checkFamily h0 h1 h2 h3 h4 ih0 ih1 ih2 ih3 ih4 => exact .checkFamily ih0 ih1 ih2 ih3 ih4
  | quotNoLevel  => exact .quotNoLevel 
  | quotPositive h0 => exact .quotPositive h0
  | quotFamily h0 h1 h2 ih0 ih1 ih2 => exact .quotFamily ih0 ih1 ih2
  | kCtor h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih0 ih1 ih9 ih10 ih11 ih12 => exact .kCtor ih0 ih1 h2 h3 h4 h5 h6 h7 h8 ih9 ih10 ih11 ih12
  | structEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih2 ih3 ih5 ih13 ih14 => exact .structEta h0 h1 ih2 ih3 h4 ih5 h6 h7 h8 h9 h10 h11 h12 ih13 ih14
  | etaNotProp h0 ih0 => exact .etaNotProp ih0
  | etaProofOnly h0 h1 ih0 ih1 => exact .etaProofOnly ih0 ih1
  | etaFieldsDone  => exact .etaFieldsDone 
  | etaFieldsNext h0 h1 h2 h3 ih1 ih2 ih3 => exact .etaFieldsNext h0 ih1 ih2 ih3
  | proofOnly h0 h1 h2 h3 h4 h5 h6 ih4 ih5 ih6 => exact .proofOnly h0 h1 h2 h3 ih4 ih5 ih6
  | fieldsEnd h0 h1 ih0 => exact .fieldsEnd ih0 h1
  | fieldsNext h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 => exact .fieldsNext ih0 h1 ih2 ih3 h4 h5 ih6 ih7
  | instNil  => exact .instNil 
  | instCons h0 h1 h2 h3 ih0 ih2 ih3 => exact .instCons ih0 h1 ih2 ih3
  | majorPremise h0 h1 h2 h3 h4 ih0 ih1 ih2 ih4 => exact .majorPremise ih0 ih1 ih2 h3 ih4
  | sameFamily h0 h1 h2 h3 h4 h5 ih0 ih1 ih5 => exact .sameFamily ih0 ih1 h2 h3 h4 ih5
  | convArgsNil  => exact .convArgsNil 
  | convArgsCons h0 h1 h2 ih0 ih1 ih2 => exact .convArgsCons ih0 ih1 ih2
  | convRefl  => exact .convRefl 
  | convClosure h0 => exact .convClosure h0
  | convStr h0 h1 => exact .convStr h0 h1
  | convLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 ih12 => exact .convLam ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11 ih12
  | bodiesLam h0 h1 => exact .bodiesLam h0 h1
  | bodiesTyped h0 h1 h2 h3 ih0 ih1 ih2 ih3 => exact .bodiesTyped ih0 ih1 ih2 ih3
  | convPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih2 ih3 ih4 ih5 ih10 ih11 ih12 ih13 => exact .convPi h0 h1 ih2 ih3 ih4 ih5 h6 h7 h8 h9 ih10 ih11 ih12 ih13
  | convNatSucc h0 h1 h2 ih2 => exact .convNatSucc h0 h1 ih2
  | convNatZero h0 h1 => exact .convNatZero h0 h1
  | convSpines h0 h1 ih1 => exact .convSpines h0 ih1
  | convStepL h0 h1 ih0 ih1 => exact .convStepL ih0 ih1
  | convStepR h0 h1 ih0 ih1 => exact .convStepR ih0 ih1
  | convCong h0 ih0 => exact .convCong ih0
  | convProof h0 h1 h2 h3 h4 h5 h6 ih2 ih3 ih4 ih5 ih6 => exact .convProof h0 h1 ih2 ih3 ih4 ih5 ih6
  | convEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 => exact .convEta ih0 ih1 h2 ih3 ih4 ih5 ih6 h7 h8 h9 h10 h11 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19
  | convEtaR h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 => exact .convEtaR ih0 ih1 h2 ih3 ih4 ih5 ih6 h7 h8 h9 h10 h11 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19
  | convNatL h0 h1 ih1 => exact .convNatL h0 ih1
  | convNatR h0 h1 ih1 => exact .convNatR h0 ih1
  | convStrL h0 h1 h2 ih0 ih1 ih2 => exact .convStrL ih0 ih1 ih2
  | convStrR h0 h1 h2 ih0 ih1 ih2 => exact .convStrR ih0 ih1 ih2
  | convStructEta h0 ih0 => exact .convStructEta ih0
  | convStructEtaR h0 ih0 => exact .convStructEtaR ih0
  | convUnit h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih2 ih3 ih10 ih11 ih12 => exact .convUnit h0 h1 ih2 ih3 h4 h5 h6 h7 h8 h9 ih10 ih11 ih12
  | etaConv h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih6 ih7 ih8 ih9 ih10 => exact .etaConv h0 h1 h2 h3 h4 h5 ih6 ih7 ih8 ih9 ih10
  | etaConvNil  => exact .etaConvNil 
  | etaConvCons h0 h1 h2 h3 ih0 ih1 ih2 ih3 => exact .etaConvCons ih0 ih1 ih2 ih3
  | congConv h0 ih0 => exact .congConv ih0
  | congClosure h0 => exact .congClosure h0
  | congNeutral h0 h1 ih1 => exact .congNeutral h0 ih1
  | congLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 => exact .congLam ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11
  | congPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 => exact .congPi ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11
  | congElimsNil  => exact .congElimsNil 
  | congElimsApp h0 h1 h2 ih0 ih1 ih2 => exact .congElimsApp ih0 ih1 ih2
  | congElimsProj h0 ih0 => exact .congElimsProj ih0
  | spinesNil  => exact .spinesNil 
  | spinesApp h0 h1 h2 ih0 ih1 ih2 => exact .spinesApp ih0 ih1 ih2
  | spinesProj h0 ih0 => exact .spinesProj ih0
  | spinesProof h0 h1 h2 h3 ih0 ih3 => exact .spinesProof ih0 h1 h2 ih3
  | spinesAbsent h0 h1 h2 h3 ih0 => exact .spinesAbsent ih0 h1 h2 h3
  | sigArg h0 h1 h2 ih1 ih2 => exact .sigArg h0 ih1 ih2
  | teleHere h0 h1 h2 h3 h4 ih0 ih2 ih3 => exact .teleHere ih0 h1 ih2 ih3 h4
  | teleNext h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 => exact .teleNext ih0 h1 ih2 h3 h4 ih5 ih6
  | domLam h0 ih0 => exact .domLam ih0
  | domPi h0 ih0 => exact .domPi ih0
  | domLamType  => exact .domLamType 
  | constType h0 h1 h2 ih2 => exact .constType h0 h1 ih2
  | headRigid  => exact .headRigid 
  | headLoc  => exact .headLoc 
  | headConst h0 h1 h2 h3 ih3 => exact .headConst h0 h1 h2 ih3
  | inferBound h0 h1 h2 ih2 => exact .inferBound h0 h1 ih2
  | inferFree h0 h1 h2 ih2 => exact .inferFree h0 h1 ih2
  | inferSort h0 h1 h2 h3 => exact .inferSort h0 h1 h2 h3
  | inferConst h0 h1 h2 ih2 => exact .inferConst h0 h1 ih2
  | inferNat h0 h1 h2 => exact .inferNat h0 h1 h2
  | inferStr h0 h1 ih1 => exact .inferStr h0 ih1
  | appIOUses h0 h1 h2 h3 h4 h5 h6 ih1 ih2 ih5 ih6 => exact .appIOUses h0 ih1 ih2 h3 h4 ih5 ih6
  | appIOAvoids h0 h1 h2 h3 h4 h5 ih1 ih2 ih5 => exact .appIOAvoids h0 ih1 ih2 h3 h4 ih5
  | appFullUses h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih1 ih2 ih4 ih5 ih6 ih7 ih9 ih10 => exact .appFullUses h0 ih1 ih2 h3 ih4 ih5 ih6 ih7 h8 ih9 ih10
  | appFullAvoids h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih1 ih2 ih4 ih5 ih6 ih7 ih9 => exact .appFullAvoids h0 ih1 ih2 h3 ih4 ih5 ih6 ih7 h8 ih9
  | lamIO h0 h1 h2 ih1 => exact .lamIO h0 ih1 h2
  | lamFull h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 => exact .lamFull h0 ih1 ih2 ih3 h4 h5 ih6 h7
  | inferPi h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 ih7 => exact .inferPi h0 ih1 ih2 ih3 h4 h5 ih6 ih7
  | letIO h0 h1 h2 ih1 ih2 => exact .letIO h0 ih1 ih2
  | letFull h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact .letFull h0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | inferProj h0 h1 h2 h3 ih1 ih2 ih3 => exact .inferProj h0 ih1 ih2 ih3
  | ioOfFull h0 ih0 => exact .ioOfFull ih0
  | vSortIO  => exact .vSortIO 
  | vSortFull h0 => exact .vSortFull h0
  | vNat h0 h1 => exact .vNat h0 h1
  | vStr h0 ih0 => exact .vStr ih0
  | vLamIO h0 ih0 => exact .vLamIO ih0
  | vLamFull h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 ih5 => exact .vLamFull ih0 ih1 ih2 h3 h4 ih5
  | vPiIO h0 h1 ih1 => exact .vPiIO h0 ih1
  | vPiFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih2 ih5 ih6 => exact .vPiFull ih0 ih1 ih2 h3 h4 ih5 ih6
  | vLamTypeFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih4 ih5 ih6 => exact .vLamTypeFull ih0 ih1 h2 h3 ih4 ih5 ih6
  | vNeutral h0 h1 ih0 ih1 => exact .vNeutral ih0 ih1
  | vtypeVariant h0 h1 ih1 => exact .vtypeVariant h0 ih1
  | spineNil  => exact .spineNil 
  | spineAppIO h0 h1 h2 h3 ih0 ih2 ih3 => exact .spineAppIO ih0 h1 ih2 ih3
  | spineAppFull h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih4 ih5 ih6 ih7 => exact .spineAppFull ih0 h1 ih2 ih3 ih4 ih5 ih6 ih7
  | spineProj h0 h1 ih0 ih1 => exact .spineProj ih0 ih1
  | instPi h0 ih0 => exact .instPi ih0
  | instLamType h0 ih0 => exact .instLamType ih0
  | levelSort h0 ih0 => exact .levelSort ih0
  | levelPi h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 => exact .levelPi ih0 h1 ih2 ih3 h4 h5 ih6 ih7
  | levelNeutral h0 h1 h2 ih0 ih1 ih2 => exact .levelNeutral ih0 ih1 ih2
  | propSort h0 ih0 => exact .propSort ih0
  | propPi h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 => exact .propPi ih0 h1 ih2 h3 h4 ih5 ih6
  | propYes h0 h1 h2 h3 ih0 ih1 ih2 => exact .propYes ih0 ih1 ih2 h3
  | propNo h0 h1 h2 h3 ih0 ih1 ih2 => exact .propNo ih0 ih1 ih2 h3
  | guardData  => exact .guardData 
  | guardProp h0 ih0 => exact .guardProp ih0
  | projPropIO  => exact .projPropIO 
  | projPropFull h0 ih0 => exact .projPropFull ih0
  | projType h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih0 ih6 ih7 ih8 ih9 ih10 ih12 ih13 => exact .projType ih0 h1 h2 h3 h4 h5 ih6 ih7 ih8 ih9 ih10 h11 ih12 ih13
  | projFieldsDone  => exact .projFieldsDone 
  | projFieldsUses h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih4 ih5 ih6 ih7 ih8 => exact .projFieldsUses h0 ih1 h2 h3 ih4 ih5 ih6 ih7 ih8
  | projFieldsAvoids h0 h1 h2 h3 h4 h5 ih1 ih4 ih5 => exact .projFieldsAvoids h0 ih1 h2 h3 ih4 ih5

theorem cond_sized {c : Prop} {P : Nat → Prop} (h : c → ∃ s, P s) : ∃ s, c → P s := by
  by_cases hc : c
  · obtain ⟨s, hs⟩ := h hc
    exact ⟨s, fun _ => hs⟩
  · exact ⟨0, fun h' => absurd h' hc⟩

/-- Every derivation has a size. -/
theorem Derives.sized {W : World} {Δ f} (h : Derives W Δ f) : ∃ s, DerivesS W Δ f s := by
  induction h with
  | bound h0 h1 =>
    exact ⟨_, .bound h0 h1⟩
  | free h0 h1 =>
    exact ⟨_, .free h0 h1⟩
  | sort h0 h1 h2 =>
    exact ⟨_, .sort h0 h1 h2⟩
  | const h0 h1 h2 h3 =>
    exact ⟨_, .const h0 h1 h2 h3⟩
  | nat h0 h1 =>
    exact ⟨_, .nat h0 h1⟩
  | str h0 =>
    exact ⟨_, .str h0⟩
  | lam h0 h1 =>
    exact ⟨_, .lam h0 h1⟩
  | pi h0 h1 =>
    exact ⟨_, .pi h0 h1⟩
  | app h0 h1 h2 h3 ih1 ih2 ih3 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .app h0 ih1 ih2 ih3⟩
  | letE h0 h1 h2 ih1 ih2 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .letE h0 ih1 ih2⟩
  | proj h0 h1 h2 ih1 ih2 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .proj h0 ih1 ih2⟩
  | beta h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .beta ih0⟩
  | succLit h0 =>
    exact ⟨_, .succLit h0⟩
  | neutralApp h0 =>
    exact ⟨_, .neutralApp h0⟩
  | elimsNil  =>
    exact ⟨_, .elimsNil ⟩
  | elimsApp h0 h1 ih0 ih1 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .elimsApp ih0 ih1⟩
  | elimsProjRed h0 h1 h2 h3 ih1 ih2 ih3 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .elimsProjRed h0 ih1 ih2 ih3⟩
  | elimsProj h0 h1 h2 ih1 ih2 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .elimsProj h0 ih1 ih2⟩
  | ctorProj h0 h1 h2 h3 =>
    exact ⟨_, .ctorProj h0 h1 h2 h3⟩
  | neutralProj h0 =>
    exact ⟨_, .neutralProj h0⟩
  | strProj h0 h1 h2 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .strProj ih0 ih1 ih2⟩
  | strNil h0 h1 h2 h3 h4 h5 h6 h7 h8 ih7 ih8 =>
    obtain ⟨_, ih7⟩ := ih7
    obtain ⟨_, ih8⟩ := cond_sized ih8
    exact ⟨_, .strNil h0 h1 h2 h3 h4 h5 h6 ih7 ih8⟩
  | strCons h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih7 ih8 ih9 ih10 ih11 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih7⟩ := ih7
    obtain ⟨_, ih8⟩ := ih8
    obtain ⟨_, ih9⟩ := ih9
    obtain ⟨_, ih10⟩ := ih10
    obtain ⟨_, ih11⟩ := cond_sized ih11
    exact ⟨_, .strCons ih0 h1 h2 h3 h4 h5 h6 ih7 ih8 ih9 ih10 ih11⟩
  | strCtor h0 h1 h2 h3 h4 ih1 ih4 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih4⟩ := ih4
    exact ⟨_, .strCtor h0 ih1 h2 h3 ih4⟩
  | stringIO h0 h1 =>
    exact ⟨_, .stringIO h0 h1⟩
  | stringFull h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih3 ih6 ih7 ih8 ih9 =>
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    obtain ⟨_, ih8⟩ := cond_sized ih8
    obtain ⟨_, ih9⟩ := cond_sized ih9
    exact ⟨_, .stringFull h0 h1 h2 ih3 h4 h5 ih6 ih7 ih8 ih9 h10⟩
  | asLit h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .asLit ih0⟩
  | asZero h0 h1 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .asZero ih0 h1⟩
  | asSucc h0 h1 h2 ih0 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .asSucc ih0 h1 ih2⟩
  | whnfRefl  =>
    exact ⟨_, .whnfRefl ⟩
  | whnfStep h0 h1 ih0 ih1 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .whnfStep ih0 ih1⟩
  | stepLocal h0 h1 ih0 ih1 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .stepLocal ih0 ih1⟩
  | stepNative h0 h1 h2 h3 h4 h5 ih3 ih4 =>
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih4⟩ := ih4
    exact ⟨_, .stepNative h0 h1 h2 ih3 ih4 h5⟩
  | stepDelta h0 h1 h2 h3 h4 h5 ih4 ih5 =>
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := ih5
    exact ⟨_, .stepDelta h0 h1 h2 h3 ih4 ih5⟩
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ih4 ih5 ih6 ih7 ih14 ih15 ih16 ih17 =>
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    obtain ⟨_, ih14⟩ := ih14
    obtain ⟨_, ih15⟩ := ih15
    obtain ⟨_, ih16⟩ := ih16
    obtain ⟨_, ih17⟩ := ih17
    exact ⟨_, .stepIota h0 h1 h2 h3 ih4 ih5 ih6 ih7 h8 h9 h10 h11 h12 h13 ih14 ih15 ih16 ih17⟩
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 ih3 ih4 ih6 ih7 ih8 =>
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    obtain ⟨_, ih8⟩ := ih8
    exact ⟨_, .stepQuot h0 h1 h2 ih3 ih4 h5 ih6 ih7 ih8⟩
  | iotaPlain  =>
    exact ⟨_, .iotaPlain ⟩
  | iotaKLike h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .iotaKLike ih0⟩
  | etaSame  =>
    exact ⟨_, .etaSame ⟩
  | etaExpand h0 h1 ih1 =>
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .etaExpand h0 ih1⟩
  | litSame  =>
    exact ⟨_, .litSame ⟩
  | litNat h0 =>
    exact ⟨_, .litNat h0⟩
  | litStr h0 h1 ih0 ih1 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .litStr ih0 ih1⟩
  | checkK  =>
    exact ⟨_, .checkK ⟩
  | checkPositive h0 h1 h2 h3 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .checkPositive ih0 ih1 ih2 h3⟩
  | checkFamily h0 h1 h2 h3 h4 ih0 ih1 ih2 ih3 ih4 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih4⟩ := ih4
    exact ⟨_, .checkFamily ih0 ih1 ih2 ih3 ih4⟩
  | quotNoLevel  =>
    exact ⟨_, .quotNoLevel ⟩
  | quotPositive h0 =>
    exact ⟨_, .quotPositive h0⟩
  | quotFamily h0 h1 h2 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .quotFamily ih0 ih1 ih2⟩
  | kCtor h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih0 ih1 ih9 ih10 ih11 ih12 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih9⟩ := ih9
    obtain ⟨_, ih10⟩ := ih10
    obtain ⟨_, ih11⟩ := cond_sized ih11
    obtain ⟨_, ih12⟩ := cond_sized ih12
    exact ⟨_, .kCtor ih0 ih1 h2 h3 h4 h5 h6 h7 h8 ih9 ih10 ih11 ih12⟩
  | structEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih2 ih3 ih5 ih13 ih14 =>
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih13⟩ := ih13
    obtain ⟨_, ih14⟩ := ih14
    exact ⟨_, .structEta h0 h1 ih2 ih3 h4 ih5 h6 h7 h8 h9 h10 h11 h12 ih13 ih14⟩
  | etaNotProp h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .etaNotProp ih0⟩
  | etaProofOnly h0 h1 ih0 ih1 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .etaProofOnly ih0 ih1⟩
  | etaFieldsDone  =>
    exact ⟨_, .etaFieldsDone ⟩
  | etaFieldsNext h0 h1 h2 h3 ih1 ih2 ih3 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .etaFieldsNext h0 ih1 ih2 ih3⟩
  | proofOnly h0 h1 h2 h3 h4 h5 h6 ih4 ih5 ih6 =>
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih6⟩ := ih6
    exact ⟨_, .proofOnly h0 h1 h2 h3 ih4 ih5 ih6⟩
  | fieldsEnd h0 h1 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .fieldsEnd ih0 h1⟩
  | fieldsNext h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    exact ⟨_, .fieldsNext ih0 h1 ih2 ih3 h4 h5 ih6 ih7⟩
  | instNil  =>
    exact ⟨_, .instNil ⟩
  | instCons h0 h1 h2 h3 ih0 ih2 ih3 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .instCons ih0 h1 ih2 ih3⟩
  | majorPremise h0 h1 h2 h3 h4 ih0 ih1 ih2 ih4 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih4⟩ := ih4
    exact ⟨_, .majorPremise ih0 ih1 ih2 h3 ih4⟩
  | sameFamily h0 h1 h2 h3 h4 h5 ih0 ih1 ih5 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih5⟩ := ih5
    exact ⟨_, .sameFamily ih0 ih1 h2 h3 h4 ih5⟩
  | convArgsNil  =>
    exact ⟨_, .convArgsNil ⟩
  | convArgsCons h0 h1 h2 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := cond_sized ih0
    obtain ⟨_, ih1⟩ := cond_sized ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .convArgsCons ih0 ih1 ih2⟩
  | convRefl  =>
    exact ⟨_, .convRefl ⟩
  | convClosure h0 =>
    exact ⟨_, .convClosure h0⟩
  | convStr h0 h1 =>
    exact ⟨_, .convStr h0 h1⟩
  | convLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 ih12 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := cond_sized ih2
    obtain ⟨_, ih3⟩ := cond_sized ih3
    obtain ⟨_, ih8⟩ := ih8
    obtain ⟨_, ih9⟩ := ih9
    obtain ⟨_, ih10⟩ := ih10
    obtain ⟨_, ih11⟩ := cond_sized ih11
    obtain ⟨_, ih12⟩ := cond_sized ih12
    exact ⟨_, .convLam ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11 ih12⟩
  | bodiesLam h0 h1 =>
    exact ⟨_, .bodiesLam h0 h1⟩
  | bodiesTyped h0 h1 h2 h3 ih0 ih1 ih2 ih3 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := cond_sized ih2
    obtain ⟨_, ih3⟩ := cond_sized ih3
    exact ⟨_, .bodiesTyped ih0 ih1 ih2 ih3⟩
  | convPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih2 ih3 ih4 ih5 ih10 ih11 ih12 ih13 =>
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih4⟩ := cond_sized ih4
    obtain ⟨_, ih5⟩ := cond_sized ih5
    obtain ⟨_, ih10⟩ := ih10
    obtain ⟨_, ih11⟩ := ih11
    obtain ⟨_, ih12⟩ := cond_sized ih12
    obtain ⟨_, ih13⟩ := cond_sized ih13
    exact ⟨_, .convPi h0 h1 ih2 ih3 ih4 ih5 h6 h7 h8 h9 ih10 ih11 ih12 ih13⟩
  | convNatSucc h0 h1 h2 ih2 =>
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .convNatSucc h0 h1 ih2⟩
  | convNatZero h0 h1 =>
    exact ⟨_, .convNatZero h0 h1⟩
  | convSpines h0 h1 ih1 =>
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .convSpines h0 ih1⟩
  | convStepL h0 h1 ih0 ih1 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .convStepL ih0 ih1⟩
  | convStepR h0 h1 ih0 ih1 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .convStepR ih0 ih1⟩
  | convCong h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .convCong ih0⟩
  | convProof h0 h1 h2 h3 h4 h5 h6 ih2 ih3 ih4 ih5 ih6 =>
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := cond_sized ih5
    obtain ⟨_, ih6⟩ := cond_sized ih6
    exact ⟨_, .convProof h0 h1 ih2 ih3 ih4 ih5 ih6⟩
  | convEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := cond_sized ih5
    obtain ⟨_, ih6⟩ := cond_sized ih6
    obtain ⟨_, ih12⟩ := ih12
    obtain ⟨_, ih13⟩ := ih13
    obtain ⟨_, ih14⟩ := ih14
    obtain ⟨_, ih15⟩ := ih15
    obtain ⟨_, ih16⟩ := cond_sized ih16
    obtain ⟨_, ih17⟩ := cond_sized ih17
    obtain ⟨_, ih18⟩ := cond_sized ih18
    obtain ⟨_, ih19⟩ := cond_sized ih19
    exact ⟨_, .convEta ih0 ih1 h2 ih3 ih4 ih5 ih6 h7 h8 h9 h10 h11 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19⟩
  | convEtaR h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := cond_sized ih5
    obtain ⟨_, ih6⟩ := cond_sized ih6
    obtain ⟨_, ih12⟩ := ih12
    obtain ⟨_, ih13⟩ := ih13
    obtain ⟨_, ih14⟩ := ih14
    obtain ⟨_, ih15⟩ := ih15
    obtain ⟨_, ih16⟩ := cond_sized ih16
    obtain ⟨_, ih17⟩ := cond_sized ih17
    obtain ⟨_, ih18⟩ := cond_sized ih18
    obtain ⟨_, ih19⟩ := cond_sized ih19
    exact ⟨_, .convEtaR ih0 ih1 h2 ih3 ih4 ih5 ih6 h7 h8 h9 h10 h11 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19⟩
  | convNatL h0 h1 ih1 =>
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .convNatL h0 ih1⟩
  | convNatR h0 h1 ih1 =>
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .convNatR h0 ih1⟩
  | convStrL h0 h1 h2 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .convStrL ih0 ih1 ih2⟩
  | convStrR h0 h1 h2 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .convStrR ih0 ih1 ih2⟩
  | convStructEta h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .convStructEta ih0⟩
  | convStructEtaR h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .convStructEtaR ih0⟩
  | convUnit h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih2 ih3 ih10 ih11 ih12 =>
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih10⟩ := ih10
    obtain ⟨_, ih11⟩ := cond_sized ih11
    obtain ⟨_, ih12⟩ := cond_sized ih12
    exact ⟨_, .convUnit h0 h1 ih2 ih3 h4 h5 h6 h7 h8 h9 ih10 ih11 ih12⟩
  | etaConv h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih6 ih7 ih8 ih9 ih10 =>
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    obtain ⟨_, ih8⟩ := cond_sized ih8
    obtain ⟨_, ih9⟩ := cond_sized ih9
    obtain ⟨_, ih10⟩ := ih10
    exact ⟨_, .etaConv h0 h1 h2 h3 h4 h5 ih6 ih7 ih8 ih9 ih10⟩
  | etaConvNil  =>
    exact ⟨_, .etaConvNil ⟩
  | etaConvCons h0 h1 h2 h3 ih0 ih1 ih2 ih3 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := cond_sized ih1
    obtain ⟨_, ih2⟩ := cond_sized ih2
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .etaConvCons ih0 ih1 ih2 ih3⟩
  | congConv h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .congConv ih0⟩
  | congClosure h0 =>
    exact ⟨_, .congClosure h0⟩
  | congNeutral h0 h1 ih1 =>
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .congNeutral h0 ih1⟩
  | congLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := cond_sized ih2
    obtain ⟨_, ih3⟩ := cond_sized ih3
    obtain ⟨_, ih8⟩ := ih8
    obtain ⟨_, ih9⟩ := ih9
    obtain ⟨_, ih10⟩ := cond_sized ih10
    obtain ⟨_, ih11⟩ := cond_sized ih11
    exact ⟨_, .congLam ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11⟩
  | congPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := cond_sized ih2
    obtain ⟨_, ih3⟩ := cond_sized ih3
    obtain ⟨_, ih8⟩ := ih8
    obtain ⟨_, ih9⟩ := ih9
    obtain ⟨_, ih10⟩ := cond_sized ih10
    obtain ⟨_, ih11⟩ := cond_sized ih11
    exact ⟨_, .congPi ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11⟩
  | congElimsNil  =>
    exact ⟨_, .congElimsNil ⟩
  | congElimsApp h0 h1 h2 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := cond_sized ih0
    obtain ⟨_, ih1⟩ := cond_sized ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .congElimsApp ih0 ih1 ih2⟩
  | congElimsProj h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .congElimsProj ih0⟩
  | spinesNil  =>
    exact ⟨_, .spinesNil ⟩
  | spinesApp h0 h1 h2 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := cond_sized ih1
    obtain ⟨_, ih2⟩ := cond_sized ih2
    exact ⟨_, .spinesApp ih0 ih1 ih2⟩
  | spinesProj h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .spinesProj ih0⟩
  | spinesProof h0 h1 h2 h3 ih0 ih3 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .spinesProof ih0 h1 h2 ih3⟩
  | spinesAbsent h0 h1 h2 h3 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .spinesAbsent ih0 h1 h2 h3⟩
  | sigArg h0 h1 h2 ih1 ih2 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .sigArg h0 ih1 ih2⟩
  | teleHere h0 h1 h2 h3 h4 ih0 ih2 ih3 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .teleHere ih0 h1 ih2 ih3 h4⟩
  | teleNext h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih6⟩ := ih6
    exact ⟨_, .teleNext ih0 h1 ih2 h3 h4 ih5 ih6⟩
  | domLam h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .domLam ih0⟩
  | domPi h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .domPi ih0⟩
  | domLamType  =>
    exact ⟨_, .domLamType ⟩
  | constType h0 h1 h2 ih2 =>
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .constType h0 h1 ih2⟩
  | headRigid  =>
    exact ⟨_, .headRigid ⟩
  | headLoc  =>
    exact ⟨_, .headLoc ⟩
  | headConst h0 h1 h2 h3 ih3 =>
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .headConst h0 h1 h2 ih3⟩
  | inferBound h0 h1 h2 ih2 =>
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .inferBound h0 h1 ih2⟩
  | inferFree h0 h1 h2 ih2 =>
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .inferFree h0 h1 ih2⟩
  | inferSort h0 h1 h2 h3 =>
    exact ⟨_, .inferSort h0 h1 h2 h3⟩
  | inferConst h0 h1 h2 ih2 =>
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .inferConst h0 h1 ih2⟩
  | inferNat h0 h1 h2 =>
    exact ⟨_, .inferNat h0 h1 h2⟩
  | inferStr h0 h1 ih1 =>
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .inferStr h0 ih1⟩
  | appIOUses h0 h1 h2 h3 h4 h5 h6 ih1 ih2 ih5 ih6 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih6⟩ := ih6
    exact ⟨_, .appIOUses h0 ih1 ih2 h3 h4 ih5 ih6⟩
  | appIOAvoids h0 h1 h2 h3 h4 h5 ih1 ih2 ih5 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih5⟩ := ih5
    exact ⟨_, .appIOAvoids h0 ih1 ih2 h3 h4 ih5⟩
  | appFullUses h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih1 ih2 ih4 ih5 ih6 ih7 ih9 ih10 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih6⟩ := cond_sized ih6
    obtain ⟨_, ih7⟩ := cond_sized ih7
    obtain ⟨_, ih9⟩ := ih9
    obtain ⟨_, ih10⟩ := ih10
    exact ⟨_, .appFullUses h0 ih1 ih2 h3 ih4 ih5 ih6 ih7 h8 ih9 ih10⟩
  | appFullAvoids h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih1 ih2 ih4 ih5 ih6 ih7 ih9 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih6⟩ := cond_sized ih6
    obtain ⟨_, ih7⟩ := cond_sized ih7
    obtain ⟨_, ih9⟩ := ih9
    exact ⟨_, .appFullAvoids h0 ih1 ih2 h3 ih4 ih5 ih6 ih7 h8 ih9⟩
  | lamIO h0 h1 h2 ih1 =>
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .lamIO h0 ih1 h2⟩
  | lamFull h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih6⟩ := ih6
    exact ⟨_, .lamFull h0 ih1 ih2 ih3 h4 h5 ih6 h7⟩
  | inferPi h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 ih7 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    exact ⟨_, .inferPi h0 ih1 ih2 ih3 h4 h5 ih6 ih7⟩
  | letIO h0 h1 h2 ih1 ih2 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .letIO h0 ih1 ih2⟩
  | letFull h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := cond_sized ih5
    obtain ⟨_, ih6⟩ := cond_sized ih6
    obtain ⟨_, ih7⟩ := ih7
    obtain ⟨_, ih8⟩ := ih8
    exact ⟨_, .letFull h0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8⟩
  | inferProj h0 h1 h2 h3 ih1 ih2 ih3 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .inferProj h0 ih1 ih2 ih3⟩
  | ioOfFull h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .ioOfFull ih0⟩
  | vSortIO  =>
    exact ⟨_, .vSortIO ⟩
  | vSortFull h0 =>
    exact ⟨_, .vSortFull h0⟩
  | vNat h0 h1 =>
    exact ⟨_, .vNat h0 h1⟩
  | vStr h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .vStr ih0⟩
  | vLamIO h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .vLamIO ih0⟩
  | vLamFull h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 ih5 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih5⟩ := ih5
    exact ⟨_, .vLamFull ih0 ih1 ih2 h3 h4 ih5⟩
  | vPiIO h0 h1 ih1 =>
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .vPiIO h0 ih1⟩
  | vPiFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih2 ih5 ih6 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih6⟩ := ih6
    exact ⟨_, .vPiFull ih0 ih1 ih2 h3 h4 ih5 ih6⟩
  | vLamTypeFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih4 ih5 ih6 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih6⟩ := ih6
    exact ⟨_, .vLamTypeFull ih0 ih1 h2 h3 ih4 ih5 ih6⟩
  | vNeutral h0 h1 ih0 ih1 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .vNeutral ih0 ih1⟩
  | vtypeVariant h0 h1 ih1 =>
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .vtypeVariant h0 ih1⟩
  | spineNil  =>
    exact ⟨_, .spineNil ⟩
  | spineAppIO h0 h1 h2 h3 ih0 ih2 ih3 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    exact ⟨_, .spineAppIO ih0 h1 ih2 ih3⟩
  | spineAppFull h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih4 ih5 ih6 ih7 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih4⟩ := cond_sized ih4
    obtain ⟨_, ih5⟩ := cond_sized ih5
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    exact ⟨_, .spineAppFull ih0 h1 ih2 ih3 ih4 ih5 ih6 ih7⟩
  | spineProj h0 h1 ih0 ih1 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    exact ⟨_, .spineProj ih0 ih1⟩
  | instPi h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .instPi ih0⟩
  | instLamType h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .instLamType ih0⟩
  | levelSort h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .levelSort ih0⟩
  | levelPi h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    exact ⟨_, .levelPi ih0 h1 ih2 ih3 h4 h5 ih6 ih7⟩
  | levelNeutral h0 h1 h2 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .levelNeutral ih0 ih1 ih2⟩
  | propSort h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .propSort ih0⟩
  | propPi h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih5⟩ := ih5
    obtain ⟨_, ih6⟩ := ih6
    exact ⟨_, .propPi ih0 h1 ih2 h3 h4 ih5 ih6⟩
  | propYes h0 h1 h2 h3 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .propYes ih0 ih1 ih2 h3⟩
  | propNo h0 h1 h2 h3 ih0 ih1 ih2 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact ⟨_, .propNo ih0 ih1 ih2 h3⟩
  | guardData  =>
    exact ⟨_, .guardData ⟩
  | guardProp h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .guardProp ih0⟩
  | projPropIO  =>
    exact ⟨_, .projPropIO ⟩
  | projPropFull h0 ih0 =>
    obtain ⟨_, ih0⟩ := ih0
    exact ⟨_, .projPropFull ih0⟩
  | projType h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih0 ih6 ih7 ih8 ih9 ih10 ih12 ih13 =>
    obtain ⟨_, ih0⟩ := ih0
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    obtain ⟨_, ih8⟩ := ih8
    obtain ⟨_, ih9⟩ := ih9
    obtain ⟨_, ih10⟩ := ih10
    obtain ⟨_, ih12⟩ := ih12
    obtain ⟨_, ih13⟩ := ih13
    exact ⟨_, .projType ih0 h1 h2 h3 h4 h5 ih6 ih7 ih8 ih9 ih10 h11 ih12 ih13⟩
  | projFieldsDone  =>
    exact ⟨_, .projFieldsDone ⟩
  | projFieldsUses h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih4⟩ := cond_sized ih4
    obtain ⟨_, ih5⟩ := cond_sized ih5
    obtain ⟨_, ih6⟩ := ih6
    obtain ⟨_, ih7⟩ := ih7
    obtain ⟨_, ih8⟩ := ih8
    exact ⟨_, .projFieldsUses h0 ih1 h2 h3 ih4 ih5 ih6 ih7 ih8⟩
  | projFieldsAvoids h0 h1 h2 h3 h4 h5 ih1 ih4 ih5 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih4⟩ := ih4
    obtain ⟨_, ih5⟩ := ih5
    exact ⟨_, .projFieldsAvoids h0 ih1 h2 h3 ih4 ih5⟩

/-- Sizes are positive. -/
theorem DerivesS.pos {W : World} {Δ f s} (h : DerivesS W Δ f s) : 0 < s := by
  cases h <;> omega

end Kernel.Proof.Nbe
