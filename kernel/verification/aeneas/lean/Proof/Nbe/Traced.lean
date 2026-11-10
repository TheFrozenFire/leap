import Proof.Nbe.Judgments
import Proof.Nbe.ProvenanceSupport

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Executions recorded in a ghost trace

`DerivesT W T Δ f n` is `Derives W Δ f` recorded at node `n` of the ghost
trace `T`: rule by rule the same branches and checks, each premise
derivation recorded at its own node, and the conclusion's node depending
exactly on its premises' nodes (a premise required only under a condition,
only when it holds: `Trace.opt`). `DerivesT.derives` forgets the nodes, and
every derivation is recordable into every trace under construction with
fresh nodes (`Derives.traced`, `Build.Records`): one node per derivation, none
shared. The file is generated from `Judgments.lean` by `gen-traced.py`. -/

/-- Successful computations of the evaluator recorded in a ghost trace. -/
inductive DerivesT (W : World) (tr : Trace) : Ctx → Form → Nat → Prop
  | bound {Δ σ e i v nd} :
      W.node e = some (.Bound i) →
      σ.cell i.val = some v →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.eval σ e v) nd
  | free {Δ σ e i l nd} :
      W.node e = some (.Free i) →
      Δ.locals i.val = some l →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.eval σ e (l.code i.val)) nd
  | sort {Δ σ e j u v nd} :
      W.node e = some (.Sort j) →
      W.level j = some u →
      v = .sort (u.under σ) →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.eval σ e v) nd
  | const {Δ σ e n us ls c v nd} :
      W.node e = some (.Const n us) →
      W.args us = some ls →
      W.ClassFits n c →
      v = .neutral (.const n (ls.map (·.under σ)) c) [] →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.eval σ e v) nd
  | nat {Δ σ e b k nd} :
      W.node e = some (.Nat b) →
      Spec.NatReads (alloc.sync.Arc.deref b) k →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.eval σ e (.nat k)) nd
  | str {Δ σ e s nd} :
      W.node e = some (.Str s) →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.eval σ e (.str e)) nd
  | lam {Δ σ σ' e d b nd} :
      W.node e = some (.Lam d b) →
      Agree W e σ σ' →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.eval σ e (.lam d σ' b)) nd
  | pi {Δ σ σ' e d b nd} :
      W.node e = some (.Pi d b) →
      Agree W e σ σ' →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.eval σ e (.pi d σ' b)) nd
  | app {Δ σ e f a F A R nd1 nd2 nd3 nd} :
      W.node e = some (.App f a) →
      DerivesT W tr Δ (.eval σ f F) nd1 →
      DerivesT W tr Δ (.eval σ a A) nd2 →
      DerivesT W tr Δ (.apply F A R) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.eval σ e R) nd
  | letE {Δ σ e t v b x r nd1 nd2 nd} :
      W.node e = some (.Let t v b) →
      DerivesT W tr Δ (.eval σ v x) nd1 →
      DerivesT W tr Δ (.eval (σ.push x) b r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.eval σ e r) nd
  | proj {Δ σ e n i s S R nd1 nd2 nd} :
      W.node e = some (.Proj n i s) →
      DerivesT W tr Δ (.eval σ s S) nd1 →
      DerivesT W tr Δ (.project S n i.val R) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.eval σ e R) nd
  | beta {Δ d σ b a r nd1 nd} :
      DerivesT W tr Δ (.eval (σ.push a) b r) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.apply (.lam d σ b) a r) nd
  | succLit {Δ n us k nd} :
      W.known.nat_succ = some n →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.apply (.neutral (.const n us .Constructor) []) (.nat k) (.nat (k + 1))) nd
  | neutralApp {Δ h es a nd} :
      ¬ SuccLit W h es a →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.apply (.neutral h es) a (.neutral h (es ++ [.app a]))) nd
  | elimsNil {Δ f nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.applyElims f [] f) nd
  | elimsApp {Δ f a f' es r nd1 nd2 nd} :
      DerivesT W tr Δ (.apply f a f') nd1 →
      DerivesT W tr Δ (.applyElims f' es r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.applyElims f (.app a :: es) r) nd
  | elimsProjRed {Δ f f' n i g es r nd1 nd2 nd3 nd} :
      Reducible f →
      DerivesT W tr Δ (.whnf f f') nd1 →
      DerivesT W tr Δ (.project f' n i g) nd2 →
      DerivesT W tr Δ (.applyElims g es r) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.applyElims f (.proj n i :: es) r) nd
  | elimsProj {Δ f n i g es r nd1 nd2 nd} :
      ¬ Reducible f →
      DerivesT W tr Δ (.project f n i g) nd1 →
      DerivesT W tr Δ (.applyElims g es r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.applyElims f (.proj n i :: es) r) nd
  | ctorProj {Δ c us es n i d p f r nd} :
      W.decl c = some d →
      d.kind = .Constructor n p f →
      NoProj es →
      es[p.val + i]? = some (.app r) →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.project (.neutral (.const c us .Constructor) es) n i r) nd
  | neutralProj {Δ h es n i nd} :
      ProjStuck W h es n i →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i]))) nd
  | strProj {Δ e c c' n i r nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.strCtor (.str e) c) nd1 →
      DerivesT W tr Δ (.whnf c c') nd2 →
      DerivesT W tr Δ (.project c' n i r) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.project (.str e) n i r) nd
  | strNil {Δ check ch ni co cn ol chC niC r T nd1 nd2 nd} :
      W.Known W.known.char_ ch →
      W.Known W.known.list_nil ni →
      W.Known W.known.list_cons co →
      W.Known W.known.char_of_nat cn →
      W.Known W.known.string_of_list ol →
      W.Named ch [] chC →
      W.Named ni [Lvl.zero] niC →
      DerivesT W tr Δ (.apply niC chC r) nd1 →
      (check = true → DerivesT W tr Δ (.vtype .full r T) nd2) →
      tr.deps nd = (insert nd1 ∅) ∪ Trace.opt (check = true) nd2 →
      DerivesT W tr Δ (.strList check [] r) nd
  | strCons {Δ check c cs ch co cn chC coC cnC L C1 Ch P r T nd1 nd2 nd3 nd4 nd5 nd6 nd} :
      DerivesT W tr Δ (.strList check cs L) nd1 →
      W.Known W.known.char_ ch →
      W.Known W.known.list_cons co →
      W.Known W.known.char_of_nat cn →
      W.Named ch [] chC →
      W.Named co [Lvl.zero] coC →
      W.Named cn [] cnC →
      DerivesT W tr Δ (.apply coC chC C1) nd2 →
      DerivesT W tr Δ (.apply cnC (.nat c.toNat) Ch) nd3 →
      DerivesT W tr Δ (.apply C1 Ch P) nd4 →
      DerivesT W tr Δ (.apply P L r) nd5 →
      (check = true → DerivesT W tr Δ (.vtype .full r T) nd6) →
      tr.deps nd = (insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))))) ∪ Trace.opt (check = true) nd6 →
      DerivesT W tr Δ (.strList check (c :: cs) r) nd
  | strCtor {Δ e s L ol olC r nd1 nd2 nd} :
      W.node e = some (.Str s) →
      DerivesT W tr Δ (.strList false (alloc.sync.Arc.deref s).toList L) nd1 →
      W.Known W.known.string_of_list ol →
      W.Named ol [] olC →
      DerivesT W tr Δ (.apply olC L r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.strCtor (.str e) r) nd
  | stringIO {Δ e n τ nd} :
      W.Known W.known.string n →
      W.Named n [] τ →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.stringType .io (.str e) τ) nd
  | stringFull {Δ e s n τ τ' L ol olC C A dir nd1 nd2 nd3 nd4 nd5 nd} :
      W.Known W.known.string n →
      W.Named n [] τ →
      W.node e = some (.Str s) →
      DerivesT W tr Δ (.strList true (alloc.sync.Arc.deref s).toList L) nd1 →
      W.Known W.known.string_of_list ol →
      W.Named ol [] olC →
      DerivesT W tr Δ (.apply olC L C) nd2 →
      DerivesT W tr Δ (.vtype .full C A) nd3 →
      (dir = true → DerivesT W tr Δ (.conv A τ') nd4) →
      (dir = false → DerivesT W tr Δ (.conv τ' A) nd5) →
      W.Named n [] τ' →
      tr.deps nd = ((insert nd3 (insert nd2 (insert nd1 ∅))) ∪ Trace.opt (dir = true) nd4) ∪ Trace.opt (dir = false) nd5 →
      DerivesT W tr Δ (.stringType .full (.str e) τ) nd
  | asLit {Δ v k nd1 nd} :
      DerivesT W tr Δ (.whnf v (.nat k)) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.asNat v k) nd
  | asZero {Δ v c us nd1 nd} :
      DerivesT W tr Δ (.whnf v (.neutral (.const c us .Constructor) [])) nd1 →
      W.known.nat_zero = some c →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.asNat v 0) nd
  | asSucc {Δ v c us a k nd1 nd2 nd} :
      DerivesT W tr Δ (.whnf v (.neutral (.const c us .Constructor) [.app a])) nd1 →
      W.known.nat_succ = some c →
      DerivesT W tr Δ (.asNat a k) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.asNat v (k + 1)) nd
  | whnfRefl {Δ v nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.whnf v v) nd
  | whnfStep {Δ v v' r nd1 nd2 nd} :
      DerivesT W tr Δ (.step v v') nd1 →
      DerivesT W tr Δ (.whnf v' r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.whnf v r) nd
  | stepLocal {Δ lid i ty value es h r nd1 nd2 nd} :
      DerivesT W tr Δ (.eval (.mk id []) value h) nd1 →
      DerivesT W tr Δ (.applyElims h es r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.step (.neutral (.loc lid i ty (some value)) es) r) nd
  | stepNative {Δ n us a b op x y r nd1 nd2 nd} :
      W.ClassIs n .Definition →
      W.natOp n = some op →
      W.authorized n →
      DerivesT W tr Δ (.asNat a x) nd1 →
      DerivesT W tr Δ (.asNat b y) nd2 →
      NativeResult W op x y r →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.step (.neutral (.const n us .Definition) [.app a, .app b]) r) nd
  | stepDelta {Δ n us es d value hints h r nd1 nd2 nd} :
      W.decl n = some d →
      d.kind = .Definition value hints →
      d.Safe →
      d.params.length = us.length →
      DerivesT W tr Δ (.eval (CEnv.root d.params us) value h) nd1 →
      DerivesT W tr Δ (.applyElims h es r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.step (.neutral (.const n us .Definition) es) r) nd
  | stepIota {Δ n us es d np ni nm nmin rules k induct m0 m1 m2 m3 c cus ces cargs rule cd cparent cparams fields rhs r1 r nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd} :
      W.decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k induct →
      d.params.length = us.length →
      (leadingArgs es).1[np.val + nm.val + nmin.val + ni.val]? = some m0 →
      DerivesT W tr Δ (.iotaK k induct np.val m0 m1) nd1 →
      DerivesT W tr Δ (.iotaEta induct m1 m2) nd2 →
      DerivesT W tr Δ (.whnf m2 m3) nd3 →
      DerivesT W tr Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) ces)) nd4 →
      appArgs ces = some cargs →
      rules.val.find? (·.ctor = c) = some rule →
      W.decl c = some cd →
      cd.kind = .Constructor cparent cparams fields →
      fields = rule.nfields →
      cargs.length = cparams.val + fields.val →
      DerivesT W tr Δ (.iotaCheck k n us ((leadingArgs es).1.take (np.val + nm.val + nmin.val + ni.val)) (.neutral (.const c cus .Constructor) ces)) nd5 →
      DerivesT W tr Δ (.eval (CEnv.root d.params us) rule.rhs rhs) nd6 →
      DerivesT W tr Δ (.applyElims rhs (appElims ((leadingArgs es).1.take (np.val + nm.val + nmin.val) ++ cargs.drop (cargs.length - rule.nfields.val) ++ (leadingArgs es).1.drop (np.val + nm.val + nmin.val + ni.val + 1))) r1) nd7 →
      DerivesT W tr Δ (.applyElims r1 (leadingArgs es).2 r) nd8 →
      tr.deps nd = insert nd8 (insert nd7 (insert nd6 (insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))))))) →
      DerivesT W tr Δ (.step (.neutral (.const n us .Recursor) es) r) nd
  | stepQuot {Δ n us c es m0 mc mus x0 x1 rep f r1 r2 r nd1 nd2 nd3 nd4 nd5 nd} :
      (c = .QuotLift ∨ c = .QuotInd) →
      W.ClassIs n c →
      (leadingArgs es).1[quotMajor c]? = some m0 →
      DerivesT W tr Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) nd1 →
      DerivesT W tr Δ (.quotCheck n us ((leadingArgs es).1.take (quotMajor c)) (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) nd2 →
      (leadingArgs es).1[3]? = some f →
      DerivesT W tr Δ (.apply f rep r1) nd3 →
      DerivesT W tr Δ (.applyElims r1 (appElims ((leadingArgs es).1.drop (quotMajor c + 1))) r2) nd4 →
      DerivesT W tr Δ (.applyElims r2 (leadingArgs es).2 r) nd5 →
      tr.deps nd = insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) →
      DerivesT W tr Δ (.step (.neutral (.const n us c) es) r) nd
  | iotaPlain {Δ induct np m nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.iotaK false induct np m m) nd
  | iotaKLike {Δ induct np m c nd1 nd} :
      DerivesT W tr Δ (.kCtor induct np m c) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.iotaK true induct np m c) nd
  | etaSame {Δ induct m nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.iotaEta induct m m) nd
  | etaExpand {Δ induct m r nd1 nd} :
      ¬ IsCtorV m →
      DerivesT W tr Δ (.structEta induct m r) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.iotaEta induct m r) nd
  | litSame {Δ m nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.iotaLit m m) nd
  | litNat {Δ k c nd} :
      NatCtor W k c →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.iotaLit (.nat k) c) nd
  | litStr {Δ e c c' nd1 nd2 nd} :
      DerivesT W tr Δ (.strCtor (.str e) c) nd1 →
      DerivesT W tr Δ (.whnf c c') nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.iotaLit (.str e) c') nd
  | checkK {Δ n us pre m nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.iotaCheck true n us pre m) nd
  | checkPositive {Δ n us pre m E S l nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.majorPremise n us pre E) nd1 →
      DerivesT W tr Δ (.vtype .io E S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort l)) nd3 →
      l.Positive →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.iotaCheck false n us pre m) nd
  | checkFamily {Δ n us pre m E S l ps sc A nd1 nd2 nd3 nd4 nd5 nd} :
      DerivesT W tr Δ (.majorPremise n us pre E) nd1 →
      DerivesT W tr Δ (.vtype .io E S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort l)) nd3 →
      DerivesT W tr (Δ.rescope ps sc) (.vtype .full m A) nd4 →
      DerivesT W tr Δ (.sameFamily A E) nd5 →
      tr.deps nd = insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) →
      DerivesT W tr Δ (.iotaCheck false n us pre m) nd
  | quotNoLevel {Δ n pre m nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.quotCheck n [] pre m) nd
  | quotPositive {Δ n l us pre m nd} :
      l.Positive →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.quotCheck n (l :: us) pre m) nd
  | quotFamily {Δ n l us pre m E ps sc A nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.majorPremise n (l :: us) pre E) nd1 →
      DerivesT W tr (Δ.rescope ps sc) (.vtype .full m A) nd2 →
      DerivesT W tr Δ (.sameFamily A E) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.quotCheck n (l :: us) pre m) nd
  | kCtor {Δ induct np m ty i ls ci tes targs id inp ini ctors recursive reflexive nested all ctor cc c ct dir nd1 nd2 nd3 nd4 nd5 nd6 nd} :
      DerivesT W tr Δ (.vtype .io m ty) nd1 →
      DerivesT W tr Δ (.whnf ty (.neutral (.const i ls ci) tes)) nd2 →
      i = induct →
      appArgs tes = some targs →
      np ≤ targs.length →
      W.decl i = some id →
      id.kind = .Inductive inp ini ctors recursive reflexive nested all →
      ctors.val.head? = some ctor →
      W.Named ctor ls cc →
      DerivesT W tr Δ (.applyElims cc (appElims (targs.take np)) c) nd3 →
      DerivesT W tr Δ (.vtype .io c ct) nd4 →
      (dir = true → DerivesT W tr Δ (.conv ct (.neutral (.const i ls ci) tes)) nd5) →
      (dir = false → DerivesT W tr Δ (.conv (.neutral (.const i ls ci) tes) ct) nd6) →
      tr.deps nd = ((insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) ∪ Trace.opt (dir = true) nd5) ∪ Trace.opt (dir = false) nd6 →
      DerivesT W tr Δ (.kCtor induct np m c) nd
  | structEta {Δ induct m ty ls ci tes targs d params ni ctors recursive reflexive nested all ctor cd cparent cparams fields cc r0 r nd1 nd2 nd3 nd4 nd5 nd} :
      NonrecStructure W induct →
      m.IsNeutral →
      DerivesT W tr Δ (.vtype .io m ty) nd1 →
      DerivesT W tr Δ (.whnf ty (.neutral (.const induct ls ci) tes)) nd2 →
      appArgs tes = some targs →
      DerivesT W tr Δ (.etaProp (.neutral (.const induct ls ci) tes) induct ls targs) nd3 →
      W.decl induct = some d →
      d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor →
      W.decl ctor = some cd →
      cd.kind = .Constructor cparent cparams fields →
      params.val ≤ targs.length →
      W.Named ctor ls cc →
      DerivesT W tr Δ (.applyElims cc (appElims (targs.take params.val)) r0) nd4 →
      DerivesT W tr Δ (.etaFields m induct 0 fields.val r0 r) nd5 →
      tr.deps nd = insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) →
      DerivesT W tr Δ (.structEta induct m r) nd
  | etaNotProp {Δ ty induct us targs nd1 nd} :
      DerivesT W tr Δ (.isProp ty false) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.etaProp ty induct us targs) nd
  | etaProofOnly {Δ ty induct us targs nd1 nd2 nd} :
      DerivesT W tr Δ (.isProp ty true) nd1 →
      DerivesT W tr Δ (.proofOnly induct us targs) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.etaProp ty induct us targs) nd
  | etaFieldsDone {Δ m induct f acc nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.etaFields m induct f f acc acc) nd
  | etaFieldsNext {Δ m induct f fields acc p acc' r nd1 nd2 nd3 nd} :
      f < fields →
      DerivesT W tr Δ (.project m induct f p) nd1 →
      DerivesT W tr Δ (.apply acc p acc') nd2 →
      DerivesT W tr Δ (.etaFields m induct (f + 1) fields acc' r) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.etaFields m induct f fields acc r) nd
  | proofOnly {Δ induct us targs d params ni ctors recursive reflexive nested all ctor T0 T nd1 nd2 nd3 nd} :
      W.decl induct = some d →
      d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor →
      params.val ≤ targs.length →
      DerivesT W tr Δ (.constType ctor us T0) nd1 →
      DerivesT W tr Δ (.instMany T0 (targs.take params.val) T) nd2 →
      DerivesT W tr Δ (.fieldsProofs T) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.proofOnly induct us targs) nd
  | fieldsEnd {Δ T P nd1 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      ¬ IsPi P →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.fieldsProofs T) nd
  | fieldsNext {Δ T P D k B nd1 nd2 nd3 nd4 nd5 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd2 →
      DerivesT W tr Δ (.isProp D true) nd3 →
      P.Below k →
      D.Below k →
      DerivesT W tr Δ (.inst P (.rigidVar k D) B) nd4 →
      DerivesT W tr Δ (.fieldsProofs B) nd5 →
      tr.deps nd = insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) →
      DerivesT W tr Δ (.fieldsProofs T) nd
  | instNil {Δ T nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.instMany T [] T) nd
  | instCons {Δ T P a args T' R nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.inst P a T') nd2 →
      DerivesT W tr Δ (.instMany T' args R) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.instMany T (a :: args) R) nd
  | majorPremise {Δ n us pre T T' P D nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr Δ (.constType n us T) nd1 →
      DerivesT W tr Δ (.instMany T pre T') nd2 →
      DerivesT W tr Δ (.whnf T' P) nd3 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd4 →
      tr.deps nd = insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))) →
      DerivesT W tr Δ (.majorPremise n us pre D) nd
  | sameFamily {Δ A E n ls ca aes ce ees aa ea nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf A (.neutral (.const n ls ca) aes)) nd1 →
      DerivesT W tr Δ (.whnf E (.neutral (.const n ls ce) ees)) nd2 →
      appArgs aes = some aa →
      appArgs ees = some ea →
      aa.length = ea.length →
      DerivesT W tr Δ (.convArgs aa ea) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.sameFamily A E) nd
  | convArgsNil {Δ nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.convArgs [] []) nd
  | convArgsCons {Δ x xs y ys dir nd1 nd2 nd3 nd} :
      (dir = true → DerivesT W tr Δ (.conv x y) nd1) →
      (dir = false → DerivesT W tr Δ (.conv y x) nd2) →
      DerivesT W tr Δ (.convArgs xs ys) nd3 →
      tr.deps nd = insert nd3 (((∅) ∪ Trace.opt (dir = true) nd1) ∪ Trace.opt (dir = false) nd2) →
      DerivesT W tr Δ (.convArgs (x :: xs) (y :: ys)) nd
  | convRefl {Δ x nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.conv x x) nd
  | convClosure {Δ x y nd} :
      SameClosure W x y →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.conv x y) nd
  | convStr {Δ a b s nd} :
      W.node a = some (.Str s) →
      W.node b = some (.Str s) →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.conv (.str a) (.str b)) nd
  | convLam {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd9 nd} :
      DerivesT W tr Δ (.dom (.lam d1 σ1 b1) dx) nd1 →
      DerivesT W tr Δ (.dom (.lam d2 σ2 b2) dy) nd2 →
      (dirD = true → DerivesT W tr Δ (.conv dx dy) nd3) →
      (dirD = false → DerivesT W tr Δ (.conv dy dx) nd4) →
      σ1.Below k →
      σ2.Below k →
      dx.Below k →
      dy.Below k →
      DerivesT W tr Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) nd5 →
      DerivesT W tr Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') nd6 →
      DerivesT W tr Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) (.rigidVar k dx) bx by') nd7 →
      (dirB = true → DerivesT W tr Δ (.conv bx by') nd8) →
      (dirB = false → DerivesT W tr Δ (.conv by' bx) nd9) →
      tr.deps nd = ((insert nd7 (insert nd6 (insert nd5 (((insert nd2 (insert nd1 ∅)) ∪ Trace.opt (dirD = true) nd3) ∪ Trace.opt (dirD = false) nd4)))) ∪ Trace.opt (dirB = true) nd8) ∪ Trace.opt (dirB = false) nd9 →
      DerivesT W tr Δ (.conv (.lam d1 σ1 b1) (.lam d2 σ2 b2)) nd
  | bodiesLam {Δ x y v bx by' nd} :
      IsLam bx →
      IsLam by' →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.lamBodies x y v bx by') nd
  | bodiesTyped {Δ d1 σ1 b1 d2 σ2 b2 v bx by' ps sc tx ty dir nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr (Δ.rescope ps sc) (.infer .full (σ1.push v) b1 tx) nd1 →
      DerivesT W tr (Δ.rescope ps sc) (.infer .full (σ2.push v) b2 ty) nd2 →
      (dir = true → DerivesT W tr Δ (.conv tx ty) nd3) →
      (dir = false → DerivesT W tr Δ (.conv ty tx) nd4) →
      tr.deps nd = ((insert nd2 (insert nd1 ∅)) ∪ Trace.opt (dir = true) nd3) ∪ Trace.opt (dir = false) nd4 →
      DerivesT W tr Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) v bx by') nd
  | convPi {Δ x y dx dy k bx by' dirD dirB nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd} :
      IsPi x →
      IsPi y →
      DerivesT W tr Δ (.dom x dx) nd1 →
      DerivesT W tr Δ (.dom y dy) nd2 →
      (dirD = true → DerivesT W tr Δ (.conv dx dy) nd3) →
      (dirD = false → DerivesT W tr Δ (.conv dy dx) nd4) →
      x.Below k →
      y.Below k →
      dx.Below k →
      dy.Below k →
      DerivesT W tr Δ (.inst x (.rigidVar k dx) bx) nd5 →
      DerivesT W tr Δ (.inst y (.rigidVar k dx) by') nd6 →
      (dirB = true → DerivesT W tr Δ (.conv bx by') nd7) →
      (dirB = false → DerivesT W tr Δ (.conv by' bx) nd8) →
      tr.deps nd = ((insert nd6 (insert nd5 (((insert nd2 (insert nd1 ∅)) ∪ Trace.opt (dirD = true) nd3) ∪ Trace.opt (dirD = false) nd4))) ∪ Trace.opt (dirB = true) nd7) ∪ Trace.opt (dirB = false) nd8 →
      DerivesT W tr Δ (.conv x y) nd
  | convNatSucc {Δ x y px py nd1 nd} :
      natPred W x = some px →
      natPred W y = some py →
      DerivesT W tr Δ (.conv px py) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.conv x y) nd
  | convNatZero {Δ x y nd} :
      NatZero W x →
      NatZero W y →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.conv x y) nd
  | convSpines {Δ hx ex hy ey nd1 nd} :
      SameHead hx hy →
      DerivesT W tr Δ (.spines hx ex ey) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.conv (.neutral hx ex) (.neutral hy ey)) nd
  | convStepL {Δ x x' y nd1 nd2 nd} :
      DerivesT W tr Δ (.step x x') nd1 →
      DerivesT W tr Δ (.conv x' y) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.conv x y) nd
  | convStepR {Δ x y y' nd1 nd2 nd} :
      DerivesT W tr Δ (.step y y') nd1 →
      DerivesT W tr Δ (.conv x y') nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.conv x y) nd
  | convCong {Δ x y nd1 nd} :
      DerivesT W tr Δ (.cong x y) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.conv x y) nd
  | convProof {Δ x y tx ty dir nd1 nd2 nd3 nd4 nd5 nd} :
      ¬ IsTypeOrLit x →
      ¬ IsTypeOrLit y →
      DerivesT W tr Δ (.vtype .io x tx) nd1 →
      DerivesT W tr Δ (.isProp tx true) nd2 →
      DerivesT W tr Δ (.vtype .io y ty) nd3 →
      (dir = true → DerivesT W tr Δ (.conv tx ty) nd4) →
      (dir = false → DerivesT W tr Δ (.conv ty tx) nd5) →
      tr.deps nd = ((insert nd3 (insert nd2 (insert nd1 ∅))) ∪ Trace.opt (dir = true) nd4) ∪ Trace.opt (dir = false) nd5 →
      DerivesT W tr Δ (.conv x y) nd
  | convEta {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd9 nd10 nd11 nd12 nd13 nd14 nd} :
      DerivesT W tr Δ (.vtype .io (.neutral h es) t) nd1 →
      DerivesT W tr Δ (.whnf t P) nd2 →
      IsPi P →
      DerivesT W tr Δ (.dom (.lam d σ b) dl) nd3 →
      DerivesT W tr Δ (.dom P dt) nd4 →
      (dirD = true → DerivesT W tr Δ (.conv dl dt) nd5) →
      (dirD = false → DerivesT W tr Δ (.conv dt dl) nd6) →
      σ.Below k →
      (CVal.neutral h es).Below k →
      P.Below k →
      dl.Below k →
      dt.Below k →
      DerivesT W tr Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) nd7 →
      DerivesT W tr Δ (.apply (.neutral h es) (.rigidVar k dl) bo) nd8 →
      DerivesT W tr (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) nd9 →
      DerivesT W tr (Δ.rescope ps sc) (.vtype .full bo tb) nd10 →
      (dirT = true → DerivesT W tr Δ (.conv tl tb) nd11) →
      (dirT = false → DerivesT W tr Δ (.conv tb tl) nd12) →
      (dirB = true → DerivesT W tr Δ (.conv bl bo) nd13) →
      (dirB = false → DerivesT W tr Δ (.conv bo bl) nd14) →
      tr.deps nd = ((((insert nd10 (insert nd9 (insert nd8 (insert nd7 (((insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) ∪ Trace.opt (dirD = true) nd5) ∪ Trace.opt (dirD = false) nd6))))) ∪ Trace.opt (dirT = true) nd11) ∪ Trace.opt (dirT = false) nd12) ∪ Trace.opt (dirB = true) nd13) ∪ Trace.opt (dirB = false) nd14 →
      DerivesT W tr Δ (.conv (.lam d σ b) (.neutral h es)) nd
  | convEtaR {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd9 nd10 nd11 nd12 nd13 nd14 nd} :
      DerivesT W tr Δ (.vtype .io (.neutral h es) t) nd1 →
      DerivesT W tr Δ (.whnf t P) nd2 →
      IsPi P →
      DerivesT W tr Δ (.dom (.lam d σ b) dl) nd3 →
      DerivesT W tr Δ (.dom P dt) nd4 →
      (dirD = true → DerivesT W tr Δ (.conv dl dt) nd5) →
      (dirD = false → DerivesT W tr Δ (.conv dt dl) nd6) →
      σ.Below k →
      (CVal.neutral h es).Below k →
      P.Below k →
      dl.Below k →
      dt.Below k →
      DerivesT W tr Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) nd7 →
      DerivesT W tr Δ (.apply (.neutral h es) (.rigidVar k dl) bo) nd8 →
      DerivesT W tr (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) nd9 →
      DerivesT W tr (Δ.rescope ps sc) (.vtype .full bo tb) nd10 →
      (dirT = true → DerivesT W tr Δ (.conv tl tb) nd11) →
      (dirT = false → DerivesT W tr Δ (.conv tb tl) nd12) →
      (dirB = true → DerivesT W tr Δ (.conv bl bo) nd13) →
      (dirB = false → DerivesT W tr Δ (.conv bo bl) nd14) →
      tr.deps nd = ((((insert nd10 (insert nd9 (insert nd8 (insert nd7 (((insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) ∪ Trace.opt (dirD = true) nd5) ∪ Trace.opt (dirD = false) nd6))))) ∪ Trace.opt (dirT = true) nd11) ∪ Trace.opt (dirT = false) nd12) ∪ Trace.opt (dirB = true) nd13) ∪ Trace.opt (dirB = false) nd14 →
      DerivesT W tr Δ (.conv (.neutral h es) (.lam d σ b)) nd
  | convNatL {Δ k c h es nd1 nd} :
      NatCtor W k c →
      DerivesT W tr Δ (.conv c (.neutral h es)) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.conv (.nat k) (.neutral h es)) nd
  | convNatR {Δ k c h es nd1 nd} :
      NatCtor W k c →
      DerivesT W tr Δ (.conv (.neutral h es) c) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.conv (.neutral h es) (.nat k)) nd
  | convStrL {Δ e c c' h es nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.strCtor (.str e) c) nd1 →
      DerivesT W tr Δ (.whnf c c') nd2 →
      DerivesT W tr Δ (.conv c' (.neutral h es)) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.conv (.str e) (.neutral h es)) nd
  | convStrR {Δ e c c' h es nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.strCtor (.str e) c) nd1 →
      DerivesT W tr Δ (.whnf c c') nd2 →
      DerivesT W tr Δ (.conv (.neutral h es) c') nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.conv (.neutral h es) (.str e)) nd
  | convStructEta {Δ x y nd1 nd} :
      DerivesT W tr Δ (.etaConv x y) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.conv x y) nd
  | convStructEtaR {Δ x y nd1 nd} :
      DerivesT W tr Δ (.etaConv y x) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.conv x y) nd
  | convUnit {Δ x y t i is tes d np ni ctors recursive reflexive nested all ctor cd cparent cparams ty dir nd1 nd2 nd3 nd4 nd5 nd} :
      ¬ IsTypeV x →
      ¬ IsTypeV y →
      DerivesT W tr Δ (.vtype .io x t) nd1 →
      DerivesT W tr Δ (.whnf t (.neutral (.const i is .Inductive) tes)) nd2 →
      NonrecStructure W i →
      W.decl i = some d →
      d.kind = .Inductive np ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor →
      W.decl ctor = some cd →
      cd.kind = .Constructor cparent cparams 0#usize →
      DerivesT W tr Δ (.vtype .io y ty) nd3 →
      (dir = true → DerivesT W tr Δ (.conv (.neutral (.const i is .Inductive) tes) ty) nd4) →
      (dir = false → DerivesT W tr Δ (.conv ty (.neutral (.const i is .Inductive) tes)) nd5) →
      tr.deps nd = ((insert nd3 (insert nd2 (insert nd1 ∅))) ∪ Trace.opt (dir = true) nd4) ∪ Trace.opt (dir = false) nd5 →
      DerivesT W tr Δ (.conv x y) nd
  | etaConv {Δ x c cus yes yargs cd induct params fields tx ty dir nd1 nd2 nd3 nd4 nd5 nd} :
      ¬ IsTypeV x →
      appArgs yes = some yargs →
      W.decl c = some cd →
      cd.kind = .Constructor induct params fields →
      NonrecStructure W induct →
      yargs.length = params.val + fields.val →
      DerivesT W tr Δ (.vtype .io x tx) nd1 →
      DerivesT W tr Δ (.vtype .io (.neutral (.const c cus .Constructor) yes) ty) nd2 →
      (dir = true → DerivesT W tr Δ (.conv tx ty) nd3) →
      (dir = false → DerivesT W tr Δ (.conv ty tx) nd4) →
      DerivesT W tr Δ (.etaConvFields x induct 0 (yargs.drop params.val)) nd5 →
      tr.deps nd = insert nd5 (((insert nd2 (insert nd1 ∅)) ∪ Trace.opt (dir = true) nd3) ∪ Trace.opt (dir = false) nd4) →
      DerivesT W tr Δ (.etaConv x (.neutral (.const c cus .Constructor) yes)) nd
  | etaConvNil {Δ x induct f nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.etaConvFields x induct f []) nd
  | etaConvCons {Δ x induct f a args p dir nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr Δ (.project x induct f p) nd1 →
      (dir = true → DerivesT W tr Δ (.conv p a) nd2) →
      (dir = false → DerivesT W tr Δ (.conv a p) nd3) →
      DerivesT W tr Δ (.etaConvFields x induct (f + 1) args) nd4 →
      tr.deps nd = insert nd4 (((insert nd1 ∅) ∪ Trace.opt (dir = true) nd2) ∪ Trace.opt (dir = false) nd3) →
      DerivesT W tr Δ (.etaConvFields x induct f (a :: args)) nd
  | congConv {Δ x y nd1 nd} :
      DerivesT W tr Δ (.conv x y) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.cong x y) nd
  | congClosure {Δ x y nd} :
      SameClosure W x y →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.cong x y) nd
  | congNeutral {Δ hx ex hy ey nd1 nd} :
      SameHead hx hy →
      DerivesT W tr Δ (.congElims ex ey) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.cong (.neutral hx ex) (.neutral hy ey)) nd
  | congLam {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd} :
      DerivesT W tr Δ (.dom (.lam d1 σ1 b1) dx) nd1 →
      DerivesT W tr Δ (.dom (.lam d2 σ2 b2) dy) nd2 →
      (dirD = true → DerivesT W tr Δ (.cong dx dy) nd3) →
      (dirD = false → DerivesT W tr Δ (.cong dy dx) nd4) →
      σ1.Below k →
      σ2.Below k →
      dx.Below k →
      dy.Below k →
      DerivesT W tr Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) nd5 →
      DerivesT W tr Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') nd6 →
      (dirB = true → DerivesT W tr Δ (.cong bx by') nd7) →
      (dirB = false → DerivesT W tr Δ (.cong by' bx) nd8) →
      tr.deps nd = ((insert nd6 (insert nd5 (((insert nd2 (insert nd1 ∅)) ∪ Trace.opt (dirD = true) nd3) ∪ Trace.opt (dirD = false) nd4))) ∪ Trace.opt (dirB = true) nd7) ∪ Trace.opt (dirB = false) nd8 →
      DerivesT W tr Δ (.cong (.lam d1 σ1 b1) (.lam d2 σ2 b2)) nd
  | congPi {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd} :
      DerivesT W tr Δ (.dom (.pi d1 σ1 b1) dx) nd1 →
      DerivesT W tr Δ (.dom (.pi d2 σ2 b2) dy) nd2 →
      (dirD = true → DerivesT W tr Δ (.cong dx dy) nd3) →
      (dirD = false → DerivesT W tr Δ (.cong dy dx) nd4) →
      σ1.Below k →
      σ2.Below k →
      dx.Below k →
      dy.Below k →
      DerivesT W tr Δ (.inst (.pi d1 σ1 b1) (.rigidVar k dx) bx) nd5 →
      DerivesT W tr Δ (.inst (.pi d2 σ2 b2) (.rigidVar k dx) by') nd6 →
      (dirB = true → DerivesT W tr Δ (.cong bx by') nd7) →
      (dirB = false → DerivesT W tr Δ (.cong by' bx) nd8) →
      tr.deps nd = ((insert nd6 (insert nd5 (((insert nd2 (insert nd1 ∅)) ∪ Trace.opt (dirD = true) nd3) ∪ Trace.opt (dirD = false) nd4))) ∪ Trace.opt (dirB = true) nd7) ∪ Trace.opt (dirB = false) nd8 →
      DerivesT W tr Δ (.cong (.pi d1 σ1 b1) (.pi d2 σ2 b2)) nd
  | congElimsNil {Δ nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.congElims [] []) nd
  | congElimsApp {Δ a b xs ys dir nd1 nd2 nd3 nd} :
      (dir = true → DerivesT W tr Δ (.cong a b) nd1) →
      (dir = false → DerivesT W tr Δ (.cong b a) nd2) →
      DerivesT W tr Δ (.congElims xs ys) nd3 →
      tr.deps nd = insert nd3 (((∅) ∪ Trace.opt (dir = true) nd1) ∪ Trace.opt (dir = false) nd2) →
      DerivesT W tr Δ (.congElims (.app a :: xs) (.app b :: ys)) nd
  | congElimsProj {Δ n i xs ys nd1 nd} :
      DerivesT W tr Δ (.congElims xs ys) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.congElims (.proj n i :: xs) (.proj n i :: ys)) nd
  | spinesNil {Δ h nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.spines h [] []) nd
  | spinesApp {Δ h xs ys a b dir nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.spines h xs ys) nd1 →
      (dir = true → DerivesT W tr Δ (.conv a b) nd2) →
      (dir = false → DerivesT W tr Δ (.conv b a) nd3) →
      tr.deps nd = ((insert nd1 ∅) ∪ Trace.opt (dir = true) nd2) ∪ Trace.opt (dir = false) nd3 →
      DerivesT W tr Δ (.spines h (xs ++ [.app a]) (ys ++ [.app b])) nd
  | spinesProj {Δ h xs ys n i nd1 nd} :
      DerivesT W tr Δ (.spines h xs ys) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.spines h (xs ++ [.proj n i]) (ys ++ [.proj n i])) nd
  | spinesProof {Δ n us c xs ys a b nd1 nd2 nd} :
      DerivesT W tr Δ (.spines (.const n us c) xs ys) nd1 →
      xs.length < 64 →
      NoProj xs →
      DerivesT W tr Δ (.sigArg n xs.length) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b])) nd
  | spinesAbsent {Δ n us c xs ys a b nd1 nd} :
      DerivesT W tr Δ (.spines (.const n us c) xs ys) nd1 →
      xs.length < 64 →
      NoProj xs →
      AbsentArg W n xs.length →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b])) nd
  | sigArg {Δ n k d T nd1 nd2 nd} :
      W.decl n = some d →
      DerivesT W tr Δ (.constType n (paramLevels d.params) T) nd1 →
      DerivesT W tr Δ (.teleArg T 0 k) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.sigArg n k) nd
  | teleHere {Δ T k P D u nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd2 →
      DerivesT W tr Δ (.level D u) nd3 →
      u = Lvl.zero →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.teleArg T k k) nd
  | teleNext {Δ T j k P D x B nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd2 →
      P.Below x →
      D.Below x →
      DerivesT W tr Δ (.inst P (.rigidVar x D) B) nd3 →
      DerivesT W tr Δ (.teleArg B (j + 1) k) nd4 →
      tr.deps nd = insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))) →
      DerivesT W tr Δ (.teleArg T j k) nd
  | domLam {Δ d σ b D nd1 nd} :
      DerivesT W tr Δ (.eval σ d D) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.dom (.lam d σ b) D) nd
  | domPi {Δ d σ b D nd1 nd} :
      DerivesT W tr Δ (.eval σ d D) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.dom (.pi d σ b) D) nd
  | domLamType {Δ d σ b nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.dom (.lamType d σ b) d) nd
  | constType {Δ n us d T nd1 nd} :
      W.decl n = some d →
      d.params.length = us.length →
      DerivesT W tr Δ (.eval (CEnv.root d.params us) d.ty T) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.constType n us T) nd
  | headRigid {Δ g k ty nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.headTy g (.rigid k ty) ty) nd
  | headLoc {Δ g id i ty v nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.headTy g (.loc id i ty v) ty) nd
  | headConst {Δ g n us c d τ nd1 nd} :
      W.decl n = some d →
      d.params.length = us.length →
      (g = .full → d.Safe ∧ ∀ u ∈ us, Δ.Allows u) →
      DerivesT W tr Δ (.constType n us τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.headTy g (.const n us c) τ) nd
  | inferBound {Δ g σ e i a τ nd1 nd} :
      W.node e = some (.Bound i) →
      σ.cell i.val = some a →
      DerivesT W tr Δ (.vtype g a τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferFree {Δ g σ e i l τ nd1 nd} :
      W.node e = some (.Free i) →
      Δ.locals i.val = some l →
      DerivesT W tr Δ (.vtype .io (l.code i.val) τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferSort {Δ g σ e j u τ nd} :
      W.node e = some (.Sort j) →
      W.level j = some u →
      (g = .full → Δ.Allows (u.under σ)) →
      τ = .sort (u.under σ).succ →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferConst {Δ g σ e n us ls c τ nd1 nd} :
      W.node e = some (.Const n us) →
      W.args us = some ls →
      DerivesT W tr Δ (.headTy g (.const n (ls.map (·.under σ)) c) τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferNat {Δ g σ e b n τ nd} :
      W.node e = some (.Nat b) →
      W.Known W.known.nat n →
      W.Named n [] τ →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferStr {Δ g σ e s τ nd1 nd} :
      W.node e = some (.Str s) →
      DerivesT W tr Δ (.stringType g (.str e) τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | appIOUses {Δ σ e f a T P A τ nd1 nd2 nd3 nd4 nd} :
      W.node e = some (.App f a) →
      DerivesT W tr Δ (.infer .io σ f T) nd1 →
      DerivesT W tr Δ (.whnf T P) nd2 →
      IsPi P →
      PiUses W P →
      DerivesT W tr Δ (.eval σ a A) nd3 →
      DerivesT W tr Δ (.inst P A τ) nd4 →
      tr.deps nd = insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))) →
      DerivesT W tr Δ (.infer .io σ e τ) nd
  | appIOAvoids {Δ σ e f a T P τ nd1 nd2 nd3 nd} :
      W.node e = some (.App f a) →
      DerivesT W tr Δ (.infer .io σ f T) nd1 →
      DerivesT W tr Δ (.whnf T P) nd2 →
      IsPi P →
      PiAvoids W P →
      DerivesT W tr Δ (.inst P .unused τ) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.infer .io σ e τ) nd
  | appFullUses {Δ σ e f a T P D ta dir A τ nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd} :
      W.node e = some (.App f a) →
      DerivesT W tr Δ (.infer .full σ f T) nd1 →
      DerivesT W tr Δ (.whnf T P) nd2 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd3 →
      DerivesT W tr Δ (.infer .full σ a ta) nd4 →
      (dir = true → DerivesT W tr Δ (.conv D ta) nd5) →
      (dir = false → DerivesT W tr Δ (.conv ta D) nd6) →
      PiUses W P →
      DerivesT W tr Δ (.eval σ a A) nd7 →
      DerivesT W tr Δ (.inst P A τ) nd8 →
      tr.deps nd = insert nd8 (insert nd7 (((insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) ∪ Trace.opt (dir = true) nd5) ∪ Trace.opt (dir = false) nd6)) →
      DerivesT W tr Δ (.infer .full σ e τ) nd
  | appFullAvoids {Δ σ e f a T P D ta dir τ nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd} :
      W.node e = some (.App f a) →
      DerivesT W tr Δ (.infer .full σ f T) nd1 →
      DerivesT W tr Δ (.whnf T P) nd2 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd3 →
      DerivesT W tr Δ (.infer .full σ a ta) nd4 →
      (dir = true → DerivesT W tr Δ (.conv D ta) nd5) →
      (dir = false → DerivesT W tr Δ (.conv ta D) nd6) →
      PiAvoids W P →
      DerivesT W tr Δ (.inst P .unused τ) nd7 →
      tr.deps nd = insert nd7 (((insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) ∪ Trace.opt (dir = true) nd5) ∪ Trace.opt (dir = false) nd6) →
      DerivesT W tr Δ (.infer .full σ e τ) nd
  | lamIO {Δ σ σ' e dom body d nd1 nd} :
      W.node e = some (.Lam dom body) →
      DerivesT W tr Δ (.eval σ dom d) nd1 →
      Agree W e σ σ' →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.infer .io σ e (.lamType d σ' body)) nd
  | lamFull {Δ σ σ' e dom body dt u d k bt nd1 nd2 nd3 nd4 nd} :
      W.node e = some (.Lam dom body) →
      DerivesT W tr Δ (.infer .full σ dom dt) nd1 →
      DerivesT W tr Δ (.whnf dt (.sort u)) nd2 →
      DerivesT W tr Δ (.eval σ dom d) nd3 →
      σ.Below k →
      d.Below k →
      DerivesT W tr Δ (.infer .full (σ.push (.rigidVar k d)) body bt) nd4 →
      Agree W e σ σ' →
      tr.deps nd = insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))) →
      DerivesT W tr Δ (.infer .full σ e (.lamType d σ' body)) nd
  | inferPi {Δ g σ e dom body dt u1 d k bt u2 nd1 nd2 nd3 nd4 nd5 nd} :
      W.node e = some (.Pi dom body) →
      DerivesT W tr Δ (.infer g σ dom dt) nd1 →
      DerivesT W tr Δ (.whnf dt (.sort u1)) nd2 →
      DerivesT W tr Δ (.eval σ dom d) nd3 →
      σ.Below k →
      d.Below k →
      DerivesT W tr Δ (.infer g (σ.push (.rigidVar k d)) body bt) nd4 →
      DerivesT W tr Δ (.whnf bt (.sort u2)) nd5 →
      tr.deps nd = insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) →
      DerivesT W tr Δ (.infer g σ e (.sort (u1.imax u2))) nd
  | letIO {Δ σ e t v b x τ nd1 nd2 nd} :
      W.node e = some (.Let t v b) →
      DerivesT W tr Δ (.eval σ v x) nd1 →
      DerivesT W tr Δ (.infer .io (σ.push x) b τ) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.infer .io σ e τ) nd
  | letFull {Δ σ e t v b tt u vt tv dir x τ nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd} :
      W.node e = some (.Let t v b) →
      DerivesT W tr Δ (.infer .full σ t tt) nd1 →
      DerivesT W tr Δ (.whnf tt (.sort u)) nd2 →
      DerivesT W tr Δ (.infer .full σ v vt) nd3 →
      DerivesT W tr Δ (.eval σ t tv) nd4 →
      (dir = true → DerivesT W tr Δ (.conv tv vt) nd5) →
      (dir = false → DerivesT W tr Δ (.conv vt tv) nd6) →
      DerivesT W tr Δ (.eval σ v x) nd7 →
      DerivesT W tr Δ (.infer .full (σ.push x) b τ) nd8 →
      tr.deps nd = insert nd8 (insert nd7 (((insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) ∪ Trace.opt (dir = true) nd5) ∪ Trace.opt (dir = false) nd6)) →
      DerivesT W tr Δ (.infer .full σ e τ) nd
  | inferProj {Δ g σ e n i s st sv τ nd1 nd2 nd3 nd} :
      W.node e = some (.Proj n i s) →
      DerivesT W tr Δ (.infer g σ s st) nd1 →
      DerivesT W tr Δ (.eval σ s sv) nd2 →
      DerivesT W tr Δ (.projType g sv st n i.val τ) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | ioOfFull {Δ σ e τ ps sc nd1 nd} :
      DerivesT W tr (Δ.rescope ps sc) (.infer .full σ e τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.infer .io σ e τ) nd
  | vSortIO {Δ u nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.vtype .io (.sort u) (.sort u.succ)) nd
  | vSortFull {Δ u nd} :
      Δ.Allows u →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.vtype .full (.sort u) (.sort u.succ)) nd
  | vNat {Δ g k n τ nd} :
      W.Known W.known.nat n →
      W.Named n [] τ →
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.vtype g (.nat k) τ) nd
  | vStr {Δ g e τ nd1 nd} :
      DerivesT W tr Δ (.stringType g (.str e) τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.vtype g (.str e) τ) nd
  | vLamIO {Δ d σ b D nd1 nd} :
      DerivesT W tr Δ (.dom (.lam d σ b) D) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.vtype .io (.lam d σ b) (.lamType D σ b)) nd
  | vLamFull {Δ d σ b dt u D k bt nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr Δ (.infer .full σ d dt) nd1 →
      DerivesT W tr Δ (.whnf dt (.sort u)) nd2 →
      DerivesT W tr Δ (.dom (.lam d σ b) D) nd3 →
      σ.Below k →
      D.Below k →
      DerivesT W tr Δ (.infer .full (σ.push (.rigidVar k D)) b bt) nd4 →
      tr.deps nd = insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))) →
      DerivesT W tr Δ (.vtype .full (.lam d σ b) (.lamType D σ b)) nd
  | vPiIO {Δ v u nd1 nd} :
      IsPi v →
      DerivesT W tr Δ (.level v u) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.vtype .io v (.sort u)) nd
  | vPiFull {Δ d σ b dt u1 D k bt u2 nd1 nd2 nd3 nd4 nd5 nd} :
      DerivesT W tr Δ (.infer .full σ d dt) nd1 →
      DerivesT W tr Δ (.whnf dt (.sort u1)) nd2 →
      DerivesT W tr Δ (.dom (.pi d σ b) D) nd3 →
      σ.Below k →
      D.Below k →
      DerivesT W tr Δ (.infer .full (σ.push (.rigidVar k D)) b bt) nd4 →
      DerivesT W tr Δ (.whnf bt (.sort u2)) nd5 →
      tr.deps nd = insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) →
      DerivesT W tr Δ (.vtype .full (.pi d σ b) (.sort (u1.imax u2))) nd
  | vLamTypeFull {Δ d σ b dt u1 k B bt u2 nd1 nd2 nd3 nd4 nd5 nd} :
      DerivesT W tr Δ (.vtype .full d dt) nd1 →
      DerivesT W tr Δ (.whnf dt (.sort u1)) nd2 →
      d.Below k →
      σ.Below k →
      DerivesT W tr Δ (.inst (.lamType d σ b) (.rigidVar k d) B) nd3 →
      DerivesT W tr Δ (.vtype .full B bt) nd4 →
      DerivesT W tr Δ (.whnf bt (.sort u2)) nd5 →
      tr.deps nd = insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) →
      DerivesT W tr Δ (.vtype .full (.lamType d σ b) (.sort (u1.imax u2))) nd
  | vNeutral {Δ g h es T τ nd1 nd2 nd} :
      DerivesT W tr Δ (.headTy g h T) nd1 →
      DerivesT W tr Δ (.spine g (.neutral h []) T es τ) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.vtype g (.neutral h es) τ) nd
  | vtypeVariant {Δ g c c' τ nd1 nd} :
      TagVariant W.ClassFits c c' →
      DerivesT W tr Δ (.vtype g c' τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.vtype g c τ) nd
  | spineNil {Δ g c T nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.spine g c T [] T) nd
  | spineAppIO {Δ c T P a T' es τ nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.inst P a T') nd2 →
      DerivesT W tr Δ (.spine .io (c.snoc (.app a)) T' es τ) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.spine .io c T (.app a :: es) τ) nd
  | spineAppFull {Δ c T P D a ta dir T' es τ nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd2 →
      DerivesT W tr Δ (.vtype .full a ta) nd3 →
      (dir = true → DerivesT W tr Δ (.conv D ta) nd4) →
      (dir = false → DerivesT W tr Δ (.conv ta D) nd5) →
      DerivesT W tr Δ (.inst P a T') nd6 →
      DerivesT W tr Δ (.spine .full (c.snoc (.app a)) T' es τ) nd7 →
      tr.deps nd = insert nd7 (insert nd6 (((insert nd3 (insert nd2 (insert nd1 ∅))) ∪ Trace.opt (dir = true) nd4) ∪ Trace.opt (dir = false) nd5)) →
      DerivesT W tr Δ (.spine .full c T (.app a :: es) τ) nd
  | spineProj {Δ g c T n i T' es τ nd1 nd2 nd} :
      DerivesT W tr Δ (.projType g c T n i T') nd1 →
      DerivesT W tr Δ (.spine g (c.snoc (.proj n i)) T' es τ) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      DerivesT W tr Δ (.spine g c T (.proj n i :: es) τ) nd
  | instPi {Δ d σ b a τ nd1 nd} :
      DerivesT W tr Δ (.eval (σ.push a) b τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.inst (.pi d σ b) a τ) nd
  | instLamType {Δ d σ b a τ nd1 nd} :
      DerivesT W tr Δ (.infer .io (σ.push a) b τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.inst (.lamType d σ b) a τ) nd
  | levelSort {Δ T u nd1 nd} :
      DerivesT W tr Δ (.whnf T (.sort u)) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.level T u.succ) nd
  | levelPi {Δ T P D u1 k B u2 nd1 nd2 nd3 nd4 nd5 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd2 →
      DerivesT W tr Δ (.level D u1) nd3 →
      P.Below k →
      D.Below k →
      DerivesT W tr Δ (.inst P (.rigidVar k D) B) nd4 →
      DerivesT W tr Δ (.level B u2) nd5 →
      tr.deps nd = insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) →
      DerivesT W tr Δ (.level T (u1.imax u2)) nd
  | levelNeutral {Δ T h es S u nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T (.neutral h es)) nd1 →
      DerivesT W tr Δ (.vtype .io (.neutral h es) S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort u)) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.level T u) nd
  | propSort {Δ T u nd1 nd} :
      DerivesT W tr Δ (.whnf T (.sort u)) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.isProp T false) nd
  | propPi {Δ T P D k B b nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd2 →
      P.Below k →
      D.Below k →
      DerivesT W tr Δ (.inst P (.rigidVar k D) B) nd3 →
      DerivesT W tr Δ (.isProp B b) nd4 →
      tr.deps nd = insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))) →
      DerivesT W tr Δ (.isProp T b) nd
  | propYes {Δ T h es S l nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T (.neutral h es)) nd1 →
      DerivesT W tr Δ (.vtype .io (.neutral h es) S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort l)) nd3 →
      l = Lvl.zero →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.isProp T true) nd
  | propNo {Δ T h es S l nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T (.neutral h es)) nd1 →
      DerivesT W tr Δ (.vtype .io (.neutral h es) S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort l)) nd3 →
      l ≠ Lvl.zero →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.isProp T false) nd
  | guardData {Δ D nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.propGuard false D) nd
  | guardProp {Δ D nd1 nd} :
      DerivesT W tr Δ (.isProp D true) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.propGuard true D) nd
  | projPropIO {Δ st nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.projProp .io st false) nd
  | projPropFull {Δ st b nd1 nd} :
      DerivesT W tr Δ (.isProp st b) nd1 →
      tr.deps nd = insert nd1 ∅ →
      DerivesT W tr Δ (.projProp .full st b) nd
  | projType {Δ g s st n i ls cs ses sargs d params indices ctors ctor recursive reflexive nested all prop T0 T1 T2 P τ nd1 nd2 nd3 nd4 nd5 nd6 nd7 nd8 nd} :
      DerivesT W tr Δ (.whnf st (.neutral (.const n ls cs) ses)) nd1 →
      appArgs ses = some sargs →
      W.decl n = some d →
      d.kind = .Inductive params indices ctors recursive reflexive nested all →
      ctors.val = [ctor] →
      sargs.length = params.val + indices.val →
      DerivesT W tr Δ (.projProp g (.neutral (.const n ls cs) ses) prop) nd2 →
      DerivesT W tr Δ (.constType ctor ls T0) nd3 →
      DerivesT W tr Δ (.instMany T0 (sargs.take params.val) T1) nd4 →
      DerivesT W tr Δ (.projFields s n prop 0 i T1 T2) nd5 →
      DerivesT W tr Δ (.whnf T2 P) nd6 →
      IsPi P →
      DerivesT W tr Δ (.dom P τ) nd7 →
      DerivesT W tr Δ (.propGuard prop τ) nd8 →
      tr.deps nd = insert nd8 (insert nd7 (insert nd6 (insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))))))) →
      DerivesT W tr Δ (.projType g s st n i τ) nd
  | projFieldsDone {Δ s n prop i T nd} :
      tr.deps nd = ∅ →
      DerivesT W tr Δ (.projFields s n prop i i T T) nd
  | projFieldsUses {Δ s n prop f i T P D fv T' R nd1 nd2 nd3 nd4 nd5 nd6 nd} :
      f < i →
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      PiUses W P →
      (prop = true → DerivesT W tr Δ (.dom P D) nd2) →
      (prop = true → DerivesT W tr Δ (.propGuard prop D) nd3) →
      DerivesT W tr Δ (.project s n f fv) nd4 →
      DerivesT W tr Δ (.inst P fv T') nd5 →
      DerivesT W tr Δ (.projFields s n prop (f + 1) i T' R) nd6 →
      tr.deps nd = insert nd6 (insert nd5 (insert nd4 (((insert nd1 ∅) ∪ Trace.opt (prop = true) nd2) ∪ Trace.opt (prop = true) nd3))) →
      DerivesT W tr Δ (.projFields s n prop f i T R) nd
  | projFieldsAvoids {Δ s n prop f i T P T' R nd1 nd2 nd3 nd} :
      f < i →
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      PiAvoids W P →
      DerivesT W tr Δ (.inst P .unused T') nd2 →
      DerivesT W tr Δ (.projFields s n prop (f + 1) i T' R) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      DerivesT W tr Δ (.projFields s n prop f i T R) nd

/-- A recorded derivation is a derivation. -/
theorem DerivesT.derives {W : World} {T : Trace} {Δ f n} (h : DerivesT W T Δ f n) : Derives W Δ f := by
  induction h with
  | bound h0 h1 _ => exact .bound h0 h1
  | free h0 h1 _ => exact .free h0 h1
  | sort h0 h1 h2 _ => exact .sort h0 h1 h2
  | const h0 h1 h2 h3 _ => exact .const h0 h1 h2 h3
  | nat h0 h1 _ => exact .nat h0 h1
  | str h0 _ => exact .str h0
  | lam h0 h1 _ => exact .lam h0 h1
  | pi h0 h1 _ => exact .pi h0 h1
  | app h0 h1 h2 h3 _ ih1 ih2 ih3 => exact .app h0 ih1 ih2 ih3
  | letE h0 h1 h2 _ ih1 ih2 => exact .letE h0 ih1 ih2
  | proj h0 h1 h2 _ ih1 ih2 => exact .proj h0 ih1 ih2
  | beta h0 _ ih0 => exact .beta ih0
  | succLit h0 _ => exact .succLit h0
  | neutralApp h0 _ => exact .neutralApp h0
  | elimsNil _ => exact .elimsNil 
  | elimsApp h0 h1 _ ih0 ih1 => exact .elimsApp ih0 ih1
  | elimsProjRed h0 h1 h2 h3 _ ih1 ih2 ih3 => exact .elimsProjRed h0 ih1 ih2 ih3
  | elimsProj h0 h1 h2 _ ih1 ih2 => exact .elimsProj h0 ih1 ih2
  | ctorProj h0 h1 h2 h3 _ => exact .ctorProj h0 h1 h2 h3
  | neutralProj h0 _ => exact .neutralProj h0
  | strProj h0 h1 h2 _ ih0 ih1 ih2 => exact .strProj ih0 ih1 ih2
  | strNil h0 h1 h2 h3 h4 h5 h6 h7 h8 _ ih7 ih8 => exact .strNil h0 h1 h2 h3 h4 h5 h6 ih7 ih8
  | strCons h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ ih0 ih7 ih8 ih9 ih10 ih11 => exact .strCons ih0 h1 h2 h3 h4 h5 h6 ih7 ih8 ih9 ih10 ih11
  | strCtor h0 h1 h2 h3 h4 _ ih1 ih4 => exact .strCtor h0 ih1 h2 h3 ih4
  | stringIO h0 h1 _ => exact .stringIO h0 h1
  | stringFull h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih3 ih6 ih7 ih8 ih9 => exact .stringFull h0 h1 h2 ih3 h4 h5 ih6 ih7 ih8 ih9 h10
  | asLit h0 _ ih0 => exact .asLit ih0
  | asZero h0 h1 _ ih0 => exact .asZero ih0 h1
  | asSucc h0 h1 h2 _ ih0 ih2 => exact .asSucc ih0 h1 ih2
  | whnfRefl _ => exact .whnfRefl 
  | whnfStep h0 h1 _ ih0 ih1 => exact .whnfStep ih0 ih1
  | stepLocal h0 h1 _ ih0 ih1 => exact .stepLocal ih0 ih1
  | stepNative h0 h1 h2 h3 h4 h5 _ ih3 ih4 => exact .stepNative h0 h1 h2 ih3 ih4 h5
  | stepDelta h0 h1 h2 h3 h4 h5 _ ih4 ih5 => exact .stepDelta h0 h1 h2 h3 ih4 ih5
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 _ ih4 ih5 ih6 ih7 ih14 ih15 ih16 ih17 => exact .stepIota h0 h1 h2 h3 ih4 ih5 ih6 ih7 h8 h9 h10 h11 h12 h13 ih14 ih15 ih16 ih17
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 _ ih3 ih4 ih6 ih7 ih8 => exact .stepQuot h0 h1 h2 ih3 ih4 h5 ih6 ih7 ih8
  | iotaPlain _ => exact .iotaPlain 
  | iotaKLike h0 _ ih0 => exact .iotaKLike ih0
  | etaSame _ => exact .etaSame 
  | etaExpand h0 h1 _ ih1 => exact .etaExpand h0 ih1
  | litSame _ => exact .litSame 
  | litNat h0 _ => exact .litNat h0
  | litStr h0 h1 _ ih0 ih1 => exact .litStr ih0 ih1
  | checkK _ => exact .checkK 
  | checkPositive h0 h1 h2 h3 _ ih0 ih1 ih2 => exact .checkPositive ih0 ih1 ih2 h3
  | checkFamily h0 h1 h2 h3 h4 _ ih0 ih1 ih2 ih3 ih4 => exact .checkFamily ih0 ih1 ih2 ih3 ih4
  | quotNoLevel _ => exact .quotNoLevel 
  | quotPositive h0 _ => exact .quotPositive h0
  | quotFamily h0 h1 h2 _ ih0 ih1 ih2 => exact .quotFamily ih0 ih1 ih2
  | kCtor h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ ih0 ih1 ih9 ih10 ih11 ih12 => exact .kCtor ih0 ih1 h2 h3 h4 h5 h6 h7 h8 ih9 ih10 ih11 ih12
  | structEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ ih2 ih3 ih5 ih13 ih14 => exact .structEta h0 h1 ih2 ih3 h4 ih5 h6 h7 h8 h9 h10 h11 h12 ih13 ih14
  | etaNotProp h0 _ ih0 => exact .etaNotProp ih0
  | etaProofOnly h0 h1 _ ih0 ih1 => exact .etaProofOnly ih0 ih1
  | etaFieldsDone _ => exact .etaFieldsDone 
  | etaFieldsNext h0 h1 h2 h3 _ ih1 ih2 ih3 => exact .etaFieldsNext h0 ih1 ih2 ih3
  | proofOnly h0 h1 h2 h3 h4 h5 h6 _ ih4 ih5 ih6 => exact .proofOnly h0 h1 h2 h3 ih4 ih5 ih6
  | fieldsEnd h0 h1 _ ih0 => exact .fieldsEnd ih0 h1
  | fieldsNext h0 h1 h2 h3 h4 h5 h6 h7 _ ih0 ih2 ih3 ih6 ih7 => exact .fieldsNext ih0 h1 ih2 ih3 h4 h5 ih6 ih7
  | instNil _ => exact .instNil 
  | instCons h0 h1 h2 h3 _ ih0 ih2 ih3 => exact .instCons ih0 h1 ih2 ih3
  | majorPremise h0 h1 h2 h3 h4 _ ih0 ih1 ih2 ih4 => exact .majorPremise ih0 ih1 ih2 h3 ih4
  | sameFamily h0 h1 h2 h3 h4 h5 _ ih0 ih1 ih5 => exact .sameFamily ih0 ih1 h2 h3 h4 ih5
  | convArgsNil _ => exact .convArgsNil 
  | convArgsCons h0 h1 h2 _ ih0 ih1 ih2 => exact .convArgsCons ih0 ih1 ih2
  | convRefl _ => exact .convRefl 
  | convClosure h0 _ => exact .convClosure h0
  | convStr h0 h1 _ => exact .convStr h0 h1
  | convLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 ih12 => exact .convLam ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11 ih12
  | bodiesLam h0 h1 _ => exact .bodiesLam h0 h1
  | bodiesTyped h0 h1 h2 h3 _ ih0 ih1 ih2 ih3 => exact .bodiesTyped ih0 ih1 ih2 ih3
  | convPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 _ ih2 ih3 ih4 ih5 ih10 ih11 ih12 ih13 => exact .convPi h0 h1 ih2 ih3 ih4 ih5 h6 h7 h8 h9 ih10 ih11 ih12 ih13
  | convNatSucc h0 h1 h2 _ ih2 => exact .convNatSucc h0 h1 ih2
  | convNatZero h0 h1 _ => exact .convNatZero h0 h1
  | convSpines h0 h1 _ ih1 => exact .convSpines h0 ih1
  | convStepL h0 h1 _ ih0 ih1 => exact .convStepL ih0 ih1
  | convStepR h0 h1 _ ih0 ih1 => exact .convStepR ih0 ih1
  | convCong h0 _ ih0 => exact .convCong ih0
  | convProof h0 h1 h2 h3 h4 h5 h6 _ ih2 ih3 ih4 ih5 ih6 => exact .convProof h0 h1 ih2 ih3 ih4 ih5 ih6
  | convEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 _ ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 => exact .convEta ih0 ih1 h2 ih3 ih4 ih5 ih6 h7 h8 h9 h10 h11 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19
  | convEtaR h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 _ ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 => exact .convEtaR ih0 ih1 h2 ih3 ih4 ih5 ih6 h7 h8 h9 h10 h11 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19
  | convNatL h0 h1 _ ih1 => exact .convNatL h0 ih1
  | convNatR h0 h1 _ ih1 => exact .convNatR h0 ih1
  | convStrL h0 h1 h2 _ ih0 ih1 ih2 => exact .convStrL ih0 ih1 ih2
  | convStrR h0 h1 h2 _ ih0 ih1 ih2 => exact .convStrR ih0 ih1 ih2
  | convStructEta h0 _ ih0 => exact .convStructEta ih0
  | convStructEtaR h0 _ ih0 => exact .convStructEtaR ih0
  | convUnit h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ ih2 ih3 ih10 ih11 ih12 => exact .convUnit h0 h1 ih2 ih3 h4 h5 h6 h7 h8 h9 ih10 ih11 ih12
  | etaConv h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih6 ih7 ih8 ih9 ih10 => exact .etaConv h0 h1 h2 h3 h4 h5 ih6 ih7 ih8 ih9 ih10
  | etaConvNil _ => exact .etaConvNil 
  | etaConvCons h0 h1 h2 h3 _ ih0 ih1 ih2 ih3 => exact .etaConvCons ih0 ih1 ih2 ih3
  | congConv h0 _ ih0 => exact .congConv ih0
  | congClosure h0 _ => exact .congClosure h0
  | congNeutral h0 h1 _ ih1 => exact .congNeutral h0 ih1
  | congLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 => exact .congLam ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11
  | congPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 => exact .congPi ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11
  | congElimsNil _ => exact .congElimsNil 
  | congElimsApp h0 h1 h2 _ ih0 ih1 ih2 => exact .congElimsApp ih0 ih1 ih2
  | congElimsProj h0 _ ih0 => exact .congElimsProj ih0
  | spinesNil _ => exact .spinesNil 
  | spinesApp h0 h1 h2 _ ih0 ih1 ih2 => exact .spinesApp ih0 ih1 ih2
  | spinesProj h0 _ ih0 => exact .spinesProj ih0
  | spinesProof h0 h1 h2 h3 _ ih0 ih3 => exact .spinesProof ih0 h1 h2 ih3
  | spinesAbsent h0 h1 h2 h3 _ ih0 => exact .spinesAbsent ih0 h1 h2 h3
  | sigArg h0 h1 h2 _ ih1 ih2 => exact .sigArg h0 ih1 ih2
  | teleHere h0 h1 h2 h3 h4 _ ih0 ih2 ih3 => exact .teleHere ih0 h1 ih2 ih3 h4
  | teleNext h0 h1 h2 h3 h4 h5 h6 _ ih0 ih2 ih5 ih6 => exact .teleNext ih0 h1 ih2 h3 h4 ih5 ih6
  | domLam h0 _ ih0 => exact .domLam ih0
  | domPi h0 _ ih0 => exact .domPi ih0
  | domLamType _ => exact .domLamType 
  | constType h0 h1 h2 _ ih2 => exact .constType h0 h1 ih2
  | headRigid _ => exact .headRigid 
  | headLoc _ => exact .headLoc 
  | headConst h0 h1 h2 h3 _ ih3 => exact .headConst h0 h1 h2 ih3
  | inferBound h0 h1 h2 _ ih2 => exact .inferBound h0 h1 ih2
  | inferFree h0 h1 h2 _ ih2 => exact .inferFree h0 h1 ih2
  | inferSort h0 h1 h2 h3 _ => exact .inferSort h0 h1 h2 h3
  | inferConst h0 h1 h2 _ ih2 => exact .inferConst h0 h1 ih2
  | inferNat h0 h1 h2 _ => exact .inferNat h0 h1 h2
  | inferStr h0 h1 _ ih1 => exact .inferStr h0 ih1
  | appIOUses h0 h1 h2 h3 h4 h5 h6 _ ih1 ih2 ih5 ih6 => exact .appIOUses h0 ih1 ih2 h3 h4 ih5 ih6
  | appIOAvoids h0 h1 h2 h3 h4 h5 _ ih1 ih2 ih5 => exact .appIOAvoids h0 ih1 ih2 h3 h4 ih5
  | appFullUses h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih1 ih2 ih4 ih5 ih6 ih7 ih9 ih10 => exact .appFullUses h0 ih1 ih2 h3 ih4 ih5 ih6 ih7 h8 ih9 ih10
  | appFullAvoids h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ih1 ih2 ih4 ih5 ih6 ih7 ih9 => exact .appFullAvoids h0 ih1 ih2 h3 ih4 ih5 ih6 ih7 h8 ih9
  | lamIO h0 h1 h2 _ ih1 => exact .lamIO h0 ih1 h2
  | lamFull h0 h1 h2 h3 h4 h5 h6 h7 _ ih1 ih2 ih3 ih6 => exact .lamFull h0 ih1 ih2 ih3 h4 h5 ih6 h7
  | inferPi h0 h1 h2 h3 h4 h5 h6 h7 _ ih1 ih2 ih3 ih6 ih7 => exact .inferPi h0 ih1 ih2 ih3 h4 h5 ih6 ih7
  | letIO h0 h1 h2 _ ih1 ih2 => exact .letIO h0 ih1 ih2
  | letFull h0 h1 h2 h3 h4 h5 h6 h7 h8 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact .letFull h0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | inferProj h0 h1 h2 h3 _ ih1 ih2 ih3 => exact .inferProj h0 ih1 ih2 ih3
  | ioOfFull h0 _ ih0 => exact .ioOfFull ih0
  | vSortIO _ => exact .vSortIO 
  | vSortFull h0 _ => exact .vSortFull h0
  | vNat h0 h1 _ => exact .vNat h0 h1
  | vStr h0 _ ih0 => exact .vStr ih0
  | vLamIO h0 _ ih0 => exact .vLamIO ih0
  | vLamFull h0 h1 h2 h3 h4 h5 _ ih0 ih1 ih2 ih5 => exact .vLamFull ih0 ih1 ih2 h3 h4 ih5
  | vPiIO h0 h1 _ ih1 => exact .vPiIO h0 ih1
  | vPiFull h0 h1 h2 h3 h4 h5 h6 _ ih0 ih1 ih2 ih5 ih6 => exact .vPiFull ih0 ih1 ih2 h3 h4 ih5 ih6
  | vLamTypeFull h0 h1 h2 h3 h4 h5 h6 _ ih0 ih1 ih4 ih5 ih6 => exact .vLamTypeFull ih0 ih1 h2 h3 ih4 ih5 ih6
  | vNeutral h0 h1 _ ih0 ih1 => exact .vNeutral ih0 ih1
  | vtypeVariant h0 h1 _ ih1 => exact .vtypeVariant h0 ih1
  | spineNil _ => exact .spineNil 
  | spineAppIO h0 h1 h2 h3 _ ih0 ih2 ih3 => exact .spineAppIO ih0 h1 ih2 ih3
  | spineAppFull h0 h1 h2 h3 h4 h5 h6 h7 _ ih0 ih2 ih3 ih4 ih5 ih6 ih7 => exact .spineAppFull ih0 h1 ih2 ih3 ih4 ih5 ih6 ih7
  | spineProj h0 h1 _ ih0 ih1 => exact .spineProj ih0 ih1
  | instPi h0 _ ih0 => exact .instPi ih0
  | instLamType h0 _ ih0 => exact .instLamType ih0
  | levelSort h0 _ ih0 => exact .levelSort ih0
  | levelPi h0 h1 h2 h3 h4 h5 h6 h7 _ ih0 ih2 ih3 ih6 ih7 => exact .levelPi ih0 h1 ih2 ih3 h4 h5 ih6 ih7
  | levelNeutral h0 h1 h2 _ ih0 ih1 ih2 => exact .levelNeutral ih0 ih1 ih2
  | propSort h0 _ ih0 => exact .propSort ih0
  | propPi h0 h1 h2 h3 h4 h5 h6 _ ih0 ih2 ih5 ih6 => exact .propPi ih0 h1 ih2 h3 h4 ih5 ih6
  | propYes h0 h1 h2 h3 _ ih0 ih1 ih2 => exact .propYes ih0 ih1 ih2 h3
  | propNo h0 h1 h2 h3 _ ih0 ih1 ih2 => exact .propNo ih0 ih1 ih2 h3
  | guardData _ => exact .guardData 
  | guardProp h0 _ ih0 => exact .guardProp ih0
  | projPropIO _ => exact .projPropIO 
  | projPropFull h0 _ ih0 => exact .projPropFull ih0
  | projType h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 _ ih0 ih6 ih7 ih8 ih9 ih10 ih12 ih13 => exact .projType ih0 h1 h2 h3 h4 h5 ih6 ih7 ih8 ih9 ih10 h11 ih12 ih13
  | projFieldsDone _ => exact .projFieldsDone 
  | projFieldsUses h0 h1 h2 h3 h4 h5 h6 h7 h8 _ ih1 ih4 ih5 ih6 ih7 ih8 => exact .projFieldsUses h0 ih1 h2 h3 ih4 ih5 ih6 ih7 ih8
  | projFieldsAvoids h0 h1 h2 h3 h4 h5 _ ih1 ih4 ih5 => exact .projFieldsAvoids h0 ih1 h2 h3 ih4 ih5

/-- **Every derivation is recordable** with fresh nodes, into every trace under
construction. -/
theorem Derives.traced {W : World} {Δ f} (h : Derives W Δ f) :
    Build.Records (fun T n => DerivesT W T Δ f n) := by
  induction h with
  | bound h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .bound h0 h1 hd
  | free h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .free h0 h1 hd
  | sort h0 h1 h2 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .sort h0 h1 h2 hd
  | const h0 h1 h2 h3 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .const h0 h1 h2 h3 hd
  | nat h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .nat h0 h1 hd
  | str h0 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .str h0 hd
  | lam h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .lam h0 h1 hd
  | pi h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .pi h0 h1 hd
  | app h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .app h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | letE h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .letE h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | proj h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .proj h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | beta h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .beta (t1 Bf k) hd
  | succLit h0 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .succLit h0 hd
  | neutralApp h0 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .neutralApp h0 hd
  | elimsNil  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .elimsNil  hd
  | elimsApp h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .elimsApp (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | elimsProjRed h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .elimsProjRed h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | elimsProj h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .elimsProj h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | ctorProj h0 h1 h2 h3 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .ctorProj h0 h1 h2 h3 hd
  | neutralProj h0 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .neutralProj h0 hd
  | strProj h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .strProj (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | strNil h0 h1 h2 h3 h4 h5 h6 h7 h8 ih7 ih8 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih7
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih8
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .strNil h0 h1 h2 h3 h4 h5 h6 (t1 Bf (k2.trans k)) (fun hc => t2 hc Bf k) hd
  | strCons h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih7 ih8 ih9 ih10 ih11 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih7
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih8
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih9
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih10
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih11
    exact a6.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .strCons (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans k)))))) h1 h2 h3 h4 h5 h6 (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans k))))) (t3 Bf (k4.trans (k5.trans (k6.trans k)))) (t4 Bf (k5.trans (k6.trans k))) (t5 Bf (k6.trans k)) (fun hc => t6 hc Bf k) hd
  | strCtor h0 h1 h2 h3 h4 ih1 ih4 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih4
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .strCtor h0 (t1 Bf (k2.trans k)) h2 h3 (t2 Bf k) hd
  | stringIO h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .stringIO h0 h1 hd
  | stringFull h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih3 ih6 ih7 ih8 ih9 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih3
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih6
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih7
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih8
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih9
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .stringFull h0 h1 h2 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) h4 h5 (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) (fun hc => t4 hc Bf (k5.trans k)) (fun hc => t5 hc Bf k) h10 hd
  | asLit h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .asLit (t1 Bf k) hd
  | asZero h0 h1 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .asZero (t1 Bf k) h1 hd
  | asSucc h0 h1 h2 ih0 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .asSucc (t1 Bf (k2.trans k)) h1 (t2 Bf k) hd
  | whnfRefl  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .whnfRefl  hd
  | whnfStep h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .whnfStep (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | stepLocal h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .stepLocal (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | stepNative h0 h1 h2 h3 h4 h5 ih3 ih4 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih3
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih4
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .stepNative h0 h1 h2 (t1 Bf (k2.trans k)) (t2 Bf k) h5 hd
  | stepDelta h0 h1 h2 h3 h4 h5 ih4 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih4
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih5
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .stepDelta h0 h1 h2 h3 (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ih4 ih5 ih6 ih7 ih14 ih15 ih16 ih17 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih4
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih5
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih6
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih7
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih14
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih15
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih16
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.step ih17
    exact a8.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .stepIota h0 h1 h2 h3 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) h8 h9 h10 h11 h12 h13 (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) (t7 Bf (k8.trans k)) (t8 Bf k) hd
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 ih3 ih4 ih6 ih7 ih8 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih3
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih4
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih6
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih7
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih8
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .stepQuot h0 h1 h2 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) h5 (t3 Bf (k4.trans (k5.trans k))) (t4 Bf (k5.trans k)) (t5 Bf k) hd
  | iotaPlain  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .iotaPlain  hd
  | iotaKLike h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .iotaKLike (t1 Bf k) hd
  | etaSame  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .etaSame  hd
  | etaExpand h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .etaExpand h0 (t1 Bf k) hd
  | litSame  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .litSame  hd
  | litNat h0 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .litNat h0 hd
  | litStr h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .litStr (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | checkK  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .checkK  hd
  | checkPositive h0 h1 h2 h3 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .checkPositive (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) h3 hd
  | checkFamily h0 h1 h2 h3 h4 ih0 ih1 ih2 ih3 ih4 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih3
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih4
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .checkFamily (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) (t4 Bf (k5.trans k)) (t5 Bf k) hd
  | quotNoLevel  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .quotNoLevel  hd
  | quotPositive h0 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .quotPositive h0 hd
  | quotFamily h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .quotFamily (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | kCtor h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih0 ih1 ih9 ih10 ih11 ih12 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih9
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih10
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih11
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih12
    exact a6.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .kCtor (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans k)))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans k))))) h2 h3 h4 h5 h6 h7 h8 (t3 Bf (k4.trans (k5.trans (k6.trans k)))) (t4 Bf (k5.trans (k6.trans k))) (fun hc => t5 hc Bf (k6.trans k)) (fun hc => t6 hc Bf k) hd
  | structEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih2 ih3 ih5 ih13 ih14 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih3
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih13
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih14
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .structEta h0 h1 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) h4 (t3 Bf (k4.trans (k5.trans k))) h6 h7 h8 h9 h10 h11 h12 (t4 Bf (k5.trans k)) (t5 Bf k) hd
  | etaNotProp h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .etaNotProp (t1 Bf k) hd
  | etaProofOnly h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .etaProofOnly (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | etaFieldsDone  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .etaFieldsDone  hd
  | etaFieldsNext h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .etaFieldsNext h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | proofOnly h0 h1 h2 h3 h4 h5 h6 ih4 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih4
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih5
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih6
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .proofOnly h0 h1 h2 h3 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | fieldsEnd h0 h1 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .fieldsEnd (t1 Bf k) h1 hd
  | fieldsNext h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih7
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .fieldsNext (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) h1 (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) h4 h5 (t4 Bf (k5.trans k)) (t5 Bf k) hd
  | instNil  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .instNil  hd
  | instCons h0 h1 h2 h3 ih0 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .instCons (t1 Bf (k2.trans (k3.trans k))) h1 (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | majorPremise h0 h1 h2 h3 h4 ih0 ih1 ih2 ih4 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih4
    exact a4.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .majorPremise (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) (t3 Bf (k4.trans k)) h3 (t4 Bf k) hd
  | sameFamily h0 h1 h2 h3 h4 h5 ih0 ih1 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .sameFamily (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) h2 h3 h4 (t3 Bf k) hd
  | convArgsNil  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convArgsNil  hd
  | convArgsCons h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).stepOpt ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convArgsCons (fun hc => t1 hc Bf (k2.trans (k3.trans k))) (fun hc => t2 hc Bf (k3.trans k)) (t3 Bf k) hd
  | convRefl  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convRefl  hd
  | convClosure h0 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convClosure h0 hd
  | convStr h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convStr h0 h1 hd
  | convLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 ih12 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih3
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih8
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih9
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih10
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.stepOpt ih11
    obtain ⟨B9, nd9, k9, a9, t9⟩ := a8.stepOpt ih12
    exact a9.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convLam (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans k))))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans k)))))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans k))))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans k)))))) h4 h5 h6 h7 (t5 Bf (k6.trans (k7.trans (k8.trans (k9.trans k))))) (t6 Bf (k7.trans (k8.trans (k9.trans k)))) (t7 Bf (k8.trans (k9.trans k))) (fun hc => t8 hc Bf (k9.trans k)) (fun hc => t9 hc Bf k) hd
  | bodiesLam h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .bodiesLam h0 h1 hd
  | bodiesTyped h0 h1 h2 h3 ih0 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih3
    exact a4.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .bodiesTyped (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) (fun hc => t3 hc Bf (k4.trans k)) (fun hc => t4 hc Bf k) hd
  | convPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih2 ih3 ih4 ih5 ih10 ih11 ih12 ih13 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih3
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih4
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih10
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih11
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.stepOpt ih12
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.stepOpt ih13
    exact a8.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convPi h0 h1 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) h6 h7 h8 h9 (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) (fun hc => t7 hc Bf (k8.trans k)) (fun hc => t8 hc Bf k) hd
  | convNatSucc h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convNatSucc h0 h1 (t1 Bf k) hd
  | convNatZero h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convNatZero h0 h1 hd
  | convSpines h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convSpines h0 (t1 Bf k) hd
  | convStepL h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convStepL (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | convStepR h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convStepR (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | convCong h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convCong (t1 Bf k) hd
  | convProof h0 h1 h2 h3 h4 h5 h6 ih2 ih3 ih4 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih3
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih4
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih6
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convProof h0 h1 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) (fun hc => t4 hc Bf (k5.trans k)) (fun hc => t5 hc Bf k) hd
  | convEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih4
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih5
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih6
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih12
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.step ih13
    obtain ⟨B9, nd9, k9, a9, t9⟩ := a8.step ih14
    obtain ⟨B10, nd10, k10, a10, t10⟩ := a9.step ih15
    obtain ⟨B11, nd11, k11, a11, t11⟩ := a10.stepOpt ih16
    obtain ⟨B12, nd12, k12, a12, t12⟩ := a11.stepOpt ih17
    obtain ⟨B13, nd13, k13, a13, t13⟩ := a12.stepOpt ih18
    obtain ⟨B14, nd14, k14, a14, t14⟩ := a13.stepOpt ih19
    exact a14.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convEta (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))))))) h2 (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))))) (fun hc => t5 hc Bf (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))) (fun hc => t6 hc Bf (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))) h7 h8 h9 h10 h11 (t7 Bf (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))) (t8 Bf (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))) (t9 Bf (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))) (t10 Bf (k11.trans (k12.trans (k13.trans (k14.trans k))))) (fun hc => t11 hc Bf (k12.trans (k13.trans (k14.trans k)))) (fun hc => t12 hc Bf (k13.trans (k14.trans k))) (fun hc => t13 hc Bf (k14.trans k)) (fun hc => t14 hc Bf k) hd
  | convEtaR h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih4
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih5
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih6
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih12
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.step ih13
    obtain ⟨B9, nd9, k9, a9, t9⟩ := a8.step ih14
    obtain ⟨B10, nd10, k10, a10, t10⟩ := a9.step ih15
    obtain ⟨B11, nd11, k11, a11, t11⟩ := a10.stepOpt ih16
    obtain ⟨B12, nd12, k12, a12, t12⟩ := a11.stepOpt ih17
    obtain ⟨B13, nd13, k13, a13, t13⟩ := a12.stepOpt ih18
    obtain ⟨B14, nd14, k14, a14, t14⟩ := a13.stepOpt ih19
    exact a14.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convEtaR (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))))))) h2 (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))))) (fun hc => t5 hc Bf (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))) (fun hc => t6 hc Bf (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))) h7 h8 h9 h10 h11 (t7 Bf (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))) (t8 Bf (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))) (t9 Bf (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))) (t10 Bf (k11.trans (k12.trans (k13.trans (k14.trans k))))) (fun hc => t11 hc Bf (k12.trans (k13.trans (k14.trans k)))) (fun hc => t12 hc Bf (k13.trans (k14.trans k))) (fun hc => t13 hc Bf (k14.trans k)) (fun hc => t14 hc Bf k) hd
  | convNatL h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convNatL h0 (t1 Bf k) hd
  | convNatR h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convNatR h0 (t1 Bf k) hd
  | convStrL h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convStrL (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | convStrR h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convStrR (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | convStructEta h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convStructEta (t1 Bf k) hd
  | convStructEtaR h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convStructEtaR (t1 Bf k) hd
  | convUnit h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih2 ih3 ih10 ih11 ih12 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih3
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih10
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih11
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih12
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .convUnit h0 h1 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) h4 h5 h6 h7 h8 h9 (t3 Bf (k4.trans (k5.trans k))) (fun hc => t4 hc Bf (k5.trans k)) (fun hc => t5 hc Bf k) hd
  | etaConv h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih6 ih7 ih8 ih9 ih10 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih6
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih7
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih8
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih9
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih10
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .etaConv h0 h1 h2 h3 h4 h5 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (fun hc => t3 hc Bf (k4.trans (k5.trans k))) (fun hc => t4 hc Bf (k5.trans k)) (t5 Bf k) hd
  | etaConvNil  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .etaConvNil  hd
  | etaConvCons h0 h1 h2 h3 ih0 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih3
    exact a4.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .etaConvCons (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (fun hc => t2 hc Bf (k3.trans (k4.trans k))) (fun hc => t3 hc Bf (k4.trans k)) (t4 Bf k) hd
  | congConv h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .congConv (t1 Bf k) hd
  | congClosure h0 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .congClosure h0 hd
  | congNeutral h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .congNeutral h0 (t1 Bf k) hd
  | congLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih3
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih8
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih9
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.stepOpt ih10
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.stepOpt ih11
    exact a8.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .congLam (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) h4 h5 h6 h7 (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) (fun hc => t7 hc Bf (k8.trans k)) (fun hc => t8 hc Bf k) hd
  | congPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih3
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih8
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih9
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.stepOpt ih10
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.stepOpt ih11
    exact a8.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .congPi (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) h4 h5 h6 h7 (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) (fun hc => t7 hc Bf (k8.trans k)) (fun hc => t8 hc Bf k) hd
  | congElimsNil  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .congElimsNil  hd
  | congElimsApp h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).stepOpt ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .congElimsApp (fun hc => t1 hc Bf (k2.trans (k3.trans k))) (fun hc => t2 hc Bf (k3.trans k)) (t3 Bf k) hd
  | congElimsProj h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .congElimsProj (t1 Bf k) hd
  | spinesNil  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .spinesNil  hd
  | spinesApp h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .spinesApp (t1 Bf (k2.trans (k3.trans k))) (fun hc => t2 hc Bf (k3.trans k)) (fun hc => t3 hc Bf k) hd
  | spinesProj h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .spinesProj (t1 Bf k) hd
  | spinesProof h0 h1 h2 h3 ih0 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih3
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .spinesProof (t1 Bf (k2.trans k)) h1 h2 (t2 Bf k) hd
  | spinesAbsent h0 h1 h2 h3 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .spinesAbsent (t1 Bf k) h1 h2 h3 hd
  | sigArg h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .sigArg h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | teleHere h0 h1 h2 h3 h4 ih0 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .teleHere (t1 Bf (k2.trans (k3.trans k))) h1 (t2 Bf (k3.trans k)) (t3 Bf k) h4 hd
  | teleNext h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    exact a4.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .teleNext (t1 Bf (k2.trans (k3.trans (k4.trans k)))) h1 (t2 Bf (k3.trans (k4.trans k))) h3 h4 (t3 Bf (k4.trans k)) (t4 Bf k) hd
  | domLam h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .domLam (t1 Bf k) hd
  | domPi h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .domPi (t1 Bf k) hd
  | domLamType  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .domLamType  hd
  | constType h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .constType h0 h1 (t1 Bf k) hd
  | headRigid  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .headRigid  hd
  | headLoc  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .headLoc  hd
  | headConst h0 h1 h2 h3 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih3
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .headConst h0 h1 h2 (t1 Bf k) hd
  | inferBound h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .inferBound h0 h1 (t1 Bf k) hd
  | inferFree h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .inferFree h0 h1 (t1 Bf k) hd
  | inferSort h0 h1 h2 h3 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .inferSort h0 h1 h2 h3 hd
  | inferConst h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .inferConst h0 h1 (t1 Bf k) hd
  | inferNat h0 h1 h2 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .inferNat h0 h1 h2 hd
  | inferStr h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .inferStr h0 (t1 Bf k) hd
  | appIOUses h0 h1 h2 h3 h4 h5 h6 ih1 ih2 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    exact a4.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .appIOUses h0 (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) h3 h4 (t3 Bf (k4.trans k)) (t4 Bf k) hd
  | appIOAvoids h0 h1 h2 h3 h4 h5 ih1 ih2 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .appIOAvoids h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) h3 h4 (t3 Bf k) hd
  | appFullUses h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih1 ih2 ih4 ih5 ih6 ih7 ih9 ih10 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih4
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih6
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih7
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih9
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.step ih10
    exact a8.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .appFullUses h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) h3 (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) (fun hc => t5 hc Bf (k6.trans (k7.trans (k8.trans k)))) (fun hc => t6 hc Bf (k7.trans (k8.trans k))) h8 (t7 Bf (k8.trans k)) (t8 Bf k) hd
  | appFullAvoids h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih1 ih2 ih4 ih5 ih6 ih7 ih9 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih4
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih6
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih7
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih9
    exact a7.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .appFullAvoids h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k)))))) h3 (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans k))))) (t4 Bf (k5.trans (k6.trans (k7.trans k)))) (fun hc => t5 hc Bf (k6.trans (k7.trans k))) (fun hc => t6 hc Bf (k7.trans k)) h8 (t7 Bf k) hd
  | lamIO h0 h1 h2 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .lamIO h0 (t1 Bf k) h2 hd
  | lamFull h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    exact a4.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .lamFull h0 (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) (t3 Bf (k4.trans k)) h4 h5 (t4 Bf k) h7 hd
  | inferPi h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 ih7 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih7
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .inferPi h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) h4 h5 (t4 Bf (k5.trans k)) (t5 Bf k) hd
  | letIO h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .letIO h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | letFull h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih4
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih5
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih6
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih7
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.step ih8
    exact a8.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .letFull h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) (fun hc => t5 hc Bf (k6.trans (k7.trans (k8.trans k)))) (fun hc => t6 hc Bf (k7.trans (k8.trans k))) (t7 Bf (k8.trans k)) (t8 Bf k) hd
  | inferProj h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .inferProj h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | ioOfFull h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .ioOfFull (t1 Bf k) hd
  | vSortIO  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vSortIO  hd
  | vSortFull h0 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vSortFull h0 hd
  | vNat h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vNat h0 h1 hd
  | vStr h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vStr (t1 Bf k) hd
  | vLamIO h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vLamIO (t1 Bf k) hd
  | vLamFull h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih5
    exact a4.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vLamFull (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) (t3 Bf (k4.trans k)) h3 h4 (t4 Bf k) hd
  | vPiIO h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vPiIO h0 (t1 Bf k) hd
  | vPiFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih2 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih6
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vPiFull (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) h3 h4 (t4 Bf (k5.trans k)) (t5 Bf k) hd
  | vLamTypeFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih4 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih4
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih6
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vLamTypeFull (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) h2 h3 (t3 Bf (k4.trans (k5.trans k))) (t4 Bf (k5.trans k)) (t5 Bf k) hd
  | vNeutral h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vNeutral (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | vtypeVariant h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .vtypeVariant h0 (t1 Bf k) hd
  | spineNil  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .spineNil  hd
  | spineAppIO h0 h1 h2 h3 ih0 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .spineAppIO (t1 Bf (k2.trans (k3.trans k))) h1 (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | spineAppFull h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih4
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih5
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih6
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih7
    exact a7.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .spineAppFull (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k))))))) h1 (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k)))))) (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans k))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans k)))) (fun hc => t5 hc Bf (k6.trans (k7.trans k))) (t6 Bf (k7.trans k)) (t7 Bf k) hd
  | spineProj h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .spineProj (t1 Bf (k2.trans k)) (t2 Bf k) hd
  | instPi h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .instPi (t1 Bf k) hd
  | instLamType h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .instLamType (t1 Bf k) hd
  | levelSort h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .levelSort (t1 Bf k) hd
  | levelPi h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih7
    exact a5.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .levelPi (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) h1 (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) h4 h5 (t4 Bf (k5.trans k)) (t5 Bf k) hd
  | levelNeutral h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .levelNeutral (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd
  | propSort h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .propSort (t1 Bf k) hd
  | propPi h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    exact a4.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .propPi (t1 Bf (k2.trans (k3.trans (k4.trans k)))) h1 (t2 Bf (k3.trans (k4.trans k))) h3 h4 (t3 Bf (k4.trans k)) (t4 Bf k) hd
  | propYes h0 h1 h2 h3 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .propYes (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) h3 hd
  | propNo h0 h1 h2 h3 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .propNo (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) h3 hd
  | guardData  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .guardData  hd
  | guardProp h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .guardProp (t1 Bf k) hd
  | projPropIO  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .projPropIO  hd
  | projPropFull h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .projPropFull (t1 Bf k) hd
  | projType h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih0 ih6 ih7 ih8 ih9 ih10 ih12 ih13 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih6
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih7
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih8
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih9
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih10
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih12
    obtain ⟨B8, nd8, k8, a8, t8⟩ := a7.step ih13
    exact a8.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .projType (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) h1 h2 h3 h4 h5 (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) h11 (t7 Bf (k8.trans k)) (t8 Bf k) hd
  | projFieldsDone  =>
    intro B0
    exact (Build.Acc.start B0).close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .projFieldsDone  hd
  | projFieldsUses h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih4 ih5 ih6 ih7 ih8 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih4
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih7
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih8
    exact a6.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .projFieldsUses h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans k)))))) h2 h3 (fun hc => t2 hc Bf (k3.trans (k4.trans (k5.trans (k6.trans k))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans k)))) (t4 Bf (k5.trans (k6.trans k))) (t5 Bf (k6.trans k)) (t6 Bf k) hd
  | projFieldsAvoids h0 h1 h2 h3 h4 h5 ih1 ih4 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih4
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    exact a3.close (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd => .projFieldsAvoids h0 (t1 Bf (k2.trans (k3.trans k))) h2 h3 (t2 Bf (k3.trans k)) (t3 Bf k) hd

end Kernel.Proof.Nbe
