import Proof.Nbe.Judgments
import Proof.Nbe.ProvenanceSupport

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Executions recorded in a ghost trace

`DerivesT W T Δ f n` is `Derives W Δ f` recorded at node `n` of the ghost
trace `T`: rule by rule the same branches and checks, each premise
derivation recorded at its own node, and the conclusion's node depending
exactly on its premises' nodes (a premise required only under a condition,
only when it holds: `Trace.opt`), and the node recording the rule, so a node
determines the rule deriving it. `DerivesT.derives` forgets the nodes, and
every derivation is recordable into every trace under construction with
fresh nodes (`Derives.traced`, `Build.Records`): one node per derivation, none
shared. The file is generated from `Judgments.lean` by `gen-traced.py`. -/

/-- Successful computations of the evaluator recorded in a ghost trace. -/
inductive DerivesT (W : World) (tr : Trace) : Ctx → Form → Nat → Prop
  | bound {Δ σ e i v nd} :
      W.node e = some (.Bound i) →
      σ.cell i.val = some v →
      tr.deps nd = ∅ →
      tr.rule nd = 0 →
      DerivesT W tr Δ (.eval σ e v) nd
  | free {Δ σ e i l nd} :
      W.node e = some (.Free i) →
      Δ.locals i.val = some l →
      tr.deps nd = ∅ →
      tr.rule nd = 1 →
      DerivesT W tr Δ (.eval σ e (l.code i.val)) nd
  | sort {Δ σ e j u v nd} :
      W.node e = some (.Sort j) →
      W.level j = some u →
      v = .sort (u.under σ) →
      tr.deps nd = ∅ →
      tr.rule nd = 2 →
      DerivesT W tr Δ (.eval σ e v) nd
  | const {Δ σ e n us ls c v nd} :
      W.node e = some (.Const n us) →
      W.args us = some ls →
      W.ClassFits n c →
      v = .neutral (.const n (ls.map (·.under σ)) c) [] →
      tr.deps nd = ∅ →
      tr.rule nd = 3 →
      DerivesT W tr Δ (.eval σ e v) nd
  | nat {Δ σ e b k nd} :
      W.node e = some (.Nat b) →
      Spec.NatReads (alloc.sync.Arc.deref b) k →
      tr.deps nd = ∅ →
      tr.rule nd = 4 →
      DerivesT W tr Δ (.eval σ e (.nat k)) nd
  | str {Δ σ e s nd} :
      W.node e = some (.Str s) →
      tr.deps nd = ∅ →
      tr.rule nd = 5 →
      DerivesT W tr Δ (.eval σ e (.str e)) nd
  | lam {Δ σ σ' e d b nd} :
      W.node e = some (.Lam d b) →
      Agree W e σ σ' →
      tr.deps nd = ∅ →
      tr.rule nd = 6 →
      DerivesT W tr Δ (.eval σ e (.lam d σ' b)) nd
  | pi {Δ σ σ' e d b nd} :
      W.node e = some (.Pi d b) →
      Agree W e σ σ' →
      tr.deps nd = ∅ →
      tr.rule nd = 7 →
      DerivesT W tr Δ (.eval σ e (.pi d σ' b)) nd
  | app {Δ σ e f a F A R nd1 nd2 nd3 nd} :
      W.node e = some (.App f a) →
      DerivesT W tr Δ (.eval σ f F) nd1 →
      DerivesT W tr Δ (.eval σ a A) nd2 →
      DerivesT W tr Δ (.apply F A R) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 8 →
      DerivesT W tr Δ (.eval σ e R) nd
  | letE {Δ σ e t v b x r nd1 nd2 nd} :
      W.node e = some (.Let t v b) →
      DerivesT W tr Δ (.eval σ v x) nd1 →
      DerivesT W tr Δ (.eval (σ.push x) b r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 9 →
      DerivesT W tr Δ (.eval σ e r) nd
  | proj {Δ σ e n i s S R nd1 nd2 nd} :
      W.node e = some (.Proj n i s) →
      DerivesT W tr Δ (.eval σ s S) nd1 →
      DerivesT W tr Δ (.project S n i.val R) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 10 →
      DerivesT W tr Δ (.eval σ e R) nd
  | beta {Δ d σ b a r nd1 nd} :
      DerivesT W tr Δ (.eval (σ.push a) b r) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 11 →
      DerivesT W tr Δ (.apply (.lam d σ b) a r) nd
  | succLit {Δ n us k nd} :
      W.known.nat_succ = some n →
      tr.deps nd = ∅ →
      tr.rule nd = 12 →
      DerivesT W tr Δ (.apply (.neutral (.const n us .Constructor) []) (.nat k) (.nat (k + 1))) nd
  | neutralApp {Δ h es a nd} :
      ¬ SuccLit W h es a →
      tr.deps nd = ∅ →
      tr.rule nd = 13 →
      DerivesT W tr Δ (.apply (.neutral h es) a (.neutral h (es ++ [.app a]))) nd
  | elimsNil {Δ f nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 14 →
      DerivesT W tr Δ (.applyElims f [] f) nd
  | elimsApp {Δ f a f' es r nd1 nd2 nd} :
      DerivesT W tr Δ (.apply f a f') nd1 →
      DerivesT W tr Δ (.applyElims f' es r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 15 →
      DerivesT W tr Δ (.applyElims f (.app a :: es) r) nd
  | elimsProjRed {Δ f f' n i g es r nd1 nd2 nd3 nd} :
      Reducible f →
      DerivesT W tr Δ (.whnf f f') nd1 →
      DerivesT W tr Δ (.project f' n i g) nd2 →
      DerivesT W tr Δ (.applyElims g es r) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 16 →
      DerivesT W tr Δ (.applyElims f (.proj n i :: es) r) nd
  | elimsProj {Δ f n i g es r nd1 nd2 nd} :
      ¬ Reducible f →
      DerivesT W tr Δ (.project f n i g) nd1 →
      DerivesT W tr Δ (.applyElims g es r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 17 →
      DerivesT W tr Δ (.applyElims f (.proj n i :: es) r) nd
  | ctorProj {Δ c us es n i d p f r nd} :
      W.decl c = some d →
      d.kind = .Constructor n p f →
      NoProj es →
      es[p.val + i]? = some (.app r) →
      tr.deps nd = ∅ →
      tr.rule nd = 18 →
      DerivesT W tr Δ (.project (.neutral (.const c us .Constructor) es) n i r) nd
  | neutralProj {Δ h es n i nd} :
      ProjStuck W h es n i →
      tr.deps nd = ∅ →
      tr.rule nd = 19 →
      DerivesT W tr Δ (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i]))) nd
  | strProj {Δ e c c' n i r nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.strCtor (.str e) c) nd1 →
      DerivesT W tr Δ (.whnf c c') nd2 →
      DerivesT W tr Δ (.project c' n i r) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 20 →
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
      tr.rule nd = 21 →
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
      tr.rule nd = 22 →
      DerivesT W tr Δ (.strList check (c :: cs) r) nd
  | strCtor {Δ e s L ol olC r nd1 nd2 nd} :
      W.node e = some (.Str s) →
      DerivesT W tr Δ (.strList false (alloc.sync.Arc.deref s).toList L) nd1 →
      W.Known W.known.string_of_list ol →
      W.Named ol [] olC →
      DerivesT W tr Δ (.apply olC L r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 23 →
      DerivesT W tr Δ (.strCtor (.str e) r) nd
  | stringIO {Δ e n τ nd} :
      W.Known W.known.string n →
      W.Named n [] τ →
      tr.deps nd = ∅ →
      tr.rule nd = 24 →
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
      tr.rule nd = 25 →
      DerivesT W tr Δ (.stringType .full (.str e) τ) nd
  | asLit {Δ v k nd1 nd} :
      DerivesT W tr Δ (.whnf v (.nat k)) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 26 →
      DerivesT W tr Δ (.asNat v k) nd
  | asZero {Δ v c us nd1 nd} :
      DerivesT W tr Δ (.whnf v (.neutral (.const c us .Constructor) [])) nd1 →
      W.known.nat_zero = some c →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 27 →
      DerivesT W tr Δ (.asNat v 0) nd
  | asSucc {Δ v c us a k nd1 nd2 nd} :
      DerivesT W tr Δ (.whnf v (.neutral (.const c us .Constructor) [.app a])) nd1 →
      W.known.nat_succ = some c →
      DerivesT W tr Δ (.asNat a k) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 28 →
      DerivesT W tr Δ (.asNat v (k + 1)) nd
  | whnfRefl {Δ v nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 29 →
      DerivesT W tr Δ (.whnf v v) nd
  | whnfStep {Δ v v' r nd1 nd2 nd} :
      DerivesT W tr Δ (.step v v') nd1 →
      DerivesT W tr Δ (.whnf v' r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 30 →
      DerivesT W tr Δ (.whnf v r) nd
  | stepLocal {Δ lid i ty value es h r nd1 nd2 nd} :
      DerivesT W tr Δ (.eval (.mk id []) value h) nd1 →
      DerivesT W tr Δ (.applyElims h es r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 31 →
      DerivesT W tr Δ (.step (.neutral (.loc lid i ty (some value)) es) r) nd
  | stepNative {Δ n us a b op x y r nd1 nd2 nd} :
      W.ClassIs n .Definition →
      W.natOp n = some op →
      W.authorized n →
      DerivesT W tr Δ (.asNat a x) nd1 →
      DerivesT W tr Δ (.asNat b y) nd2 →
      NativeResult W op x y r →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 32 →
      DerivesT W tr Δ (.step (.neutral (.const n us .Definition) [.app a, .app b]) r) nd
  | stepDelta {Δ n us es d value hints h r nd1 nd2 nd} :
      W.decl n = some d →
      d.kind = .Definition value hints →
      d.Safe →
      d.params.length = us.length →
      DerivesT W tr Δ (.eval (CEnv.root d.params us) value h) nd1 →
      DerivesT W tr Δ (.applyElims h es r) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 33 →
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
      tr.rule nd = 34 →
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
      tr.rule nd = 35 →
      DerivesT W tr Δ (.step (.neutral (.const n us c) es) r) nd
  | iotaPlain {Δ induct np m nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 36 →
      DerivesT W tr Δ (.iotaK false induct np m m) nd
  | iotaKLike {Δ induct np m c nd1 nd} :
      DerivesT W tr Δ (.kCtor induct np m c) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 37 →
      DerivesT W tr Δ (.iotaK true induct np m c) nd
  | etaSame {Δ induct m nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 38 →
      DerivesT W tr Δ (.iotaEta induct m m) nd
  | etaExpand {Δ induct m r nd1 nd} :
      ¬ IsCtorV m →
      DerivesT W tr Δ (.structEta induct m r) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 39 →
      DerivesT W tr Δ (.iotaEta induct m r) nd
  | litSame {Δ m nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 40 →
      DerivesT W tr Δ (.iotaLit m m) nd
  | litNat {Δ k c nd} :
      NatCtor W k c →
      tr.deps nd = ∅ →
      tr.rule nd = 41 →
      DerivesT W tr Δ (.iotaLit (.nat k) c) nd
  | litStr {Δ e c c' nd1 nd2 nd} :
      DerivesT W tr Δ (.strCtor (.str e) c) nd1 →
      DerivesT W tr Δ (.whnf c c') nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 42 →
      DerivesT W tr Δ (.iotaLit (.str e) c') nd
  | checkK {Δ n us pre m nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 43 →
      DerivesT W tr Δ (.iotaCheck true n us pre m) nd
  | checkPositive {Δ n us pre m E S l nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.majorPremise n us pre E) nd1 →
      DerivesT W tr Δ (.vtype .io E S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort l)) nd3 →
      l.Positive →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 44 →
      DerivesT W tr Δ (.iotaCheck false n us pre m) nd
  | checkFamily {Δ n us pre m E S l ps sc A nd1 nd2 nd3 nd4 nd5 nd} :
      DerivesT W tr Δ (.majorPremise n us pre E) nd1 →
      DerivesT W tr Δ (.vtype .io E S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort l)) nd3 →
      DerivesT W tr (Δ.rescope ps sc) (.vtype .full m A) nd4 →
      DerivesT W tr Δ (.sameFamily A E) nd5 →
      tr.deps nd = insert nd5 (insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅)))) →
      tr.rule nd = 45 →
      DerivesT W tr Δ (.iotaCheck false n us pre m) nd
  | quotNoLevel {Δ n pre m nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 46 →
      DerivesT W tr Δ (.quotCheck n [] pre m) nd
  | quotPositive {Δ n l us pre m nd} :
      l.Positive →
      tr.deps nd = ∅ →
      tr.rule nd = 47 →
      DerivesT W tr Δ (.quotCheck n (l :: us) pre m) nd
  | quotFamily {Δ n l us pre m E ps sc A nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.majorPremise n (l :: us) pre E) nd1 →
      DerivesT W tr (Δ.rescope ps sc) (.vtype .full m A) nd2 →
      DerivesT W tr Δ (.sameFamily A E) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 48 →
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
      tr.rule nd = 49 →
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
      tr.rule nd = 50 →
      DerivesT W tr Δ (.structEta induct m r) nd
  | etaNotProp {Δ ty induct us targs nd1 nd} :
      DerivesT W tr Δ (.isProp ty false) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 51 →
      DerivesT W tr Δ (.etaProp ty induct us targs) nd
  | etaProofOnly {Δ ty induct us targs nd1 nd2 nd} :
      DerivesT W tr Δ (.isProp ty true) nd1 →
      DerivesT W tr Δ (.proofOnly induct us targs) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 52 →
      DerivesT W tr Δ (.etaProp ty induct us targs) nd
  | etaFieldsDone {Δ m induct f acc nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 53 →
      DerivesT W tr Δ (.etaFields m induct f f acc acc) nd
  | etaFieldsNext {Δ m induct f fields acc p acc' r nd1 nd2 nd3 nd} :
      f < fields →
      DerivesT W tr Δ (.project m induct f p) nd1 →
      DerivesT W tr Δ (.apply acc p acc') nd2 →
      DerivesT W tr Δ (.etaFields m induct (f + 1) fields acc' r) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 54 →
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
      tr.rule nd = 55 →
      DerivesT W tr Δ (.proofOnly induct us targs) nd
  | fieldsEnd {Δ T P nd1 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      ¬ IsPi P →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 56 →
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
      tr.rule nd = 57 →
      DerivesT W tr Δ (.fieldsProofs T) nd
  | instNil {Δ T nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 58 →
      DerivesT W tr Δ (.instMany T [] T) nd
  | instCons {Δ T P a args T' R nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.inst P a T') nd2 →
      DerivesT W tr Δ (.instMany T' args R) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 59 →
      DerivesT W tr Δ (.instMany T (a :: args) R) nd
  | majorPremise {Δ n us pre T T' P D nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr Δ (.constType n us T) nd1 →
      DerivesT W tr Δ (.instMany T pre T') nd2 →
      DerivesT W tr Δ (.whnf T' P) nd3 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd4 →
      tr.deps nd = insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))) →
      tr.rule nd = 60 →
      DerivesT W tr Δ (.majorPremise n us pre D) nd
  | sameFamily {Δ A E n ls ca aes ce ees aa ea nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf A (.neutral (.const n ls ca) aes)) nd1 →
      DerivesT W tr Δ (.whnf E (.neutral (.const n ls ce) ees)) nd2 →
      appArgs aes = some aa →
      appArgs ees = some ea →
      aa.length = ea.length →
      DerivesT W tr Δ (.convArgs aa ea) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 61 →
      DerivesT W tr Δ (.sameFamily A E) nd
  | convArgsNil {Δ nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 62 →
      DerivesT W tr Δ (.convArgs [] []) nd
  | convArgsCons {Δ x xs y ys dir nd1 nd2 nd3 nd} :
      (dir = true → DerivesT W tr Δ (.conv x y) nd1) →
      (dir = false → DerivesT W tr Δ (.conv y x) nd2) →
      DerivesT W tr Δ (.convArgs xs ys) nd3 →
      tr.deps nd = insert nd3 (((∅) ∪ Trace.opt (dir = true) nd1) ∪ Trace.opt (dir = false) nd2) →
      tr.rule nd = 63 →
      DerivesT W tr Δ (.convArgs (x :: xs) (y :: ys)) nd
  | convRefl {Δ x nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 64 →
      DerivesT W tr Δ (.conv x x) nd
  | convClosure {Δ x y nd} :
      SameClosure W x y →
      tr.deps nd = ∅ →
      tr.rule nd = 65 →
      DerivesT W tr Δ (.conv x y) nd
  | convStr {Δ a b s nd} :
      W.node a = some (.Str s) →
      W.node b = some (.Str s) →
      tr.deps nd = ∅ →
      tr.rule nd = 66 →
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
      tr.rule nd = 67 →
      DerivesT W tr Δ (.conv (.lam d1 σ1 b1) (.lam d2 σ2 b2)) nd
  | bodiesLam {Δ x y v bx by' nd} :
      IsLam bx →
      IsLam by' →
      tr.deps nd = ∅ →
      tr.rule nd = 68 →
      DerivesT W tr Δ (.lamBodies x y v bx by') nd
  | bodiesTyped {Δ d1 σ1 b1 d2 σ2 b2 v bx by' ps sc tx ty dir nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr (Δ.rescope ps sc) (.infer .full (σ1.push v) b1 tx) nd1 →
      DerivesT W tr (Δ.rescope ps sc) (.infer .full (σ2.push v) b2 ty) nd2 →
      (dir = true → DerivesT W tr Δ (.conv tx ty) nd3) →
      (dir = false → DerivesT W tr Δ (.conv ty tx) nd4) →
      tr.deps nd = ((insert nd2 (insert nd1 ∅)) ∪ Trace.opt (dir = true) nd3) ∪ Trace.opt (dir = false) nd4 →
      tr.rule nd = 69 →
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
      tr.rule nd = 70 →
      DerivesT W tr Δ (.conv x y) nd
  | convNatSucc {Δ x y px py nd1 nd} :
      natPred W x = some px →
      natPred W y = some py →
      DerivesT W tr Δ (.conv px py) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 71 →
      DerivesT W tr Δ (.conv x y) nd
  | convNatZero {Δ x y nd} :
      NatZero W x →
      NatZero W y →
      tr.deps nd = ∅ →
      tr.rule nd = 72 →
      DerivesT W tr Δ (.conv x y) nd
  | convSpines {Δ hx ex hy ey nd1 nd} :
      SameHead hx hy →
      DerivesT W tr Δ (.spines hx ex ey) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 73 →
      DerivesT W tr Δ (.conv (.neutral hx ex) (.neutral hy ey)) nd
  | convStepL {Δ x x' y nd1 nd2 nd} :
      DerivesT W tr Δ (.step x x') nd1 →
      DerivesT W tr Δ (.conv x' y) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 74 →
      DerivesT W tr Δ (.conv x y) nd
  | convStepR {Δ x y y' nd1 nd2 nd} :
      DerivesT W tr Δ (.step y y') nd1 →
      DerivesT W tr Δ (.conv x y') nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 75 →
      DerivesT W tr Δ (.conv x y) nd
  | convCong {Δ x y nd1 nd} :
      DerivesT W tr Δ (.cong x y) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 76 →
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
      tr.rule nd = 77 →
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
      tr.rule nd = 78 →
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
      tr.rule nd = 79 →
      DerivesT W tr Δ (.conv (.neutral h es) (.lam d σ b)) nd
  | convNatL {Δ k c h es nd1 nd} :
      NatCtor W k c →
      DerivesT W tr Δ (.conv c (.neutral h es)) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 80 →
      DerivesT W tr Δ (.conv (.nat k) (.neutral h es)) nd
  | convNatR {Δ k c h es nd1 nd} :
      NatCtor W k c →
      DerivesT W tr Δ (.conv (.neutral h es) c) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 81 →
      DerivesT W tr Δ (.conv (.neutral h es) (.nat k)) nd
  | convStrL {Δ e c c' h es nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.strCtor (.str e) c) nd1 →
      DerivesT W tr Δ (.whnf c c') nd2 →
      DerivesT W tr Δ (.conv c' (.neutral h es)) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 82 →
      DerivesT W tr Δ (.conv (.str e) (.neutral h es)) nd
  | convStrR {Δ e c c' h es nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.strCtor (.str e) c) nd1 →
      DerivesT W tr Δ (.whnf c c') nd2 →
      DerivesT W tr Δ (.conv (.neutral h es) c') nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 83 →
      DerivesT W tr Δ (.conv (.neutral h es) (.str e)) nd
  | convStructEta {Δ x y nd1 nd} :
      DerivesT W tr Δ (.etaConv x y) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 84 →
      DerivesT W tr Δ (.conv x y) nd
  | convStructEtaR {Δ x y nd1 nd} :
      DerivesT W tr Δ (.etaConv y x) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 85 →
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
      tr.rule nd = 86 →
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
      tr.rule nd = 87 →
      DerivesT W tr Δ (.etaConv x (.neutral (.const c cus .Constructor) yes)) nd
  | etaConvNil {Δ x induct f nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 88 →
      DerivesT W tr Δ (.etaConvFields x induct f []) nd
  | etaConvCons {Δ x induct f a args p dir nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr Δ (.project x induct f p) nd1 →
      (dir = true → DerivesT W tr Δ (.conv p a) nd2) →
      (dir = false → DerivesT W tr Δ (.conv a p) nd3) →
      DerivesT W tr Δ (.etaConvFields x induct (f + 1) args) nd4 →
      tr.deps nd = insert nd4 (((insert nd1 ∅) ∪ Trace.opt (dir = true) nd2) ∪ Trace.opt (dir = false) nd3) →
      tr.rule nd = 89 →
      DerivesT W tr Δ (.etaConvFields x induct f (a :: args)) nd
  | congConv {Δ x y nd1 nd} :
      DerivesT W tr Δ (.conv x y) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 90 →
      DerivesT W tr Δ (.cong x y) nd
  | congClosure {Δ x y nd} :
      SameClosure W x y →
      tr.deps nd = ∅ →
      tr.rule nd = 91 →
      DerivesT W tr Δ (.cong x y) nd
  | congNeutral {Δ hx ex hy ey nd1 nd} :
      SameHead hx hy →
      DerivesT W tr Δ (.congElims ex ey) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 92 →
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
      tr.rule nd = 93 →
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
      tr.rule nd = 94 →
      DerivesT W tr Δ (.cong (.pi d1 σ1 b1) (.pi d2 σ2 b2)) nd
  | congElimsNil {Δ nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 95 →
      DerivesT W tr Δ (.congElims [] []) nd
  | congElimsApp {Δ a b xs ys dir nd1 nd2 nd3 nd} :
      (dir = true → DerivesT W tr Δ (.cong a b) nd1) →
      (dir = false → DerivesT W tr Δ (.cong b a) nd2) →
      DerivesT W tr Δ (.congElims xs ys) nd3 →
      tr.deps nd = insert nd3 (((∅) ∪ Trace.opt (dir = true) nd1) ∪ Trace.opt (dir = false) nd2) →
      tr.rule nd = 96 →
      DerivesT W tr Δ (.congElims (.app a :: xs) (.app b :: ys)) nd
  | congElimsProj {Δ n i xs ys nd1 nd} :
      DerivesT W tr Δ (.congElims xs ys) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 97 →
      DerivesT W tr Δ (.congElims (.proj n i :: xs) (.proj n i :: ys)) nd
  | spinesNil {Δ h nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 98 →
      DerivesT W tr Δ (.spines h [] []) nd
  | spinesApp {Δ h xs ys a b dir nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.spines h xs ys) nd1 →
      (dir = true → DerivesT W tr Δ (.conv a b) nd2) →
      (dir = false → DerivesT W tr Δ (.conv b a) nd3) →
      tr.deps nd = ((insert nd1 ∅) ∪ Trace.opt (dir = true) nd2) ∪ Trace.opt (dir = false) nd3 →
      tr.rule nd = 99 →
      DerivesT W tr Δ (.spines h (xs ++ [.app a]) (ys ++ [.app b])) nd
  | spinesProj {Δ h xs ys n i nd1 nd} :
      DerivesT W tr Δ (.spines h xs ys) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 100 →
      DerivesT W tr Δ (.spines h (xs ++ [.proj n i]) (ys ++ [.proj n i])) nd
  | spinesProof {Δ n us c xs ys a b nd1 nd2 nd} :
      DerivesT W tr Δ (.spines (.const n us c) xs ys) nd1 →
      xs.length < 64 →
      NoProj xs →
      DerivesT W tr Δ (.sigArg n xs.length) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 101 →
      DerivesT W tr Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b])) nd
  | spinesAbsent {Δ n us c xs ys a b nd1 nd} :
      DerivesT W tr Δ (.spines (.const n us c) xs ys) nd1 →
      xs.length < 64 →
      NoProj xs →
      AbsentArg W n xs.length →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 102 →
      DerivesT W tr Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b])) nd
  | sigArg {Δ n k d T nd1 nd2 nd} :
      W.decl n = some d →
      DerivesT W tr Δ (.constType n (paramLevels d.params) T) nd1 →
      DerivesT W tr Δ (.teleArg T 0 k) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 103 →
      DerivesT W tr Δ (.sigArg n k) nd
  | teleHere {Δ T k P D u nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.dom P D) nd2 →
      DerivesT W tr Δ (.level D u) nd3 →
      u = Lvl.zero →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 104 →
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
      tr.rule nd = 105 →
      DerivesT W tr Δ (.teleArg T j k) nd
  | domLam {Δ d σ b D nd1 nd} :
      DerivesT W tr Δ (.eval σ d D) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 106 →
      DerivesT W tr Δ (.dom (.lam d σ b) D) nd
  | domPi {Δ d σ b D nd1 nd} :
      DerivesT W tr Δ (.eval σ d D) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 107 →
      DerivesT W tr Δ (.dom (.pi d σ b) D) nd
  | domLamType {Δ d σ b nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 108 →
      DerivesT W tr Δ (.dom (.lamType d σ b) d) nd
  | constType {Δ n us d T nd1 nd} :
      W.decl n = some d →
      d.params.length = us.length →
      DerivesT W tr Δ (.eval (CEnv.root d.params us) d.ty T) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 109 →
      DerivesT W tr Δ (.constType n us T) nd
  | headRigid {Δ g k ty nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 110 →
      DerivesT W tr Δ (.headTy g (.rigid k ty) ty) nd
  | headLoc {Δ g id i ty v nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 111 →
      DerivesT W tr Δ (.headTy g (.loc id i ty v) ty) nd
  | headConst {Δ g n us c d τ nd1 nd} :
      W.decl n = some d →
      d.params.length = us.length →
      (g = .full → d.Safe ∧ ∀ u ∈ us, Δ.Allows u) →
      DerivesT W tr Δ (.constType n us τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 112 →
      DerivesT W tr Δ (.headTy g (.const n us c) τ) nd
  | inferBound {Δ g σ e i a τ nd1 nd} :
      W.node e = some (.Bound i) →
      σ.cell i.val = some a →
      DerivesT W tr Δ (.vtype g a τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 113 →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferFree {Δ g σ e i l τ nd1 nd} :
      W.node e = some (.Free i) →
      Δ.locals i.val = some l →
      DerivesT W tr Δ (.vtype .io (l.code i.val) τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 114 →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferSort {Δ g σ e j u τ nd} :
      W.node e = some (.Sort j) →
      W.level j = some u →
      (g = .full → Δ.Allows (u.under σ)) →
      τ = .sort (u.under σ).succ →
      tr.deps nd = ∅ →
      tr.rule nd = 115 →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferConst {Δ g σ e n us ls c τ nd1 nd} :
      W.node e = some (.Const n us) →
      W.args us = some ls →
      DerivesT W tr Δ (.headTy g (.const n (ls.map (·.under σ)) c) τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 116 →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferNat {Δ g σ e b n τ nd} :
      W.node e = some (.Nat b) →
      W.Known W.known.nat n →
      W.Named n [] τ →
      tr.deps nd = ∅ →
      tr.rule nd = 117 →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | inferStr {Δ g σ e s τ nd1 nd} :
      W.node e = some (.Str s) →
      DerivesT W tr Δ (.stringType g (.str e) τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 118 →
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
      tr.rule nd = 119 →
      DerivesT W tr Δ (.infer .io σ e τ) nd
  | appIOAvoids {Δ σ e f a T P τ nd1 nd2 nd3 nd} :
      W.node e = some (.App f a) →
      DerivesT W tr Δ (.infer .io σ f T) nd1 →
      DerivesT W tr Δ (.whnf T P) nd2 →
      IsPi P →
      PiAvoids W P →
      DerivesT W tr Δ (.inst P .unused τ) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 120 →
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
      tr.rule nd = 121 →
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
      tr.rule nd = 122 →
      DerivesT W tr Δ (.infer .full σ e τ) nd
  | lamIO {Δ σ σ' e dom body d nd1 nd} :
      W.node e = some (.Lam dom body) →
      DerivesT W tr Δ (.eval σ dom d) nd1 →
      Agree W e σ σ' →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 123 →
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
      tr.rule nd = 124 →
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
      tr.rule nd = 125 →
      DerivesT W tr Δ (.infer g σ e (.sort (u1.imax u2))) nd
  | letIO {Δ σ e t v b x τ nd1 nd2 nd} :
      W.node e = some (.Let t v b) →
      DerivesT W tr Δ (.eval σ v x) nd1 →
      DerivesT W tr Δ (.infer .io (σ.push x) b τ) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 126 →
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
      tr.rule nd = 127 →
      DerivesT W tr Δ (.infer .full σ e τ) nd
  | inferProj {Δ g σ e n i s st sv τ nd1 nd2 nd3 nd} :
      W.node e = some (.Proj n i s) →
      DerivesT W tr Δ (.infer g σ s st) nd1 →
      DerivesT W tr Δ (.eval σ s sv) nd2 →
      DerivesT W tr Δ (.projType g sv st n i.val τ) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 128 →
      DerivesT W tr Δ (.infer g σ e τ) nd
  | ioOfFull {Δ σ e τ ps sc nd1 nd} :
      DerivesT W tr (Δ.rescope ps sc) (.infer .full σ e τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 129 →
      DerivesT W tr Δ (.infer .io σ e τ) nd
  | vSortIO {Δ u nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 130 →
      DerivesT W tr Δ (.vtype .io (.sort u) (.sort u.succ)) nd
  | vSortFull {Δ u nd} :
      Δ.Allows u →
      tr.deps nd = ∅ →
      tr.rule nd = 131 →
      DerivesT W tr Δ (.vtype .full (.sort u) (.sort u.succ)) nd
  | vNat {Δ g k n τ nd} :
      W.Known W.known.nat n →
      W.Named n [] τ →
      tr.deps nd = ∅ →
      tr.rule nd = 132 →
      DerivesT W tr Δ (.vtype g (.nat k) τ) nd
  | vStr {Δ g e τ nd1 nd} :
      DerivesT W tr Δ (.stringType g (.str e) τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 133 →
      DerivesT W tr Δ (.vtype g (.str e) τ) nd
  | vLamIO {Δ d σ b D nd1 nd} :
      DerivesT W tr Δ (.dom (.lam d σ b) D) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 134 →
      DerivesT W tr Δ (.vtype .io (.lam d σ b) (.lamType D σ b)) nd
  | vLamFull {Δ d σ b dt u D k bt nd1 nd2 nd3 nd4 nd} :
      DerivesT W tr Δ (.infer .full σ d dt) nd1 →
      DerivesT W tr Δ (.whnf dt (.sort u)) nd2 →
      DerivesT W tr Δ (.dom (.lam d σ b) D) nd3 →
      σ.Below k →
      D.Below k →
      DerivesT W tr Δ (.infer .full (σ.push (.rigidVar k D)) b bt) nd4 →
      tr.deps nd = insert nd4 (insert nd3 (insert nd2 (insert nd1 ∅))) →
      tr.rule nd = 135 →
      DerivesT W tr Δ (.vtype .full (.lam d σ b) (.lamType D σ b)) nd
  | vPiIO {Δ v u nd1 nd} :
      IsPi v →
      DerivesT W tr Δ (.level v u) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 136 →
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
      tr.rule nd = 137 →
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
      tr.rule nd = 138 →
      DerivesT W tr Δ (.vtype .full (.lamType d σ b) (.sort (u1.imax u2))) nd
  | vNeutral {Δ g h es T τ nd1 nd2 nd} :
      DerivesT W tr Δ (.headTy g h T) nd1 →
      DerivesT W tr Δ (.spine g (.neutral h []) T es τ) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 139 →
      DerivesT W tr Δ (.vtype g (.neutral h es) τ) nd
  | vtypeVariant {Δ g c c' τ nd1 nd} :
      TagVariant W.ClassFits c c' →
      DerivesT W tr Δ (.vtype g c' τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 140 →
      DerivesT W tr Δ (.vtype g c τ) nd
  | spineNil {Δ g c T nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 141 →
      DerivesT W tr Δ (.spine g c T [] T) nd
  | spineAppIO {Δ c T P a T' es τ nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      DerivesT W tr Δ (.inst P a T') nd2 →
      DerivesT W tr Δ (.spine .io (c.snoc (.app a)) T' es τ) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 142 →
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
      tr.rule nd = 143 →
      DerivesT W tr Δ (.spine .full c T (.app a :: es) τ) nd
  | spineProj {Δ g c T n i T' es τ nd1 nd2 nd} :
      DerivesT W tr Δ (.projType g c T n i T') nd1 →
      DerivesT W tr Δ (.spine g (c.snoc (.proj n i)) T' es τ) nd2 →
      tr.deps nd = insert nd2 (insert nd1 ∅) →
      tr.rule nd = 144 →
      DerivesT W tr Δ (.spine g c T (.proj n i :: es) τ) nd
  | instPi {Δ d σ b a τ nd1 nd} :
      DerivesT W tr Δ (.eval (σ.push a) b τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 145 →
      DerivesT W tr Δ (.inst (.pi d σ b) a τ) nd
  | instLamType {Δ d σ b a τ nd1 nd} :
      DerivesT W tr Δ (.infer .io (σ.push a) b τ) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 146 →
      DerivesT W tr Δ (.inst (.lamType d σ b) a τ) nd
  | levelSort {Δ T u nd1 nd} :
      DerivesT W tr Δ (.whnf T (.sort u)) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 147 →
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
      tr.rule nd = 148 →
      DerivesT W tr Δ (.level T (u1.imax u2)) nd
  | levelNeutral {Δ T h es S u nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T (.neutral h es)) nd1 →
      DerivesT W tr Δ (.vtype .io (.neutral h es) S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort u)) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 149 →
      DerivesT W tr Δ (.level T u) nd
  | propSort {Δ T u nd1 nd} :
      DerivesT W tr Δ (.whnf T (.sort u)) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 150 →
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
      tr.rule nd = 151 →
      DerivesT W tr Δ (.isProp T b) nd
  | propYes {Δ T h es S l nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T (.neutral h es)) nd1 →
      DerivesT W tr Δ (.vtype .io (.neutral h es) S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort l)) nd3 →
      l = Lvl.zero →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 152 →
      DerivesT W tr Δ (.isProp T true) nd
  | propNo {Δ T h es S l nd1 nd2 nd3 nd} :
      DerivesT W tr Δ (.whnf T (.neutral h es)) nd1 →
      DerivesT W tr Δ (.vtype .io (.neutral h es) S) nd2 →
      DerivesT W tr Δ (.whnf S (.sort l)) nd3 →
      l ≠ Lvl.zero →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 153 →
      DerivesT W tr Δ (.isProp T false) nd
  | guardData {Δ D nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 154 →
      DerivesT W tr Δ (.propGuard false D) nd
  | guardProp {Δ D nd1 nd} :
      DerivesT W tr Δ (.isProp D true) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 155 →
      DerivesT W tr Δ (.propGuard true D) nd
  | projPropIO {Δ st nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 156 →
      DerivesT W tr Δ (.projProp .io st false) nd
  | projPropFull {Δ st b nd1 nd} :
      DerivesT W tr Δ (.isProp st b) nd1 →
      tr.deps nd = insert nd1 ∅ →
      tr.rule nd = 157 →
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
      tr.rule nd = 158 →
      DerivesT W tr Δ (.projType g s st n i τ) nd
  | projFieldsDone {Δ s n prop i T nd} :
      tr.deps nd = ∅ →
      tr.rule nd = 159 →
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
      tr.rule nd = 160 →
      DerivesT W tr Δ (.projFields s n prop f i T R) nd
  | projFieldsAvoids {Δ s n prop f i T P T' R nd1 nd2 nd3 nd} :
      f < i →
      DerivesT W tr Δ (.whnf T P) nd1 →
      IsPi P →
      PiAvoids W P →
      DerivesT W tr Δ (.inst P .unused T') nd2 →
      DerivesT W tr Δ (.projFields s n prop (f + 1) i T' R) nd3 →
      tr.deps nd = insert nd3 (insert nd2 (insert nd1 ∅)) →
      tr.rule nd = 161 →
      DerivesT W tr Δ (.projFields s n prop f i T R) nd

/-- A recorded derivation is a derivation. -/
theorem DerivesT.derives {W : World} {T : Trace} {Δ f n} (h : DerivesT W T Δ f n) : Derives W Δ f := by
  induction h with
  | bound h0 h1 _ _ => exact .bound h0 h1
  | free h0 h1 _ _ => exact .free h0 h1
  | sort h0 h1 h2 _ _ => exact .sort h0 h1 h2
  | const h0 h1 h2 h3 _ _ => exact .const h0 h1 h2 h3
  | nat h0 h1 _ _ => exact .nat h0 h1
  | str h0 _ _ => exact .str h0
  | lam h0 h1 _ _ => exact .lam h0 h1
  | pi h0 h1 _ _ => exact .pi h0 h1
  | app h0 h1 h2 h3 _ _ ih1 ih2 ih3 => exact .app h0 ih1 ih2 ih3
  | letE h0 h1 h2 _ _ ih1 ih2 => exact .letE h0 ih1 ih2
  | proj h0 h1 h2 _ _ ih1 ih2 => exact .proj h0 ih1 ih2
  | beta h0 _ _ ih0 => exact .beta ih0
  | succLit h0 _ _ => exact .succLit h0
  | neutralApp h0 _ _ => exact .neutralApp h0
  | elimsNil _ _ => exact .elimsNil 
  | elimsApp h0 h1 _ _ ih0 ih1 => exact .elimsApp ih0 ih1
  | elimsProjRed h0 h1 h2 h3 _ _ ih1 ih2 ih3 => exact .elimsProjRed h0 ih1 ih2 ih3
  | elimsProj h0 h1 h2 _ _ ih1 ih2 => exact .elimsProj h0 ih1 ih2
  | ctorProj h0 h1 h2 h3 _ _ => exact .ctorProj h0 h1 h2 h3
  | neutralProj h0 _ _ => exact .neutralProj h0
  | strProj h0 h1 h2 _ _ ih0 ih1 ih2 => exact .strProj ih0 ih1 ih2
  | strNil h0 h1 h2 h3 h4 h5 h6 h7 h8 _ _ ih7 ih8 => exact .strNil h0 h1 h2 h3 h4 h5 h6 ih7 ih8
  | strCons h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ _ ih0 ih7 ih8 ih9 ih10 ih11 => exact .strCons ih0 h1 h2 h3 h4 h5 h6 ih7 ih8 ih9 ih10 ih11
  | strCtor h0 h1 h2 h3 h4 _ _ ih1 ih4 => exact .strCtor h0 ih1 h2 h3 ih4
  | stringIO h0 h1 _ _ => exact .stringIO h0 h1
  | stringFull h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ ih3 ih6 ih7 ih8 ih9 => exact .stringFull h0 h1 h2 ih3 h4 h5 ih6 ih7 ih8 ih9 h10
  | asLit h0 _ _ ih0 => exact .asLit ih0
  | asZero h0 h1 _ _ ih0 => exact .asZero ih0 h1
  | asSucc h0 h1 h2 _ _ ih0 ih2 => exact .asSucc ih0 h1 ih2
  | whnfRefl _ _ => exact .whnfRefl 
  | whnfStep h0 h1 _ _ ih0 ih1 => exact .whnfStep ih0 ih1
  | stepLocal h0 h1 _ _ ih0 ih1 => exact .stepLocal ih0 ih1
  | stepNative h0 h1 h2 h3 h4 h5 _ _ ih3 ih4 => exact .stepNative h0 h1 h2 ih3 ih4 h5
  | stepDelta h0 h1 h2 h3 h4 h5 _ _ ih4 ih5 => exact .stepDelta h0 h1 h2 h3 ih4 ih5
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 _ _ ih4 ih5 ih6 ih7 ih14 ih15 ih16 ih17 => exact .stepIota h0 h1 h2 h3 ih4 ih5 ih6 ih7 h8 h9 h10 h11 h12 h13 ih14 ih15 ih16 ih17
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 _ _ ih3 ih4 ih6 ih7 ih8 => exact .stepQuot h0 h1 h2 ih3 ih4 h5 ih6 ih7 ih8
  | iotaPlain _ _ => exact .iotaPlain 
  | iotaKLike h0 _ _ ih0 => exact .iotaKLike ih0
  | etaSame _ _ => exact .etaSame 
  | etaExpand h0 h1 _ _ ih1 => exact .etaExpand h0 ih1
  | litSame _ _ => exact .litSame 
  | litNat h0 _ _ => exact .litNat h0
  | litStr h0 h1 _ _ ih0 ih1 => exact .litStr ih0 ih1
  | checkK _ _ => exact .checkK 
  | checkPositive h0 h1 h2 h3 _ _ ih0 ih1 ih2 => exact .checkPositive ih0 ih1 ih2 h3
  | checkFamily h0 h1 h2 h3 h4 _ _ ih0 ih1 ih2 ih3 ih4 => exact .checkFamily ih0 ih1 ih2 ih3 ih4
  | quotNoLevel _ _ => exact .quotNoLevel 
  | quotPositive h0 _ _ => exact .quotPositive h0
  | quotFamily h0 h1 h2 _ _ ih0 ih1 ih2 => exact .quotFamily ih0 ih1 ih2
  | kCtor h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ _ ih0 ih1 ih9 ih10 ih11 ih12 => exact .kCtor ih0 ih1 h2 h3 h4 h5 h6 h7 h8 ih9 ih10 ih11 ih12
  | structEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ _ ih2 ih3 ih5 ih13 ih14 => exact .structEta h0 h1 ih2 ih3 h4 ih5 h6 h7 h8 h9 h10 h11 h12 ih13 ih14
  | etaNotProp h0 _ _ ih0 => exact .etaNotProp ih0
  | etaProofOnly h0 h1 _ _ ih0 ih1 => exact .etaProofOnly ih0 ih1
  | etaFieldsDone _ _ => exact .etaFieldsDone 
  | etaFieldsNext h0 h1 h2 h3 _ _ ih1 ih2 ih3 => exact .etaFieldsNext h0 ih1 ih2 ih3
  | proofOnly h0 h1 h2 h3 h4 h5 h6 _ _ ih4 ih5 ih6 => exact .proofOnly h0 h1 h2 h3 ih4 ih5 ih6
  | fieldsEnd h0 h1 _ _ ih0 => exact .fieldsEnd ih0 h1
  | fieldsNext h0 h1 h2 h3 h4 h5 h6 h7 _ _ ih0 ih2 ih3 ih6 ih7 => exact .fieldsNext ih0 h1 ih2 ih3 h4 h5 ih6 ih7
  | instNil _ _ => exact .instNil 
  | instCons h0 h1 h2 h3 _ _ ih0 ih2 ih3 => exact .instCons ih0 h1 ih2 ih3
  | majorPremise h0 h1 h2 h3 h4 _ _ ih0 ih1 ih2 ih4 => exact .majorPremise ih0 ih1 ih2 h3 ih4
  | sameFamily h0 h1 h2 h3 h4 h5 _ _ ih0 ih1 ih5 => exact .sameFamily ih0 ih1 h2 h3 h4 ih5
  | convArgsNil _ _ => exact .convArgsNil 
  | convArgsCons h0 h1 h2 _ _ ih0 ih1 ih2 => exact .convArgsCons ih0 ih1 ih2
  | convRefl _ _ => exact .convRefl 
  | convClosure h0 _ _ => exact .convClosure h0
  | convStr h0 h1 _ _ => exact .convStr h0 h1
  | convLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ _ ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 ih12 => exact .convLam ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11 ih12
  | bodiesLam h0 h1 _ _ => exact .bodiesLam h0 h1
  | bodiesTyped h0 h1 h2 h3 _ _ ih0 ih1 ih2 ih3 => exact .bodiesTyped ih0 ih1 ih2 ih3
  | convPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih2 ih3 ih4 ih5 ih10 ih11 ih12 ih13 => exact .convPi h0 h1 ih2 ih3 ih4 ih5 h6 h7 h8 h9 ih10 ih11 ih12 ih13
  | convNatSucc h0 h1 h2 _ _ ih2 => exact .convNatSucc h0 h1 ih2
  | convNatZero h0 h1 _ _ => exact .convNatZero h0 h1
  | convSpines h0 h1 _ _ ih1 => exact .convSpines h0 ih1
  | convStepL h0 h1 _ _ ih0 ih1 => exact .convStepL ih0 ih1
  | convStepR h0 h1 _ _ ih0 ih1 => exact .convStepR ih0 ih1
  | convCong h0 _ _ ih0 => exact .convCong ih0
  | convProof h0 h1 h2 h3 h4 h5 h6 _ _ ih2 ih3 ih4 ih5 ih6 => exact .convProof h0 h1 ih2 ih3 ih4 ih5 ih6
  | convEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 _ _ ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 => exact .convEta ih0 ih1 h2 ih3 ih4 ih5 ih6 h7 h8 h9 h10 h11 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19
  | convEtaR h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 _ _ ih0 ih1 ih3 ih4 ih5 ih6 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19 => exact .convEtaR ih0 ih1 h2 ih3 ih4 ih5 ih6 h7 h8 h9 h10 h11 ih12 ih13 ih14 ih15 ih16 ih17 ih18 ih19
  | convNatL h0 h1 _ _ ih1 => exact .convNatL h0 ih1
  | convNatR h0 h1 _ _ ih1 => exact .convNatR h0 ih1
  | convStrL h0 h1 h2 _ _ ih0 ih1 ih2 => exact .convStrL ih0 ih1 ih2
  | convStrR h0 h1 h2 _ _ ih0 ih1 ih2 => exact .convStrR ih0 ih1 ih2
  | convStructEta h0 _ _ ih0 => exact .convStructEta ih0
  | convStructEtaR h0 _ _ ih0 => exact .convStructEtaR ih0
  | convUnit h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ _ ih2 ih3 ih10 ih11 ih12 => exact .convUnit h0 h1 ih2 ih3 h4 h5 h6 h7 h8 h9 ih10 ih11 ih12
  | etaConv h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ ih6 ih7 ih8 ih9 ih10 => exact .etaConv h0 h1 h2 h3 h4 h5 ih6 ih7 ih8 ih9 ih10
  | etaConvNil _ _ => exact .etaConvNil 
  | etaConvCons h0 h1 h2 h3 _ _ ih0 ih1 ih2 ih3 => exact .etaConvCons ih0 ih1 ih2 ih3
  | congConv h0 _ _ ih0 => exact .congConv ih0
  | congClosure h0 _ _ => exact .congClosure h0
  | congNeutral h0 h1 _ _ ih1 => exact .congNeutral h0 ih1
  | congLam h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ _ ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 => exact .congLam ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11
  | congPi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ _ ih0 ih1 ih2 ih3 ih8 ih9 ih10 ih11 => exact .congPi ih0 ih1 ih2 ih3 h4 h5 h6 h7 ih8 ih9 ih10 ih11
  | congElimsNil _ _ => exact .congElimsNil 
  | congElimsApp h0 h1 h2 _ _ ih0 ih1 ih2 => exact .congElimsApp ih0 ih1 ih2
  | congElimsProj h0 _ _ ih0 => exact .congElimsProj ih0
  | spinesNil _ _ => exact .spinesNil 
  | spinesApp h0 h1 h2 _ _ ih0 ih1 ih2 => exact .spinesApp ih0 ih1 ih2
  | spinesProj h0 _ _ ih0 => exact .spinesProj ih0
  | spinesProof h0 h1 h2 h3 _ _ ih0 ih3 => exact .spinesProof ih0 h1 h2 ih3
  | spinesAbsent h0 h1 h2 h3 _ _ ih0 => exact .spinesAbsent ih0 h1 h2 h3
  | sigArg h0 h1 h2 _ _ ih1 ih2 => exact .sigArg h0 ih1 ih2
  | teleHere h0 h1 h2 h3 h4 _ _ ih0 ih2 ih3 => exact .teleHere ih0 h1 ih2 ih3 h4
  | teleNext h0 h1 h2 h3 h4 h5 h6 _ _ ih0 ih2 ih5 ih6 => exact .teleNext ih0 h1 ih2 h3 h4 ih5 ih6
  | domLam h0 _ _ ih0 => exact .domLam ih0
  | domPi h0 _ _ ih0 => exact .domPi ih0
  | domLamType _ _ => exact .domLamType 
  | constType h0 h1 h2 _ _ ih2 => exact .constType h0 h1 ih2
  | headRigid _ _ => exact .headRigid 
  | headLoc _ _ => exact .headLoc 
  | headConst h0 h1 h2 h3 _ _ ih3 => exact .headConst h0 h1 h2 ih3
  | inferBound h0 h1 h2 _ _ ih2 => exact .inferBound h0 h1 ih2
  | inferFree h0 h1 h2 _ _ ih2 => exact .inferFree h0 h1 ih2
  | inferSort h0 h1 h2 h3 _ _ => exact .inferSort h0 h1 h2 h3
  | inferConst h0 h1 h2 _ _ ih2 => exact .inferConst h0 h1 ih2
  | inferNat h0 h1 h2 _ _ => exact .inferNat h0 h1 h2
  | inferStr h0 h1 _ _ ih1 => exact .inferStr h0 ih1
  | appIOUses h0 h1 h2 h3 h4 h5 h6 _ _ ih1 ih2 ih5 ih6 => exact .appIOUses h0 ih1 ih2 h3 h4 ih5 ih6
  | appIOAvoids h0 h1 h2 h3 h4 h5 _ _ ih1 ih2 ih5 => exact .appIOAvoids h0 ih1 ih2 h3 h4 ih5
  | appFullUses h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ ih1 ih2 ih4 ih5 ih6 ih7 ih9 ih10 => exact .appFullUses h0 ih1 ih2 h3 ih4 ih5 ih6 ih7 h8 ih9 ih10
  | appFullAvoids h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 _ _ ih1 ih2 ih4 ih5 ih6 ih7 ih9 => exact .appFullAvoids h0 ih1 ih2 h3 ih4 ih5 ih6 ih7 h8 ih9
  | lamIO h0 h1 h2 _ _ ih1 => exact .lamIO h0 ih1 h2
  | lamFull h0 h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 ih3 ih6 => exact .lamFull h0 ih1 ih2 ih3 h4 h5 ih6 h7
  | inferPi h0 h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 ih3 ih6 ih7 => exact .inferPi h0 ih1 ih2 ih3 h4 h5 ih6 ih7
  | letIO h0 h1 h2 _ _ ih1 ih2 => exact .letIO h0 ih1 ih2
  | letFull h0 h1 h2 h3 h4 h5 h6 h7 h8 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact .letFull h0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | inferProj h0 h1 h2 h3 _ _ ih1 ih2 ih3 => exact .inferProj h0 ih1 ih2 ih3
  | ioOfFull h0 _ _ ih0 => exact .ioOfFull ih0
  | vSortIO _ _ => exact .vSortIO 
  | vSortFull h0 _ _ => exact .vSortFull h0
  | vNat h0 h1 _ _ => exact .vNat h0 h1
  | vStr h0 _ _ ih0 => exact .vStr ih0
  | vLamIO h0 _ _ ih0 => exact .vLamIO ih0
  | vLamFull h0 h1 h2 h3 h4 h5 _ _ ih0 ih1 ih2 ih5 => exact .vLamFull ih0 ih1 ih2 h3 h4 ih5
  | vPiIO h0 h1 _ _ ih1 => exact .vPiIO h0 ih1
  | vPiFull h0 h1 h2 h3 h4 h5 h6 _ _ ih0 ih1 ih2 ih5 ih6 => exact .vPiFull ih0 ih1 ih2 h3 h4 ih5 ih6
  | vLamTypeFull h0 h1 h2 h3 h4 h5 h6 _ _ ih0 ih1 ih4 ih5 ih6 => exact .vLamTypeFull ih0 ih1 h2 h3 ih4 ih5 ih6
  | vNeutral h0 h1 _ _ ih0 ih1 => exact .vNeutral ih0 ih1
  | vtypeVariant h0 h1 _ _ ih1 => exact .vtypeVariant h0 ih1
  | spineNil _ _ => exact .spineNil 
  | spineAppIO h0 h1 h2 h3 _ _ ih0 ih2 ih3 => exact .spineAppIO ih0 h1 ih2 ih3
  | spineAppFull h0 h1 h2 h3 h4 h5 h6 h7 _ _ ih0 ih2 ih3 ih4 ih5 ih6 ih7 => exact .spineAppFull ih0 h1 ih2 ih3 ih4 ih5 ih6 ih7
  | spineProj h0 h1 _ _ ih0 ih1 => exact .spineProj ih0 ih1
  | instPi h0 _ _ ih0 => exact .instPi ih0
  | instLamType h0 _ _ ih0 => exact .instLamType ih0
  | levelSort h0 _ _ ih0 => exact .levelSort ih0
  | levelPi h0 h1 h2 h3 h4 h5 h6 h7 _ _ ih0 ih2 ih3 ih6 ih7 => exact .levelPi ih0 h1 ih2 ih3 h4 h5 ih6 ih7
  | levelNeutral h0 h1 h2 _ _ ih0 ih1 ih2 => exact .levelNeutral ih0 ih1 ih2
  | propSort h0 _ _ ih0 => exact .propSort ih0
  | propPi h0 h1 h2 h3 h4 h5 h6 _ _ ih0 ih2 ih5 ih6 => exact .propPi ih0 h1 ih2 h3 h4 ih5 ih6
  | propYes h0 h1 h2 h3 _ _ ih0 ih1 ih2 => exact .propYes ih0 ih1 ih2 h3
  | propNo h0 h1 h2 h3 _ _ ih0 ih1 ih2 => exact .propNo ih0 ih1 ih2 h3
  | guardData _ _ => exact .guardData 
  | guardProp h0 _ _ ih0 => exact .guardProp ih0
  | projPropIO _ _ => exact .projPropIO 
  | projPropFull h0 _ _ ih0 => exact .projPropFull ih0
  | projType h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih0 ih6 ih7 ih8 ih9 ih10 ih12 ih13 => exact .projType ih0 h1 h2 h3 h4 h5 ih6 ih7 ih8 ih9 ih10 h11 ih12 ih13
  | projFieldsDone _ _ => exact .projFieldsDone 
  | projFieldsUses h0 h1 h2 h3 h4 h5 h6 h7 h8 _ _ ih1 ih4 ih5 ih6 ih7 ih8 => exact .projFieldsUses h0 ih1 h2 h3 ih4 ih5 ih6 ih7 ih8
  | projFieldsAvoids h0 h1 h2 h3 h4 h5 _ _ ih1 ih4 ih5 => exact .projFieldsAvoids h0 ih1 h2 h3 ih4 ih5

/-- **Every derivation is recordable** with fresh nodes, into every trace under
construction. -/
theorem Derives.traced {W : World} {Δ f} (h : Derives W Δ f) :
    Build.Records (fun T n => DerivesT W T Δ f n) := by
  induction h with
  | bound h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 0) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .bound h0 h1 hd hr
  | free h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 1) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .free h0 h1 hd hr
  | sort h0 h1 h2 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 2) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .sort h0 h1 h2 hd hr
  | const h0 h1 h2 h3 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 3) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .const h0 h1 h2 h3 hd hr
  | nat h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 4) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .nat h0 h1 hd hr
  | str h0 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 5) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .str h0 hd hr
  | lam h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 6) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .lam h0 h1 hd hr
  | pi h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 7) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .pi h0 h1 hd hr
  | app h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (l := 8) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .app h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | letE h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (l := 9) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .letE h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | proj h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (l := 10) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .proj h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | beta h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 11) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .beta (t1 Bf k) hd hr
  | succLit h0 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 12) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .succLit h0 hd hr
  | neutralApp h0 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 13) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .neutralApp h0 hd hr
  | elimsNil  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 14) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .elimsNil  hd hr
  | elimsApp h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (l := 15) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .elimsApp (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | elimsProjRed h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (l := 16) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .elimsProjRed h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | elimsProj h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (l := 17) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .elimsProj h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | ctorProj h0 h1 h2 h3 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 18) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .ctorProj h0 h1 h2 h3 hd hr
  | neutralProj h0 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 19) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .neutralProj h0 hd hr
  | strProj h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 20) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .strProj (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | strNil h0 h1 h2 h3 h4 h5 h6 h7 h8 ih7 ih8 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih7
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih8
    exact a2.close (l := 21) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .strNil h0 h1 h2 h3 h4 h5 h6 (t1 Bf (k2.trans k)) (fun hc => t2 hc Bf k) hd hr
  | strCons h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih7 ih8 ih9 ih10 ih11 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih7
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih8
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih9
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih10
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih11
    exact a6.close (l := 22) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .strCons (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans k)))))) h1 h2 h3 h4 h5 h6 (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans k))))) (t3 Bf (k4.trans (k5.trans (k6.trans k)))) (t4 Bf (k5.trans (k6.trans k))) (t5 Bf (k6.trans k)) (fun hc => t6 hc Bf k) hd hr
  | strCtor h0 h1 h2 h3 h4 ih1 ih4 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih4
    exact a2.close (l := 23) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .strCtor h0 (t1 Bf (k2.trans k)) h2 h3 (t2 Bf k) hd hr
  | stringIO h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 24) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .stringIO h0 h1 hd hr
  | stringFull h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih3 ih6 ih7 ih8 ih9 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih3
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih6
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih7
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih8
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih9
    exact a5.close (l := 25) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .stringFull h0 h1 h2 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) h4 h5 (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) (fun hc => t4 hc Bf (k5.trans k)) (fun hc => t5 hc Bf k) h10 hd hr
  | asLit h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 26) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .asLit (t1 Bf k) hd hr
  | asZero h0 h1 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 27) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .asZero (t1 Bf k) h1 hd hr
  | asSucc h0 h1 h2 ih0 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (l := 28) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .asSucc (t1 Bf (k2.trans k)) h1 (t2 Bf k) hd hr
  | whnfRefl  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 29) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .whnfRefl  hd hr
  | whnfStep h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (l := 30) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .whnfStep (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | stepLocal h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (l := 31) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .stepLocal (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | stepNative h0 h1 h2 h3 h4 h5 ih3 ih4 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih3
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih4
    exact a2.close (l := 32) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .stepNative h0 h1 h2 (t1 Bf (k2.trans k)) (t2 Bf k) h5 hd hr
  | stepDelta h0 h1 h2 h3 h4 h5 ih4 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih4
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih5
    exact a2.close (l := 33) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .stepDelta h0 h1 h2 h3 (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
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
    exact a8.close (l := 34) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .stepIota h0 h1 h2 h3 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) h8 h9 h10 h11 h12 h13 (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) (t7 Bf (k8.trans k)) (t8 Bf k) hd hr
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 ih3 ih4 ih6 ih7 ih8 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih3
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih4
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih6
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih7
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih8
    exact a5.close (l := 35) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .stepQuot h0 h1 h2 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) h5 (t3 Bf (k4.trans (k5.trans k))) (t4 Bf (k5.trans k)) (t5 Bf k) hd hr
  | iotaPlain  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 36) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .iotaPlain  hd hr
  | iotaKLike h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 37) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .iotaKLike (t1 Bf k) hd hr
  | etaSame  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 38) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .etaSame  hd hr
  | etaExpand h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (l := 39) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .etaExpand h0 (t1 Bf k) hd hr
  | litSame  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 40) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .litSame  hd hr
  | litNat h0 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 41) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .litNat h0 hd hr
  | litStr h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (l := 42) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .litStr (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | checkK  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 43) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .checkK  hd hr
  | checkPositive h0 h1 h2 h3 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 44) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .checkPositive (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) h3 hd hr
  | checkFamily h0 h1 h2 h3 h4 ih0 ih1 ih2 ih3 ih4 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih3
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih4
    exact a5.close (l := 45) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .checkFamily (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) (t4 Bf (k5.trans k)) (t5 Bf k) hd hr
  | quotNoLevel  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 46) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .quotNoLevel  hd hr
  | quotPositive h0 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 47) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .quotPositive h0 hd hr
  | quotFamily h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 48) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .quotFamily (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | kCtor h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih0 ih1 ih9 ih10 ih11 ih12 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih9
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih10
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih11
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih12
    exact a6.close (l := 49) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .kCtor (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans k)))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans k))))) h2 h3 h4 h5 h6 h7 h8 (t3 Bf (k4.trans (k5.trans (k6.trans k)))) (t4 Bf (k5.trans (k6.trans k))) (fun hc => t5 hc Bf (k6.trans k)) (fun hc => t6 hc Bf k) hd hr
  | structEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih2 ih3 ih5 ih13 ih14 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih3
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih13
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih14
    exact a5.close (l := 50) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .structEta h0 h1 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) h4 (t3 Bf (k4.trans (k5.trans k))) h6 h7 h8 h9 h10 h11 h12 (t4 Bf (k5.trans k)) (t5 Bf k) hd hr
  | etaNotProp h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 51) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .etaNotProp (t1 Bf k) hd hr
  | etaProofOnly h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (l := 52) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .etaProofOnly (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | etaFieldsDone  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 53) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .etaFieldsDone  hd hr
  | etaFieldsNext h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (l := 54) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .etaFieldsNext h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | proofOnly h0 h1 h2 h3 h4 h5 h6 ih4 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih4
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih5
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih6
    exact a3.close (l := 55) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .proofOnly h0 h1 h2 h3 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | fieldsEnd h0 h1 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 56) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .fieldsEnd (t1 Bf k) h1 hd hr
  | fieldsNext h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih7
    exact a5.close (l := 57) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .fieldsNext (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) h1 (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) h4 h5 (t4 Bf (k5.trans k)) (t5 Bf k) hd hr
  | instNil  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 58) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .instNil  hd hr
  | instCons h0 h1 h2 h3 ih0 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (l := 59) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .instCons (t1 Bf (k2.trans (k3.trans k))) h1 (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | majorPremise h0 h1 h2 h3 h4 ih0 ih1 ih2 ih4 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih4
    exact a4.close (l := 60) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .majorPremise (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) (t3 Bf (k4.trans k)) h3 (t4 Bf k) hd hr
  | sameFamily h0 h1 h2 h3 h4 h5 ih0 ih1 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    exact a3.close (l := 61) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .sameFamily (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) h2 h3 h4 (t3 Bf k) hd hr
  | convArgsNil  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 62) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convArgsNil  hd hr
  | convArgsCons h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).stepOpt ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 63) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convArgsCons (fun hc => t1 hc Bf (k2.trans (k3.trans k))) (fun hc => t2 hc Bf (k3.trans k)) (t3 Bf k) hd hr
  | convRefl  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 64) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convRefl  hd hr
  | convClosure h0 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 65) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convClosure h0 hd hr
  | convStr h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 66) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convStr h0 h1 hd hr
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
    exact a9.close (l := 67) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convLam (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans k))))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans k)))))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans k))))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans k)))))) h4 h5 h6 h7 (t5 Bf (k6.trans (k7.trans (k8.trans (k9.trans k))))) (t6 Bf (k7.trans (k8.trans (k9.trans k)))) (t7 Bf (k8.trans (k9.trans k))) (fun hc => t8 hc Bf (k9.trans k)) (fun hc => t9 hc Bf k) hd hr
  | bodiesLam h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 68) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .bodiesLam h0 h1 hd hr
  | bodiesTyped h0 h1 h2 h3 ih0 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih3
    exact a4.close (l := 69) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .bodiesTyped (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) (fun hc => t3 hc Bf (k4.trans k)) (fun hc => t4 hc Bf k) hd hr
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
    exact a8.close (l := 70) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convPi h0 h1 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) h6 h7 h8 h9 (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) (fun hc => t7 hc Bf (k8.trans k)) (fun hc => t8 hc Bf k) hd hr
  | convNatSucc h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (l := 71) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convNatSucc h0 h1 (t1 Bf k) hd hr
  | convNatZero h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 72) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convNatZero h0 h1 hd hr
  | convSpines h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (l := 73) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convSpines h0 (t1 Bf k) hd hr
  | convStepL h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (l := 74) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convStepL (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | convStepR h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (l := 75) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convStepR (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | convCong h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 76) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convCong (t1 Bf k) hd hr
  | convProof h0 h1 h2 h3 h4 h5 h6 ih2 ih3 ih4 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih3
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih4
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih6
    exact a5.close (l := 77) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convProof h0 h1 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) (fun hc => t4 hc Bf (k5.trans k)) (fun hc => t5 hc Bf k) hd hr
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
    exact a14.close (l := 78) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convEta (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))))))) h2 (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))))) (fun hc => t5 hc Bf (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))) (fun hc => t6 hc Bf (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))) h7 h8 h9 h10 h11 (t7 Bf (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))) (t8 Bf (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))) (t9 Bf (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))) (t10 Bf (k11.trans (k12.trans (k13.trans (k14.trans k))))) (fun hc => t11 hc Bf (k12.trans (k13.trans (k14.trans k)))) (fun hc => t12 hc Bf (k13.trans (k14.trans k))) (fun hc => t13 hc Bf (k14.trans k)) (fun hc => t14 hc Bf k) hd hr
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
    exact a14.close (l := 79) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convEtaR (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))))))) h2 (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))))) (fun hc => t5 hc Bf (k6.trans (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))))) (fun hc => t6 hc Bf (k7.trans (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))))) h7 h8 h9 h10 h11 (t7 Bf (k8.trans (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))))) (t8 Bf (k9.trans (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k))))))) (t9 Bf (k10.trans (k11.trans (k12.trans (k13.trans (k14.trans k)))))) (t10 Bf (k11.trans (k12.trans (k13.trans (k14.trans k))))) (fun hc => t11 hc Bf (k12.trans (k13.trans (k14.trans k)))) (fun hc => t12 hc Bf (k13.trans (k14.trans k))) (fun hc => t13 hc Bf (k14.trans k)) (fun hc => t14 hc Bf k) hd hr
  | convNatL h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (l := 80) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convNatL h0 (t1 Bf k) hd hr
  | convNatR h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (l := 81) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convNatR h0 (t1 Bf k) hd hr
  | convStrL h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 82) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convStrL (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | convStrR h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 83) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convStrR (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | convStructEta h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 84) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convStructEta (t1 Bf k) hd hr
  | convStructEtaR h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 85) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convStructEtaR (t1 Bf k) hd hr
  | convUnit h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih2 ih3 ih10 ih11 ih12 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih3
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih10
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih11
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih12
    exact a5.close (l := 86) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .convUnit h0 h1 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) h4 h5 h6 h7 h8 h9 (t3 Bf (k4.trans (k5.trans k))) (fun hc => t4 hc Bf (k5.trans k)) (fun hc => t5 hc Bf k) hd hr
  | etaConv h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih6 ih7 ih8 ih9 ih10 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih6
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih7
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih8
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih9
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih10
    exact a5.close (l := 87) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .etaConv h0 h1 h2 h3 h4 h5 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (fun hc => t3 hc Bf (k4.trans (k5.trans k))) (fun hc => t4 hc Bf (k5.trans k)) (t5 Bf k) hd hr
  | etaConvNil  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 88) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .etaConvNil  hd hr
  | etaConvCons h0 h1 h2 h3 ih0 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih3
    exact a4.close (l := 89) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .etaConvCons (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (fun hc => t2 hc Bf (k3.trans (k4.trans k))) (fun hc => t3 hc Bf (k4.trans k)) (t4 Bf k) hd hr
  | congConv h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 90) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .congConv (t1 Bf k) hd hr
  | congClosure h0 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 91) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .congClosure h0 hd hr
  | congNeutral h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (l := 92) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .congNeutral h0 (t1 Bf k) hd hr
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
    exact a8.close (l := 93) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .congLam (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) h4 h5 h6 h7 (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) (fun hc => t7 hc Bf (k8.trans k)) (fun hc => t8 hc Bf k) hd hr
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
    exact a8.close (l := 94) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .congPi (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) h4 h5 h6 h7 (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) (fun hc => t7 hc Bf (k8.trans k)) (fun hc => t8 hc Bf k) hd hr
  | congElimsNil  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 95) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .congElimsNil  hd hr
  | congElimsApp h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).stepOpt ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 96) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .congElimsApp (fun hc => t1 hc Bf (k2.trans (k3.trans k))) (fun hc => t2 hc Bf (k3.trans k)) (t3 Bf k) hd hr
  | congElimsProj h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 97) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .congElimsProj (t1 Bf k) hd hr
  | spinesNil  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 98) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .spinesNil  hd hr
  | spinesApp h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih2
    exact a3.close (l := 99) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .spinesApp (t1 Bf (k2.trans (k3.trans k))) (fun hc => t2 hc Bf (k3.trans k)) (fun hc => t3 hc Bf k) hd hr
  | spinesProj h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 100) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .spinesProj (t1 Bf k) hd hr
  | spinesProof h0 h1 h2 h3 ih0 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih3
    exact a2.close (l := 101) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .spinesProof (t1 Bf (k2.trans k)) h1 h2 (t2 Bf k) hd hr
  | spinesAbsent h0 h1 h2 h3 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 102) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .spinesAbsent (t1 Bf k) h1 h2 h3 hd hr
  | sigArg h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (l := 103) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .sigArg h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | teleHere h0 h1 h2 h3 h4 ih0 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (l := 104) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .teleHere (t1 Bf (k2.trans (k3.trans k))) h1 (t2 Bf (k3.trans k)) (t3 Bf k) h4 hd hr
  | teleNext h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    exact a4.close (l := 105) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .teleNext (t1 Bf (k2.trans (k3.trans (k4.trans k)))) h1 (t2 Bf (k3.trans (k4.trans k))) h3 h4 (t3 Bf (k4.trans k)) (t4 Bf k) hd hr
  | domLam h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 106) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .domLam (t1 Bf k) hd hr
  | domPi h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 107) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .domPi (t1 Bf k) hd hr
  | domLamType  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 108) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .domLamType  hd hr
  | constType h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (l := 109) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .constType h0 h1 (t1 Bf k) hd hr
  | headRigid  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 110) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .headRigid  hd hr
  | headLoc  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 111) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .headLoc  hd hr
  | headConst h0 h1 h2 h3 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih3
    exact a1.close (l := 112) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .headConst h0 h1 h2 (t1 Bf k) hd hr
  | inferBound h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (l := 113) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .inferBound h0 h1 (t1 Bf k) hd hr
  | inferFree h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (l := 114) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .inferFree h0 h1 (t1 Bf k) hd hr
  | inferSort h0 h1 h2 h3 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 115) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .inferSort h0 h1 h2 h3 hd hr
  | inferConst h0 h1 h2 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih2
    exact a1.close (l := 116) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .inferConst h0 h1 (t1 Bf k) hd hr
  | inferNat h0 h1 h2 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 117) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .inferNat h0 h1 h2 hd hr
  | inferStr h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (l := 118) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .inferStr h0 (t1 Bf k) hd hr
  | appIOUses h0 h1 h2 h3 h4 h5 h6 ih1 ih2 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    exact a4.close (l := 119) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .appIOUses h0 (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) h3 h4 (t3 Bf (k4.trans k)) (t4 Bf k) hd hr
  | appIOAvoids h0 h1 h2 h3 h4 h5 ih1 ih2 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    exact a3.close (l := 120) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .appIOAvoids h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) h3 h4 (t3 Bf k) hd hr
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
    exact a8.close (l := 121) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .appFullUses h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) h3 (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) (fun hc => t5 hc Bf (k6.trans (k7.trans (k8.trans k)))) (fun hc => t6 hc Bf (k7.trans (k8.trans k))) h8 (t7 Bf (k8.trans k)) (t8 Bf k) hd hr
  | appFullAvoids h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih1 ih2 ih4 ih5 ih6 ih7 ih9 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih4
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih6
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.stepOpt ih7
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih9
    exact a7.close (l := 122) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .appFullAvoids h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k)))))) h3 (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans k))))) (t4 Bf (k5.trans (k6.trans (k7.trans k)))) (fun hc => t5 hc Bf (k6.trans (k7.trans k))) (fun hc => t6 hc Bf (k7.trans k)) h8 (t7 Bf k) hd hr
  | lamIO h0 h1 h2 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (l := 123) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .lamIO h0 (t1 Bf k) h2 hd hr
  | lamFull h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    exact a4.close (l := 124) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .lamFull h0 (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) (t3 Bf (k4.trans k)) h4 h5 (t4 Bf k) h7 hd hr
  | inferPi h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 ih7 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih7
    exact a5.close (l := 125) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .inferPi h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) h4 h5 (t4 Bf (k5.trans k)) (t5 Bf k) hd hr
  | letIO h0 h1 h2 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    exact a2.close (l := 126) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .letIO h0 (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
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
    exact a8.close (l := 127) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .letFull h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) (fun hc => t5 hc Bf (k6.trans (k7.trans (k8.trans k)))) (fun hc => t6 hc Bf (k7.trans (k8.trans k))) (t7 Bf (k8.trans k)) (t8 Bf k) hd hr
  | inferProj h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (l := 128) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .inferProj h0 (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | ioOfFull h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 129) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .ioOfFull (t1 Bf k) hd hr
  | vSortIO  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 130) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vSortIO  hd hr
  | vSortFull h0 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 131) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vSortFull h0 hd hr
  | vNat h0 h1 =>
    intro B0
    exact (Build.Acc.start B0).close (l := 132) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vNat h0 h1 hd hr
  | vStr h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 133) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vStr (t1 Bf k) hd hr
  | vLamIO h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 134) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vLamIO (t1 Bf k) hd hr
  | vLamFull h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih5
    exact a4.close (l := 135) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vLamFull (t1 Bf (k2.trans (k3.trans (k4.trans k)))) (t2 Bf (k3.trans (k4.trans k))) (t3 Bf (k4.trans k)) h3 h4 (t4 Bf k) hd hr
  | vPiIO h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (l := 136) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vPiIO h0 (t1 Bf k) hd hr
  | vPiFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih2 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih6
    exact a5.close (l := 137) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vPiFull (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) h3 h4 (t4 Bf (k5.trans k)) (t5 Bf k) hd hr
  | vLamTypeFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih4 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih4
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih5
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih6
    exact a5.close (l := 138) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vLamTypeFull (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) (t2 Bf (k3.trans (k4.trans (k5.trans k)))) h2 h3 (t3 Bf (k4.trans (k5.trans k))) (t4 Bf (k5.trans k)) (t5 Bf k) hd hr
  | vNeutral h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (l := 139) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vNeutral (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | vtypeVariant h0 h1 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    exact a1.close (l := 140) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .vtypeVariant h0 (t1 Bf k) hd hr
  | spineNil  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 141) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .spineNil  hd hr
  | spineAppIO h0 h1 h2 h3 ih0 ih2 ih3 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    exact a3.close (l := 142) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .spineAppIO (t1 Bf (k2.trans (k3.trans k))) h1 (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | spineAppFull h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.stepOpt ih4
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.stepOpt ih5
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih6
    obtain ⟨B7, nd7, k7, a7, t7⟩ := a6.step ih7
    exact a7.close (l := 143) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .spineAppFull (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k))))))) h1 (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k)))))) (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans k))))) (fun hc => t4 hc Bf (k5.trans (k6.trans (k7.trans k)))) (fun hc => t5 hc Bf (k6.trans (k7.trans k))) (t6 Bf (k7.trans k)) (t7 Bf k) hd hr
  | spineProj h0 h1 ih0 ih1 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    exact a2.close (l := 144) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .spineProj (t1 Bf (k2.trans k)) (t2 Bf k) hd hr
  | instPi h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 145) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .instPi (t1 Bf k) hd hr
  | instLamType h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 146) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .instLamType (t1 Bf k) hd hr
  | levelSort h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 147) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .levelSort (t1 Bf k) hd hr
  | levelPi h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih3
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih7
    exact a5.close (l := 148) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .levelPi (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans k))))) h1 (t2 Bf (k3.trans (k4.trans (k5.trans k)))) (t3 Bf (k4.trans (k5.trans k))) h4 h5 (t4 Bf (k5.trans k)) (t5 Bf k) hd hr
  | levelNeutral h0 h1 h2 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 149) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .levelNeutral (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) hd hr
  | propSort h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 150) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .propSort (t1 Bf k) hd hr
  | propPi h0 h1 h2 h3 h4 h5 h6 ih0 ih2 ih5 ih6 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih2
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    exact a4.close (l := 151) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .propPi (t1 Bf (k2.trans (k3.trans (k4.trans k)))) h1 (t2 Bf (k3.trans (k4.trans k))) h3 h4 (t3 Bf (k4.trans k)) (t4 Bf k) hd hr
  | propYes h0 h1 h2 h3 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 152) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .propYes (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) h3 hd hr
  | propNo h0 h1 h2 h3 ih0 ih1 ih2 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih1
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih2
    exact a3.close (l := 153) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .propNo (t1 Bf (k2.trans (k3.trans k))) (t2 Bf (k3.trans k)) (t3 Bf k) h3 hd hr
  | guardData  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 154) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .guardData  hd hr
  | guardProp h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 155) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .guardProp (t1 Bf k) hd hr
  | projPropIO  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 156) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .projPropIO  hd hr
  | projPropFull h0 ih0 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih0
    exact a1.close (l := 157) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .projPropFull (t1 Bf k) hd hr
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
    exact a8.close (l := 158) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .projType (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))))) h1 h2 h3 h4 h5 (t2 Bf (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k))))))) (t3 Bf (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k)))))) (t4 Bf (k5.trans (k6.trans (k7.trans (k8.trans k))))) (t5 Bf (k6.trans (k7.trans (k8.trans k)))) (t6 Bf (k7.trans (k8.trans k))) h11 (t7 Bf (k8.trans k)) (t8 Bf k) hd hr
  | projFieldsDone  =>
    intro B0
    exact (Build.Acc.start B0).close (l := 159) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .projFieldsDone  hd hr
  | projFieldsUses h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih4 ih5 ih6 ih7 ih8 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.stepOpt ih4
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.stepOpt ih5
    obtain ⟨B4, nd4, k4, a4, t4⟩ := a3.step ih6
    obtain ⟨B5, nd5, k5, a5, t5⟩ := a4.step ih7
    obtain ⟨B6, nd6, k6, a6, t6⟩ := a5.step ih8
    exact a6.close (l := 160) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .projFieldsUses h0 (t1 Bf (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans k)))))) h2 h3 (fun hc => t2 hc Bf (k3.trans (k4.trans (k5.trans (k6.trans k))))) (fun hc => t3 hc Bf (k4.trans (k5.trans (k6.trans k)))) (t4 Bf (k5.trans (k6.trans k))) (t5 Bf (k6.trans k)) (t6 Bf k) hd hr
  | projFieldsAvoids h0 h1 h2 h3 h4 h5 ih1 ih4 ih5 =>
    intro B0
    obtain ⟨B1, nd1, k1, a1, t1⟩ := (Build.Acc.start B0).step ih1
    obtain ⟨B2, nd2, k2, a2, t2⟩ := a1.step ih4
    obtain ⟨B3, nd3, k3, a3, t3⟩ := a2.step ih5
    exact a3.close (l := 161) (Q := fun tr n => DerivesT W tr _ _ n) fun Bf k hd hr => .projFieldsAvoids h0 (t1 Bf (k2.trans (k3.trans k))) h2 h3 (t2 Bf (k3.trans k)) (t3 Bf k) hd hr

end Kernel.Proof.Nbe
