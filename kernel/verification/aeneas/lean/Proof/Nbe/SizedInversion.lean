import Proof.Nbe.Sized

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Inversion of sized derivations

For each of the forms `whnf`, `step`, `apply`, `applyElims`, `project` and
`eval`: a sized derivation is one of the rules concluding that form, with the
rule's premises and the size the rule assigns. Every premise derivation's size
is strictly smaller than the conclusion's. The file is generated from
`Sized.lean` by `gen-inversion.py`. -/

/-- Inversion of a sized `whnf` derivation. -/
theorem DerivesS.whnf_inv {W : World} {Δ q0 q1 qsz} (hd : DerivesS W Δ (.whnf q0 q1) qsz) :
    (∃ v, q0 = v ∧ q1 = v ∧ qsz = (1)) ∨
    (∃ v v' r s1 s2, q0 = v ∧ q1 = r ∧ qsz = (s1 + s2 + 1) ∧ DerivesS W Δ (.step v v') s1 ∧ DerivesS W Δ (.whnf v' r) s2) := by
  cases hd with
  | whnfRefl  => exact Or.inl ⟨_, rfl, rfl, rfl⟩
  | whnfStep h0 h1 => exact Or.inr (⟨_, _, _, _, _, rfl, rfl, rfl, h0, h1⟩)

/-- Inversion of a sized `step` derivation. -/
theorem DerivesS.step_inv {W : World} {Δ q0 q1 qsz} (hd : DerivesS W Δ (.step q0 q1) qsz) :
    (∃ lid i ty value es h r s1 s2, q0 = (.neutral (.loc lid i ty (some value)) es) ∧ q1 = r ∧ qsz = (s1 + s2 + 1) ∧ DerivesS W Δ (.eval (.mk id []) value h) s1 ∧ DerivesS W Δ (.applyElims h es r) s2) ∨
    (∃ n us a b op x y r s1 s2, q0 = (.neutral (.const n us .Definition) [.app a, .app b]) ∧ q1 = r ∧ qsz = (s1 + s2 + 1) ∧ W.ClassIs n .Definition ∧ W.natOp n = some op ∧ W.authorized n ∧ DerivesS W Δ (.asNat a x) s1 ∧ DerivesS W Δ (.asNat b y) s2 ∧ NativeResult W op x y r) ∨
    (∃ n us es d value hints h r s1 s2, q0 = (.neutral (.const n us .Definition) es) ∧ q1 = r ∧ qsz = (s1 + s2 + 1) ∧ W.decl n = some d ∧ d.kind = .Definition value hints ∧ d.Safe ∧ d.params.length = us.length ∧ DerivesS W Δ (.eval (CEnv.root d.params us) value h) s1 ∧ DerivesS W Δ (.applyElims h es r) s2) ∨
    (∃ n us es d np ni nm nmin rules k induct m0 m1 m2 m3 c cus ces cargs rule cd cparent cparams fields rhs r1 r s1 s2 s3 s4 s5 s6 s7 s8, q0 = (.neutral (.const n us .Recursor) es) ∧ q1 = r ∧ qsz = (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + 1) ∧ W.decl n = some d ∧ d.kind = .Recursor np ni nm nmin rules k induct ∧ d.params.length = us.length ∧ (leadingArgs es).1[np.val + nm.val + nmin.val + ni.val]? = some m0 ∧ DerivesS W Δ (.iotaK k induct np.val m0 m1) s1 ∧ DerivesS W Δ (.iotaEta induct m1 m2) s2 ∧ DerivesS W Δ (.whnf m2 m3) s3 ∧ DerivesS W Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) ces)) s4 ∧ appArgs ces = some cargs ∧ rules.val.find? (·.ctor = c) = some rule ∧ W.decl c = some cd ∧ cd.kind = .Constructor cparent cparams fields ∧ fields = rule.nfields ∧ cargs.length = cparams.val + fields.val ∧ DerivesS W Δ (.iotaCheck k n us ((leadingArgs es).1.take (np.val + nm.val + nmin.val + ni.val)) (.neutral (.const c cus .Constructor) ces)) s5 ∧ DerivesS W Δ (.eval (CEnv.root d.params us) rule.rhs rhs) s6 ∧ DerivesS W Δ (.applyElims rhs (appElims ((leadingArgs es).1.take (np.val + nm.val + nmin.val) ++ cargs.drop (cargs.length - rule.nfields.val) ++ (leadingArgs es).1.drop (np.val + nm.val + nmin.val + ni.val + 1))) r1) s7 ∧ DerivesS W Δ (.applyElims r1 (leadingArgs es).2 r) s8) ∨
    (∃ n us c es m0 mc mus x0 x1 rep f r1 r2 r s1 s2 s3 s4 s5, q0 = (.neutral (.const n us c) es) ∧ q1 = r ∧ qsz = (s1 + s2 + s3 + s4 + s5 + 1) ∧ ((c = .QuotLift ∨ c = .QuotInd)) ∧ W.ClassIs n c ∧ (leadingArgs es).1[quotMajor c]? = some m0 ∧ DerivesS W Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) s1 ∧ DerivesS W Δ (.quotCheck n us ((leadingArgs es).1.take (quotMajor c)) (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) s2 ∧ (leadingArgs es).1[3]? = some f ∧ DerivesS W Δ (.apply f rep r1) s3 ∧ DerivesS W Δ (.applyElims r1 (appElims ((leadingArgs es).1.drop (quotMajor c + 1))) r2) s4 ∧ DerivesS W Δ (.applyElims r2 (leadingArgs es).2 r) s5) := by
  cases hd with
  | stepLocal h0 h1 => exact Or.inl ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl, h0, h1⟩
  | stepNative h0 h1 h2 h3 h4 h5 => exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, h0, h1, h2, h3, h4, h5⟩)
  | stepDelta h0 h1 h2 h3 h4 h5 => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, h0, h1, h2, h3, h4, h5⟩))
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩)))
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩))))

/-- Inversion of a sized `apply` derivation. -/
theorem DerivesS.apply_inv {W : World} {Δ q0 q1 q2 qsz} (hd : DerivesS W Δ (.apply q0 q1 q2) qsz) :
    (∃ d σ b a r s1, q0 = (.lam d σ b) ∧ q1 = a ∧ q2 = r ∧ qsz = (s1 + 1) ∧ DerivesS W Δ (.eval (σ.push a) b r) s1) ∨
    (∃ n us k, q0 = (.neutral (.const n us .Constructor) []) ∧ q1 = (.nat k) ∧ q2 = (.nat (k + 1)) ∧ qsz = (1) ∧ W.known.nat_succ = some n) ∨
    (∃ h es a, q0 = (.neutral h es) ∧ q1 = a ∧ q2 = (.neutral h (es ++ [.app a])) ∧ qsz = (1) ∧ ¬ SuccLit W h es a) := by
  cases hd with
  | beta h0 => exact Or.inl ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, h0⟩
  | succLit h0 => exact Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl, rfl, h0⟩)
  | neutralApp h0 => exact Or.inr (Or.inr (⟨_, _, _, rfl, rfl, rfl, rfl, h0⟩))

/-- Inversion of a sized `applyElims` derivation. -/
theorem DerivesS.applyElims_inv {W : World} {Δ q0 q1 q2 qsz} (hd : DerivesS W Δ (.applyElims q0 q1 q2) qsz) :
    (∃ f, q0 = f ∧ q1 = [] ∧ q2 = f ∧ qsz = (1)) ∨
    (∃ f a f' es r s1 s2, q0 = f ∧ q1 = (.app a :: es) ∧ q2 = r ∧ qsz = (s1 + s2 + 1) ∧ DerivesS W Δ (.apply f a f') s1 ∧ DerivesS W Δ (.applyElims f' es r) s2) ∨
    (∃ f f' n i g es r s1 s2 s3, q0 = f ∧ q1 = (.proj n i :: es) ∧ q2 = r ∧ qsz = (s1 + s2 + s3 + 1) ∧ Reducible f ∧ DerivesS W Δ (.whnf f f') s1 ∧ DerivesS W Δ (.project f' n i g) s2 ∧ DerivesS W Δ (.applyElims g es r) s3) ∨
    (∃ f n i g es r s1 s2, q0 = f ∧ q1 = (.proj n i :: es) ∧ q2 = r ∧ qsz = (s1 + s2 + 1) ∧ ¬ Reducible f ∧ DerivesS W Δ (.project f n i g) s1 ∧ DerivesS W Δ (.applyElims g es r) s2) := by
  cases hd with
  | elimsNil  => exact Or.inl ⟨_, rfl, rfl, rfl, rfl⟩
  | elimsApp h0 h1 => exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1⟩)
  | elimsProjRed h0 h1 h2 h3 => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1, h2, h3⟩))
  | elimsProj h0 h1 h2 => exact Or.inr (Or.inr (Or.inr (⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1, h2⟩)))

/-- Inversion of a sized `project` derivation. -/
theorem DerivesS.project_inv {W : World} {Δ q0 q1 q2 q3 qsz} (hd : DerivesS W Δ (.project q0 q1 q2 q3) qsz) :
    (∃ c us es n i d p f r, q0 = (.neutral (.const c us .Constructor) es) ∧ q1 = n ∧ q2 = i ∧ q3 = r ∧ qsz = (1) ∧ W.decl c = some d ∧ d.kind = .Constructor n p f ∧ NoProj es ∧ es[p.val + i]? = some (.app r)) ∨
    (∃ h es n i, q0 = (.neutral h es) ∧ q1 = n ∧ q2 = i ∧ q3 = (.neutral h (es ++ [.proj n i])) ∧ qsz = (1) ∧ ProjStuck W h es n i) ∨
    (∃ e c c' n i r s1 s2 s3, q0 = (.str e) ∧ q1 = n ∧ q2 = i ∧ q3 = r ∧ qsz = (s1 + s2 + s3 + 1) ∧ DerivesS W Δ (.strCtor (.str e) c) s1 ∧ DerivesS W Δ (.whnf c c') s2 ∧ DerivesS W Δ (.project c' n i r) s3) := by
  cases hd with
  | ctorProj h0 h1 h2 h3 => exact Or.inl ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h0, h1, h2, h3⟩
  | neutralProj h0 => exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, h0⟩)
  | strProj h0 h1 h2 => exact Or.inr (Or.inr (⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h0, h1, h2⟩))

/-- Inversion of a sized `eval` derivation. -/
theorem DerivesS.eval_inv {W : World} {Δ q0 q1 q2 qsz} (hd : DerivesS W Δ (.eval q0 q1 q2) qsz) :
    (∃ σ e i v, q0 = σ ∧ q1 = e ∧ q2 = v ∧ qsz = (1) ∧ W.node e = some (.Bound i) ∧ σ.cell i.val = some v) ∨
    (∃ σ e i l, q0 = σ ∧ q1 = e ∧ q2 = (l.code i.val) ∧ qsz = (1) ∧ W.node e = some (.Free i) ∧ Δ.locals i.val = some l) ∨
    (∃ σ e j u v, q0 = σ ∧ q1 = e ∧ q2 = v ∧ qsz = (1) ∧ W.node e = some (.Sort j) ∧ W.level j = some u ∧ v = .sort (u.under σ)) ∨
    (∃ σ e n us ls c v, q0 = σ ∧ q1 = e ∧ q2 = v ∧ qsz = (1) ∧ W.node e = some (.Const n us) ∧ W.args us = some ls ∧ W.ClassFits n c ∧ v = .neutral (.const n (ls.map (·.under σ)) c) []) ∨
    (∃ σ e b k, q0 = σ ∧ q1 = e ∧ q2 = (.nat k) ∧ qsz = (1) ∧ W.node e = some (.Nat b) ∧ Spec.NatReads (alloc.sync.Arc.deref b) k) ∨
    (∃ σ e s, q0 = σ ∧ q1 = e ∧ q2 = (.str e) ∧ qsz = (1) ∧ W.node e = some (.Str s)) ∨
    (∃ σ σ' e d b, q0 = σ ∧ q1 = e ∧ q2 = (.lam d σ' b) ∧ qsz = (1) ∧ W.node e = some (.Lam d b) ∧ Agree W e σ σ') ∨
    (∃ σ σ' e d b, q0 = σ ∧ q1 = e ∧ q2 = (.pi d σ' b) ∧ qsz = (1) ∧ W.node e = some (.Pi d b) ∧ Agree W e σ σ') ∨
    (∃ σ e f a F A R s1 s2 s3, q0 = σ ∧ q1 = e ∧ q2 = R ∧ qsz = (s1 + s2 + s3 + 1) ∧ W.node e = some (.App f a) ∧ DerivesS W Δ (.eval σ f F) s1 ∧ DerivesS W Δ (.eval σ a A) s2 ∧ DerivesS W Δ (.apply F A R) s3) ∨
    (∃ σ e t v b x r s1 s2, q0 = σ ∧ q1 = e ∧ q2 = r ∧ qsz = (s1 + s2 + 1) ∧ W.node e = some (.Let t v b) ∧ DerivesS W Δ (.eval σ v x) s1 ∧ DerivesS W Δ (.eval (σ.push x) b r) s2) ∨
    (∃ σ e n i s S R s1 s2, q0 = σ ∧ q1 = e ∧ q2 = R ∧ qsz = (s1 + s2 + 1) ∧ W.node e = some (.Proj n i s) ∧ DerivesS W Δ (.eval σ s S) s1 ∧ DerivesS W Δ (.project S n i.val R) s2) := by
  cases hd with
  | bound h0 h1 => exact Or.inl ⟨_, _, _, _, rfl, rfl, rfl, rfl, h0, h1⟩
  | free h0 h1 => exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, rfl, rfl, h0, h1⟩)
  | sort h0 h1 h2 => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1, h2⟩))
  | const h0 h1 h2 h3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1, h2, h3⟩)))
  | nat h0 h1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, rfl, rfl, h0, h1⟩))))
  | str h0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl, rfl, h0⟩)))))
  | lam h0 h1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1⟩))))))
  | pi h0 h1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1⟩)))))))
  | app h0 h1 h2 h3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1, h2, h3⟩))))))))
  | letE h0 h1 h2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1, h2⟩)))))))))
  | proj h0 h1 h2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, h0, h1, h2⟩))))))))))

end Kernel.Proof.Nbe
