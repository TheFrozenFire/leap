import Proof.Terms.PublicConstruction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Scope traversals treat literals, universe-bearing leaves, and annotated locals as opaque. -/
inductive RigidExpr : ConLeche.Expr → Prop
  | free (i ty) : RigidExpr (.fvar i ty)
  | sort (u) : RigidExpr (.sort u)
  | const (n us) : RigidExpr (.const n us)
  | lit (l) : RigidExpr (.lit l)

/-- The scope-store shape and the expression it expands to. -/
inductive ShapeReads (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : scope_store.Shape → ConLeche.Expr → Prop
  | bound {i} : ShapeReads t env locals (.Bound i) (.bvar i.val)
  | rigid {i x} : ExprReads t env locals i x → RigidExpr x → ShapeReads t env locals (.Rigid i) x
  | app {a b A B} : ExprReads t env locals a A → ExprReads t env locals b B →
      ShapeReads t env locals (.App a b) (.app A B)
  | lam {a b A B} : ExprReads t env locals a A → ExprReads t env locals b B →
      ShapeReads t env locals (.Bind true a b) (.lam A B)
  | pi {a b A B} : ExprReads t env locals a A → ExprReads t env locals b B →
      ShapeReads t env locals (.Bind false a b) (.forallE A B)
  | letE {a v b A V B} : ExprReads t env locals a A → ExprReads t env locals v V →
      ExprReads t env locals b B → ShapeReads t env locals (.Let a v b) (.letE A V B)
  | proj {n i a nm A} : NameReads env.name_keys n nm → ExprReads t env locals a A →
      ShapeReads t env locals (.Proj n i a) (.proj (ConLeche.Name.ofLeanName nm) i.val A)

/-- The executable shape query exposes exactly the reading's outer constructor. -/
theorem shape_spec {t env locals i x shape}
    (hw : TermsWF t env locals)
    (hr : ExprReads t env locals i x)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape t.scope i = ok shape) :
    ShapeReads t env locals shape x := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hindex, h⟩ := bind_eq_ok h
  have hs : (arenaData t.scope.nodes)[i.val]? = some node := by simpa using node_index hindex hw.nodes
  cases hr with
  | bound hi => rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h; exact .bound
  | free hi hl =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h
    exact .rigid (.free hi hl) (.free _ _)
  | sort hi hu =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h
    exact .rigid (.sort hi hu) (.sort _)
  | const hi hn hu =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h
    exact .rigid (.const hi hn hu) (.const _ _)
  | app hi ha hb =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h; exact .app ha hb
  | lam hi ha hb =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h; exact .lam ha hb
  | pi hi ha hb =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h; exact .pi ha hb
  | letE hi ha hv hb =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h; exact .letE ha hv hb
  | proj hi hn ha =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h; exact .proj hn ha
  | nat hi hn =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h
    exact .rigid (.nat hi hn) (.lit _)
  | str hi =>
    rw [hi] at hs; cases Option.some.inj hs; cases Result.ok_injective h
    exact .rigid (.str hi) (.lit _)

/-- The scope engine's bound query is the con-leche loose-variable bound. -/
theorem bound_spec {t env locals i x bound}
    (hw : TermsWF t env locals) (hr : ExprReads t env locals i x)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.bound t.scope i = ok bound) :
    bound.val = x.bvarBound := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.bound at h
  simp only [lift, bind_ok] at h
  obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact (hw.metadata.index hw.metas hr hm).loose

/-- Interning a scope shape preserves the store invariant and realizes its expression. -/
theorem scope_intern_spec {t env locals shape x out}
    (hw : TermsWF t env locals) (hr : ShapeReads t env locals shape x)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern t.scope shape = ok out) :
    TermsWF {t with scope := out.2} env locals ∧ ArenaExtends t.scope.nodes out.2.nodes ∧
      ∀ i, out.1 = some i → ExprReads {t with scope := out.2} env locals i x := by
  cases hr with
  | rigid hr hx =>
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
    simp only [lift, bind_ok] at h
    obtain ⟨old, ho, h⟩ := bind_eq_ok h
    cases old with
    | none => cases Result.ok_injective h; exact ⟨hw, .refl _, by simp⟩
    | some node =>
      obtain ⟨rigid, _, h⟩ := bind_eq_ok h
      cases rigid <;> cases Result.ok_injective h
      · exact ⟨hw, .refl _, by simp⟩
      · exact ⟨hw, .refl _, fun i hi => by cases Option.some.inj hi; exact hr⟩
  | bound =>
    simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
      scope_backend.make_node, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    exact ⟨storage_node_wf hw (.bound) trivial h, storage_node_spec hw.nodes (.bound) h⟩
  | app ha hb =>
    simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
      scope_backend.make_node, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    exact ⟨storage_node_wf hw (.app ha hb) trivial h, storage_node_spec hw.nodes (.app ha hb) h⟩
  | lam ha hb =>
    simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
      scope_backend.make_node, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    exact ⟨storage_node_wf hw (.lam ha hb) trivial h, storage_node_spec hw.nodes (.lam ha hb) h⟩
  | pi ha hb =>
    simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
      scope_backend.make_node, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    exact ⟨storage_node_wf hw (.pi ha hb) trivial h, storage_node_spec hw.nodes (.pi ha hb) h⟩
  | letE ha hv hb =>
    simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
      scope_backend.make_node, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    exact ⟨storage_node_wf hw (.letE ha hv hb) trivial h, storage_node_spec hw.nodes (.letE ha hv hb) h⟩
  | proj hn ha =>
    simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
      scope_backend.make_node, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    exact ⟨storage_node_wf hw (.proj hn ha) trivial h, storage_node_spec hw.nodes (.proj hn ha) h⟩

/-- Scope updates extend expression readings when universe and name storage are fixed. -/
theorem scope_extends {t : term.Terms} {s s' : scope_backend.Storage} {env : env.Environment}
    (h : ArenaExtends s.nodes s'.nodes) :
    ReadingExtends {t with scope := s} {t with scope := s'} env env :=
  ⟨h, .refl _, .refl _⟩

end Kernel.Proof.Terms
