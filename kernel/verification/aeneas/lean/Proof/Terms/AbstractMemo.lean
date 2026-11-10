import Proof.Terms.PackedMemo
import Proof.Terms.ScopeFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A free local's target handle is unique among the source arena's occurrences of that local. -/
structure FreeTarget (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (target var : U32) (ty : ConLeche.Expr) : Prop where
  reads : ExprReads t env locals target (.fvar var.val ty)
  unique : ∀ e ty', ExprReads t env locals e (.fvar var.val ty') → e = target

/-- A rigid source handle denotes the chosen local exactly when its handle is the target. -/
theorem FreeTarget.rigid_abstract {t env locals target var ty e x}
    (ht : FreeTarget t env locals target var ty) (hr : ExprReads t env locals e x)
    (hx : RigidExpr x) (depth : Nat) :
    x.abstract1 var.val depth = if e = target then .bvar depth else x := by
  cases hx with
  | free i type =>
    by_cases hi : i = var.val
    · subst i
      have he := ht.unique e type hr
      simp [ConLeche.Expr.abstract1, he]
    · have he : e ≠ target := by
        intro he
        subst e
        have hh := hr.functional ht.reads
        cases hh
        exact hi rfl
      simp [ConLeche.Expr.abstract1, hi, he]
  | sort u | const n us | lit l =>
    have he : e ≠ target := by intro he; subst e; have hh := hr.functional ht.reads; contradiction
    simp [ConLeche.Expr.abstract1, he]

/-- Persistent abstraction entries record the source and the annotated free-local target. -/
def AbstractMemoWF (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (memo : verified_cache.Cache) : Prop :=
  PackedMemoWF (fun key r => ∃ x, ∃ var : U32, ∃ ty,
    ExprReads t env locals key.1 x ∧ ExprReads t env locals key.2.1 (.fvar var.val ty) ∧
    ExprReads t env locals r (x.abstract1 var.val key.2.2.val)) memo

theorem AbstractMemoWF.mono {t t' env locals memo} (hw : AbstractMemoWF t env locals memo)
    (he : ReadingExtends t t' env env) : AbstractMemoWF t' env locals memo :=
  hw.imp fun _ _ ⟨x, var, ty, hx, hv, hr⟩ => ⟨x, var, ty, hx.mono he, hv.mono he, hr.mono he⟩

theorem AbstractMemoWF.sound {t env locals memo e target ty depth r x} {var : U32}
    (hw : AbstractMemoWF t env locals memo) (hx : ExprReads t env locals e x)
    (hv : ExprReads t env locals target (.fvar var.val ty))
    (h : verified_cache.Cache.get memo (e, target, depth) = ok (some r)) :
    ExprReads t env locals r (x.abstract1 var.val depth.val) := by
  obtain ⟨x', var', ty', hx', hv', hr⟩ := hw.get h
  have he := hv.functional hv'
  have hi : var.val = var'.val := ConLeche.Expr.fvar.inj he |>.1
  rw [hx.functional hx', hi]
  exact hr

/-- A negative occurrence query is justified by the source's free-variable bound. -/
theorem may_contain_atom_spec {t env locals e x target ty answer} {var : U32}
    (hw : TermsWF t env locals) (hx : ExprReads t env locals e x)
    (ht : ExprReads t env locals target (.fvar var.val ty))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.may_contain_atom t.scope e target = ok answer) :
    answer = false → x.fvarRange ≤ var.val := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.may_contain_atom at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hi := Kernel.Proof.Levels.arena_try_get hn hw.nodes
  have htarget : (arenaData t.scope.nodes)[target.val]? = some (.Free var) := by
    generalize he : ConLeche.Expr.fvar var.val ty = y at ht
    cases ht <;> try contradiction
    next var' type' hi hl =>
      have hv : var = var' := UScalar.eq_of_val_eq (ConLeche.Expr.fvar.inj he).1
      subst var'
      assumption
  have hi' : (arenaData t.scope.nodes)[target.val]? = node := by simpa using hi
  have he : node = some (.Free var) := hi'.symm.trans htarget
  rw [he] at h
  simp only at h
  obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
  have hfree := (hw.metadata.index hw.metas hx hm).free
  intro hf
  cases Result.ok_injective h
  scalar_tac

/-- Saving a local-abstraction result preserves its cache and the term invariant. -/
theorem save_abstract_spec {t env locals e target ty depth r x s'} {var : U32}
    (hw : TermsWF t env locals) (hm : AbstractMemoWF t env locals t.scope.abstract_cache)
    (hx : ExprReads t env locals e x) (hv : ExprReads t env locals target (.fvar var.val ty))
    (hr : ExprReads t env locals r (x.abstract1 var.val depth.val))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract t.scope e target depth r = ok s') :
    TermsWF {t with scope := s'} env locals ∧ ArenaExtends t.scope.nodes s'.nodes ∧
      AbstractMemoWF {t with scope := s'} env locals s'.abstract_cache ∧
      ExprReads {t with scope := s'} env locals r (x.abstract1 var.val depth.val) := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  obtain ⟨memo, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hin : AbstractMemoWF t env locals memo := hm.insert ⟨x, var, ty, hx, hv, hr⟩ hi
  have he : ReadingExtends t {t with scope := {t.scope with abstract_cache := memo}} env env :=
    ⟨.refl _, .refl _, .refl _⟩
  exact ⟨hw.transport rfl rfl rfl, .refl _, hin.mono he, hr.mono he⟩

end Kernel.Proof.Terms
