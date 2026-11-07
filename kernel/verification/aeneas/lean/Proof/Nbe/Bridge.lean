import Proof.Nbe.Cache
import Proof.CoreBlock

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## Reading the generated view -/

theorem view_val_of_slot (view : nbe.View) (p : nbe.V) (slot : nbe.Slot)
    (h : view.s.vals.val[p.val]? = some slot) : nbe.View.val view p = ok slot.val := by
  have hc : (UScalar.cast UScalarTy.Usize p).val = p.val := U32.cast_Usize_val_eq p
  unfold nbe.View.val
  simp [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hc, h]

/-- The engine's view of a value is its slot's value. -/
theorem engine_view_val {names} {self : nbe.Engine} {p : nbe.V} {x : nbe.Val}
    (h : Rd.slotVal ⟨names, self.s⟩ p = some x) :
    ∃ view, nbe.Engine.view self = ok view ∧ nbe.View.val view p = ok x := by
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, rfl, view_val_of_slot _ p slot hs⟩

/-! ## Callee contracts -/

/-- The reading of an engine's store. -/
abbrev Rd.ofEngine (names : verified_arena.Arena env.NameKey) (self : nbe.Engine) : Rd :=
  ⟨names, self.s⟩

/-- The frame an engine is checking in: the depth of its next fresh variable
and its checking scope. -/
def EngineFrame (self : nbe.Engine) (Δ : Ctx) : Prop :=
  Δ.depth = self.d.val ∧ Δ.scope = self.scope.val

/-- Every entry of the environment-extension table is the extension it is keyed by. -/
def ExtendedOK (R : Rd) : Prop :=
  ∀ k e, TableHas R.s.extended k e → ∃ (parent : nbe.EnvId) (value : nbe.V) (node pnode : Rd.EnvCore),
    k.val = parent.val * 2 ^ 32 + value.val ∧ R.envAt e = some node ∧
    R.envAt parent = some pnode ∧ node.parent = parent ∧ node.value = value ∧
    node.frame = nbe.NONE ∧ node.len.val = pnode.len.val + 1 ∧ node.subst = pnode.subst

/-- The contract of the generated `extend`: it returns an environment reading as
the captured environment pushed with the value's code, growing the store
append-only and keeping the extension table's invariant and the frame. -/
def ExtendSpec (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ (self : nbe.Engine) env a env' self' σ ca,
    ExtendedOK (Rd.ofEngine names self) →
    nbe.Engine.extend self env a = ok (env', self') →
    EnvRep (Rd.ofEngine names self) env σ → ReadsVal (Rd.ofEngine names self) a ca →
    StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names self') ∧
      ExtendedOK (Rd.ofEngine names self') ∧ EnvRep (Rd.ofEngine names self') env' (σ.push ca) ∧
      self'.d = self.d ∧ self'.scope = self.scope

/-- The infer-only contract of the recursive `infer` of `fs`: a successful
result reads as a type its subject derives, cache-free, in the engine's frame. -/
def InferIOSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ Δ (self : nbe.Engine) env e t self' σ, EngineFrame self Δ →
    Proof.Core.infer fs self false env e = ok (.Ok t, self') →
    EnvRep (Rd.ofEngine names self) env σ →
    ∃ τ, StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names self') ∧
      ReadsVal (Rd.ofEngine names self') t τ ∧ InferD W Δ .io σ e τ

/-! ## Delayed instantiation -/

/-- Successful forcing of a lambda's type is exactly the suspended infer-only
inference of its body under the captured environment pushed with the actual
argument's code. -/
theorem instantiate_lamType_exact {W names} (fs : Proof.Core.Functions)
    (hext : ExtendSpec names) (hinf : InferIOSpec W names fs)
    {Δ} {self : nbe.Engine} {p a : nbe.V} {d σ b ca}
    (hf : EngineFrame self Δ) (hok : ExtendedOK (Rd.ofEngine names self))
    (hp : ReadsVal (Rd.ofEngine names self) p (.lamType d σ b))
    (ha : ReadsVal (Rd.ofEngine names self) a ca) {t self'}
    (h : Proof.Core.instantiate (Proof.Core.body fs) self p a = ok (.Ok t, self')) :
    ∃ τ, StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names self') ∧
      ReadsVal (Rd.ofEngine names self') t τ ∧ InstD W Δ (.lamType d σ b) ca τ := by
  cases hp with
  | lamType hv _ henv =>
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at h
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp only [hv1, hv2, bind_ok] at h
    obtain ⟨⟨env2, self1⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨hs1, -, hr1, hd, hsc⟩ := hext self _ a env2 self1 σ ca hok hx henv ha
    obtain ⟨τ, hs2, hτ, hi⟩ := hinf Δ self1 env2 b t self' (σ.push ca)
      ⟨hf.1.trans (by rw [hd]), hf.2.trans (by rw [hsc])⟩ h hr1
    exact ⟨τ, hs1.trans hs2, hτ, .instLamType hi⟩

/-! ## Binder domains -/

/-- Setting a slot's memo fields keeps every reading. -/
theorem StoreExtends.memo (R : Rd) (i : Std.Usize) (slot : nbe.Slot)
    (h : R.s.vals.val[i.val]? = some slot) (dom : Std.U32) :
    StoreExtends R ⟨R.names, { R.s with vals := R.s.vals.set i { slot with dom := dom } }⟩ := by
  refine ⟨Spec.ArenaExtends.refl _, Spec.ArenaExtends.refl _, ?_, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h⟩
  intro w x hw
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq] at hw ⊢
  by_cases hi : w.val = i.val
  · rw [hi] at hw ⊢
    rw [h] at hw
    have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.getElem?_set_self hb, Option.map_some] at hw ⊢
    exact hw
  · rw [List.getElem?_set_ne (Ne.symm hi)]
    exact hw

/-- The domain of a binder value: a lambda or Π evaluates its domain term, a
lambda's type stores its domain. -/
def BinderDom (W : World) (Δ : Ctx) : CVal → CVal → Prop
  | .lam d σ _, D | .pi d σ _, D => EvalD W Δ σ d D
  | .lamType d _ _, D => D = d
  | _, _ => False

/-- Every cached binder domain reads as the binder's domain. -/
def DomCacheOK (W : World) (Δ : Ctx) (R : Rd) : Prop :=
  ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot → slot.dom ≠ nbe.NONE →
    ∃ a D, ReadsVal R v a ∧ ReadsVal R slot.dom D ∧ BinderDom W Δ a D

/-- The contract of the recursive `eval` of `fs`. -/
def EvalSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ Δ (self : nbe.Engine) env e v self' σ, EngineFrame self Δ →
    Proof.Core.eval fs self env e = ok (.Ok v, self') →
    EnvRep (Rd.ofEngine names self) env σ → DomCacheOK W Δ (Rd.ofEngine names self) →
    ∃ a, StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names self') ∧
      DomCacheOK W Δ (Rd.ofEngine names self') ∧
      ReadsVal (Rd.ofEngine names self') v a ∧ EvalD W Δ σ e a

/-- Recording a binder's domain in its slot keeps the domain cache's invariant. -/
theorem DomCacheOK.setDom {W Δ} {R : Rd} (hc : DomCacheOK W Δ R) {v : nbe.V} (i : Std.Usize)
    (hi : i.val = v.val) {slot : nbe.Slot} (hs : R.s.vals.val[i.val]? = some slot) {dom : Std.U32}
    {a D} (ha : ReadsVal R v a) (hd : ReadsVal R dom D) (hb : BinderDom W Δ a D) :
    DomCacheOK W Δ ⟨R.names, { R.s with vals := R.s.vals.set i { slot with dom := dom } }⟩ := by
  have hx := StoreExtends.memo R i slot hs dom
  intro w s' hw hne
  simp only [alloc.vec.Vec.set_val_eq] at hw
  by_cases hwi : w.val = i.val
  · have hb' : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hwi, List.getElem?_set_self hb'] at hw
    cases hw
    have hwv : w = v := by apply UScalar.eq_of_val_eq; omega
    subst hwv
    exact ⟨a, D, ha.mono hx, hd.mono hx, hb⟩
  · rw [List.getElem?_set_ne (Ne.symm hwi)] at hw
    obtain ⟨a', D', ha', hd', hb'⟩ := hc w s' hw hne
    exact ⟨a', D', ha'.mono hx, hd'.mono hx, hb'⟩

/-- The generated `lam_domain` returns a value reading as the binder's domain:
the cached one, or the evaluated domain term of a lambda or Π, or a lambda
type's stored domain, which it then caches. -/
theorem lam_domain_correct {W names} (fs : Proof.Core.Functions) (hev : EvalSpec W names fs)
    {Δ} {self : nbe.Engine} {v : nbe.V} {a : CVal} (hf : EngineFrame self Δ)
    (hc : DomCacheOK W Δ (Rd.ofEngine names self)) (ha : ReadsVal (Rd.ofEngine names self) v a)
    {d self'} (h : Proof.Core.lam_domain (Proof.Core.body fs) self v = ok (.Ok d, self')) :
    ∃ D, StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names self') ∧
      DomCacheOK W Δ (Rd.ofEngine names self') ∧
      ReadsVal (Rd.ofEngine names self') d D ∧ BinderDom W Δ a D := by
  have hsv : ∃ x, Rd.slotVal (Rd.ofEngine names self) v = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨x, hx⟩ := hsv
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hcast : (UScalar.cast UScalarTy.Usize v).val = v.val := U32.cast_Usize_val_eq v
  dsimp only [Proof.Core.lam_domain, Proof.Core.body] at h
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i hne
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨a', D, ha', hd, hb⟩ := hc v slot hs (by simpa using hne)
    rw [Reads.functional ha ha'] at *
    exact ⟨D, StoreExtends.refl _, hc, hd, hb⟩
  · obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
    simp only [hv1, hv2, bind_ok] at h
    have ha0 := ha
    cases ha with
    | lam hv henv | pi hv henv =>
      rw [Option.some.inj (hx.symm.trans hv)] at h
      simp only [bind_ok] at h
      obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
      cases r with
      | Err => simp at h
      | Ok val =>
        obtain ⟨a1, hs1, hc1, hr1, hev1⟩ := hev Δ self _ _ val self1 _ hf he henv hc
        obtain ⟨slot1, hslot1, -⟩ := Option.map_eq_some_iff.mp (hs1.vals v _ hx)
        have hslot1' : self1.s.vals.val[v.val]? = some slot1 := hslot1
        simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hslot1'] at h
        obtain ⟨rfl, rfl⟩ := h
        have hm := StoreExtends.memo (Rd.ofEngine names self1) (UScalar.cast .Usize v) slot1
          (by rw [hcast]; exact hslot1) val
        refine ⟨a1, hs1.trans hm, ?_, hr1.mono hm, hev1⟩
        exact hc1.setDom _ hcast (by rw [hcast]; exact hslot1)
          (ha0.mono hs1) hr1 hev1
    | @lamType _ dv _ _ _ _ hv hd henv =>
      rw [Option.some.inj (hx.symm.trans hv)] at h
      have hs' : self.s.vals.val[v.val]? = some slot := hs
      simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hs'] at h
      obtain ⟨rfl, rfl⟩ := h
      have hm := StoreExtends.memo (Rd.ofEngine names self) (UScalar.cast .Usize v) slot
        (by rw [hcast]; exact hs) dv
      exact ⟨_, hm, hc.setDom _ hcast (by rw [hcast]; exact hs) ha0 hd rfl,
        hd.mono hm, rfl⟩
    | neutral hv | sort hv | nat hv | str hv | unused hv =>
      rw [Option.some.inj (hx.symm.trans hv)] at h
      simp at h

end Kernel.Proof.Nbe
