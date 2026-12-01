import Layered.Check.Bind
import Layered.Terms.StoreBuilders

/-!
# Building Terms with Checker Locals

`QS t locals rs vs` tracks a term store with the invariant `StoreOK`, handles `rs` decoding to raw
terms, and bound-variable handles `vs` of the local context. Each builder step extends it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- A term store with decoded handles `rs` and local-variable handles `vs`. -/
structure QS (t : term.Terms) (locals : alloc.vec.Vec (U32 × Option U32))
    (rs : List (U32 × RawTerm)) (vs : List (U32 × (U32 × RawTerm))) : Prop where
  ok : StoreOK t.u.levels t.scope
  raws : ∀ p ∈ rs, RawTermDenotes (arenaCell t.scope.nodes) p.1 p.2
  vars : ∀ p ∈ vs, VarOK t.scope.nodes locals p.1 p.2

theorem QS.extend {t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {i : U32} {r : RawTerm}
    (hq : QS t locals rs vs) (hok : StoreOK t'.u.levels t'.scope) (hx : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hr : RawTermDenotes (arenaCell t'.scope.nodes) i r) : QS t' locals ((i, r) :: rs) vs where
  ok := hok
  raws := fun p hp => by
    cases hp with
    | head => exact hr
    | tail _ hp => exact (hq.raws p hp).mono hx
  vars := fun p hp => (hq.vars p hp).mono hx

theorem qs_node {t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {n : expr_ast.Node} {i : U32}
    {r : RawTerm} (hq : QS t locals rs vs) (hn : RawOfNode (arenaCell t.scope.nodes) n r)
    (h : term.Terms.node t n = ok (i, t')) : QS t' locals ((i, r) :: rs) vs := by
  obtain ⟨hok, hx, _, hr⟩ := terms_node_store_ok hq.ok hn h
  exact hq.extend hok hx hr

theorem qs_app {t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {f a i : U32} {rf ra : RawTerm}
    (hq : QS t locals rs vs) (hf : (f, rf) ∈ rs) (ha : (a, ra) ∈ rs)
    (h : term.Terms.app t f a = ok (i, t')) : QS t' locals ((i, .app rf ra) :: rs) vs := by
  obtain ⟨hok, hx, _, hr⟩ := app_store_ok hq.ok (hq.raws _ hf) (hq.raws _ ha) h
  exact hq.extend hok hx hr

theorem qs_apps {t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {f i : U32} {args : Slice U32}
    {rf : RawTerm} {ras : List RawTerm} (hq : QS t locals rs vs) (hf : (f, rf) ∈ rs)
    (hargs : List.Forall₂ (fun h r => (h, r) ∈ rs) args.val ras)
    (h : term.Terms.apps t f args = ok (i, t')) : QS t' locals ((i, ras.foldl .app rf) :: rs) vs := by
  obtain ⟨hok, hx, _, hr⟩ := apps_store_ok hq.ok (hq.raws _ hf)
    (hargs.imp (fun _ _ hm => hq.raws _ hm)) h
  exact hq.extend hok hx hr

theorem qs_constant {t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {n i : U32} {us : Slice U32}
    (hq : QS t locals rs vs) (h : term.Terms.constant t n us = ok (i, t')) :
    QS t' locals ((i, .const n us.val) :: rs) vs := by
  obtain ⟨hok, hx, _, hr⟩ := constant_store_ok hq.ok h
  exact hq.extend hok hx hr

/-- `ck'` extends `ck`'s terms and appends to its local context, keeping everything else. -/
def Grown (ck ck' : check.Checker) : Prop :=
  ∃ (t : term.Terms) (lv : alloc.vec.Vec (U32 × Option U32)) (lb : alloc.vec.Vec (U32 × U32))
    (xs : List (U32 × Option U32)),
    ck' = { ck with en := { ck.en with t := t, locals := lv, local_binders := lb } } ∧
      lv.val = ck.en.locals.val ++ xs

theorem Grown.refl (ck : check.Checker) : Grown ck ck :=
  ⟨ck.en.t, ck.en.locals, ck.en.local_binders, [], rfl, by simp⟩

theorem Grown.trans {a b c : check.Checker} (h1 : Grown a b) (h2 : Grown b c) : Grown a c := by
  obtain ⟨t1, lv1, lb1, xs1, rfl, e1⟩ := h1
  obtain ⟨t2, lv2, lb2, xs2, rfl, e2⟩ := h2
  exact ⟨t2, lv2, lb2, xs1 ++ xs2, rfl, by rw [e2]; change lv1.val ++ xs2 = _; rw [e1]; simp⟩

theorem Grown.withT {a b : check.Checker} (h : Grown a b) (t : term.Terms) :
    Grown a { b with en := { b.en with t := t } } := by
  obtain ⟨t1, lv1, lb1, xs1, rfl, e1⟩ := h
  exact ⟨t, lv1, lb1, xs1, rfl, e1⟩

theorem qs_local {ck ck' : check.Checker} {ty h : U32} {T : RawTerm} {rs : List (U32 × RawTerm)}
    {vs : List (U32 × (U32 × RawTerm))} (hq : QS ck.en.t ck.en.locals rs vs) (hty : (ty, T) ∈ rs)
    (hl : check.Checker.local ck ty none none = ok (h, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧
      ck'.en.locals.val.length = ck.en.locals.val.length + 1 ∧
      QS ck'.en.t ck'.en.locals ((h, .free x) :: rs) ((h, (x, T)) :: vs) ∧ Grown ck ck' ∧
      ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes := by
  obtain ⟨x, t', lv, lb, rfl, hx, hlv, hok, hext, _, hcell⟩ := checker_local_ok hq.ok hl
  refine ⟨x, hx, by simp [hlv], ⟨hok, fun p hp => ?_, fun p hp => ?_⟩, ⟨t', lv, lb, _, rfl, hlv⟩, hext⟩
  · cases hp with
    | head => exact .free hcell
    | tail _ hp => exact (hq.raws p hp).mono hext
  · cases hp with
    | head =>
      refine ⟨ty, none, hcell, ?_, (hq.raws _ hty).mono hext⟩
      change lv.val[x.val]? = _
      rw [hlv, hx]
      simp
    | tail _ hp =>
      obtain ⟨ty', val', hc, hloc, hr⟩ := hq.vars p hp
      have hlt : p.2.1.val < ck.en.locals.val.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hloc
        cases hloc
      refine ⟨ty', val', hext _ _ hc, ?_, hr.mono hext⟩
      change lv.val[p.2.1.val]? = _
      rw [hlv, List.getElem?_append_left hlt]
      exact hloc

theorem qs_bind {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lam : Bool}
    {rb : RawTerm} {xs : List (U32 × RawTerm)} {rs : List (U32 × RawTerm)}
    {vs : List (U32 × (U32 × RawTerm))} (hq : QS ck.en.t ck.en.locals rs vs)
    (hv : List.Forall₂ (fun h p => (h, p) ∈ vs) vars.val xs) (hsmall : vars.val.length < 2 ^ 32)
    (hb : (body, rb) ∈ rs) (h : check.Checker.bind ck vars body lam = ok (r, ck')) :
    ck'.en.locals = ck.en.locals ∧ QS ck'.en.t ck'.en.locals ((r, bindRaw lam xs rb) :: rs) vs ∧
      Grown ck ck' ∧ ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes := by
  obtain ⟨t', rfl, hok, hx, _, hr⟩ :=
    checker_bind_ok hq.ok (hv.imp (fun _ _ hm => hq.vars _ hm)) hsmall (hq.raws _ hb) h
  exact ⟨rfl, hq.extend hok hx hr, (Grown.refl ck).withT t', hx⟩

theorem u32_eq_false {i j : U32} (h : i.val ≠ j.val) : (i = j) = False :=
  eq_false (fun he => h (congrArg UScalar.val he))

end Layered.Check
