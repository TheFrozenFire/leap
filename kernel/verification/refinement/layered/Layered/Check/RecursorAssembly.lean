import Layered.Check.RecursorBridge

/-!
# Assembling a Recursor Row's Reading

A generated recursor row's type `recTyRaw` binds, in order, the parameter, motive, minor premise, index and major
premise locals over the motive applied to the indices and the major premise. Its reading is the nested Π over the
readings of these five binder lists, each read over the binders before it, over the reading of the body.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- A binder list stacks its locals, most recent first, on the locals before it. -/
theorem BindRawDenotes.clos_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {φ₀ : U32 → Option (Var k)}
    {m m' : Nat} {clos clos' : List U32} {Ξ : LocalTele ζ ps.length (k + clos.length) m}
    {xs : List (U32 × RawTerm)} {Δ : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length)}
    {Ξ' : LocalTele ζ ps.length (k + clos'.length) m'}
    (h : BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ xs clos' Δ Ξ') :
    clos' = (xs.map (·.1)).reverse ++ clos := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => rw [ih]; simp

/-- A stacked local, closed, reads as its stack variable. -/
theorem exprDenotes_closeStack_free {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k m : Nat} (φ₀ : U32 → Option (Var k))
    {clos : List U32} (hnd : clos.Nodup) {Ξ : LocalTele ζ ps.length (k + clos.length) m}
    {x : U32} (hx : x ∈ clos) {v : Var (k + clos.length)} (hv : extendFreeStack φ₀ clos x = some v)
    {e : U32} (he : RawTermDenotes nodes e (closeStack (.free x) clos 0)) :
    ExprDenotes E K B nodes levels ps hnodup Ξ (liftFreeN clos.length φ₀) e (.var v) ∧
    ExprProjTeleOK E B nodes e (.var (ℓ := ps.length) v) := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  rw [closeStack_free_getElem hnd 0 p hp, Nat.zero_add] at he
  rw [extendFreeStack_getElem φ₀ clos hnd p hp] at hv
  cases hv
  cases he with
  | bound hc => exact ⟨.bound (by omega) hc, .bound hc⟩

#print axioms exprDenotes_closeStack_free

/-- The body of a recursor's type: the motive applied to the index locals, applied to the major premise. -/
def recBodyRaw (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) : RawTerm :=
  .app ((iq.1.map fun q => RawTerm.free q.1).foldl .app (.free iq.2.2.1)) (.free iq.2.1.1)

/-- **A recursor row's type.** `recTyRaw` reads as the nested Π over the readings of its five binder lists, each
read over the lists before it, over the body's reading. -/
theorem recTyRaw_read {L : LogicalWorld} {Pv Mv Miv : List (U32 × RawTerm)}
    {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)}
    {c1 c2 c3 c4 c5 : List U32} {m1 m2 m3 m4 m5 : Nat}
    {Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + c1.length)}
    {Δ2 : Metalean.Ctx L.ζ L.ps.length (0 + c1.length) (0 + c2.length)}
    {Δ3 : Metalean.Ctx L.ζ L.ps.length (0 + c2.length) (0 + c3.length)}
    {Δ4 : Metalean.Ctx L.ζ L.ps.length (0 + c3.length) (0 + c4.length)}
    {Δ5 : Metalean.Ctx L.ζ L.ps.length (0 + c4.length) (0 + c5.length)}
    {Ξ1 : LocalTele L.ζ L.ps.length (0 + c1.length) m1} {Ξ2 : LocalTele L.ζ L.ps.length (0 + c2.length) m2}
    {Ξ3 : LocalTele L.ζ L.ps.length (0 + c3.length) m3} {Ξ4 : LocalTele L.ζ L.ps.length (0 + c4.length) m4}
    {Ξ5 : LocalTele L.ζ L.ps.length (0 + c5.length) m5}
    (h1 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) List.nil .nil Pv
      c1 Δ1 Ξ1)
    (h2 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c1 Ξ1 Mv c2 Δ2 Ξ2)
    (h3 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c2 Ξ2 Miv c3 Δ3 Ξ3)
    (h4 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c3 Ξ3 iq.1 c4 Δ4 Ξ4)
    (h5 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c4 Ξ4 ([iq.2.1]) c5
      Δ5 Ξ5)
    (hnd : c5.Nodup) {b' : Expr L.ζ L.ps.length (0 + c5.length)}
    (hb : ∀ {eb : U32}, RawTermDenotes L.nodes eb (closeStack (recBodyRaw iq) c5 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ5 (fun _ => none) eb b' ∧
      ExprProjTeleOK L.E L.B L.nodes eb b')
    {e : U32} (he : RawTermDenotes L.nodes e (recTyRaw Pv Mv Miv iq)) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e
      (Δ1.pi (Δ2.pi (Δ3.pi (Δ4.pi (Δ5.pi b'))))) ∧
    ExprProjTeleOK L.E L.B L.nodes e (Δ1.pi (Δ2.pi (Δ3.pi (Δ4.pi (Δ5.pi b'))))) := by
  have n4 : c4.Nodup := by rw [h5.clos_eq] at hnd; exact hnd.of_append_right
  have n3 : c3.Nodup := by rw [h4.clos_eq] at n4; exact n4.of_append_right
  have n2 : c2.Nodup := by rw [h3.clos_eq] at n3; exact n3.of_append_right
  have n1 : c1.Nodup := by rw [h2.clos_eq] at n2; exact n2.of_append_right
  have k5 : ∀ {eb : U32}, RawTermDenotes L.nodes eb (closeStack (bindRaw false ([iq.2.1]) (recBodyRaw iq)) c4 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ4 (liftFreeN c4.length (fun _ => none)) eb
        (Δ5.pi b') ∧ ExprProjTeleOK L.E L.B L.nodes eb (Δ5.pi b') := fun {eb} heb => by
    have h := exprDenotes_bindRaw_stack false h5 (fun _ _ => rfl) n4
      (fun {e'} he' => by rw [liftFreeN_none']; exact hb he') heb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h
  have k4 : ∀ {eb : U32}, RawTermDenotes L.nodes eb
      (closeStack (bindRaw false iq.1 (bindRaw false ([iq.2.1]) (recBodyRaw iq))) c3 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ3 (liftFreeN c3.length (fun _ => none)) eb
        (Δ4.pi (Δ5.pi b')) ∧ ExprProjTeleOK L.E L.B L.nodes eb (Δ4.pi (Δ5.pi b')) := fun {eb} heb => by
    have h := exprDenotes_bindRaw_stack false h4 (fun _ _ => rfl) n3 k5 heb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h
  have k3 : ∀ {eb : U32}, RawTermDenotes L.nodes eb
      (closeStack (bindRaw false Miv (bindRaw false iq.1 (bindRaw false ([iq.2.1]) (recBodyRaw iq)))) c2 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ2 (liftFreeN c2.length (fun _ => none)) eb
        (Δ3.pi (Δ4.pi (Δ5.pi b'))) ∧ ExprProjTeleOK L.E L.B L.nodes eb (Δ3.pi (Δ4.pi (Δ5.pi b'))) :=
    fun {eb} heb => by
      have h := exprDenotes_bindRaw_stack false h3 (fun _ _ => rfl) n2 k4 heb
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have k2 : ∀ {eb : U32}, RawTermDenotes L.nodes eb
      (closeStack (bindRaw false Mv (bindRaw false Miv (bindRaw false iq.1 (bindRaw false ([iq.2.1])
        (recBodyRaw iq))))) c1 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ1 (liftFreeN c1.length (fun _ => none)) eb
        (Δ2.pi (Δ3.pi (Δ4.pi (Δ5.pi b')))) ∧
      ExprProjTeleOK L.E L.B L.nodes eb (Δ2.pi (Δ3.pi (Δ4.pi (Δ5.pi b')))) := fun {eb} heb => by
    have h := exprDenotes_bindRaw_stack false h2 (fun _ _ => rfl) n1 k3 heb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h
  have h := exprDenotes_bindRaw_stack false h1 (fun _ h => by cases h) List.nodup_nil k2 he
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact h

#print axioms recTyRaw_read

theorem closeStack_foldl_app (clos : List U32) (D : Nat) :
    ∀ (args : List RawTerm) (h : RawTerm),
      closeStack (args.foldl .app h) clos D = (args.map (closeStack · clos D)).foldl .app (closeStack h clos D)
  | [], _ => rfl
  | a :: args, h => by
    simp only [List.foldl_cons, List.map_cons]
    rw [closeStack_foldl_app clos D args (.app h a), closeStack_app]

theorem mem_of_extendFreeStack_none {clos : List U32} {x : U32} {v : Var (0 + clos.length)}
    (h : extendFreeStack (k := 0) (fun _ => none) clos x = some v) : x ∈ clos := by
  by_contra hx
  rw [extendFreeStack_not_mem _ clos x hx] at h
  cases h

/-- **A recursor's body.** Closed over the recursor's locals, the motive local applied to the index locals and the
major premise reads as the motive's variable applied to the index variables and the major premise's variable. -/
theorem recBody_read {L : LogicalWorld} {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)}
    {c5 : List U32} (hnd : c5.Nodup) {m5 : Nat} {Ξ5 : LocalTele L.ζ L.ps.length (0 + c5.length) m5}
    {vM vMaj : Var (0 + c5.length)} {vs : List (Var (0 + c5.length))}
    (hM : extendFreeStack (k := 0) (fun _ => none) c5 iq.2.2.1 = some vM)
    (hMaj : extendFreeStack (k := 0) (fun _ => none) c5 iq.2.1.1 = some vMaj)
    (hvs : List.Forall₂ (fun q v => extendFreeStack (k := 0) (fun _ => none) c5 q.1 = some v) iq.1 vs) :
    ∀ {eb : U32}, RawTermDenotes L.nodes eb (closeStack (recBodyRaw iq) c5 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ5 (fun _ => none) eb
        (.app ((vs.map Expr.var).foldl .app (.var vM)) (.var vMaj)) ∧
      ExprProjTeleOK L.E L.B L.nodes eb
        (.app ((vs.map Expr.var).foldl .app (.var vM)) (.var vMaj) : Expr L.ζ L.ps.length (0 + c5.length)) := by
  intro eb heb
  have hfree : ∀ {x : U32} {v : Var (0 + c5.length)}, extendFreeStack (k := 0) (fun _ => none) c5 x = some v →
      ∀ u, RawTermDenotes L.nodes u (closeStack (.free x) c5 0) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ5 (fun _ => none) u (.var v) ∧
        ExprProjTeleOK L.E L.B L.nodes u (.var (ℓ := L.ps.length) v) := by
    intro x v hv u hu
    have h := exprDenotes_closeStack_free (E := L.E) (K := .all) (B := L.B) (levels := L.srcLevels)
      (hnodup := L.hnodup) (Ξ := Ξ5) (fun _ => none) hnd (mem_of_extendFreeStack_none hv) hv hu
    rw [liftFreeN_none'] at h
    exact h
  unfold recBodyRaw at heb
  rw [closeStack_app, closeStack_foldl_app, List.map_map] at heb
  cases heb with
  | app hc hf ha =>
    have hargs : List.Forall₂ (fun r a' => ∀ u, RawTermDenotes L.nodes u r →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ5 (fun _ => none) u a' ∧
        ExprProjTeleOK L.E L.B L.nodes u a')
        (iq.1.map ((closeStack · c5 0) ∘ fun q => RawTerm.free q.1)) (vs.map Expr.var) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hvs.imp fun q v hv => hfree hv
    obtain ⟨hdf, hpf⟩ := exprDenotes_foldl_app_of_raw hargs (fun u hu => hfree hM u hu) hf
    obtain ⟨hda, hpa⟩ := hfree hMaj _ ha
    exact ⟨.app hc hdf hda, .app hc hpf hpa⟩

#print axioms recBody_read

end Layered.Check
