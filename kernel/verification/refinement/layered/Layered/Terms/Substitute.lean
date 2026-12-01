import Layered.Terms.ScopeContract

/-!
# Substitution on Terms (`term.rs`: `subst`, `subst_at`)

`Terms::subst_at e v d` replaces the loose index `d` of `e` by `v`, through
`scope_adapter::single` and `verified_scope_engine::subst` on the term store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

variable {L : verified_arena.Arena level_ast.Univ}

theorem values_args {s : scope_backend.Storage} (h : ValuesOK s) :
    ∃ args, List.Forall₂ (RawTermDenotes (arenaCell s.nodes)) s.values.val args := by
  have key : ∀ l : List U32, (∀ x ∈ l, ∃ r, RawTermDenotes (arenaCell s.nodes) x r) →
      ∃ args, List.Forall₂ (RawTermDenotes (arenaCell s.nodes)) l args := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], .nil⟩
    | cons x l ih =>
      intro hl
      obtain ⟨r, hr⟩ := hl x (by simp)
      obtain ⟨rs, hrs⟩ := ih (fun y hy => hl y (by simp [hy]))
      exact ⟨r :: rs, .cons hr hrs⟩
  exact key _ h

/-- `Storage::single` (`scope_backend.rs:335-337`). -/
theorem storage_single_ok {s s' : scope_backend.Storage} {e v d : U32} {o : Option U32}
    {te tv : RawTerm} (hok : StoreOK L s) (he : RawTermDenotes (arenaCell s.nodes) e te)
    (hv : RawTermDenotes (arenaCell s.nodes) v tv)
    (h : scope_backend.Storage.single s e v d = ok (o, s')) :
    StoreOK L s' ∧ ArenaExtends s.nodes s'.nodes ∧ s'.values = s.values ∧
      ∀ r, o = some r → RawTermDenotes (arenaCell s'.nodes) r (te.substOne tv d.val) := by
  obtain ⟨args, hargs⟩ := values_args hok.values
  unfold scope_backend.Storage.single at h
  obtain ⟨hinv, hext, hr⟩ :=
    scope_engine_subst_sound (storeContract L args) v s e d o s' h te tv ⟨hok, hargs⟩ he hv
  have hinv' : ScopeInv L args s' := hinv
  have hext' : ArenaExtends s.nodes s'.nodes ∧ s'.values = s.values := hext
  exact ⟨hinv'.store, hext'.1, hext'.2, hr⟩

/-- `Terms::subst_at` (`term.rs:270-272`). -/
theorem terms_subst_at_ok {t t' : term.Terms} {e v d r : U32} {te tv : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (he : RawTermDenotes (arenaCell t.scope.nodes) e te)
    (hv : RawTermDenotes (arenaCell t.scope.nodes) v tv)
    (h : term.Terms.subst_at t e v d = ok (r, t')) :
    t' = { t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧
      RawTermDenotes (arenaCell t'.scope.nodes) r (te.substOne tv d.val) := by
  unfold term.Terms.subst_at term.scope_adapter.single at h
  obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hst, hx, _, hr⟩ := storage_single_ok hok he hv hs
  cases o with
  | none => simp [core.option.Option.expect] at hi
  | some r' =>
    simp only [core.option.Option.expect] at hi
    cases Result.ok_injective hi
    exact ⟨rfl, hst, hx, hr _ rfl⟩

/-- `Terms::subst` (`term.rs:263-265`). -/
theorem terms_subst_ok {t t' : term.Terms} {e v r : U32} {te tv : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (he : RawTermDenotes (arenaCell t.scope.nodes) e te)
    (hv : RawTermDenotes (arenaCell t.scope.nodes) v tv)
    (h : term.Terms.subst t e v = ok (r, t')) :
    t' = { t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧
      RawTermDenotes (arenaCell t'.scope.nodes) r (te.substOne tv 0) := by
  unfold term.Terms.subst at h
  exact terms_subst_at_ok hok he hv h

#print axioms terms_subst_ok

end Layered.Terms
