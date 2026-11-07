import Proof.Inductive.Install
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- A finite sequence of successful generated environment insertions. Declarations retain their order, signatures and complete kinds. -/
inductive Insertions : env.Environment → env.Environment → List env.Decl → Prop
  | nil {e} : Insertions e e []
  | cons {before middle after d ds} : env.Environment.insert before d = ok (.Ok (), middle) →
      Insertions middle after ds → Insertions before after (d :: ds)

/-- Consecutive successful insertion sequences compose in declaration order. -/
theorem Insertions.append {before middle after ds es}
    (first : Insertions before middle ds) (second : Insertions middle after es) :
    Insertions before after (ds ++ es) := by
  induction first with
  | nil => exact second
  | cons hi _ ih => exact .cons hi (ih second)

/-- Every declaration already installed before a successful insertion sequence retains its exact value. -/
theorem Insertions.retains {before after ds} (h : Insertions before after ds) :
    ∀ n d, lookupDecl before n = ok (some d) → lookupDecl after n = ok (some d) := by
  induction h with
  | nil => exact fun _ _ hd => hd
  | @cons before middle after d ds hi _ ih =>
    obtain ⟨absent, lookup, _, _⟩ := environment_insert_spec hi
    intro n old hd
    apply ih n old
    rw [lookup]
    split
    · next hn => rw [hn, absent] at hd; simp at hd
    · exact hd

/-- Every declaration in a successful insertion sequence is present afterwards with its complete original data. -/
theorem Insertions.present {before after ds} (h : Insertions before after ds) :
    ∀ d ∈ ds, lookupDecl after d.name = ok (some d) := by
  induction h with
  | nil => simp
  | @cons before middle after d ds hi hs ih =>
    intro decl hm
    rcases List.mem_cons.mp hm with rfl | hm
    · apply hs.retains
      rw [(environment_insert_spec hi).2.1]
      simp
    · exact ih decl hm

/-- Successful insertion introduces no declarations beyond the supplied list. -/
theorem Insertions.coverage {before after ds} (h : Insertions before after ds) :
    ∀ n d, lookupDecl after n = ok (some d) →
      lookupDecl before n = ok (some d) ∨ d ∈ ds ∧ d.name = n := by
  induction h with
  | nil => exact fun _ _ hd => .inl hd
  | @cons before middle after d ds hi hs ih =>
    intro n decl hd
    rcases ih n decl hd with hm | ⟨hm, hn⟩
    · rw [(environment_insert_spec hi).2.1] at hm
      split at hm
      · next hn =>
        have he : d = decl := Option.some.inj (Result.ok_injective hm)
        subst decl
        exact .inr ⟨List.mem_cons_self, hn.symm⟩
      · exact .inl hm
    · exact .inr ⟨List.mem_cons_of_mem _ hm, hn⟩

/-- The actual generated declaration loop is exactly a sequence of successful environment insertions and changes no other input fields. -/
theorem declare_loop_spec :
    ∀ iter input after, inductive.declare_loop iter input = ok (.Ok (), after) →
      ∃ e, after = { input with env := e } ∧
        Insertions input.env e (iter.slice.val.drop iter.i) := by
  partial_induct inductive.declare_loop
  intro rec ih iter input after h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok] at h
    obtain ⟨cloned, hc, h⟩ := bind_eq_ok h
    have he := Reader.declaration_clone_result hc
    subst cloned
    obtain ⟨⟨result, e⟩, hi, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok value =>
      cases value
      obtain ⟨final, hfinal, trace⟩ := ih _ _ after h
      refine ⟨final, ?_, ?_⟩
      · simpa using hfinal
      · rw [List.drop_eq_getElem_cons hbound]
        exact .cons hi trace
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    refine ⟨input.env, rfl, ?_⟩
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    rw [List.drop_eq_nil_iff.mpr hi]
    exact .nil

/-- The public generated declaration helper installs exactly its declaration slice, through the generated environment API. -/
theorem declare_spec {input after decls}
    (h : inductive.declare input decls = ok (.Ok (), after)) :
    ∃ e, after = { input with env := e } ∧ Insertions input.env e decls.val := by
  unfold inductive.declare at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa using declare_loop_spec _ _ _ h

end Kernel.Proof.Inductive
