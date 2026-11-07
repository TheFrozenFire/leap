import Kernel.Funs
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- A successful structural match against a reference loaded from the generated
binary's immutable reference table. No external pin list is an argument. -/
def EmbeddedMatch (t : term.Terms) (e : env.Environment) (n : U32) : Prop :=
  ∃ (i : Usize) (source : Str) (reference : native.Reference),
    Array.index_usize native.REFERENCES i = ok source ∧
    native.Reference.load source = ok reference ∧
    native.matches reference t e n = ok true

/-- Successful authorization selects an embedded reference whose loader and
structural matcher both succeed. -/
theorem authorized_loop_embedded (t : term.Terms) (e : env.Environment) (n : U32) :
    ∀ i, native.authorized_loop t e n i = ok true → EmbeddedMatch t e n := by
  partial_induct native.authorized_loop
  intro loop ih i h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨cells, hc, h⟩ := bind_eq_ok h
    obtain ⟨cell, hcell, h⟩ := bind_eq_ok h
    obtain ⟨reference, hr, h⟩ := bind_eq_ok h
    obtain ⟨matched, hm, h⟩ := bind_eq_ok h
    cases matched with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨next, hn, h⟩ := bind_eq_ok h
      exact ih next h
    | true =>
      unfold std.sync.once_lock.OnceLock.get_or_init at hr
      change (do
        let source ← Array.index_usize native.REFERENCES i
        native.Reference.load source) = ok reference at hr
      obtain ⟨source, hsource, hload⟩ := bind_eq_ok hr
      exact ⟨i, source, reference, hsource, hload, hm⟩
  · simp at h

/-- The authorization gate cannot select an arbitrary caller-supplied package. -/
theorem authorized_embedded {t : term.Terms} {e : env.Environment} {n : U32}
    (h : native.authorized t e n = ok true) : EmbeddedMatch t e n :=
  authorized_loop_embedded t e n 0#usize h

/-- An index successfully read from the embedded table is one of its three
slots, without expanding the reference strings. -/
theorem reference_index_bound {i : Usize} {source : Str}
    (h : Array.index_usize native.REFERENCES i = ok source) : i.val < 3 := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i value hv
    have hi := (List.getElem_of_getElem? hv).choose
    have hb := native.REFERENCES.property
    simp only [UScalar.ofNatCore_val_eq] at hb
    omega

/-- Every successful authorization matches one of the three embedded slots. -/
theorem authorized_three_slots {t : term.Terms} {e : env.Environment} {n : U32}
    (h : native.authorized t e n = ok true) :
    ∃ (i : Usize) (source : Str) (reference : native.Reference),
      i.val < 3 ∧ Array.index_usize native.REFERENCES i = ok source ∧
      native.Reference.load source = ok reference ∧
      native.matches reference t e n = ok true := by
  obtain ⟨i, source, reference, hi, hl, hm⟩ := authorized_embedded h
  exact ⟨i, source, reference, reference_index_bound hi, hi, hl, hm⟩

/-- The concrete initializer assigned to a private native-reference cache
slot; its argument is the index into the generated immutable table. -/
noncomputable abbrev referenceInitializer :=
  native.authorized.closure.Insts.CoreOpsFunctionFnOnceTupleReference

/-- Successful loading of a slot supplies precisely its concrete initializer's
successful value. -/
theorem reference_initializer {i : Usize} {source : Str} {reference : native.Reference}
    (hi : Array.index_usize native.REFERENCES i = ok source)
    (hl : native.Reference.load source = ok reference) :
    referenceInitializer.call_once i () = ok reference := by
  change (do
    let text ← Array.index_usize native.REFERENCES i
    native.Reference.load text) = ok reference
  simp only [hi, bind_ok, hl]

/-- A slot that is empty or stores the successful value of its own embedded
reference has the cache coherence needed by the library projection. -/
theorem reference_cache_coherent {i : Usize} {source : Str} {reference : native.Reference}
    {state : Kernel.Model.OnceState native.Reference}
    (hi : Array.index_usize native.REFERENCES i = ok source)
    (hl : native.Reference.load source = ok reference)
    (hs : state = none ∨ state = some reference) :
    LibraryModel.CacheCoherent referenceInitializer i state :=
  ⟨reference, reference_initializer hi hl, hs⟩

/-- The persistent Rust-cache transition agrees in value with the generated
recomputation model under the concrete slot's canonical-value invariant. -/
theorem reference_cache_refines {i : Usize} {source : Str} {reference : native.Reference}
    {state : Kernel.Model.OnceState native.Reference}
    (hi : Array.index_usize native.REFERENCES i = ok source)
    (hl : native.Reference.load source = ok reference)
    (hs : state = none ∨ state = some reference) :
    (do let (value, _) ← Kernel.Model.onceInit referenceInitializer state i; ok value) =
      std.sync.once_lock.OnceLock.get_or_init referenceInitializer () i :=
  LibraryModel.once_recompute_refines _ _ _ (reference_cache_coherent hi hl hs)

/-- Every occupied cache slot contains the successful load of its own
embedded source. An empty slot imposes no totality premise on its loader. -/
def ReferenceCacheInvariant (i : Usize) (state : Kernel.Model.OnceState native.Reference) : Prop :=
  ∀ reference, state = some reference → ∃ source,
    Array.index_usize native.REFERENCES i = ok source ∧
    native.Reference.load source = ok reference

/-- A freshly allocated reference slot has no occupied-cache obligation. -/
theorem reference_cache_empty (i : Usize) : ReferenceCacheInvariant i none := by
  intro reference h
  cases h

/-- Each successful persistent-cache access returns a reference from that
slot's embedded source, stores precisely it, and preserves the slot invariant.
This partial-correctness statement needs no totality assumption for loaders
of unaccessed or empty slots. -/
theorem reference_cache_step {i : Usize}
    {before after : Kernel.Model.OnceState native.Reference} {reference : native.Reference}
    (hi : ReferenceCacheInvariant i before)
    (h : Kernel.Model.onceInit referenceInitializer before i = ok (reference, after)) :
    (∃ source, Array.index_usize native.REFERENCES i = ok source ∧
      native.Reference.load source = ok reference) ∧
      after = some reference ∧ ReferenceCacheInvariant i after := by
  have hsource : ∃ source, Array.index_usize native.REFERENCES i = ok source ∧
      native.Reference.load source = ok reference := by
    cases before with
    | none =>
      unfold Kernel.Model.onceInit at h
      obtain ⟨loaded, hl, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      change (do
        let source ← Array.index_usize native.REFERENCES i
        native.Reference.load source) = ok reference at hl
      obtain ⟨source, hs, hl⟩ := bind_eq_ok hl
      exact ⟨source, hs, hl⟩
    | some cached =>
      simp only [Kernel.Model.onceInit, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hi cached rfl
  have hafter : after = some reference := by
    cases before with
    | none =>
      unfold Kernel.Model.onceInit at h
      obtain ⟨loaded, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rfl
    | some cached =>
      simp only [Kernel.Model.onceInit, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  refine ⟨hsource, hafter, ?_⟩
  intro loaded hl
  rw [hafter] at hl
  cases Option.some.inj hl
  exact hsource

end Kernel.Proof.Native
