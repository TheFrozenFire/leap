import Layered.Check.HasOcc
import Layered.Check.Iter
import Layered.Check.EnvOKSteps

/-!
# Independence of Earlier Recursive Fields

`inductive::independent` (`inductive.rs:427-463`) refuses a term that mentions one of the given
field locals, skipping subterms whose free locals all lie below the least of them. An accepted check
certifies that the decoded term mentions none of the locals.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- The free local `i` occurs in a term. -/
def FreeIn (i : U32) : RawTerm → Prop
  | .free v => v = i
  | .app f a | .lam f a | .pi f a => FreeIn i f ∨ FreeIn i a
  | .letE t v b => FreeIn i t ∨ FreeIn i v ∨ FreeIn i b
  | .proj _ _ s => FreeIn i s
  | _ => False

theorem freeIn_lt {i : U32} : ∀ {raw : RawTerm}, FreeIn i raw → i.val < raw.freeBound
  | .free v, h => by simp only [FreeIn] at h; subst h; simp [RawTerm.freeBound]
  | .app f a, h | .lam f a, h | .pi f a, h => by
    simp only [FreeIn] at h
    simp only [RawTerm.freeBound]
    rcases h with h | h
    · have := freeIn_lt h; omega
    · have := freeIn_lt h; omega
  | .letE t v b, h => by
    simp only [FreeIn] at h
    simp only [RawTerm.freeBound]
    rcases h with h | h | h
    · have := freeIn_lt h; omega
    · have := freeIn_lt h; omega
    · have := freeIn_lt h; omega
  | .proj _ _ s, h => by simp only [FreeIn] at h; simpa [RawTerm.freeBound] using freeIn_lt h
  | .bound _, h | .sort _, h | .const _ _, h | .natLit _, h | .strLit _, h => by simp [FreeIn] at h

/-- A node is no free local among `idxs`. -/
def FreeClean (idxs : List U32) : expr_ast.Node → Prop
  | .Free i => i ∉ idxs
  | _ => True

/-- A handle the walk skips: `Storage::free_at` bounds its free locals by `first`. -/
def FreeAtMost (s : scope_backend.Storage) (first x : U32) : Prop :=
  ∃ i, scope_backend.Storage.free_at s x = Result.ok i ∧ i.val ≤ first.val

/-- A set of handles each either skipped (`B`) or a node that is not one of `idxs` with its children in
the set. -/
def IndepClosed (N : Nat → Option expr_ast.Node) (B : U32 → Prop) (idxs : List U32) (F : U32 → Prop) :
    Prop :=
  ∀ x, F x → B x ∨ ∃ n, N x.val = some n ∧ FreeClean idxs n ∧ ∀ c ∈ nodeChildren n, F c

theorem indepClosed_no_free {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (hok : TermStoreOK L s) {first : U32} {idxs : List U32} {F : U32 → Prop}
    (hF : IndepClosed (termCell s) (FreeAtMost s first) idxs F) (hmin : ∀ i ∈ idxs, first.val ≤ i.val) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes (termCell s) x raw → F x → ∀ i ∈ idxs, ¬ FreeIn i raw := by
  have pruned : ∀ {x : U32} {raw : RawTerm},
      RawTermDenotes (termCell s) x raw → FreeAtMost s first x →
      ∀ i ∈ idxs, ¬ FreeIn i raw := fun {x} {raw} hr hfa i hi h => by
    obtain ⟨i', hi', hle⟩ := hfa
    have h1 : raw.freeBound = i'.val := free_at_freeBound hok hi' raw hr
    have h2 := freeIn_lt h
    have h3 := hmin i hi
    omega
  intro x raw hr
  induction hr with
  | bound hc => intro _ _ _ h; simp [FreeIn] at h
  | sort hc => intro _ _ _ h; simp [FreeIn] at h
  | const hc => intro _ _ _ h; simp [FreeIn] at h
  | natLit hc => intro _ _ _ h; simp [FreeIn] at h
  | strLit hc => intro _ _ _ h; simp [FreeIn] at h
  | free hc =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, hcl, -⟩
    · exact pruned (.free hc) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      simp only [FreeIn] at h
      subst h
      exact hcl hi
  | app hc h1 h2 ih1 ih2 =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.app hc h1 h2) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      rcases h with h | h
      · exact ih1 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih2 (hch _ (by simp [nodeChildren])) i hi h
  | lam hc h1 h2 ih1 ih2 =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.lam hc h1 h2) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      rcases h with h | h
      · exact ih1 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih2 (hch _ (by simp [nodeChildren])) i hi h
  | pi hc h1 h2 ih1 ih2 =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.pi hc h1 h2) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      rcases h with h | h
      · exact ih1 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih2 (hch _ (by simp [nodeChildren])) i hi h
  | letE hc h1 h2 h3 ih1 ih2 ih3 =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.letE hc h1 h2 h3) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      rcases h with h | h | h
      · exact ih1 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih2 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih3 (hch _ (by simp [nodeChildren])) i hi h
  | proj hc h1 ih =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.proj hc h1) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      exact ih (hch _ (by simp [nodeChildren])) i hi h
/-- The walk's invariant: every seen node is clean, and its children are seen, still to visit, or
skipped (`B`). -/
def IndepWalkOK (N : Nat → Option expr_ast.Node) (B : U32 → Prop) (idxs : List U32)
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (todo : List U32) : Prop :=
  ∀ x, SetMem seen x → ∃ n, N x.val = some n ∧ FreeClean idxs n ∧ ∀ c ∈ nodeChildren n,
    SetMem seen c ∨ c ∈ todo ∨ B c

private theorem vec_pop_spec' {v v' : alloc.vec.Vec U32} {o : Option U32}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (o, v')) :
    (o = none ∧ v.val = []) ∨ ∃ e, o = some e ∧ v.val = v'.val ++ [e] := by
  unfold alloc.vec.Vec.pop at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rcases List.eq_nil_or_concat v.val with hv | ⟨l, e, hv⟩
  · exact .inl ⟨by rw [hv]; rfl, hv⟩
  · refine .inr ⟨e, by rw [hv]; simp, ?_⟩
    simp only [alloc.vec.Vec.from_val]
    rw [hv]
    simp

/-- The walk of `inductive::independent` keeps its invariant. A `TermStoreOK` store, not only `TermStoreWF`:
`view_node` reads a `Const`/`Nat`/`Str` tag without decoding its payload, so only full cell decoding makes
every visited leaf a `termCell`. -/
private theorem independent_loop_ok {L : verified_arena.Arena level_ast.Univ} :
    ∀ (todo : alloc.vec.Vec U32) (t : term.Terms) (e : U32) (indices : alloc.vec.Vec U32) (first : U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) r,
      inductive.independent_loop todo t e indices first seen = Result.ok r → r = Sum.inl () →
      TermStoreOK L t.scope →
      IndepWalkOK (termCell t.scope) (FreeAtMost t.scope first) indices.val seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        IndepClosed (termCell t.scope) (FreeAtMost t.scope first) indices.val F := by
  sorry

open Classical in
/-- The local index the closure of `independent` reads off a field handle. -/
noncomputable def fieldIndex (t : term.Terms) (x : U32) : U32 :=
  if h : ∃ i, termCell t.scope x.val = some (.Free i) then Classical.choose h else 0#u32

private theorem fieldIndex_of {t : term.Terms} {x i : U32}
    (h : termCell t.scope x.val = some (.Free i)) : fieldIndex t x = i := by
  sorry

/-- `inductive::independent` (`inductive.rs:427-463`): an accepted check certifies that the decoded
term mentions none of the free locals the field handles are. -/
theorem independent_sound {L : verified_arena.Arena level_ast.Univ} {t : term.Terms} {e : U32}
    {fields : Slice U32} {raw : RawTerm} (hok : TermStoreOK L t.scope)
    (hr : RawTermDenotes (termCell t.scope) e raw)
    (h : inductive.independent t e fields = Result.ok (.Ok ())) :
    ∀ x ∈ fields.val, ∀ i, termCell t.scope x.val = some (.Free i) → ¬ FreeIn i raw := by
  sorry

end Layered.Check
