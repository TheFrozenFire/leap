import Layered.Check.Unwind
import Layered.Check.MapSpec
import Layered.Terms.Spine
import LeapRefinement.Levels.Universe
import Layered.Check.Instantiate

/-!
# Uniform Occurrences of a Block's Types

`inductive::uniform` (`inductive.rs:149-205`) walks a written constructor type and checks that the
block's types occur in it only applied to the block's parameters, as the bound variables of the
enclosing parameter binders, and at the block's universe levels; projections of the block's types and
literals whose support names are the block's are refused (ideas/inductive-admission.md §3). An
accepted walk is a `Uniform` certificate on the decoded term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- Where the block's types `names` may occur in a term under `d` binders: a maximal application of a
block type to at most `np` arguments is the type applied to exactly the `np` parameters, as the
bound variables of the outermost `np` binders, at the universe levels `levels`. -/
inductive Uniform (names levels : List U32) (np : Nat) (natOK strOK : Prop) : Nat → RawTerm → Prop where
  | hit {d : Nat} {e : RawTerm} {n : U32} {us : List U32} :
      (RawTerm.spine e).1 = .const n us → n ∈ names → (RawTerm.spine e).2.length = np →
      us = levels → np ≤ d →
      (∀ i, i < np → (RawTerm.spine e).2[i]? = some (.bound (d - 1 - i))) →
      Uniform names levels np natOK strOK d e
  | bound {d i : Nat} : Uniform names levels np natOK strOK d (.bound i)
  | free {d : Nat} {v : U32} : Uniform names levels np natOK strOK d (.free v)
  | sort {d : Nat} {l : U32} : Uniform names levels np natOK strOK d (.sort l)
  | const {d : Nat} {n : U32} {us : List U32} : n ∉ names →
      Uniform names levels np natOK strOK d (.const n us)
  | app {d : Nat} {f a : RawTerm} :
      (∀ n us, (RawTerm.spine (.app f a)).1 = .const n us → n ∈ names →
        np < (RawTerm.spine (.app f a)).2.length) →
      Uniform names levels np natOK strOK d f → Uniform names levels np natOK strOK d a →
      Uniform names levels np natOK strOK d (.app f a)
  | lam {d : Nat} {t b : RawTerm} : Uniform names levels np natOK strOK d t →
      Uniform names levels np natOK strOK (d + 1) b → Uniform names levels np natOK strOK d (.lam t b)
  | pi {d : Nat} {t b : RawTerm} : Uniform names levels np natOK strOK d t →
      Uniform names levels np natOK strOK (d + 1) b → Uniform names levels np natOK strOK d (.pi t b)
  | letE {d : Nat} {t v b : RawTerm} : Uniform names levels np natOK strOK d t →
      Uniform names levels np natOK strOK d v → Uniform names levels np natOK strOK (d + 1) b →
      Uniform names levels np natOK strOK d (.letE t v b)
  | proj {d : Nat} {n i : U32} {s : RawTerm} : n ∉ names → Uniform names levels np natOK strOK d s →
      Uniform names levels np natOK strOK d (.proj n i s)
  | natLit {d k : Nat} : natOK → Uniform names levels np natOK strOK d (.natLit k)
  | strLit {d : Nat} {s : String} : strOK → Uniform names levels np natOK strOK d (.strLit s)

/-! ### The seen set -/

theorem lawfulEq_pair_u32 : LawfulEq (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := by
  intro a b
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  change Pair.Insts.CoreCmpPartialEqPair.eq _ _ (a1, a2) (b1, b2) = _
  unfold Pair.Insts.CoreCmpPartialEqPair.eq
  rw [Leap.Refinement.Models.eqSpec_u32 a1 b1]
  by_cases h1 : a1 = b1
  · subst h1
    simp only [decide_true, bind_ok, ↓reduceIte]
    by_cases h2 : a2 = b2 <;> simp [liftFun2, core.cmp.impls.PartialEqU32.eq, h2]
  · simp [h1]

/-- Inserting into the seen set reports whether the key was absent, and adds it. -/
theorem seen_insert {seen seen' : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher
      alloc.alloc.Global} {k : U32 × U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen k = Result.ok (b, seen')) :
    (b = true → ¬ SetMem seen k) ∧ (b = false → SetMem seen k) ∧
      ∀ q, SetMem seen' q ↔ q = k ∨ SetMem seen q :=
  hashset_insert_mem _ _ _ lawfulEq_pair_u32 h

/-! ### The walk -/

private theorem usize_cast_u32 {i : Usize} (h : i.val < 2 ^ 32) : (UScalar.cast .U32 i).val = i.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt h

theorem slice_u32_ne_false {a b : Slice U32}
    (h : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU32) a b =
      Result.ok false) : a.val = b.val := by
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using Result.ok_injective h
  subst hc'
  unfold core.slice.cmp.PartialEqSlice.eq at hc
  split at hc
  · rename_i hlen
    have hlen' : a.val.length = b.val.length := by simpa [Slice.length] using hlen
    generalize a.val = xs at hc hlen' ⊢
    generalize b.val = ys at hc hlen' ⊢
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen'
      | cons y ys =>
        simp only [List.zip_cons_cons, List.allM] at hc
        obtain ⟨c, hc1, hc⟩ := bind_eq_ok hc
        have hc1' : c = decide (x.val = y.val) := by
          simp [liftFun2, core.cmp.impls.PartialEqU32.ne] at hc1
          exact hc1.symm
        subst hc1'
        by_cases hxy : x.val = y.val
        · have hxy' : x = y := UScalar.eq_of_val_eq hxy
          subst hxy'
          simp only [decide_true] at hc
          rw [ih ys hc (by simpa using hlen')]
        · simp [hxy, Pure.pure] at hc
  · simp at hc

private theorem node_ne_bound {n : expr_ast.Node} {i : U32} {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default expr_ast.Node.Insts.CoreCmpPartialEqNode n (.Bound i) = Result.ok b)
    (hb : b = false) : n = .Bound i := by
  subst hb
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using (Result.ok_injective h)
  subst hc'
  change expr_ast.Node.Insts.CoreCmpPartialEqNode.eq n (.Bound i) = Result.ok true at hc
  unfold expr_ast.Node.Insts.CoreCmpPartialEqNode.eq at hc
  cases n <;> simp_all [expr_ast.Node.read_discriminant, lift, core.cmp.impls.PartialEqU32.eq]

/-- The argument loop of `uniform` (`inductive.rs:171-176`) checks that the argument at each
remaining position `j` is the bound variable `depth - 1 - j`. -/
private theorem uniform_loop_ok {t : term.Terms} {ev : env.Environment}
    {e : U32} {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {f : U32} {args : small_args.Arguments} {n : U32} {empty : Bool}
    {s : scope_backend.Storage} {n1 : U32} {empty1 levelsMatch : Bool} {sl : Slice U32} (hw : TermStoreWF t.scope)
    (hlen : sl.val.length < 2 ^ 32) (hdepth : sl.val.length ≤ depth.val) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.uniform_loop it t ev e np depth seen f args n empty s n1 empty1 levelsMatch sl = Result.ok r → r = .Ok () →
      it.iter.slice = sl → it.count.val = it.iter.i →
      ∀ j (hj : j < sl.val.length), it.iter.i ≤ j → j < depth.val ∧
        ∃ b : U32, b.val = depth.val - 1 - j ∧ termCell t.scope (sl.val[j]).val = some (.Bound b) := by
  sorry

/-- Every pair in the seen set is certified, or is one of the enclosing walks `S`. -/
def SeenOK (N : Nat → Option expr_ast.Node) (P : Nat → RawTerm → Prop)
    (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
    (S : List (U32 × U32)) : Prop :=
  ∀ k, SetMem seen k → (∃ r, RawTermDenotes N k.1 r ∧ P k.2.val r) ∨ k ∈ S

private theorem seenOK_insert {N : Nat → Option expr_ast.Node} {P : Nat → RawTerm → Prop}
    {seen seen1 : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {S : List (U32 × U32)} {k : U32 × U32} (h : SeenOK N P seen S)
    (hm : ∀ q, SetMem seen1 q ↔ q = k ∨ SetMem seen q) : SeenOK N P seen1 (k :: S) := by
  intro q hq
  rcases (hm q).mp hq with rfl | hq
  · exact .inr (.head _)
  · rcases h q hq with h1 | h1
    · exact .inl h1
    · exact .inr (.tail _ h1)

private theorem seenOK_close {N : Nat → Option expr_ast.Node} {P : Nat → RawTerm → Prop}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {S : List (U32 × U32)} {k : U32 × U32} {raw : RawTerm} (h : SeenOK N P seen (k :: S))
    (hr : RawTermDenotes N k.1 raw) (hp : P k.2.val raw) : SeenOK N P seen S := by
  intro q hq
  rcases h q hq with h1 | h1
  · exact .inl h1
  · rcases List.mem_cons.mp h1 with rfl | h1
    · exact .inl ⟨raw, hr, hp⟩
    · exact .inr h1

private theorem forall2_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {x : α}, List.Forall₂ R xs ys → xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ R x y
  | [], [], _, _, .nil, h => by simp at h
  | _ :: _, _ :: _, 0, _, .cons hr _, h => by simp at h; subst h; exact ⟨_, rfl, hr⟩
  | _ :: _, _ :: _, i + 1, _, .cons _ hrest, h => by simpa using forall2_getElem? hrest (by simpa using h)

private theorem stack_push {N : Nat → Option expr_ast.Node} {S : List (U32 × U32)} {e d : U32}
    {raw child : RawTerm} (hr : RawTermDenotes N e raw)
    (hS : ∀ k ∈ S, ∀ r, RawTermDenotes N k.1 r → sizeOf raw < sizeOf r) (hc : sizeOf child < sizeOf raw) :
    ∀ k ∈ (e, d) :: S, ∀ r, RawTermDenotes N k.1 r → sizeOf child < sizeOf r := by
  intro k hk r hkr
  rcases List.mem_cons.mp hk with rfl | hk
  · rw [← RawTermDenotes.functional hr hkr]; exact hc
  · exact Nat.lt_trans hc (hS k hk r hkr)

/-- Expression indices on the active uniformity walk. -/
def stackIds (s : List (U32 × U32)) : Finset Nat :=
  (s.map fun k => k.1.val).toFinset

private theorem stackIds_lt {s : List (U32 × U32)} {e : U32}
    (outside : e.val ∉ stackIds s) : (stackIds s).card < 2 ^ 32 := by
  have incl : stackIds s ⊆ Finset.range (2 ^ 32) := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr k.1.hBounds
  have strict : stackIds s ⊂ Finset.range (2 ^ 32) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨incl, fun eq => outside ?_⟩
    rw [eq]
    exact Finset.mem_range.mpr e.hBounds
  simpa using Finset.card_lt_card strict

private theorem stackIds_push {s : List (U32 × U32)} {e d : U32} (outside : e.val ∉ stackIds s) :
    (stackIds ((e, d) :: s)).card = (stackIds s).card + 1 := by
  simp only [stackIds, List.map_cons, List.toFinset_cons]
  exact Finset.card_insert_of_notMem outside

private theorem stackId_absent {N : Nat → Option expr_ast.Node} {s : List (U32 × U32)}
    {e : U32} {raw : RawTerm} (hr : RawTermDenotes N e raw)
    (hS : ∀ k ∈ s, ∀ r, RawTermDenotes N k.1 r → sizeOf raw < sizeOf r) :
    e.val ∉ stackIds s := by
  intro hm
  obtain ⟨k, hk, hval⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have he : k.1 = e := UScalar.eq_of_val_eq hval
  exact Nat.lt_irrefl _ (hS k hk raw (he.symm ▸ hr))

/-- A term whose spine head is not a block type applied to at most `np` arguments. -/
def NotHit (names : List U32) (np : Nat) (e : RawTerm) : Prop :=
  ∀ n us, (RawTerm.spine e).1 = .const n us → n ∈ names → np < (RawTerm.spine e).2.length

/-- `inductive::uniform` (`inductive.rs:149-205`): an accepted walk of `e` under `depth` binders
certifies `Uniform` of its decoded term and keeps every pair of the seen set certified. -/
theorem uniform_sound {t : term.Terms} {ev : env.Environment}
    {names levels : Slice U32} {np : Usize} (hw : TermStoreWF t.scope) (hnp : np.val < 2 ^ 32) :
    ∀ (e depth : U32) (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher
        alloc.alloc.Global) res,
      inductive.uniform t ev e names levels np depth seen = Result.ok res → res.1 = .Ok () →
      ∀ (raw : RawTerm) (S : List (U32 × U32)), RawTermDenotes (termCell t.scope) e raw →
      SeenOK (termCell t.scope) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok false)) seen S →
      (∀ k ∈ S, ∀ r, RawTermDenotes (termCell t.scope) k.1 r → sizeOf raw < sizeOf r) →
      depth.val ≤ (stackIds S).card →
      Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok false)
        depth.val raw ∧
      SeenOK (termCell t.scope) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok false)) res.2 S := by
  sorry

private theorem check_ctor_params_loop_ok {ps names levels : Slice U32} {inp : parse.Input} {np : Usize}
    {unsafe_ : Bool} (hw : TermStoreWF inp.t.scope) (hnp : np.val < 2 ^ 32) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor)
      (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.check_ctor_params_loop ps names levels iter inp np unsafe_ seen = Result.ok r → r = .Ok () →
      SeenOK (termCell inp.t.scope) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES) names
          = Result.ok false)
        (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
          names = Result.ok false)) seen ([] : List _) →
      (∀ c ∈ iter.slice.val.drop iter.i, ∃ raw, RawTermDenotes (termCell inp.t.scope) c.d.ty raw) →
      ∀ c ∈ iter.slice.val.drop iter.i, c.d.unsafe_ = unsafe_ ∧ c.d.params.val = ps.val ∧ c.params = np ∧
        ∀ raw, RawTermDenotes (termCell inp.t.scope) c.d.ty raw →
          Uniform names.val levels.val np.val
            (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
              names = Result.ok false)
            (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
              names = Result.ok false) 0 raw := by
  partial_induct inductive.check_ctor_params_loop
  intro loop ih iter seen r h hr hseen hdec c hc
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · unwind h
      all_goals (cases Result.ok_injective h; cases hr)
    rename_i hun
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · unwind h
      all_goals (cases Result.ok_injective h; cases hr)
    rename_i hbf
    split at h
    · unwind h
      all_goals (cases Result.ok_injective h; cases hr)
    rename_i hnpe
    obtain ⟨⟨r0, seen1⟩, hu, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r0 with
    | Err _ => cases Result.ok_injective h; cases hr
    | Ok _ =>
    have hparams : (iter.slice[iter.i]'hlt).d.params.val = ps.val := by
      have := (vec_ne_u32 hb).not.mp (by simpa using hbf)
      simpa using this
    have hfacts : ∀ raw, RawTermDenotes (termCell inp.t.scope) (iter.slice[iter.i]'hlt).d.ty raw →
        Uniform names.val levels.val np.val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            names = Result.ok false)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            names = Result.ok false) 0 raw := fun raw hraw =>
      (uniform_sound hw hnp _ _ _ _ hu rfl raw ([] : List _) hraw hseen (fun _ hk => by cases hk) (by simp [stackIds])).1
    have hseen1 := fun raw hraw =>
      (uniform_sound hw hnp _ _ _ _ hu rfl raw ([] : List _) hraw hseen
        (fun _ hk => by cases hk) (by simp [stackIds])).2
    rw [hdrop] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have h1 : (iter.slice[iter.i]'hlt).d.unsafe_ = unsafe_ := by simpa using hun
      have h2 : (iter.slice[iter.i]'hlt).params = np :=
        UScalar.eq_of_val_eq (by simpa using hnpe)
      exact ⟨h1, hparams, h2, hfacts⟩
    · have hseen1' : SeenOK (termCell inp.t.scope) (Uniform names.val levels.val np.val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            names = Result.ok false)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            names = Result.ok false)) seen1 ([] : List _) := by
        obtain ⟨raw0, hraw0⟩ := hdec _ (by rw [hdrop]; exact .head _)
        exact hseen1 raw0 hraw0
      exact ih _ _ _ h hr hseen1' (fun c' hc' => hdec c' (by rw [hdrop]; exact List.mem_cons_of_mem _ (by simpa using hc')))
        c (by simpa using hc)
  · rename_i hge
    have : iter.slice.val.length ≤ iter.i := by simpa [Slice.len] using hge
    simp [List.drop_eq_nil_of_le this] at hc

/-- `inductive::check_ctor_params` (`inductive.rs:760-780`): every constructor of an accepted block
has the block's safety, universe parameters and parameter count, and its written type is uniform in
the block's types. -/
theorem check_ctor_params_sound {inp : parse.Input} {ctors : Slice inductive.Ctor} {ps names levels : Slice U32}
    {np : Usize} {unsafe_ : Bool} (hw : TermStoreWF inp.t.scope) (hnp : np.val < 2 ^ 32)
    (hdec : ∀ c ∈ ctors.val, ∃ raw, RawTermDenotes (termCell inp.t.scope) c.d.ty raw)
    (h : inductive.check_ctor_params inp ctors ps np names levels unsafe_ = Result.ok (.Ok ())) :
    ∀ c ∈ ctors.val, c.d.unsafe_ = unsafe_ ∧ c.d.params.val = ps.val ∧ c.params = np ∧
      ∀ raw, RawTermDenotes (termCell inp.t.scope) c.d.ty raw →
        Uniform names.val levels.val np.val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            names = Result.ok false)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            names = Result.ok false) 0 raw := by
  unfold inductive.check_ctor_params at h
  obtain ⟨seen, hs, h⟩ := bind_eq_ok h
  obtain ⟨iter, hit, h⟩ := bind_eq_ok h
  have hnone : ∀ k, ¬ SetMem seen k := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hs
    unwind hs
    all_goals (cases Result.ok_injective hs; simp [SetMem, KernelModel.FiniteMap.empty])
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  have hempty : SeenOK (termCell inp.t.scope) (Uniform names.val levels.val np.val
      (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES) names
        = Result.ok false)
      (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
        names = Result.ok false)) seen ([] : List _) := fun k hk => absurd hk (hnone k)
  intro c hc
  exact check_ctor_params_loop_ok hw hnp _ _ _ h rfl hempty (by simpa using hdec) c (by simpa using hc)

#print axioms uniform_sound
#print axioms check_ctor_params_sound

end Layered.Check
