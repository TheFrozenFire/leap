import Layered.Check.GenerateInner
import Layered.Check.FreshEngine
import Layered.Check.InternName
import Layered.Check.RecursorClosed
import Layered.Check.FreshUniverse

/-!
# Lemmas Around `generate_inner`

Row-table updates, the checkers' gadget state, the known constants of an environment, and the frame of
`check_computation_rules`, used by the phases of `generate_inner` and by the passes around it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- A row of a `foldl` of updates is a row of the start or the update of one of the list's members. -/
theorem foldl_update_some {α : Type} (g : α → U32) (f : α → env.Decl) {n : U32} {d : env.Decl} :
    ∀ (l : List α) (r : U32 → Option env.Decl),
      l.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (g x) (some (f x))) r n = some d →
      r n = some d ∨ ∃ x ∈ l, g x = n ∧ d = f x
  | [], _, h => .inl h
  | x :: l, r, h => by
    rw [List.foldl_cons] at h
    rcases foldl_update_some g f l _ h with h1 | ⟨y, hy, hgy, rfl⟩
    · by_cases hn : n = g x
      · subst hn
        simp only [Function.update_self, Option.some.injEq] at h1
        exact .inr ⟨x, List.mem_cons_self, rfl, h1.symm⟩
      · rw [Function.update_of_ne hn] at h1
        exact .inl h1
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, hgy, rfl⟩

theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ b ∈ l2, ∃ a ∈ l1, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hr t, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := forall₂_exists_left t b h
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem vec_insert_zero {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.insert v 0#usize x = Result.ok v') : v'.val = x :: v.val := by
  unfold alloc.vec.Vec.insert at h
  split at h
  · split at h
    · cases Result.ok_injective h
      simp [alloc.vec.Vec.from, alloc.vec.Vec.val]
    · simp at h
  · simp at h

/-- A checker made by `Checker::with_safety` holds no gadgets yet. -/
theorem with_safety_gadgets {t : term.Terms} {e : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {ps : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety t e ctx st ps unsafe_ = Result.ok ck) : ck.gadgets = none := by
  unfold check.Checker.with_safety at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- A checker holding no gadgets keeps the gadget invariant over any rows. -/
theorem gadgetsInv_none {t : term.Terms} {rows : U32 → Option env.Decl} : GadgetsInv t rows none :=
  fun _ h => by cases h

/-- The known constants of an environment depend only on its name map. -/
theorem known_new_name_map {ev ev' : env.Environment} (h : ev'.name_map = ev.name_map) (ctx : synthetic.Context) :
    nbe.Known.new ev' ctx = nbe.Known.new ev ctx := by
  have hc : ∀ text, synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev' text =
      synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text := fun text => by
    unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env.Environment.impl.name_map
    rw [h]
  unfold nbe.Known.new synthetic.known nbe.Known.resolved
  simp only [hc]

/-- `inductive::check_computation_rules` (`inductive.rs:1750-1755`) grows the term store, keeping its
invariants, and hands on a checking store whose positive verdicts come from the input's checking store or from
its base verdicts, each under a key equal to the output's.

Each recursor's check (`check_recursor_rules`, `inductive.rs:1756-1770`) selects its store with
`package_store` (`parse.rs:1936-1944`): `keep_verdicts_for` (`nbe.rs:678-683`) keeps the map only under an equal
key and clears it otherwise, and base entries are seeded only when the context's key is the base key
(`package_store_from`). `with_safety` keeps the selected store's map and key (`checker_with_safety_store`) and
`into_parts` (`check.rs:221-223`) hands on the engine's store. The verdict map's inserters are
`native::authorized` and `native::record` (`native.rs:134-157`), whose callers are the declaration check's loop,
the native verifier, package recording and queries; the engine does not call them. The one thing assumed is that
the run of `recursor_rules_preserve_types` (`inductive.rs:1771-1814`) keeps `s.native` and `s.verdict_known`:
it has no engine post in the repo, and one would make this clause a theorem.

Negative entries are unconstrained: receipts are owed only for positive entries (`HolderOK`, `VerdictsOK`).
Which fields of the input change is `check_computation_rules_frame`. -/
def ComputationRulesFrame : Prop :=
  ∀ (inp inp' : parse.Input) (recs : Slice env.Decl),
    inductive.check_computation_rules inp recs = Result.ok (.Ok (), inp') →
    StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      TermArenasExtend inp.t.scope inp'.t.scope ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
      (∀ m, (m, true) ∈ inp'.package_verdicts.2.contents.entries →
        ((m, true) ∈ inp.package_verdicts.2.contents.entries ∧ inp'.package_verdicts.1 = inp.package_verdicts.1) ∨
        ((m, true) ∈ inp.base_verdicts.2.contents.entries ∧ inp'.package_verdicts.1 = inp.base_verdicts.1))

/-- An admissible row stays admissible over a larger term store and an environment with the same names. -/
theorem RowOK.mono {t t' : term.Terms} {ev ev' : env.Environment} {d : env.Decl} (h : RowOK t ev d)
    (hn : TermArenasExtend t.scope t'.scope) (hlw : InMemoryArenaWF t.u.levels)
    (hlw' : InMemoryArenaWF t'.u.levels) (hl : ArenaExtends t.u.levels t'.u.levels) (hnm : ev'.names = ev.names) :
    RowOK t' ev' d := by
  obtain ⟨⟨r1, hr1, h1⟩, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨⟨r1, hr1.mono hn, h1⟩, fun val hints hk => ?_, fun np ni nm nmin rules k ind r hk hm => ?_,
    fun np ni ctors rec refl nst all res idx hk =>
      Nat.lt_of_lt_of_le (h4 np ni ctors rec refl nst all res idx hk) (arenaLen_le_of_extends hlw hlw' hl),
    h5, by rw [hnm]; exact h6, by rw [hnm]; exact h7, h8⟩
  · obtain ⟨r, hr, h0⟩ := h2 val hints hk
    exact ⟨r, hr.mono hn, h0⟩
  · obtain ⟨r', hr, h0⟩ := h3 np ni nm nmin rules k ind r hk hm
    exact ⟨r', hr.mono hn, h0⟩

theorem foldl_update_not_mem {n : U32} :
    ∀ (ds : List env.Decl) (r : U32 → Option env.Decl), n ∉ ds.map (·.name) →
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r n = r n
  | [], _, _ => rfl
  | d :: ds, r, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rw [List.foldl_cons, foldl_update_not_mem ds _ hn.2, Function.update_of_ne hn.1]

theorem foldl_update_congr :
    ∀ (ds : List env.Decl) (r r' : U32 → Option env.Decl), (∀ n, n ∉ ds.map (·.name) → r n = r' n) →
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r =
        ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r'
  | [], _, _, h => funext fun n => h n List.not_mem_nil
  | d :: ds, r, r', h => by
    rw [List.foldl_cons, List.foldl_cons]
    refine foldl_update_congr ds _ _ fun n hn => ?_
    by_cases hd : n = d.name
    · subst hd; simp only [Function.update_self]
    · rw [Function.update_of_ne hd, Function.update_of_ne hd]
      exact h n (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hd, hn⟩)

theorem clearRules_name (d : env.Decl) : (clearRules d).name = d.name := by
  unfold clearRules; split <;> rfl

/-- Installing the full rows over their rule-free ones leaves the full rows. -/
theorem foldl_update_clearRules (ds : List env.Decl) (r : U32 → Option env.Decl) :
    ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        ((ds.map clearRules).foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r) =
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r :=
  foldl_update_congr ds _ _ fun n hn => foldl_update_not_mem _ r (by
    rw [List.map_map]; simpa only [Function.comp_def, clearRules_name] using hn)

/-- Native authorization reads the environment only through its declarations and name tables. -/
def AuthorizedEnvCongr : Prop :=
  ∀ (t : term.Terms) (ev ev' : env.Environment) (ctx : synthetic.Context) (n : U32),
    ev'.decls = ev.decls → ev'.checking_cache = ev.checking_cache → ev'.names = ev.names →
    ev'.name_map = ev.name_map → ev'.name_keys = ev.name_keys → ev'.name_intern = ev.name_intern →
    (NativeMatch t ev' ctx n ↔ NativeMatch t ev ctx n)

end Layered.Check
