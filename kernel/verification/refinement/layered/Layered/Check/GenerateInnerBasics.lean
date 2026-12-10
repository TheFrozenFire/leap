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

/-- Checker entry at the input's captured context. The retained value store admits a witness map,
while the actual native map and the base map carry their own keyed receipts. -/
structure GenerationCheckInput (inp : parse.Input) (checks : nbe.Store)
    (rows : U32 → Option env.Decl) : Prop where
  storeOK : StoreOK inp.t.u.levels inp.t.scope
  levelWF : LevelArenaWF inp.t.u.levels
  instOK : InstOK inp.t
  envOK : EnvOK inp.t inp.env inp.context rows
  liveEnvOK : EnvOK inp.t inp.env synthetic.Context.LIVE rows
  captured : inp.context.live = false
  generationBound : inp.context.generation.val ≤ inp.generations.val
  resolutions : KnownResolutions inp.env inp.context inp.context.known
  natReserved :
    (∃ n, (staticWorld inp.t inp.env inp.context inp.context.known).authorized n) →
    NatReservedOK (staticWorld inp.t inp.env inp.context inp.context.known)
  retained :
    (checks.generation = none ∨ checks.generation = some inp.context.generation) →
    ∃ (G : Ghost) (vs : NativeVerdicts),
      StoreInv (staticWorld inp.t inp.env inp.context inp.context.known)
        G { checks with native := vs } inp.env
  holder : HolderOK inp.t inp.env checks.verdict_known checks.native
  base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2

/-- The name tables justify LIVE reserved-name lookups at any row table whose environment invariant
holds at a captured context. -/
theorem EnvOK.live_of_nameTables {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows) (tables : NameTablesOK ev) :
    EnvOK t ev synthetic.Context.LIVE rows := by
  refine { h with reservedNamed := ?_ }
  intro text n _ hresolve
  rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hresolve
  obtain ⟨o, ho, hr⟩ := bind_eq_ok hresolve
  cases Result.ok_injective hr
  exact tables.2.2.2.2.2.1 text n ho

/-- A reset leaves default value storage at an untagged generation. Its value-store invariant can
use the default map in any world. -/
theorem reset_keeping_verdicts_retained {before after : nbe.Store}
    (h : nbe.Store.reset_keeping_verdicts before = Result.ok after) (W : Layered.Nbe.World) (ev : env.Environment) :
    after.generation = none ∧
      ∃ vs : NativeVerdicts, StoreInv W Ghost.init { after with native := vs } ev := by
  obtain ⟨⟨fresh, hf, rfl⟩, _⟩ := reset_keeping_verdicts_spec h
  refine ⟨?_, fresh.native, ?_⟩
  · exact (store_default_spec hf).2.2.2
  · have hinv := (store_default_inv (W := W) (env := ev) hf).1
    exact hinv.transport (hnat := hinv.native) (by cases hinv.clearable; constructor <;> assumption)
      (fun _ _ h => h) rfl rfl (fun _ _ h => h) hinv.cache.scopes hinv.scopesValid hinv.scopesBound
      hinv.lastScopeValid

/-- A store staged at the prior context's generation is discarded after a refresh. -/
theorem GenerationCheckInput.not_retained_after_refresh {inp out : parse.Input} {checks : nbe.Store}
    {rows : U32 → Option env.Decl} (h : GenerationCheckInput inp checks rows)
    (hg : checks.generation = some inp.context.generation)
    (fresh : inp.generations.val < out.context.generation.val) :
    ¬ (checks.generation = none ∨ checks.generation = some out.context.generation) := by
  rw [hg]
  rintro (he | he)
  · cases he
  · have hv := congrArg UScalar.val (Option.some.inj he)
    exact (Nat.not_lt_of_ge h.generationBound) (by simpa only [← hv] using fresh)

/-- `inductive::check_computation_rules` (`inductive.rs`) grows the term store, keeping its invariants, and hands
back a checking store whose positive verdicts come from the store it was handed or from the input's base verdicts,
each under a key equal to the returned store's.

Each recursor's check (`check_recursor_rules`) selects its store with `stage_store` (`parse.rs`): `for_context` keeps
the map only under an equal key, and base entries are seeded only under the base key (`stage_store_from`).
`with_safety` keeps the selected store's map and key (`checker_with_safety_store`), and `into_parts` (`check.rs`)
hands back the engine's store. The verdict map's inserters are `native::authorized` and `native::record`
(`native.rs`), which the engine does not call.

Negative entries are unconstrained: receipts are owed only for positive entries (`HolderOK`, `VerdictsOK`).
Which fields of the input change is `check_computation_rules_frame`. -/
def ComputationRulesFrame : Prop :=
  ∀ (rows : U32 → Option env.Decl) (inp inp' : parse.Input)
    (checks checks' : nbe.Store) (recs : Slice env.Decl),
    inductive.check_computation_rules inp checks recs = Result.ok (.Ok (), inp', checks') →
    GenerationCheckInput inp checks rows →
    (∀ d ∈ recs.val, d.ty.val < termLen inp.t.scope ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ rule ∈ rules.val, rule.rhs.val < termLen inp.t.scope) →
    inp' = { inp with t := inp'.t } ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      TermArenasExtend inp.t.scope inp'.t.scope ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
      (∀ m, (m, true) ∈ checks'.native.contents.entries →
        ((m, true) ∈ checks.native.contents.entries ∧ checks'.verdict_known = checks.verdict_known) ∨
        ((m, true) ∈ inp.base_verdicts.2.contents.entries ∧ checks'.verdict_known = inp.base_verdicts.1)) ∧
      GenerationCheckInput inp' checks' rows

theorem computationRulesFrame : ComputationRulesFrame := by
  sorry

/-- An admissible row stays admissible over a larger term store and an environment with the same names. -/
theorem RowOK.mono {t t' : term.Terms} {ev ev' : env.Environment} {d : env.Decl} (h : RowOK t ev d)
    (hn : TermArenasExtend t.scope t'.scope) (hlw : ArenaWF t.u.levels)
    (hlw' : ArenaWF t'.u.levels) (hl : ArenaExtends t.u.levels t'.u.levels) (hnm : ev'.names = ev.names) :
    RowOK t' ev' d := by
  obtain ⟨⟨r1, hr1, h1⟩, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨⟨r1, hr1.mono hn.cells, h1⟩, fun val hints hk => ?_, fun np ni nm nmin rules k ind r hk hm => ?_,
    fun np ni ctors rec refl nst all res idx hk =>
      Nat.lt_of_lt_of_le (h4 np ni ctors rec refl nst all res idx hk) (arenaLen_le_of_extends hlw hlw' hl),
    h5, by rw [hnm]; exact h6, by rw [hnm]; exact h7, h8⟩
  · obtain ⟨r, hr, h0⟩ := h2 val hints hk
    exact ⟨r, hr.mono hn.cells, h0⟩
  · obtain ⟨r', hr, h0⟩ := h3 np ni nm nmin rules k ind r hk hm
    exact ⟨r', hr.mono hn.cells, h0⟩


/-- The terms read by the computation-rules checker are in range for admissible rows. -/
theorem RowOK.computationHandles {t : term.Terms} {ev : env.Environment} {d : env.Decl}
    (h : RowOK t ev d) (hw : TermStoreWF t.scope) :
    d.ty.val < termLen t.scope ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ rule ∈ rules.val, rule.rhs.val < termLen t.scope := by
  obtain ⟨r, hr, _⟩ := h.1
  refine ⟨rawTermDenotes_lt hw hr, ?_⟩
  intro np ni nm nmin rules k ind hk rule hm
  obtain ⟨r, hr, _⟩ := h.2.2.1 np ni nm nmin rules k ind rule hk hm
  exact rawTermDenotes_lt hw hr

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
    (∀ m, lookupDeclInMap ev'.decls m = lookupDeclInMap ev.decls m) → ev'.checking_cache = ev.checking_cache → ev'.names = ev.names →
    ev'.name_map = ev.name_map → ev'.name_keys = ev.name_keys → ev'.name_intern = ev.name_intern →
    (NativeMatch t ev' ctx n ↔ NativeMatch t ev ctx n)

end Layered.Check
