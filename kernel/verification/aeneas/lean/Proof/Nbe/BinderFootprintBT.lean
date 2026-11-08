import Proof.Nbe.TypingBodies
import Proof.Nbe.UnderFootprint
import Proof.Nbe.SortFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Term inference preserves the source prefix at either checking grade. -/
def InferFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Bool → nbe.EnvId → U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ check, EvalFootprintContract W names (fun self env e => f self check env e)

/-- A binder callback's value stays in the common prefix of its environment, source and argument. -/
def InferBinderFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → U32 → nbe.V →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env e v out, f self env e v = ok out → ∀ G Δ σ a,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    ReadsVal (Rd.ofEngine names self) v a → σ.Below Δ.depth → a.Below Δ.depth →
    G.UsableEnv Δ env → G.UsableVal Δ v → TermScoped W Δ.termLocals.length e →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e →
      σ.LocalPrefix W n → a.LocalPrefix W n → PrefixPost W names n self out

/-- A level callback preserves the prefix shared by its environment, source and argument. -/
def InferLevelBinderFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → U32 → nbe.V →
      Result (core.result.Result U32 nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env e v out, f self env e v = ok out → ∀ G Δ σ a,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    ReadsVal (Rd.ofEngine names self) v a → σ.Below Δ.depth → a.Below Δ.depth →
    G.UsableEnv Δ env → G.UsableVal Δ v → TermScoped W Δ.termLocals.length e →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e →
      σ.LocalPrefix W n → a.LocalPrefix W n → ReadFootprintPost W names n self out (fun _ _ => True)

/-- A captured value and binder argument jointly bound a level callback's local creations. -/
def ValueBinderLevelFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result U32 nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self p x out, f self p x = ok out → ∀ G Δ P X,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
    ReadsVal (Rd.ofEngine names self) x X → P.Below Δ.depth → X.Below Δ.depth →
    G.UsableVal Δ p → G.UsableVal Δ x →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → P.LocalPrefix W n → X.LocalPrefix W n →
      ReadFootprintPost W names n self out (fun _ _ => True)

/-- Instantiation evaluates a Pi body or infers a delayed lambda type within its captures' common prefix. -/
theorem instantiate_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions)
    (eval : EvalFootprintContract W names (Proof.Core.eval fs))
    (infer : InferFootprintContract W names (Proof.Core.infer fs)) :
    Val2FootprintContract W names (Proof.Core.instantiate (Proof.Core.body fs)) := by
  intro self p arg out call G Δ P A inv hp ha bp ba up ua n prefixes within argWithin
  cases hp with
  | @pi _ dom env body σ hv henv =>
    obtain ⟨slot, stored, raw⟩ := Option.map_eq_some_iff.mp hv
    have parts := inv.handles.slots p slot stored
    rw [raw] at parts
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at call
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp only [hv1, hv2, bind_ok] at call
    obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
    obtain ⟨growth, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
      extend_spec names self env arg inner en σ A inv.store.extended extended henv ha
    obtain ⟨G1, inv1, _, _, _, _, usable, _⟩ :=
      inv.extend growth ready (extend_clearable inv.clearable extended).extended old fresh entries returned
        (EnvRep.isSome henv) (Reads.isSome ha) (parts.2.1 _ up) ua
    obtain ⟨foot, prefixes1, result⟩ := eval _ inner body out call G1 Δ (σ.push A)
      inv1 reading (bp.push ba) usable (inv.termScopes.closures p _ hv up).2 n
        (prefixes.transfer growth rfl rfl) within.2.2 (within.2.1.push argWithin)
    exact ⟨(LocalFootprint.of_eq rfl).trans foot, prefixes1, result⟩
  | @lamType _ dom env body D σ hv hd henv =>
    obtain ⟨slot, stored, raw⟩ := Option.map_eq_some_iff.mp hv
    have parts := inv.handles.slots p slot stored
    rw [raw] at parts
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at call
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp only [hv1, hv2, bind_ok] at call
    obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
    obtain ⟨growth, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
      extend_spec names self env arg inner en σ A inv.store.extended extended henv ha
    obtain ⟨G1, inv1, _, _, _, _, usable, _⟩ :=
      inv.extend growth ready (extend_clearable inv.clearable extended).extended old fresh entries returned
        (EnvRep.isSome henv) (Reads.isSome ha) (parts.2.2.2.1 _ up) ua

    obtain ⟨foot, prefixes1, result⟩ := infer false _ inner body out call G1 Δ (σ.push A)
      inv1 reading (bp.2.push ba) usable (inv.termScopes.closures p _ hv up) n
        (prefixes.transfer growth rfl rfl) within.2.2 (within.2.1.push argWithin)
    exact ⟨(LocalFootprint.of_eq rfl).trans foot, prefixes1, result⟩
  | neutral hv | lam hv | sort hv | nat hv | str hv | unused hv =>
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at call
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp [hv1, hv2] at call

/-- Full inference under a supplied binder argument preserves its captures' common local prefix. -/
theorem infer_compound_closure_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (infer : InferFootprintContract W names (Proof.Core.infer fs)) :
    InferBinderFootprintContract W names (fun self env body a =>
      Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs) (env, body) (self, a)) := by
  intro self env body a out call G Δ σ ca inv henv ha hb hba hu hua terms n prefixes term within argWithin
  dsimp only [Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
  obtain ⟨growth, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
    extend_spec names self env a inner en σ ca inv.store.extended extended henv ha
  obtain ⟨G1, inv1, _, _, _, _, usable, _⟩ :=
    inv.extend growth ready (extend_clearable inv.clearable extended).extended old fresh entries returned
      (EnvRep.isSome henv) (Reads.isSome ha) hu hua

  obtain ⟨foot, prefixes1, result⟩ := infer true _ inner body out call G1 Δ (σ.push ca)
    inv1 reading (hb.push hba) usable terms n (prefixes.transfer growth rfl rfl) term
      (within.push argWithin)
  exact ⟨(LocalFootprint.of_eq rfl).trans foot, prefixes1, result⟩

/-- The checked-lambda callback is the same full-inference binder operation. -/
theorem checked_type_closure_closure_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (infer : InferFootprintContract W names (Proof.Core.infer fs)) :
    InferBinderFootprintContract W names (fun self env body a =>
      Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs) (env, body) (self, a)) :=
  infer_compound_closure_footprint_body W names fs infer

/-- Binder inference followed by sort inspection preserves the argument's and captures' local prefix. -/
theorem inferLevelBinder_footprint {W names fs} (ih : CoreSpec W names fs) (check : Bool)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs)) :
    InferLevelBinderFootprintContract W names (inferLevelBinderBT fs check) := by
  intro self env body a out call G Δ σ ca inv henv ha hb hba hu hua terms n prefixes term within argWithin
  unfold inferLevelBinderBT at call
  obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
  obtain ⟨growth, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
    extend_spec names self env a inner en σ ca inv.store.extended extended henv ha
  obtain ⟨G1, inv1, _, _, _, _, usable, _⟩ :=
    inv.extend growth ready (extend_clearable inv.clearable extended).extended old fresh entries returned
      (EnvRep.isSome henv) (Reads.isSome ha) hu hua

  obtain ⟨⟨r, en1⟩, inferred, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, result⟩ := infer check _ inner body _ inferred G1 Δ (σ.push ca)
    inv1 reading (hb.push hba) usable terms n (prefixes.transfer growth rfl rfl) term
      (within.push argWithin)
  have foot0 := (LocalFootprint.of_eq rfl).trans foot
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot0, prefixes1, fun _ _ => trivial⟩
  | Ok t =>
    obtain ⟨G2, Δ2, hg2, hf2, inv2, growth2, result2⟩ :=
      ih.infer _ check inner body _ inferred G1 Δ (σ.push ca) inv1 reading (hb.push hba) usable terms
    obtain ⟨T, hT, scopeBound, usableT, _⟩ := result2 t rfl
    obtain ⟨T', hT', bounded⟩ := result t rfl
    cases Reads.functional hT' hT
    obtain ⟨foot2, prefixes2⟩ := sort en1 t out call G2 Δ2 T inv2 hT
      (scopeBound _ (hf2.depth ▸ (hb.push hba))) (usableT _ (hf2.allows (LocalOrigin.join_allows usable (termOrigin_allows W Δ body)))) n prefixes1 bounded
    exact ⟨foot0.trans foot2, prefixes2, fun _ _ => trivial⟩

/-- The checked-Pi callback inherits its binder inference and sort-inspection footprint. -/
theorem checked_type_closure_closure_1_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs)) :
    InferLevelBinderFootprintContract W names (fun self env body a =>
      Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once
        (Proof.Core.body fs) (env, body) (self, a)) := by
  intro self env body a out call
  dsimp only [Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once,
    Proof.Core.body] at call
  apply inferLevelBinder_footprint ih true infer sort self env body a out ?_
  unfold inferLevelBinderBT Proof.Core.infer Proof.Core.sort_level
  convert call using 1
  apply congrArg (fun k => nbe.Engine.extend self env a >>= k)
  funext z
  rcases z with ⟨inner, en⟩
  apply congrArg (fun k => Proof.Core.infer fs en true inner body >>= k)
  funext z
  rcases z with ⟨r, en1⟩
  cases r <;> rfl

/-- The inference-Pi callback preserves the prefix at its captured checking grade. -/
theorem infer_compound_closure_1_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs)) (check : Bool) :
    InferLevelBinderFootprintContract W names (fun self env body a =>
      Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once
        (Proof.Core.body fs) (env, check, body) (self, a)) := by
  intro self env body a out call
  dsimp only [Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once,
    Proof.Core.body] at call
  apply inferLevelBinder_footprint ih check infer sort self env body a out ?_
  unfold inferLevelBinderBT Proof.Core.infer Proof.Core.sort_level
  convert call using 1
  apply congrArg (fun k => nbe.Engine.extend self env a >>= k)
  funext z
  rcases z with ⟨inner, en⟩
  apply congrArg (fun k => Proof.Core.infer fs en check inner body >>= k)
  funext z
  rcases z with ⟨r, en1⟩
  cases r <;> rfl

/-- The type-level binder callback composes instantiation and recursive level footprints. -/
theorem type_level_closure_closure_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs))
    (level : ScalarFootprintContract W names (Proof.Core.type_level fs)) :
    ValueBinderLevelFootprintContract W names (fun self p x =>
      Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        (Proof.Core.body fs) p (self, x)) := by
  intro self p x out call G Δ P X inv hp hx bp bx up ux n prefixes within argWithin
  dsimp only [Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, instantiated, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, result⟩ :=
    instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux n prefixes within argWithin
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1, fun _ _ => trivial⟩
  | Ok b =>
    obtain ⟨G1, Δ1, hg1, hf1, inv1, growth1, result1⟩ :=
      ih.instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux
    obtain ⟨B, hB, scopeB, usableB, _⟩ := result1 b rfl
    obtain ⟨B', hB', bounded⟩ := result b rfl
    cases Reads.functional hB' hB
    obtain ⟨foot2, prefixes2⟩ := level en b out call G1 Δ1 B inv1 hB
      (scopeB _ ⟨hf1.depth ▸ bp, hf1.depth ▸ bx⟩)
      (usableB _ (hf1.allows (LocalOrigin.join_allows up ux))) n prefixes1 bounded
    exact ⟨foot.trans foot2, prefixes2, fun _ _ => trivial⟩

/-- The checked lambda-type binder callback composes instantiation, full typing and sort footprints. -/
theorem checked_type_closure_closure_2_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs))
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs)) :
    ValueBinderLevelFootprintContract W names (fun self p x =>
      Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        (Proof.Core.body fs) p (self, x)) := by
  intro self p x out call G Δ P X inv hp hx bp bx up ux n prefixes within argWithin
  dsimp only [Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, instantiated, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, result⟩ :=
    instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux n prefixes within argWithin
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1, fun _ _ => trivial⟩
  | Ok b =>
    obtain ⟨G1, Δ1, hg1, hf1, inv1, growth1, result1⟩ :=
      ih.instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux
    obtain ⟨B, hB, scopeB, usableB, _⟩ := result1 b rfl
    obtain ⟨B', hB', boundedB⟩ := result b rfl
    cases Reads.functional hB' hB
    have belowB := scopeB _ ⟨hf1.depth ▸ bp, hf1.depth ▸ bx⟩
    have useB := usableB _ (hf1.allows (LocalOrigin.join_allows up ux))
    obtain ⟨⟨r2, en2⟩, typed, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2, result2⟩ :=
      checked en b _ typed G1 Δ1 B inv1 hB belowB useB n prefixes1 boundedB
    cases r2 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot.trans foot2, prefixes2, fun _ _ => trivial⟩
    | Ok t =>
      obtain ⟨G2, Δ2, hg2, hf2, inv2, growth2, resultT⟩ :=
        ih.checked_type en b _ typed G1 Δ1 B inv1 hB belowB useB
      obtain ⟨T, hT, scopeT, usableT, _⟩ := resultT t rfl
      obtain ⟨T', hT', boundedT⟩ := result2 t rfl
      cases Reads.functional hT' hT
      obtain ⟨foot3, prefixes3⟩ := sort en2 t out call G2 Δ2 T inv2 hT
        (scopeT _ (hf2.depth ▸ belowB)) (usableT _ (hf2.allows useB)) n prefixes2 boundedT
      exact ⟨(foot.trans foot2).trans foot3, prefixes3, fun _ _ => trivial⟩


/-- A captured-value level callback keeps its shared prefix through binder entry and exit. -/
theorem under_value_level_footprint {W names G Δ self dom D p P out n}
    (fn : core.ops.function.FnOnce nbe.V (nbe.Engine × nbe.V)
      (core.result.Result U32 nbe.Failure × nbe.Engine))
    (callback : ValueBinderLevelFootprintContract W names
      (fun en p x => fn.call_once p (en, x)))
    (call : nbe.Engine.under fn self dom p = ok out)
    (inv : Inv W G Δ names self) (hd : ReadsVal (Rd.ofEngine names self) dom D)
    (hp : ReadsVal (Rd.ofEngine names self) p P) (bd : D.Below Δ.depth) (bp : P.Below Δ.depth)
    (ud : G.UsableVal Δ dom) (up : G.UsableVal Δ p)
    (domWithin : D.LocalPrefix W n) (within : P.LocalPrefix W n) :
    ReadFootprintPost W names n self out (fun _ _ => True) := by
  apply under_footprint_contract fn (fun _ _ => True) call inv hd domWithin
  intro en x G1 Δ1 result entry argWithin invoked
  obtain ⟨hp1, bp1, up1⟩ := entry.val hp bp up
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  exact callback en p x result invoked G1 Δ1 P (.rigidVar Δ.depth D) entry.inv hp1 entry.reads
    bp1 bx up1 ux n entry.inv.prefixes within argWithin

/-- A source-body callback retains its captured environment's prefix under a fresh argument. -/
theorem under_infer_footprint {W names G Δ self dom D env body σ out n}
    (fn : core.ops.function.FnOnce (nbe.EnvId × U32) (nbe.Engine × nbe.V)
      (core.result.Result nbe.V nbe.Failure × nbe.Engine))
    (callback : InferBinderFootprintContract W names
      (fun en env body x => fn.call_once (env, body) (en, x)))
    (call : nbe.Engine.under fn self dom (env, body) = ok out)
    (inv : Inv W G Δ names self) (hd : ReadsVal (Rd.ofEngine names self) dom D)
    (he : EnvRep (Rd.ofEngine names self) env σ) (bd : D.Below Δ.depth) (be : σ.Below Δ.depth)
    (ud : G.UsableVal Δ dom) (ue : G.UsableEnv Δ env) (terms : TermScoped W Δ.termLocals.length body)
    (domWithin : D.LocalPrefix W n) (within : σ.LocalPrefix W n) (term : TermScoped W n body) :
    PrefixPost W names n self out := by
  apply under_footprint_contract fn (fun R v => PrefixValReads W n R v) call inv hd domWithin
  intro en x G1 Δ1 result entry argWithin invoked
  obtain ⟨he1, be1, ue1⟩ := entry.env he be ue
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  exact callback en env body x result invoked G1 Δ1 σ (.rigidVar Δ.depth D) entry.inv he1 entry.reads
    be1 bx ue1 ux (by rw [entry.frame.termLocals]; exact terms) n entry.inv.prefixes term within argWithin

/-- Source-body level callbacks preserve the same prefix through fresh allocation and depth restoration. -/
theorem under_infer_level_footprint {W names G Δ self dom D env body σ out n}
    (fn : core.ops.function.FnOnce (nbe.EnvId × U32) (nbe.Engine × nbe.V)
      (core.result.Result U32 nbe.Failure × nbe.Engine))
    (callback : InferLevelBinderFootprintContract W names
      (fun en env body x => fn.call_once (env, body) (en, x)))
    (call : nbe.Engine.under fn self dom (env, body) = ok out)
    (inv : Inv W G Δ names self) (hd : ReadsVal (Rd.ofEngine names self) dom D)
    (he : EnvRep (Rd.ofEngine names self) env σ) (bd : D.Below Δ.depth) (be : σ.Below Δ.depth)
    (ud : G.UsableVal Δ dom) (ue : G.UsableEnv Δ env) (terms : TermScoped W Δ.termLocals.length body)
    (domWithin : D.LocalPrefix W n) (within : σ.LocalPrefix W n) (term : TermScoped W n body) :
    ReadFootprintPost W names n self out (fun _ _ => True) := by
  apply under_footprint_contract fn (fun _ _ => True) call inv hd domWithin
  intro en x G1 Δ1 result entry argWithin invoked
  obtain ⟨he1, be1, ue1⟩ := entry.env he be ue
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  exact callback en env body x result invoked G1 Δ1 σ (.rigidVar Δ.depth D) entry.inv he1 entry.reads
    be1 bx ue1 ux (by rw [entry.frame.termLocals]; exact terms) n entry.inv.prefixes term within argWithin

end Kernel.Proof.Nbe
