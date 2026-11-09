import Proof.Nbe.ConvLoop
import Proof.Nbe.ComparisonCacheBC
import Proof.Nbe.SameClosureBC
import Proof.Nbe.FamilyFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A conversion step bounds both its state and any successor comparison. -/
def ConvStepFootprintPost (W : World) (names : verified_arena.Arena env.NameKey) (n : Nat)
    (self : nbe.Engine) (out : core.result.Result nbe.Step nbe.Failure × nbe.Engine) : Prop :=
  LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    ∀ x y, out.1 = .Ok (.Next x y) →
      PrefixValReads W n (Rd.ofEngine names out.2) x ∧ PrefixValReads W n (Rd.ofEngine names out.2) y

/-- Conversion transitions preserve the common local prefix of their operands. -/
def ConvStepFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self x y out, f self x y = ok out → ∀ G Δ a b,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
    ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
    G.UsableVal Δ x → G.UsableVal Δ y →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → b.LocalPrefix W n →
      ConvStepFootprintPost W names n self out

/-- The conversion traversal's output engine on either exit path. -/
def convLoopEngine : ConvLoopResult → nbe.Engine
  | .inl (en, _, _, _, _) => en
  | .inr (_, en) => en

/-- Conversion traversal bounds local creation by the current comparison pair. -/
def ConvLoopFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → nbe.V → nbe.V → ConvTrace → Usize → env.Environment →
      Result ConvLoopResult) : Prop :=
  ∀ self x y curX curY visited eager env out, f self x y curX curY visited eager env = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) curX a →
    ReadsVal (Rd.ofEngine names self) curY b → a.Below Δ.depth → b.Below Δ.depth →
    G.UsableVal Δ curX → G.UsableVal Δ curY →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → b.LocalPrefix W n →
      LocalFootprint n self (convLoopEngine out) ∧ StorePrefixInv W (Rd.ofEngine names (convLoopEngine out))

/-- Guarding conversion retains the callback's state and successor-prefix guarantees. -/
theorem guarded_conv_footprint {W names}
    (inst : core.ops.function.FnOnce nbe.Engine.conv.closure nbe.Engine
      (core.result.Result nbe.Step nbe.Failure × nbe.Engine))
    (safe : ConvStepFootprintContract W names (fun self x y => inst.call_once (x, y) self)) :
    ConvStepFootprintContract W names (fun self x y => nbe.Engine.guarded inst self (x, y)) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold nbe.Engine.guarded at call
  obtain ⟨depth, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun _ _ h => by cases h⟩
  · obtain ⟨⟨r, en⟩, callback, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact safe _ x y _ callback G Δ a b (inv.control self.probe self.aborted depth)
      hx hy ba bb ux uy n prefixes withinA withinB

/-- Cache probing and guarded successor comparisons preserve the current pair's prefix. -/
theorem convVisit_footprint {W names fs} (ih : CoreSpec W names fs)
    (step : ConvStepFootprintContract W names (fun self x y =>
      Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once fs (x, y) self))
    (loop : ConvLoopFootprintContract W names (Proof.Core.conv_loop0 fs))
    {self x y curX curY visited eager env out G Δ a b n}
    (call : convVisit fs self x y curX curY visited eager env = ok out)
    (inv : Inv W G Δ names self) (hx : ReadsVal (Rd.ofEngine names self) curX a)
    (hy : ReadsVal (Rd.ofEngine names self) curY b) (ba : a.Below Δ.depth) (bb : b.Below Δ.depth)
    (ux : G.UsableVal Δ curX) (uy : G.UsableVal Δ curY)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (withinA : a.LocalPrefix W n)
    (withinB : b.LocalPrefix W n) :
    LocalFootprint n self (convLoopEngine out) ∧ StorePrefixInv W (Rd.ofEngine names (convLoopEngine out)) := by
  unfold convVisit at call
  repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
      cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes⟩
    · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨result, en1⟩, stepped, call⟩ := bind_eq_ok call
      obtain ⟨foot1, prefixes1, bounded1⟩ := guarded_conv_footprint
        ⟨Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once fs⟩
        step self curX curY _ stepped G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ :=
        NeedsBC.guardedConv W names fs ih.conv_closure_call_once self curX curY _ stepped
          G Δ a b inv hx hy ba bb ux uy
      cases result with
      | Err err =>
        repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
        cases Result.ok_injective call
        exact ⟨foot1, prefixes1⟩
      | Ok result =>
        cases result with
        | Done verdict =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          cases Result.ok_injective call
          exact ⟨foot1, prefixes1⟩
        | Next newX newY =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          obtain ⟨a', b', hx', hy', ba', bb', ux', uy', _⟩ := result1 (.Next newX newY) rfl
          obtain ⟨⟨a'', hx'', withinA'⟩, ⟨b'', hy'', withinB'⟩⟩ := bounded1 newX newY rfl
          cases Reads.functional hx'' hx'
          cases Reads.functional hy'' hy'
          have pair : (G.pairOrigin curX curY).Allows Δ1 := frame1.allows (LocalOrigin.join_allows ux uy)
          obtain ⟨foot2, prefixes2⟩ := loop en1 x y newX newY _ eager env out call G1 Δ1 a' b' inv1 hx' hy'
            (ba' _ (by rw [frame1.depth]; exact ⟨ba, bb⟩))
            (bb' _ (by rw [frame1.depth]; exact ⟨ba, bb⟩))
            (ux' _ pair) (uy' _ pair) n prefixes1 withinA' withinB'
          exact ⟨foot1.trans foot2, prefixes2⟩

/-- Identity, read-only closure tests and probe controls precede prefix-preserving traversal. -/
theorem conv_loop0_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (step : ConvStepFootprintContract W names (fun self x y =>
      Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once fs (x, y) self))
    (loop : ConvLoopFootprintContract W names (Proof.Core.conv_loop0 fs)) :
    ConvLoopFootprintContract W names (Proof.Core.conv_loop0 (Proof.Core.body fs)) := by
  intro self x y curX curY visited eager env out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  dsimp only [Proof.Core.conv_loop0, Proof.Core.body] at call
  simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at call
  split at call
  · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
    obtain ⟨⟨same, en1⟩, compared, call⟩ := bind_eq_ok call
    have sameEngine : en1 = self := (same_closure_read compared inv hx hy).1
    subst en1
    cases same with
    | Err err =>
      repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
      cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes⟩
    | Ok same =>
      cases same with
      | true =>
        repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
        cases Result.ok_injective call
        exact ⟨.refl _ _, prefixes⟩
      | false =>
        have visit : ∀ probe, convVisit fs {self with probe} x y curX curY visited eager env = ok out →
            LocalFootprint n self (convLoopEngine out) ∧ StorePrefixInv W (Rd.ofEngine names (convLoopEngine out)) := by
          intro probe call
          exact convVisit_footprint ih step loop (self := {self with probe}) call (inv.probeControls probe self.exhausted)
            hx hy ba bb ux uy prefixes withinA withinB
        cases probe : self.probe with
        | none =>
          repeat' (first | dsimp! at call | simp only [probe, bind_ok, Aeneas.Std.bind_assoc] at call)
          apply visit none
          unfold convVisit
          repeat' (first | dsimp! | simp only [bind_ok, Aeneas.Std.bind_assoc])
          exact call
        | some left =>
          repeat' (first | dsimp! at call | simp only [probe, bind_ok, Aeneas.Std.bind_assoc] at call)
          split at call
          · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            cases Result.ok_injective call
            exact ⟨.refl _ _, prefixes⟩
          · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            obtain ⟨left', _, call⟩ := bind_eq_ok call
            repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            apply visit (some left')
            unfold convVisit
            repeat' (first | dsimp! | simp only [bind_ok, Aeneas.Std.bind_assoc])
            exact call

/-- Recording comparison verdicts preserves readings and the tables used by local-prefix evidence. -/
theorem record_comparisons_prefix_tables (names : verified_arena.Arena env.NameKey)
    (iter self eager verdict self')
    (call : nbe.Engine.conv_loop1 iter self eager verdict = ok self') :
    StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names self') ∧
      self'.s.locals = self.s.locals ∧ self'.s.eval = self.s.eval ∧ self'.s.local_ids = self.s.local_ids := by
  revert iter self self'
  partial_induct nbe.Engine.conv_loop1
  intro recurse ih iter self self' call
  cases iter with
  | mk keys =>
    cases keys with
    | nil =>
      simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at call
      cases Result.ok_injective call
      exact ⟨.refl _, rfl, rfl, rfl⟩
    | cons key keys =>
      simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at call
      cases verdict with
      | true =>
        simp only [ite_true] at call
        obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨growth, locals, eval, ids⟩ := ih _ _ _ call
        exact ⟨(comparisons_store_extends _ _ _ _).trans growth, locals, eval, ids⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at call
        split at call
        · exact ih _ _ _ call
        · obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨growth, locals, eval, ids⟩ := ih _ _ _ call
          exact ⟨(comparisons_store_extends _ _ _ _).trans growth, locals, eval, ids⟩

/-- Conversion composes its traversal footprint with comparison-cache recording. -/
theorem conv_footprint_body {W names fs}
    (loop : ConvLoopFootprintContract W names (Proof.Core.conv_loop0 fs)) :
    Scalar2FootprintContract W names (Proof.Core.conv (Proof.Core.body fs)) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  dsimp only [Proof.Core.conv, Proof.Core.body] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨result, traversed, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1⟩ := loop self x y x y _ _ self.env result traversed G Δ a b inv hx hy ba bb ux uy
    n prefixes withinA withinB
  cases result with
  | inr result =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1⟩
  | inl result =>
    obtain ⟨en, curX, curY, visited, verdict⟩ := result
    simp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter, bind_ok] at call
    obtain ⟨en', recorded, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨growth, locals, eval, ids⟩ := record_comparisons_prefix_tables names _ _ _ _ _ recorded
    exact ⟨foot.trans (.of_eq (congrArg (fun tab => tab.contents) ids)),
      prefixes1.transfer growth locals eval⟩

end Kernel.Proof.Nbe
