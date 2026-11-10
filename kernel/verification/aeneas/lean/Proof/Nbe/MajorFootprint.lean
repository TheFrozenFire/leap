import Proof.Nbe.ReductionMajor
import Proof.Nbe.BinderFootprintBT
import Proof.Nbe.ConstantFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The major-premise telescope loop stays within its type and remaining arguments' common prefix. -/
def MajorLoopFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ iter self constant levels ty out,
    Proof.Core.major_premise_loop fs iter self constant levels ty = ok out →
    ∀ G Δ T args key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) ty T →
      ScopedBy key T → UsableBy o (G.handles.val ty) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o (iter.slice.val.drop iter.i) args →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → T.LocalPrefix W n →
        (∀ a ∈ args, a.LocalPrefix W n) →
        PrefixPost W names n self (match out with | .inl p | .inr p => p)

/-- Computing a major-premise type preserves the common prefix of the supplied arguments. -/
def MajorFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self constant levels pre out,
    Proof.Core.major_premise fs self constant levels pre = ok out →
    ∀ G Δ us args key o, Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads levels us →
      key Δ.depth → o.Allows Δ → ArgsIn (Rd.ofEngine names self) G key o pre.val args →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → (∀ a ∈ args, a.LocalPrefix W n) →
        PrefixPost W names n self out

/-- Telescope iteration composes weak-head, instantiation and domain footprints. -/
theorem major_premise_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (inst : Val2FootprintContract W names (Proof.Core.instantiate fs))
    (loop : MajorLoopFootprintContract W names fs) :
    MajorLoopFootprintContract W names (Proof.Core.body fs) := by
  intro iter self constant levels ty out call G Δ T args key o inv read below usable hk hu reads
    n prefixes bounded argsBounded
  dsimp only [Proof.Core.major_premise_loop, Proof.Core.body] at call
  obtain ⟨⟨arg, iter'⟩, next, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining next
  cases arg with
  | none =>
    repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
    obtain ⟨⟨r, en⟩, reduced, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, bounded1⟩ :=
      whnf self ty _ reduced G Δ T inv read (below _ hk) (usable _ hu) n prefixes bounded
    cases r with
    | Err err =>
      repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1, fun _ he => by cases he⟩
    | Ok p =>
      obtain ⟨G1, Δ1, _, frame1, inv1, _, result1⟩ := ih.whnf self ty _ reduced G Δ T inv read
        (below _ hk) (usable _ hu)
      obtain ⟨P, hp, bp, up, _⟩ := result1 p rfl
      obtain ⟨P', hp', within⟩ := bounded1 p rfl
      cases Reads.functional hp' hp
      repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
      obtain ⟨view, viewed, call⟩ := bind_eq_ok call
      cases Result.ok_injective viewed
      obtain ⟨b, tested, call⟩ := bind_eq_ok call
      split at call
      · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
        obtain ⟨⟨r2, en2⟩, domain, call⟩ := bind_eq_ok call
        repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
        cases Result.ok_injective call
        obtain ⟨foot2, prefixes2, bounded2⟩ := ih.lam_domain_footprint en p _ domain G1 Δ1 P inv1 hp
          (frame1.depth ▸ bp _ (below _ hk)) (up _ (frame1.usable (usable _ hu))) n prefixes1 within
        exact ⟨foot1.trans foot2, prefixes2, bounded2⟩
      · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
        cases Result.ok_injective call
        exact ⟨foot1, prefixes1, fun _ he => by cases he⟩
  | some arg =>
    rw [remaining] at reads
    cases reads with
    | @cons _ A _ rest hA restReads =>
      obtain ⟨hA, bA, uA⟩ := hA
      have withinA := argsBounded A (by simp)
      have withinRest : ∀ a ∈ rest, a.LocalPrefix W n := fun a ha => argsBounded a (by simp [ha])
      repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
      obtain ⟨⟨r, en⟩, reduced, call⟩ := bind_eq_ok call
      obtain ⟨foot1, prefixes1, bounded1⟩ :=
        whnf self ty _ reduced G Δ T inv read (below _ hk) (usable _ hu) n prefixes bounded
      cases r with
      | Err err =>
        repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
        cases Result.ok_injective call
        exact ⟨foot1, prefixes1, fun _ he => by cases he⟩
      | Ok p =>
        obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.whnf self ty _ reduced G Δ T inv read
          (below _ hk) (usable _ hu)
        obtain ⟨P, hp, bp, up, _⟩ := result1 p rfl
        obtain ⟨P', hp', within⟩ := bounded1 p rfl
        cases Reads.functional hp' hp
        repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
        obtain ⟨view, viewed, call⟩ := bind_eq_ok call
        cases Result.ok_injective viewed
        obtain ⟨b, tested, call⟩ := bind_eq_ok call
        split at call
        · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          obtain ⟨⟨r2, en2⟩, applied, call⟩ := bind_eq_ok call
          have usableA1 : UsableBy o (G1.handles.val arg) := by rw [ghost1.valBT hA]; exact uA
          have belowP1 := frame1.depth ▸ bp _ (below _ hk)
          have belowA1 := frame1.depth ▸ bA _ hk
          have useP1 := up _ (frame1.usable (usable _ hu))
          have useA1 := usableA1 _ (frame1.usable hu)
          obtain ⟨foot2, prefixes2, bounded2⟩ := inst en p arg _ applied G1 Δ1 P A inv1 hp
            (hA.mono growth1) belowP1 belowA1 useP1 useA1 n prefixes1 within withinA
          cases r2 with
          | Err err =>
            repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            cases Result.ok_injective call
            exact ⟨foot1.trans foot2, prefixes2, fun _ he => by cases he⟩
          | Ok t =>
            obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ := ih.instantiate en p arg _ applied
              G1 Δ1 P A inv1 hp (hA.mono growth1) belowP1 belowA1 useP1 useA1
            obtain ⟨B, hB, bB, uB, _⟩ := result2 t rfl
            obtain ⟨B', hB', withinB⟩ := bounded2 t rfl
            cases Reads.functional hB' hB
            repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            have origin : (G1.pairOrigin p arg).Refines o :=
              LocalOrigin.Refines.join (up.trans usable) usableA1
            obtain ⟨foot3, prefixes3, bounded3⟩ := loop iter' en2 constant levels t out call G2 Δ2 B rest key o
              inv2 hB (fun k hk => bB k ⟨bp k (below k hk), bA k hk⟩) (uB.trans origin)
              (by rw [frame2.depth, frame1.depth]; exact hk) (frame2.usable (frame1.usable hu))
              (ArgsIn.grow (ArgsIn.grow restReads growth1 ghost1) growth2 ghost2) n prefixes2 withinB withinRest
            exact ⟨(foot1.trans foot2).trans foot3, prefixes3, bounded3⟩
        · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          cases Result.ok_injective call
          exact ⟨foot1, prefixes1, fun _ he => by cases he⟩

/-- The major-premise entry obtains an independent constant type before walking its arguments. -/
theorem major_premise_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (constSafe : ConstTypeFootprintContract W names (Proof.Core.const_type fs))
    (loop : MajorLoopFootprintContract W names fs) :
    MajorFootprintContract W names (Proof.Core.body fs) := by
  intro self c levels pre out call G Δ us args key o inv levelsRead hk hu reads n prefixes bounded
  dsimp only [Proof.Core.major_premise, Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, typed, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := constSafe self c levels _ typed G Δ us inv levelsRead n prefixes
  cases r with
  | Err err =>
    dsimp! at call
    cases Result.ok_injective call
    exact ⟨foot1, prefixes1, fun _ he => by cases he⟩
  | Ok t =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.const_type self c levels _ typed G Δ us inv levelsRead
    obtain ⟨T, hT, bT, uT, _⟩ := result1 t rfl
    obtain ⟨T', hT', within⟩ := bounded1 t rfl
    cases Reads.functional hT' hT
    dsimp! at call
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      core.slice.Slice.iter, bind_ok] at call
    obtain ⟨tail, stepped, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2, bounded2⟩ := loop ⟨pre, 0⟩ en c levels t tail stepped G1 Δ1 T args key o
      inv1 hT (fun k _ => bT k trivial) (uT.trans (LocalOrigin.Refines.independent o))
      (by rw [frame1.depth]; exact hk) (frame1.usable hu) (reads.grow growth1 ghost1) n prefixes1 within bounded
    cases tail <;> dsimp! at call <;> cases Result.ok_injective call
    all_goals exact ⟨foot1.trans foot2, prefixes2, bounded2⟩

end Kernel.Proof.Nbe
