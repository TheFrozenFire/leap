module

public import LeapRefinement.Host.Generated.Rules
public meta import LeapRefinement.Host.ReadCheck
public meta import LeapRefinement.Host.Refused

/-!
# Controls of the one-read-per-site checks

Each `fails_closed` command elaborates a construction that drops, merges or reuses a site read, or a stand-in the
kernel could unfold, and requires it to fail with the named error. The positive cases beside them pass.
-/

noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated Leap.Host.Occurrence

namespace Leap.Host.ReadCheck.Controls

/-- The equation that merges two capacity reads at one receiver into one. -/
theorem merge {T : Type} (x : alloc.vec.Vec T) (f : Std.Usize → Std.Usize → Result Unit) :
    (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a =>
      alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun b => f a b) =
    (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a => f a a) := by
  simp [alloc.vec.Vec.capacity.eq_source, alloc.vec.Vec.capacity.source]

/-- The equation that makes the second of two capacity reads unused. -/
theorem reuse {T : Type} (x : alloc.vec.Vec T) (f : Std.Usize → Std.Usize → Result Unit) :
    (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a =>
      alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun b => f a b) =
    (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a =>
      alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun _ => f a a) := by
  simp [alloc.vec.Vec.capacity.eq_source, alloc.vec.Vec.capacity.source]

-- A `lift` cannot drop the read of a sealed model stand-in.
fails_closed "ype mismatch"
example {T : Type} (v : alloc.vec.Vec T) (g : Std.Usize → Result Unit) :
    BodyImplementation (alloc.vec.Vec.capacity alloc.alloc.Global v >>= g) :=
  BodyImplementation.lift (g (alloc.vec.Vec.len v))

-- A `lift` cannot drop the read of a sealed generated stand-in.
fails_closed "ype mismatch"
example {T : Type} (guard : std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents T)) :
    BodyImplementation (storage.page_cache.unlock guard) :=
  BodyImplementation.lift (ok ())

-- Two reads at equal arguments merged into one.
fails_closed "of_eq with the equation"
check_host_tree fun (k : ArenaVector) (x : Arg (.tailCapacity k)) (f : Std.Usize → Std.Usize → Result Unit) =>
  BodyImplementation.of_eq (merge x f)
    (BodyImplementation.bind (Rule.tailCapacity k x) fun a => BodyImplementation.lift (f a a))

-- Both reads present, the first reply used for both.
fails_closed "of_eq with the equation"
check_host_tree fun (k : ArenaVector) (x : Arg (.tailCapacity k)) (f : Std.Usize → Std.Usize → Result Unit) =>
  BodyImplementation.of_eq (reuse x f)
    (BodyImplementation.bind (Rule.tailCapacity k x) fun a =>
      BodyImplementation.bind (Rule.tailCapacity k x) fun _ => BodyImplementation.lift (f a a))

-- A stand-in's own equation in `of_eq`.
fails_closed "of_eq with the equation"
check_host_tree fun (k : ArenaVector) (x : Arg (.tailCapacity k)) =>
  BodyImplementation.of_eq (congrFun (congrFun (congrFun alloc.vec.Vec.capacity.eq_source _) alloc.alloc.Global) x)
    (BodyImplementation.lift (alloc.vec.Vec.capacity.source alloc.alloc.Global x))

-- A structure instance whose recovery is not another core's or a case split's.
fails_closed "neither another core's recovery nor a casesOn"
check_host_tree fun (k : ArenaVector) (x : Arg (.tailCapacity k)) =>
  (⟨(Rule.tailCapacity k x).body, (Rule.tailCapacity k x).recovers⟩ :
    BodyImplementation (alloc.vec.Vec.capacity alloc.alloc.Global x))

-- The two reads, each reply used once.
check_host_tree fun (k : ArenaVector) (x : Arg (.tailCapacity k)) (f : Std.Usize → Std.Usize → Result Unit) =>
  BodyImplementation.bind (Rule.tailCapacity k x) fun a =>
    BodyImplementation.bind (Rule.tailCapacity k x) fun b => BodyImplementation.lift (f a b)

-- A refused symbol the kernel can unfold.
fails_closed "a definition the kernel can unfold"
refuse_in_cores [alloc.vec.Vec.capacity.source] with []

-- A site call the kernel can unfold, and a sealed one.
fails_closed "a stand-in the kernel can unfold"
check_stuck_term fun (s : String) => alloc.string.String.capacity.source s

check_stuck_term fun (s : String) => alloc.string.String.capacity s

-- The back function of an `onceLockGetMut` reply applied outside an `onceLockGetMutBack` read.
fails_closed "escapes"
check_confined_term fun (k : PageRecordKind) (c : Arg (.onceLockGetMut k)) =>
  Body.bind (Body.read (.onceLockGetMut k) c) fun r => Body.lift (ok (r.2 none))

-- An `onceLockGetMutBack` read of a function no `onceLockGetMut` reply handed out.
fails_closed "whose function is not"
check_confined_term fun (k : PageRecordKind) (f : Option (OnceLockLevel.super.Value k) →
    std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) (v : Option (OnceLockLevel.super.Value k)) =>
  Body.read (.onceLockGetMutBack k) (f, v)

-- The write-back of the value read.
check_confined_term fun (k : PageRecordKind) (c : Arg (.onceLockGetMut k)) =>
  Body.bind (Body.read (.onceLockGetMut k) c) fun r => Body.read (.onceLockGetMutBack k) (r.2, r.1)

-- A conditional's equation at a hypothesis built from a stand-in's equation (R1).
fails_closed "at a hypothesis that is not the branch's"
check_host_tree fun {T : Type} (A : Type) (v : alloc.vec.Vec T) =>
  BodyImplementation.of_eq
    (@if_pos (alloc.vec.Vec.capacity A v = alloc.vec.Vec.capacity.source A v) (Classical.propDecidable _)
      (congrFun (congrFun (congrFun alloc.vec.Vec.capacity.eq_source T) A) v) _ (ok ()) (ok ()))
    (BodyImplementation.lift (ok ()))

-- A write-back at a kind other than the read's (R2): the kinds are compared as written.
fails_closed "writes back an onceLockGetMut reply read at"
check_confined_term fun (k : PageRecordKind) (c : Arg (.onceLockGetMut k)) =>
  Body.bind (Body.read (.onceLockGetMut k) c) fun r => Body.read (.onceLockGetMutBack (id k)) (r.2, r.1)

/-- A constant in the rules' namespace that the rules module does not declare (R3). -/
public def _root_.Leap.Host.Generated.Rule.outsider {T : Type} (x : alloc.vec.Vec T) :
    BodyImplementation (alloc.vec.Vec.capacity alloc.alloc.Global x) :=
  BodyImplementation.lift _

fails_closed "not in LeapRefinement.Host.Generated.Rules"
check_host_tree fun {T : Type} (x : alloc.vec.Vec T) => Rule.outsider x

end Leap.Host.ReadCheck.Controls
