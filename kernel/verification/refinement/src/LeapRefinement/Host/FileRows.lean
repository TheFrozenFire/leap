module

public import LeapRefinement.Host.Instructions

/-!
# Files: the general `std::fs` rows and `BufWriter`'s contract

A process sees the filesystem as path bindings to inodes, the inodes' contents, its open handles and the pending
buffers of its `BufWriter`s. A site's `Ok` reply moves this state as std documents the call. A failed `open` changes
nothing (POSIX `open`: on failure no file is created or modified; `create_new` is `O_CREAT | O_EXCL`, atomic). Another
`Err` reply may leave the handle, inode, path and buffer it was called on in any state and changes nothing else, nor
allocates an inode, handle or buffer. The rows hold for a file no other process writes, unlinks or rebinds while this
process uses it.
-/

@[expose] public section
noncomputable section

open Aeneas Aeneas.Std Kernel

namespace Leap.Host

/-- An open file: its inode, its position, and whether it writes at the end. -/
structure FileHandle where
  inode : Nat
  pos : Nat
  append : Bool

structure FileState where
  paths : List U8 → Option Nat
  inodes : Nat → Option (List U8)
  handles : Nat → Option FileHandle
  /-- A `BufWriter`'s pending bytes, with the handle they go to. -/
  buffers : Nat → Option (Nat × List U8)
  nextInode : Nat
  nextHandle : Nat
  nextBuffer : Nat

namespace FileState

/-- No path, inode, handle or buffer. -/
def empty : FileState := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, 0, 0, 0⟩

/-- The counters are fresh: no inode, handle or buffer at or above its counter exists, and every path, handle and
buffer refers to an inode or handle below its counter. So an allocation at a counter never meets a live number. -/
def Fresh (fs : FileState) : Prop :=
  (∀ i, fs.nextInode ≤ i → fs.inodes i = none) ∧ (∀ h, fs.nextHandle ≤ h → fs.handles h = none) ∧
  (∀ b, fs.nextBuffer ≤ b → fs.buffers b = none) ∧ (∀ p i, fs.paths p = some i → i < fs.nextInode) ∧
  (∀ h fh, fs.handles h = some fh → fh.inode < fs.nextInode) ∧
  (∀ b h pending, fs.buffers b = some (h, pending) → h < fs.nextHandle)

theorem empty_fresh : empty.Fresh := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩ <;> intros <;> simp_all [empty]

/-- `data` written at `pos` of `content`: the gap past the end is zeros, later bytes are overwritten or kept. -/
def writeAt (content : List U8) (pos : Nat) (data : List U8) : List U8 :=
  let padded := content ++ List.replicate (pos - content.length) 0#u8
  padded.take pos ++ data ++ padded.drop (pos + data.length)

/-- `data` written through handle `h`: at its position, or at the end of an appending handle. -/
def write (fs fs' : FileState) (h : Nat) (data : List U8) : Prop :=
  ∃ fh content, fs.handles h = some fh ∧ fs.inodes fh.inode = some content ∧
    let at_ := if fh.append then content.length else fh.pos
    fs' = { fs with
      inodes := fun i => if i = fh.inode then some (writeAt content at_ data) else fs.inodes i
      handles := fun j => if j = h then some { fh with pos := at_ + data.length } else fs.handles j }

/-- A buffer's first `k` pending bytes written to its handle. -/
def flushPrefix (fs fs' : FileState) (b k : Nat) : Prop :=
  ∃ h pending mid, fs.buffers b = some (h, pending) ∧ k ≤ pending.length ∧ write fs mid h (pending.take k) ∧
    fs' = { mid with buffers := fun c => if c = b then some (h, pending.drop k) else fs.buffers c }

/-- A buffer's pending bytes all written to its handle. -/
def flushAll (fs fs' : FileState) (b : Nat) : Prop :=
  ∃ h pending, fs.buffers b = some (h, pending) ∧ flushPrefix fs fs' b pending.length

/-- `fs'` differs from `fs` at most at the listed paths, inodes, handles and buffers, and allocates no inode, handle
or buffer: an error row reuses no live number. -/
def agreeExcept (fs fs' : FileState) (paths : List (List U8)) (inodes handles buffers : List Nat) : Prop :=
  (∀ p, p ∉ paths → fs'.paths p = fs.paths p) ∧ (∀ i, i ∉ inodes → fs'.inodes i = fs.inodes i) ∧
  (∀ h, h ∉ handles → fs'.handles h = fs.handles h) ∧ (∀ b, b ∉ buffers → fs'.buffers b = fs.buffers b) ∧
  fs'.nextInode = fs.nextInode ∧ fs'.nextHandle = fs.nextHandle ∧ fs'.nextBuffer = fs.nextBuffer

/-- The inode a handle names, if it is open. -/
def inodeOf (fs : FileState) (h : Nat) : List Nat := (fs.handles h).toList.map FileHandle.inode

/-- The position a seek moves a handle to, if it is a representable offset. -/
def seekTo (fh : FileHandle) (len : Nat) : core.io.seek.SeekFrom → Option Nat
  | .Start n => some n.val
  | .Current d => let p := (fh.pos : Int) + d.val; if 0 ≤ p ∧ p ≤ U64.max then some p.toNat else none
  | .End d => let p := (len : Int) + d.val; if 0 ≤ p ∧ p ≤ U64.max then some p.toNat else none

end FileState

open Generated FileState

/-- The effect of a file site: the reply, and the files before and after. -/
def FileEffect : (k : Site) → Arg k → Reply k → FileState → FileState → Prop
  | .processId, _, _, fs, fs' => fs' = fs
  | .fileOpen, (p, o), .Ok f, fs, fs' =>
      ∃ inode bound content,
        (if o.createNewFlag then fs.paths p.bytes = none ∧ inode = fs.nextInode ∧ bound = true ∧ content = []
         else match fs.paths p.bytes with
           | some i => inode = i ∧ bound = false ∧ ∃ c, fs.inodes i = some c ∧ content = (if o.truncateFlag then [] else c)
           | none => o.createFlag ∧ inode = fs.nextInode ∧ bound = true ∧ content = []) ∧
        f.handle = fs.nextHandle ∧
        fs' = { fs with
          paths := fun q => if q = p.bytes then some inode else fs.paths q
          inodes := fun i => if i = inode then some content else fs.inodes i
          handles := fun h => if h = fs.nextHandle then some ⟨inode, 0, o.appendFlag⟩ else fs.handles h
          nextInode := if bound then fs.nextInode + 1 else fs.nextInode
          nextHandle := fs.nextHandle + 1 }
  | .fileOpen, _, .Err _, fs, fs' => fs' = fs
  | .fileSyncAll, _, .Ok (), fs, fs' => fs' = fs
  | .fileSyncAll, f, .Err _, fs, fs' => agreeExcept fs fs' [] (fs.inodeOf f.handle) [f.handle] []
  | .fsRename, (a, b), .Ok (), fs, fs' =>
      -- POSIX `rename`: two names of one file (the same name, or two links to the same inode) is a successful no-op.
      ∃ i, fs.paths a.bytes = some i ∧
        fs' = if fs.paths b.bytes = some i then fs else
          { fs with paths := fun q => if q = b.bytes then some i else if q = a.bytes then none else fs.paths q }
  | .fsRename, (a, b), .Err _, fs, fs' => agreeExcept fs fs' [a.bytes, b.bytes] [] [] []
  | .bufNew, (_, f), w, fs, fs' =>
      w = ⟨f, fs.nextBuffer⟩ ∧ fs.handles f.handle ≠ none ∧
      fs' = { fs with
        buffers := fun c => if c = fs.nextBuffer then some (f.handle, []) else fs.buffers c
        nextBuffer := fs.nextBuffer + 1 }
  | .bufWriteAll, (w, data), (.Ok (), w'), fs, fs' =>
      w' = w ∧ ∃ h pending mid k, fs.buffers w.buffer = some (h, pending) ∧
        mid = { fs with buffers := fun c => if c = w.buffer then some (h, pending ++ data.val) else fs.buffers c } ∧
        flushPrefix mid fs' w.buffer k
  | .bufFlush, w, (.Ok (), w'), fs, fs' => w' = w ∧ flushAll fs fs' w.buffer
  | .bufSeek, (w, s), (.Ok pos, w'), fs, fs' =>
      w' = w ∧ ∃ mid h fh content, flushAll fs mid w.buffer ∧ mid.buffers w.buffer = some (h, []) ∧
        mid.handles h = some fh ∧ mid.inodes fh.inode = some content ∧
        seekTo fh content.length s = some pos.val ∧
        fs' = { mid with handles := fun j => if j = h then some { fh with pos := pos.val } else mid.handles j }
  | .bufStreamPosition, w, (.Ok pos, w'), fs, fs' =>
      w' = w ∧ fs' = fs ∧ ∃ h pending fh, fs.buffers w.buffer = some (h, pending) ∧ fs.handles h = some fh ∧
        pos.val = fh.pos + pending.length
  | .bufIntoInner, w, .Ok f, fs, fs' =>
      f = w.inner ∧ ∃ mid, flushAll fs mid w.buffer ∧
        fs' = { mid with buffers := fun c => if c = w.buffer then none else mid.buffers c }
  | .bufWriteAll, (w, _), (.Err _, _), fs, fs' | .bufFlush, w, (.Err _, _), fs, fs'
  | .bufSeek, (w, _), (.Err _, _), fs, fs' | .bufStreamPosition, w, (.Err _, _), fs, fs'
  | .bufIntoInner, w, .Err _, fs, fs' =>
      agreeExcept fs fs' [] (fs.inodeOf w.inner.handle) [w.inner.handle] [w.buffer]
  | _, _, _, _, _ => False

/-- The row of a file site: its effect, after which the counters are still fresh. -/
def FileRow (k : Site) (a : Arg k) (r : Reply k) (fs fs' : FileState) : Prop :=
  FileEffect k a r fs fs' ∧ fs'.Fresh

/-- The file sites. -/
def isFileSite : Site → Bool
  | .processId | .fileOpen | .fileSyncAll | .fsRename | .bufNew | .bufWriteAll | .bufFlush | .bufSeek
  | .bufStreamPosition | .bufIntoInner => true
  | _ => false

end Leap.Host
