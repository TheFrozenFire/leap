module

public import LeapRefinement.Statement.Realizes
public import LeapRefinement.EndStatement.Calls

/-!
# End-statement transcripts, handle meanings, `Readable`, and `accepted` (milestone 5.0, `kernel-end-statement-leap.md` §§1.1–1.3, §1.9)

`Event`, `Transcript`, `Meaning`, `Meaning.le`, exact `BuilderAgrees` and `InspectionAgrees`
(promoted from prose at §1.2 line 62), `Readable`, ABI handle decoding (`Meaning.readDecl`,
`Meaning.readRow`), and the settled declaration pass (`AcceptedState`, `stepAccepted`,
`acceptedState`, `accepted`).
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Leap.EndStatement
open Model (Name ULevel Term Hints Rule QuotKind Kind Row Signature Safety CtorDecl IndDecl
  MutualDef Decl)

/-! ### Transcripts and handle meanings (§§1.1–1.2) -/

/-- One returned public call in a transcript. -/
structure Event where
  call : Call
  ret : CallReturn call

abbrev Transcript := List Event

/-- What each handle of one input stands for at one point of a transcript. -/
structure Meaning where
  «name» : U32 → Option Name
  level : U32 → Option ULevel
  term : U32 → Option Term

/-- Extension order on `Meaning` (pointwise extension of all three partial maps). -/
def Meaning.le (m₁ m₂ : Meaning) : Prop :=
  (∀ h v, m₁.name h = some v → m₂.name h = some v) ∧
  (∀ h v, m₁.level h = some v → m₂.level h = some v) ∧
  (∀ h v, m₁.term h = some v → m₂.term h = some v)

instance : LE Meaning := ⟨Meaning.le⟩

/-! ### Transcript indexing and rollback helpers (§1.9) -/

/-- The input targeted by a call (`none` for `newInput`, whose created `InputId` is its return). -/
def Call.targetInput : Call → Option InputId
  | .newInput _ => none
  | .strName iid _ _ | .numName iid _ _ | .level iid _ | .node iid _
  | .declare iid _ | .flush iid
  | .checkpoint iid | .commitCp iid _ | .rollbackCp iid _
  | .whnfUnder iid _ _ _ | .inferUnder iid _ _ _ | .defEqUnder iid _ _ _ _
  | .inspect iid _ | .viewOp iid _
  | .releaseMem iid | .takeRelease iid => some iid

def Event.input (ev : Event) : InputId :=
  match ev.call, ev.ret with
  | .newInput _, iid => iid
  | c, _ => (Call.targetInput c).getD 0

def Event.IsOkRollback (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .rollbackCp _ _, .Ok () => True
  | _, _ => False

/-- Event `ev` rolls back its input to the checkpoint created at index `j` of `tr`. -/
def Event.RollsBackTo (ev : Event) (tr : Transcript) (j : Nat) : Prop :=
  match ev.call, ev.ret with
  | .rollbackCp iid tid, .Ok () =>
      ∃ evCp, tr[j]? = some evCp ∧
        match evCp.call, evCp.ret with
        | .checkpoint iid', .Ok tid' => iid' = iid ∧ tid' = tid
        | _, _ => False
  | _, _ => False

/-- No `Ok` rollback on input `iid` occurred in `tr` at any index `k` with `i₀ ≤ k < i`. -/
def NoRollbackBetween (tr : Transcript) (iid : InputId) (i₀ i : Nat) : Prop :=
  ∀ k ev, i₀ ≤ k → k < i → tr[k]? = some ev → ev.input = iid → ¬ ev.IsOkRollback

/-- Event at index `j` has not been followed by an `Ok` rollback on its input before index `i`. -/
def Event.SinceLastRollback (ev : Event) (tr : Transcript) (j i : Nat) : Prop :=
  NoRollbackBetween tr ev.input (j + 1) i

/-! ### Exact `BuilderAgrees`, `InspectionAgrees`, and `Readable` (§1.2) -/

/-- Decode a raw `Kernel.level_ast.Univ` in meaning `m`. -/
def Meaning.readUniv (m : Meaning) : Kernel.level_ast.Univ → Option ULevel
  | .Zero => some .zero
  | .Param n => (m.name n).map .param
  | .Succ u => (m.level u).map .succ
  | .Max u v => do pure (.max (← m.level u) (← m.level v))
  | .IMax u v => do pure (.imax (← m.level u) (← m.level v))

/-- Decode a raw `Kernel.expr_ast.Node` in meaning `m`. -/
def Meaning.readNode (m : Meaning) : Kernel.expr_ast.Node → Option Term
  | .Bound i => some (.bound i.val)
  | .Free i => some (.free i.val)
  | .«Sort» l => (m.level l).map .sort
  | .Const n us => do
      let nm ← m.name n
      let ls ← (UniverseArgs.toList us).mapM m.level
      pure (.const nm ls)
  | .App f a => do pure (.app (← m.term f) (← m.term a))
  | .Lam d b => do pure (.lam (← m.term d) (← m.term b))
  | .Pi d b => do pure (.pi (← m.term d) (← m.term b))
  | .Let ty v b => do pure (.letE (← m.term ty) (← m.term v) (← m.term b))
  | .Proj owner idx s => do pure (.proj (← m.name owner) idx.val (← m.term s))
  | .Nat k => some (.natLit k.val)
  | .Str s => some (.strLit s)

/-- Decode a raw `Kernel.env.NameKey` in meaning `m`. -/
def Meaning.readNameKey (m : Meaning) : Kernel.env.NameKey → Option Name
  | .Root => some .anonymous
  | .Str pfx s => do
      let p ← m.name pfx
      let str ← strToUTF8? s
      pure (.str p str)
  | .Num pfx k => do
      let p ← m.name pfx
      pure (.num p k.val)

/-- A builder call's returned handle stands for the tree built from its arguments' meanings in `m`
(never satisfied vacuously by `none = none`, §1.2). -/
def BuilderAgrees (m : InputId → Meaning) (ev : Event) (m' : InputId → Meaning) : Prop :=
  match ev.call, ev.ret with
  | .strName iid pfx s, h =>
      ∃ p, (m iid).name pfx = some p ∧ (m' iid).name h = some (.str p s)
  | .numName iid pfx k, h =>
      ∃ p, (m iid).name pfx = some p ∧ (m' iid).name h = some (.num p k.val)
  | .level iid u, h =>
      ∃ l, (m iid).readUniv u = some l ∧ (m' iid).level h = some l
  | .node iid nd, h =>
      ∃ t, (m iid).readNode nd = some t ∧ (m' iid).term h = some t
  | _, _ => True

/-- An inspection of a name, level, or node returns the key/level/node matching the handle's
meaning in `m` (§1.2). -/
def InspectionAgrees (m : InputId → Meaning) (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .inspect iid (.nameKey h), nk =>
      ∃ nm, (m iid).readNameKey nk = some nm ∧ (m iid).name h = some nm
  | .inspect iid (.getLevel h), u =>
      ∃ l, (m iid).readUniv u = some l ∧ (m iid).level h = some l
  | .inspect iid (.getNode h), nd =>
      ∃ t, (m iid).readNode nd = some t ∧ (m iid).term h = some t
  | _, _ => True

/-! ### Decoding raw ABI declaration and row structures in a `Meaning` (§1.9) -/

def Meaning.readSig (m : Meaning) (s : Kernel.declaration.Signature) : Option Signature := do
  let nm ← m.name s.«name»
  let params ← s.params.val.mapM m.name
  let type ← m.term s.ty
  pure ⟨nm, params, type⟩

def Meaning.readHints : Kernel.env.Hints → Hints
  | .Opaque => .opaque
  | .Abbrev => .abbrev
  | .Regular h => .regular h.val

def Meaning.readSafety : Kernel.declaration.Safety → Safety
  | .Safe => .safe
  | .Unsafe => .«unsafe»
  | .Partial => .«partial»

def Meaning.readQuotKind : Kernel.declaration.QuotientKind → QuotKind
  | .«Type» => .type
  | .Constructor => .ctor
  | .Lift => .lift
  | .Induction => .ind

def Meaning.readCtorDecl (m : Meaning) (c : Kernel.declaration.Constructor) : Option CtorDecl := do
  let sig ← m.readSig c.signature
  pure { sig, fields := c.fields.val, unsafeFlag := c.unsafe_ }

def Meaning.readIndDecl (m : Meaning) (ind : Kernel.declaration.Inductive) : Option IndDecl := do
  let sig ← m.readSig ind.signature
  let ctors ← ind.constructors.val.mapM m.readCtorDecl
  pure { sig, indices := ind.indices.val, ctors, unsafeFlag := ind.unsafe_ }

def Meaning.readMutualDef (m : Meaning) (md : Kernel.declaration.MutualDefinition) :
    Option MutualDef := do
  let sig ← m.readSig md.signature
  let value ← m.term md.value
  pure { sig, value, hints := Meaning.readHints md.hints }

def Meaning.readDecl (m : Meaning) : Kernel.declaration.Declaration → Option Decl
  | .Axiom s u => do pure (.axiom (← m.readSig s) u)
  | .Definition s v h sf => do
      pure (.definition (← m.readSig s) (← m.term v) (Meaning.readHints h) (Meaning.readSafety sf))
  | .Theorem s v => do pure (.theorem (← m.readSig s) (← m.term v))
  | .Opaque s v u => do pure (.opaque (← m.readSig s) (← m.term v) u)
  | .Inductive blk => do
      let types ← blk.types.val.mapM m.readIndDecl
      pure (.inductive blk.params.val types)
  | .Quotient s qk => do pure (.quotient (← m.readSig s) (Meaning.readQuotKind qk))
  | .MutualDefinitions defs sf => do
      let ds ← defs.val.mapM m.readMutualDef
      pure (.mutualDefs ds (Meaning.readSafety sf))

def Meaning.readRule (m : Meaning) (r : Kernel.env.Rule) : Option Rule := do
  pure { ctor := ← m.name r.ctor, nfields := r.nfields.val, rhs := ← m.term r.rhs }

def Meaning.readQuotStr (s : String) : Option QuotKind :=
  match s with
  | "type" => some .type
  | "ctor" => some .ctor
  | "lift" => some .lift
  | "ind" => some .ind
  | _ => none

/-- Decode a raw `Kernel.env.Kind` in `m`. Note `Kernel.env.Kind.Quot` carries only the quotient
kind string (not family/`Eq` names), so `.quotient qk .anonymous .anonymous` is produced;
`RowMatchesE` matches only `qk`. -/
def Meaning.readKind (m : Meaning) : Kernel.env.Kind → Option Kind
  | .Axiom => some .axiom
  | .Definition v h => do pure (.definition (← m.term v) (Meaning.readHints h))
  | .Opaque => some .opaque
  | .Inductive np ni ctors rec refl nst all res idx => do
      pure (.former np.val ni.val (← ctors.val.mapM m.name) rec refl nst.val
        (← all.val.mapM m.name) (← m.level res) (← m.level idx))
  | .Constructor ind np nf => do pure (.ctor (← m.name ind) np.val nf.val)
  | .Recursor np ni nMot nMin rules kFlag ind => do
      pure (.recursor np.val ni.val nMot.val nMin.val (← rules.val.mapM m.readRule) kFlag
        (← m.name ind))
  | .Quot s => do pure (.quotient (← Meaning.readQuotStr s) .anonymous .anonymous)

def Meaning.readRow (m : Meaning) (d : Kernel.env.Decl) : Option Row := do
  pure ⟨← m.name d.«name», ← d.params.val.mapM m.name, ← m.term d.ty, ← m.readKind d.kind,
    d.unsafe_, d.«partial»⟩

/-- `ms i` is the handle meaning after the first `i` events (§1.2). -/
structure Readable (tr : Transcript) (ms : Nat → InputId → Meaning) : Prop where
  base : ∀ i iid, (ms i iid).name 0#u32 = some .anonymous ∧ (ms i iid).level 0#u32 = some .zero
  built : ∀ i ev, tr[i]? = some ev → BuilderAgrees (ms i) ev (ms (i + 1))
  inspected : ∀ i ev, tr[i]? = some ev → InspectionAgrees (ms (i + 1)) ev
  kept : ∀ i ev iid, tr[i]? = some ev → (ev.input ≠ iid ∨ ¬ ev.IsOkRollback) →
    ms i iid ≤ ms (i + 1) iid
  otherInput : ∀ i ev iid, tr[i]? = some ev → ev.input ≠ iid → ms (i + 1) iid = ms i iid
  restored : ∀ i j ev, tr[i]? = some ev → ev.RollsBackTo tr j →
    ms (i + 1) ev.input = ms j ev.input
  declared : ∀ (i : Nat) (ev : Event), tr[i]? = some ev →
    match ev.call, ev.ret with
    | .declare iid raw, .Ok () => ((ms i iid).readDecl raw).isSome
    | _, _ => True

/-! ### The settled declaration pass (`accepted`, §1.9) -/

/-- State of the transcript pass for one input: declarations seen so far (each paired with whether
a settling call has succeeded after it), plus the LIFO stack of checkpoint snapshots. -/
structure AcceptedState where
  decls : List (Decl × Bool)
  saved : List (TokenId × List (Decl × Bool))

def AcceptedState.empty : AcceptedState := ⟨[], []⟩

/-- All primary names submitted by a declaration (`Declaration::names`, `declaration.rs:138-163`). -/
def Decl.primaryNames (d : Decl) : List Name :=
  (Decl.sigs d).map (·.name)

/-- One step of the transcript pass on event `i` for input `iid`. -/
def stepAccepted (ms : Nat → InputId → Meaning) (iid : InputId)
    (i : Nat) (ev : Event) (st : AcceptedState) : AcceptedState :=
  if Call.targetInput ev.call ≠ some iid then st
  else match ev.call, ev.ret with
  | .declare _ raw, .Ok () =>
      match (ms i iid).readDecl raw with
      | none => st
      | some d =>
          let existing := st.decls.flatMap fun (d', _) => Decl.primaryNames d'
          if (Decl.primaryNames d).all (· ∈ existing) then st
          else { st with decls := st.decls ++ [(d, false)] }
  | .flush _, .Ok ()
  | .whnfUnder _ _ _ _, .Ok _
  | .inferUnder _ _ _ _, .Ok _
  | .defEqUnder _ _ _ _ _, .Ok _ =>
      { st with decls := st.decls.map fun (d, _) => (d, true) }
  | .checkpoint _, .Ok tid =>
      let settled := st.decls.map fun (d, _) => (d, true)
      { decls := settled, saved := (tid, settled) :: st.saved }
  | .commitCp _ tid, .Ok () =>
      let settled := st.decls.map fun (d, _) => (d, true)
      match st.saved with
      | (tid', _) :: rest => if tid' = tid then { decls := settled, saved := rest } else st
      | [] => st
  | .rollbackCp _ tid, .Ok () =>
      match st.saved with
      | (tid', snap) :: rest => if tid' = tid then { decls := snap, saved := rest } else st
      | [] => st
  | _, _ => st

def acceptedState (tr : Transcript) (ms : Nat → InputId → Meaning) (iid : InputId) :
    AcceptedState :=
  tr.zipIdx.foldl (fun st (ev, i) => stepAccepted ms iid i ev st) AcceptedState.empty

/-- The settled declarations of input `iid` after the transcript `tr`, in order, read in `ms`. -/
def accepted (tr : Transcript) (ms : Nat → InputId → Meaning) (iid : InputId) : List Decl :=
  ((acceptedState tr ms iid).decls.filter (·.2)).map (·.1)

/-! ### Basic lemmas on `Meaning.le` and `accepted` -/

theorem Meaning.le_refl (m : Meaning) : m ≤ m :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Meaning.le_trans {m₁ m₂ m₃ : Meaning} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) : m₁ ≤ m₃ :=
  ⟨fun h n hn => h₂₃.1 h n (h₁₂.1 h n hn),
   fun h l hl => h₂₃.2.1 h l (h₁₂.2.1 h l hl),
   fun h t ht => h₂₃.2.2 h t (h₁₂.2.2 h t ht)⟩

theorem accepted_nil (ms : Nat → InputId → Meaning) (iid : InputId) :
    accepted List.nil ms iid = [] := rfl

theorem acceptedState_snoc (tr : Transcript) (ev : Event)
    (ms : Nat → InputId → Meaning) (iid : InputId) :
    acceptedState (tr ++ [ev]) ms iid =
      stepAccepted ms iid tr.length ev (acceptedState tr ms iid) := by
  simp [acceptedState, List.zipIdx_append, List.foldl_append]

theorem Readable.meaning_mono {tr : Transcript} {ms : Nat → InputId → Meaning}
    (hr : Readable tr ms) {i₀ i : Nat} {iid : InputId}
    (hle : i₀ ≤ i) (hi : i ≤ tr.length) (hno : NoRollbackBetween tr iid i₀ i) :
    ms i₀ iid ≤ ms i iid := by
  induction i with
  | zero =>
    have : i₀ = 0 := Nat.eq_zero_of_le_zero hle
    subst this
    exact Meaning.le_refl _
  | succ k ih =>
    by_cases heq : i₀ = k + 1
    · subst heq; exact Meaning.le_refl _
    · have hle' : i₀ ≤ k := by omega
      have hk : k < tr.length := Nat.lt_of_succ_le hi
      have hno' : NoRollbackBetween tr iid i₀ k :=
        fun j ev hj1 hj2 hev hin => hno j ev hj1 (Nat.lt_succ_of_lt hj2) hev hin
      have h1 := ih hle' (Nat.le_of_lt hk) hno'
      have hev : tr[k]? = some (tr[k]'hk) := List.getElem?_eq_getElem hk
      have h2 : ms k iid ≤ ms (k + 1) iid := by
        apply hr.kept k (tr[k]'hk) iid hev
        by_cases hin : (tr[k]'hk).input = iid
        · exact Or.inr (hno k (tr[k]'hk) hle' (Nat.lt_succ_self k) hev hin)
        · exact Or.inl hin
      exact Meaning.le_trans h1 h2

end Leap.Statement
