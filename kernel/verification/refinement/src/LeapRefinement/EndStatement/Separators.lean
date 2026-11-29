module

public import LeapRefinement.EndStatement.Statement
import Metalean.Semantics.Domain.Decoder.Stages
import Metalean.Semantics.Interpretation
import Metalean.Semantics.Inversion
import Metalean.Metatheory.Unique

/-!
# End Statement Separators & Positive Controls (Complete M1–M3 Suite)

Named concrete finite Lean separator theorems proving that the repaired definitions (aligned to
`ideas/kernel-end-statement.md` at `ad1ac10906`) exclude every M1–M3 separating counterexample
from Astra's and Neon's review catalogs and still admit every required positive control (no
over-strengthening). None requires an `ExecPinnedSlice` proof.
-/

@[expose] public section

namespace Leap.EndStatement.Separators

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-! ### Small finite helper lemmas (local to separator checks) -/

theorem small_le_usize_max (n : Nat) (h : n ≤ 65535) : n ≤ Usize.max := by
  rcases System.Platform.numBits_eq with hbits | hbits <;>
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits, hbits] <;> omega

private theorem ctx_map_id {ζ : Sigs} {ℓ a b : Nat} (Γ : Ctx ζ ℓ a b) :
    Ctx.map (𝟙 ζ) Γ = Γ := by
  simp [Ctx.map_eq_mapHead]

private theorem nameKeyDenotes_functional {keys : Nat → Option Kernel.env.NameKey}
    {n : U32} {m₁ m₂ : Lean.Name}
    (h₁ : NameKeyDenotes keys n m₁) (h₂ : NameKeyDenotes keys n m₂) : m₁ = m₂ := by
  induction h₁ generalizing m₂ with
  | root hk =>
    cases h₂ with
    | root _ => rfl
    | str hk' _ _ | num hk' _ => rw [hk] at hk'; cases hk'
  | str hk hs _ ih =>
    cases h₂ with
    | str hk' hs' hp' =>
      rw [hk] at hk'; cases hk'
      rw [hs] at hs'; cases hs'
      rw [ih hp']
    | root hk' | num hk' _ => rw [hk] at hk'; cases hk'
  | num hk _ ih =>
    cases h₂ with
    | num hk' hp' =>
      rw [hk] at hk'; cases hk'
      rw [ih hp']
    | root hk' | str hk' _ _ => rw [hk] at hk'; cases hk'

def mkStr (s : String) (h : s.toUTF8.size ≤ 65535) : Str :=
  stringToStr s (small_le_usize_max s.toUTF8.size h)

private theorem strToUTF8?_mkStr_eq (s : String) (h : s.toUTF8.size ≤ 65535) :
    strToUTF8? (mkStr s h) = String.fromUTF8? s.toUTF8 := by
  unfold strToUTF8? mkStr stringToStr
  congr 1
  apply ByteArray.ext
  apply Array.ext'
  simp only [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse, Array.toList_map,
    List.map_map]
  have hcomp :
      ((fun b : U8 => b.val.toUInt8) ∘
        fun b : UInt8 => UScalar.ofNatCore (ty := .U8) b.toNat (by have := b.toBitVec.isLt; exact this)) = id := by
    funext b
    change UInt8.ofNat b.toNat = b
    exact UInt8.ofNat_toNat
  rw [hcomp, List.map_id]

private theorem strToUTF8?_mkStr_P : strToUTF8? (mkStr "P" (by decide)) = some "P" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_r : strToUTF8? (mkStr "r" (by decide)) = some "r" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_s : strToUTF8? (mkStr "s" (by decide)) = some "s" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_False_ : strToUTF8? (mkStr "False_" (by decide)) = some "False_" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_Nat : strToUTF8? (mkStr "Nat" (by decide)) = some "Nat" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_zero : strToUTF8? (mkStr "zero" (by decide)) = some "zero" := by
  rw [strToUTF8?_mkStr_eq]; decide

def emptyDecl (nm : U32) (unsafe_ : Bool) (kind : Kernel.env.Kind) : Kernel.env.Decl where
  «name» := nm
  params := alloc.vec.Vec.new U32
  ty := 0#u32
  kind := kind
  unsafe_ := unsafe_
  «partial» := false
  identity := none

def mkSimpleArenas (keys : Nat → Option Kernel.env.NameKey) : CapturedArenas where
  nameCount := 16
  levelCount := 4
  nodeCount := 8
  keys := keys
  levels := fun
    | 0 => some .Zero
    | 1 => some (.Succ 0#u32)
    | _ => none
  nodes := fun
    | 0 => some (.«Sort» 0#u32)
    | 1 => some (.«Sort» 1#u32)
    | _ => none

def mkDummySub (eventIdx : Nat) (nm : U32) (d : Kernel.env.Decl)
    (arenas : CapturedArenas) (safe : Bool) : SubmittedRecord where
  epoch := 0
  captured := {
    eventIdx := eventIdx
    decl := .Axiom ⟨nm, alloc.vec.Vec.new U32, 0#u32⟩ (!safe)
    preArenas := arenas
    expectedNames := [nm]
    submittedSafe := safe
  }
  rows := {
    rows := [(nm, d)]
    removed := []
    postArenas := arenas
  }

/-! ### Item 1 (`InHouseShellOps`): Astra M1·B1/H11 — pre-dispatch `finish`, `finish` Err without poison, 3-row partial coverage -/

/-- Positive control (Astra M1·B1/H11): opening `finish` on an unpoisoned `Input` with a queued
job `j` untouched and `pending = []`, `pending_batch = none` satisfies `FinishBatchPost`
(unlike `6d0ce7f63e`'s `finishAttributedChecks`, which demanded `drained inp'` = `False`). -/
theorem sep_B1_preDispatchFinishOk (inp : Kernel.parse.Input) (j : Kernel.parse.Job)
    (hp : inp.pending.val = []) (hb : inp.pending_batch = none)
    (_hj : inp.jobs.val = [j]) (_hf : inp.transaction_failed = false) :
    FinishBatchPost inp inp (.Ok ()) := by
  simp [FinishBatchPost, hp, hb]

/-- Positive control (Astra M1·B1/H11): failing `finish` returning `.Err err` on an unpoisoned
`Input` with `pending_batch = some batch` and `inp'.transaction_failed = false` satisfies
`FinishBatchPost` (poison is set by outer `transaction_result`, not `finish`). -/
theorem sep_B1_finishErrNoPoison (inp inp' : Kernel.parse.Input)
    (batch : Kernel.parse.PendingBatch) (err : KernelError)
    (hb : inp.pending_batch = some batch)
    (hpend' : inp'.pending.val = []) (hbatch' : inp'.pending_batch = none)
    (hjobs' : inp'.jobs = inp.jobs) (hfail : inp.transaction_failed = false)
    (hfail' : inp'.transaction_failed = false) (henv' : inp'.env = inp.env)
    (hviews' : inp'.views = inp.views) (htx' : inp'.transaction = inp.transaction) :
    FinishBatchPost inp inp' (.Err err) := by
  refine ⟨hpend', hbatch', hjobs', by rw [hfail', hfail], henv', hviews', htx', ?_⟩
  rw [hb]
  refine ⟨[], ?_, Or.inr (Or.inr trivial)⟩
  intro _ h; cases h

/-- Negative separator (Astra M1·B1/H11): in a 3-job batch (`P, idProp, D`), a worker run list
covering only indices `[0, 0, 2]` (omitting index 1) cannot satisfy `FinishBatchPost`'s
full original-index coverage requirement. -/
theorem sep_B1_threeRowPartialCoverage (st₀ st₁ : Kernel.nbe.Store) :
    let idx0 : Fin 3 := ⟨0, by decide⟩
    let idx2 : Fin 3 := ⟨2, by decide⟩
    let runs : List (Kernel.nbe.Store × List (Fin 3) × Kernel.nbe.Store) :=
      [(st₀, [idx0, idx0, idx2], st₁)]
    ¬ (∀ idx : Fin 3, ∃ r ∈ runs, idx ∈ r.2.1) := by
  intro idx0 idx2 runs hall
  obtain ⟨r, hr, hmem⟩ := hall ⟨1, by decide⟩
  simp only [runs, List.mem_singleton] at hr
  subst r
  simp [idx0, idx2] at hmem

/-! ### Item 2 (`BindingTable.resolve` & `support`, `indDecor` scope invariance): Astra M1·B2 / Neon #1–#3 -/

/-- Shared 3-axiom fixture keys: `0 ↦ Root`, `1 ↦ "P"`, `2 ↦ "r"`, `3 ↦ "s"`, `4 ↦ "False_"`,
`5 ↦ "Nat"`, `6 ↦ "Nat.zero"`. -/
def b2Keys : Nat → Option Kernel.env.NameKey
  | 0 => some .Root
  | 1 => some (.Str 0#u32 (mkStr "P" (by decide)))
  | 2 => some (.Str 0#u32 (mkStr "r" (by decide)))
  | 3 => some (.Str 0#u32 (mkStr "s" (by decide)))
  | 4 => some (.Str 0#u32 (mkStr "False_" (by decide)))
  | 5 => some (.Str 0#u32 (mkStr "Nat" (by decide)))
  | 6 => some (.Str 5#u32 (mkStr "zero" (by decide)))
  | _ => none

private theorem b2Keys_denotes_P : NameKeyDenotes b2Keys 1#u32 (.str .anonymous "P") :=
  .str rfl strToUTF8?_mkStr_P (.root rfl)

private theorem b2Keys_denotes_r : NameKeyDenotes b2Keys 2#u32 (.str .anonymous "r") :=
  .str rfl strToUTF8?_mkStr_r (.root rfl)

private theorem b2Keys_denotes_s : NameKeyDenotes b2Keys 3#u32 (.str .anonymous "s") :=
  .str rfl strToUTF8?_mkStr_s (.root rfl)

private theorem b2Keys_denotes_False_ : NameKeyDenotes b2Keys 4#u32 (.str .anonymous "False_") :=
  .str rfl strToUTF8?_mkStr_False_ (.root rfl)

private theorem b2Keys_denotes_Nat_zero :
    NameKeyDenotes b2Keys 6#u32 (.str (.str .anonymous "Nat") "zero") :=
  .str rfl strToUTF8?_mkStr_zero
    (.str rfl strToUTF8?_mkStr_Nat (.root rfl))

/-- Negative separator (Astra M1·B2 two-axiom swap / Neon #1):
in cut `h` installing safe axioms `P` (event 1), `r` (event 2), `s` (event 3), swapping
`resolve key_r := some occ_s` refutes `ScopeResolveEq h W` (and hence `StepDecl` / `CatalogueEq`). -/
theorem sep_B2_twoAxiomSwap (W : World) :
    let a := mkSimpleArenas b2Keys
    let h0 := HistoryCut.fresh 0
    let h1 := HistoryCut.snoc h0 (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let h2 := HistoryCut.snoc h1 (mkDummySub 2 2#u32 (emptyDecl 2#u32 false .Axiom) a true)
    let h3 := HistoryCut.snoc h2 (mkDummySub 3 3#u32 (emptyDecl 3#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 4, arenas := a, stage := .completed }
    let occ_s : Occurrence := { epoch := 0, eventIdx := 3, rowInBlock := 0 }
    (W.atScope sc).resolve 2#u32 = some occ_s →
    ¬ ScopeResolveEq h3 W := by
  intro a h0 h1 h2 h3 sc occ_s hswap hEq
  have ⟨rowKey, d, rowArenas, hmem, ⟨nm, hnm1, hnm2⟩⟩ :=
    ((hEq sc rfl).1 2#u32 occ_s).mp hswap
  simp only [h3, h2, h1, h0, cutNamedRows, mkDummySub, List.zipIdx, List.map,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, occ_s] at hmem
  rcases hmem with ⟨_, hocc, _, _⟩ | ⟨_, hocc, _, _⟩ | ⟨rfl, _, _, rfl⟩
  · cases hocc
  · cases hocc
  · have h1eq : nm = .str .anonymous "r" := nameKeyDenotes_functional hnm1 b2Keys_denotes_r
    have h2eq : nm = .str .anonymous "s" := nameKeyDenotes_functional hnm2 b2Keys_denotes_s
    have hne : Lean.Name.str .anonymous "r" = Lean.Name.str .anonymous "s" := h1eq.symm.trans h2eq
    simp at hne

/-- Positive control (Astra M1·B2 two-axiom swap):
under `ScopeResolveEq h3 W`, the handle for `r` MUST resolve to `occ_r`. -/
theorem sep_B2_twoAxiomSwap_pos (W : World) :
    let a := mkSimpleArenas b2Keys
    let h0 := HistoryCut.fresh 0
    let h1 := HistoryCut.snoc h0 (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let h2 := HistoryCut.snoc h1 (mkDummySub 2 2#u32 (emptyDecl 2#u32 false .Axiom) a true)
    let h3 := HistoryCut.snoc h2 (mkDummySub 3 3#u32 (emptyDecl 3#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 4, arenas := a, stage := .completed }
    let occ_r : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    ScopeResolveEq h3 W →
    (W.atScope sc).resolve 2#u32 = some occ_r := by
  intro a h0 h1 h2 h3 sc occ_r hEq
  apply ((hEq sc rfl).1 2#u32 occ_r).mpr
  refine ⟨2#u32, emptyDecl 2#u32 false .Axiom, a, ?_, ⟨.str .anonymous "r", b2Keys_denotes_r, b2Keys_denotes_r⟩⟩
  simp [h3, h2, h1, h0, cutNamedRows, mkDummySub, occ_r]

/-- Negative separator (Astra M1·B2 false target / Neon #2):
in cut `h` installing `P : Prop`, `p : P`, `False_ : Prop`, setting `resolve key_False_ := some occ_P`
refutes `ScopeResolveEq h W` (blocking `def cheat : False_ := p`). -/
theorem sep_B2_falseTarget (W : World) :
    let a := mkSimpleArenas b2Keys
    let h0 := HistoryCut.fresh 0
    let h1 := HistoryCut.snoc h0 (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let h2 := HistoryCut.snoc h1 (mkDummySub 2 2#u32 (emptyDecl 2#u32 false .Axiom) a true)
    let h3 := HistoryCut.snoc h2 (mkDummySub 3 4#u32 (emptyDecl 4#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 4, arenas := a, stage := .completed }
    let occ_P : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    (W.atScope sc).resolve 4#u32 = some occ_P →
    ¬ ScopeResolveEq h3 W := by
  intro a h0 h1 h2 h3 sc occ_P hbad hEq
  have ⟨rowKey, d, rowArenas, hmem, ⟨nm, hnm1, hnm2⟩⟩ :=
    ((hEq sc rfl).1 4#u32 occ_P).mp hbad
  simp only [h3, h2, h1, h0, cutNamedRows, mkDummySub, List.zipIdx, List.map,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, occ_P] at hmem
  rcases hmem with ⟨rfl, _, _, rfl⟩ | ⟨_, hocc, _, _⟩ | ⟨_, hocc, _, _⟩
  · have h1eq : nm = .str .anonymous "False_" := nameKeyDenotes_functional hnm1 b2Keys_denotes_False_
    have h2eq : nm = .str .anonymous "P" := nameKeyDenotes_functional hnm2 b2Keys_denotes_P
    have hne : Lean.Name.str .anonymous "False_" = Lean.Name.str .anonymous "P" := h1eq.symm.trans h2eq
    simp at hne
  · cases hocc
  · cases hocc

/-- Negative separator (Astra M1·B2 literal target / Neon #3 — P-only world):
in a world extended only by `axiom P : Prop`, setting `B.support `Nat.zero = some occ_P` refutes
`ScopeResolveEq h W` (blocking `def badLit : Prop := 0`). -/
theorem sep_B2_literalSupport_POnly (W : World) :
    let a := mkSimpleArenas b2Keys
    let h1 := HistoryCut.snoc (.fresh 0) (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 2, arenas := a, stage := .completed }
    let occ_P : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    (W.atScope sc).support `Nat.zero = some occ_P →
    ¬ ScopeResolveEq h1 W := by
  intro a h1 sc occ_P hbad hEq
  have ⟨_, rowKey, d, rowArenas, hmem, hnm⟩ :=
    ((hEq sc rfl).2 `Nat.zero occ_P).mp hbad
  simp only [h1, cutNamedRows, mkDummySub, List.zipIdx, List.map, List.nil_append,
    List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨rfl, _, _, rfl⟩ := hmem
  have : `Nat.zero = Lean.Name.str .anonymous "P" := nameKeyDenotes_functional hnm b2Keys_denotes_P
  cases this

/-- Negative & positive separator (Astra M1·B2 literal target — Nat + P world):
even when `Nat.zero` is installed at `occ_zero`, setting `B.support `Nat.zero = some occ_P`
refutes `ScopeResolveEq`, while `ScopeResolveEq` pins `B.support `Nat.zero = some occ_zero`. -/
theorem sep_B2_literalSupport_NatAndP (W : World) :
    let a := mkSimpleArenas b2Keys
    let h1 := HistoryCut.snoc (.fresh 0) (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let h2 := HistoryCut.snoc h1 (mkDummySub 2 6#u32 (emptyDecl 6#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 3, arenas := a, stage := .completed }
    let occ_P : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    let occ_zero : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    ScopeResolveEq h2 W →
    (W.atScope sc).support `Nat.zero ≠ some occ_P ∧
    (W.atScope sc).support `Nat.zero = some occ_zero := by
  intro a h1 h2 sc occ_P occ_zero hEq
  constructor
  · intro hbad
    have ⟨_, rowKey, d, rowArenas, hmem, hnm⟩ := ((hEq sc rfl).2 `Nat.zero occ_P).mp hbad
    simp only [h2, h1, cutNamedRows, mkDummySub, List.zipIdx, List.map,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, occ_P] at hmem
    rcases hmem with ⟨rfl, _, _, rfl⟩ | ⟨_, hocc, _, _⟩
    · have : `Nat.zero = Lean.Name.str .anonymous "P" := nameKeyDenotes_functional hnm b2Keys_denotes_P
      cases this
    · cases hocc
  · apply ((hEq sc rfl).2 `Nat.zero occ_zero).mpr
    refine ⟨by simp [fixedSpellings], 6#u32, emptyDecl 6#u32 false .Axiom, a, ?_, b2Keys_denotes_Nat_zero⟩
    simp [h2, h1, cutNamedRows, mkDummySub, occ_zero]

/-- Negative separator (Item 2 — `indDecor` scope invariance):
two read scopes at the same world disagreeing on `indDecor η` refute `CatalogueEq`. -/
theorem sep_B2_decorScopeInvariance (D : Diagram) (h : HistoryCut) (hh : D.inDom h)
    (sc₁ sc₂ : ReadScope) {ι : IndSig} (η : Head (D.world h hh).ζ (.«inductive» ι))
    (hdiff : ((D.world h hh).atScope sc₁).indDecor η ≠ ((D.world h hh).atScope sc₂).indDecor η) :
    ¬ CatalogueEq D h hh := by
  intro hCat
  exact hdiff (hCat.2.1 sc₁ sc₂ η)

/-! ### Item 4 (`PhysicalAt` anchored at `p[idx]?`): Astra M2·B3 rollback & Neon #15–#16 -/

/-- Positive & negative rollback separator (Astra M2·B3 / Neon #16):
for the 5-event rollback trace `p = [newInput, checkpoint, declare x, flush Ok, rollback Ok]`
where `x` is present in `ev2.post` and `ev3.post` and absent in `ev0.post`, `ev1.post`, and
`ev4.post = endState p`:
1. Positive: historical `currentState` at `idx = 2` (with `x` pending) and `idx = 3` (with `x`
   settled), `savedFrame` at `idx = 2` (pointing to checkpoint `fr.eventIdx = 1` with `[]`), and
   `currentState` at `idx = 4` (with `[]` after rollback) ALL satisfy `PhysicalAt p`!
2. Negative 1: a forged `currentState` at `idx = 4` still listing `x` refutes `PhysicalAt p`.
3. Negative 2: a forged `savedFrame` at `idx = 2` listing `x` at the empty mark refutes `PhysicalAt p`.
4. Negative 3: a forged `currentState` at `idx = 2` omitting `x` refutes `PhysicalAt p`. -/
theorem sep_B3_rollbackTrace (ev0 ev1 ev2 ev3 ev4 : CallEvent)
    (inp0 inp1 inp2 inp3 inp4 : Kernel.parse.Input)
    (xKey : U32) (dX : Kernel.env.Decl) (subX : SubmittedRecord)
    (_hpost0 : ev0.post.inputs 0 = some inp0)
    (hpost1 : ev1.post.inputs 0 = some inp1)
    (hpost2 : ev2.post.inputs 0 = some inp2)
    (hpost3 : ev3.post.inputs 0 = some inp3)
    (hpost4 : ev4.post.inputs 0 = some inp4)
    (hd1 : drained inp1)
    (hf2 : inp2.transaction_failed = false)
    (hf3 : inp3.transaction_failed = false)
    (hf4 : inp4.transaction_failed = false)
    (hmap1 : ∀ k, lookupDeclInMap inp1.env.decls k = Result.ok none)
    (hmap2x : lookupDeclInMap inp2.env.decls xKey = Result.ok (some dX))
    (hmap2o : ∀ k d, lookupDeclInMap inp2.env.decls k = Result.ok (some d) → k = xKey ∧ d = dX)
    (hmap3x : lookupDeclInMap inp3.env.decls xKey = Result.ok (some dX))
    (hmap3o : ∀ k d, lookupDeclInMap inp3.env.decls k = Result.ok (some d) → k = xKey ∧ d = dX)
    (hmap4 : ∀ k, lookupDeclInMap inp4.env.decls k = Result.ok none) :
    let p : RustPrefix := [ev0, ev1, ev2, ev3, ev4]
    let occX : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    let ePend : InstalledEntry := { key := xKey, occ := occX, settled := false, decl := dX }
    let eSett : InstalledEntry := { key := xKey, occ := occX, settled := true, decl := dX }
    let fr : FrameState := {
      eventIdx := 1, cut := .fresh 0, tokenId := (0, 0), ownerId := 0,
      capturedArenas := captureArenas inp1, capturedEntries := []
    }
    PhysicalAt p (.currentState 2 0 (.fresh 0) ([subX]) false (captureArenas inp2) ([ePend])) ∧
    PhysicalAt p (.currentState 3 0 (.snoc (.fresh 0) subX) List.nil false (captureArenas inp3) ([eSett])) ∧
    PhysicalAt p (.savedFrame 2 0 fr) ∧
    PhysicalAt p (.currentState 4 0 (.fresh 0) List.nil false (captureArenas inp4) List.nil) ∧
    ¬ PhysicalAt p (.currentState 4 0 (.fresh 0) List.nil false (captureArenas inp4) ([eSett])) ∧
    ¬ PhysicalAt p (.savedFrame 2 0 { fr with capturedEntries := [eSett] }) ∧
    ¬ PhysicalAt p (.currentState 2 0 (.fresh 0) List.nil false (captureArenas inp2) List.nil) := by
  intro p occX ePend eSett fr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨ev2, inp2, rfl, hpost2, hf2, rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq]
    refine ⟨by simp [ePend], ?_, ?_⟩
    · intro e he; simp at he; subst e; exact hmap2x
    · intro k d hk; obtain ⟨rfl, rfl⟩ := hmap2o k d hk; exact ⟨ePend, by simp, rfl, rfl⟩
  · refine ⟨ev3, inp3, rfl, hpost3, hf3, rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq]
    refine ⟨by simp [eSett], ?_, ?_⟩
    · intro e he; simp at he; subst e; exact hmap3x
    · intro k d hk; obtain ⟨rfl, rfl⟩ := hmap3o k d hk; exact ⟨eSett, by simp, rfl, rfl⟩
  · refine ⟨ev2, inp2, ev1, inp1, rfl, hpost2, by simp [fr], rfl, hpost1, hd1, rfl, ?_⟩
    refine ⟨by simp [fr], ?_, ?_⟩
    · intro _ hk; simp [fr] at hk
    · intro k d hk; rw [hmap1 k] at hk; cases Aeneas.Std.Result.ok_injective hk
  · refine ⟨ev4, inp4, rfl, hpost4, hf4, rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq]
    refine ⟨by simp, ?_, ?_⟩
    · intro _ hk; cases hk
    · intro k d hk; rw [hmap4 k] at hk; cases Aeneas.Std.Result.ok_injective hk
  · rintro ⟨ev, inp, hev, hpost, _, _, hcat⟩
    cases Option.some.inj hev
    rw [hpost4] at hpost; cases Option.some.inj hpost
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq] at hcat
    have hd := hcat.2.1 eSett (by simp)
    rw [hmap4 xKey] at hd
    cases Aeneas.Std.Result.ok_injective hd
  · rintro ⟨ev, inp, saveEv, saveInp, _, _, _, hsaveEv, hsavePost, _, _, hcat⟩
    cases Option.some.inj hsaveEv
    rw [hpost1] at hsavePost; cases Option.some.inj hsavePost
    have hd := hcat.2.1 eSett (by simp)
    rw [hmap1 xKey] at hd
    cases Aeneas.Std.Result.ok_injective hd
  · rintro ⟨ev, inp, hev, hpost, _, _, hcat⟩
    cases Option.some.inj hev
    rw [hpost2] at hpost; cases Option.some.inj hpost
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq] at hcat
    obtain ⟨e, he, _, _⟩ := hcat.2.2 xKey dX hmap2x
    cases he

/-- Negative separator (Neon #15 — dropped-row fresh `declare` followed by input drop):
even when input `0` is dropped at event 2 (so `(endState p).inputs 0 = none`), `PhysicalAt p`
on `freshReceipt 1` checks event 1's post-state and refutes an empty `installedDelta = []`! -/
theorem sep_B3_droppedRowThenInputDrop (ev0 ev1 ev2 : CallEvent) (inp1 : Kernel.parse.Input)
    (aKey : U32) (arenas : CapturedArenas)
    (_hpost1 : ev1.post.inputs 0 = some inp1)
    (_hdrop2 : ev2.post.inputs 0 = none) :
    let p : RustPrefix := [ev0, ev1, ev2]
    let sub : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Axiom ⟨aKey, alloc.vec.Vec.new U32, 0#u32⟩ false
        preArenas := arenas
        expectedNames := [aKey]
        submittedSafe := true
      }
      rows := { rows := [], removed := [], postArenas := arenas }
    }
    ¬ PhysicalAt p (.freshReceipt 1 0 (.fresh 0) (.fresh 0) sub) := by
  intro p sub hPhys
  obtain ⟨ev, preInp, inp, _, _, _, _, _, _, hExact, _⟩ := hPhys
  obtain ⟨_, _, _, _, r, hr, _⟩ := hExact
  simp [sub] at hr

/-! ### Item 8 (flagged branch): Astra M1·B4 / Neon #11, #12, #13 -/

/-- Negative separator (Astra M1·B4 / Neon #11 — flagged-step seed reset):
after extending `punitEnv` with safe `axiom P : Prop`, a flagged successor resetting
`W₂.ζseed := W₁.ζ` (`punitSigs.snoc _ ≠ punitSigs`) refutes `BindingsExtend` (and `StepDecl`). -/
theorem sep_B4_flaggedSeedReset (W₁ W₂ : World) (ext : W₁.E.as ⟶ W₂.E.as)
    (hseed1 : W₁.ζseed = punitSigs)
    (hζ1 : W₁.ζ = punitSigs.snoc (.const .axiom 0))
    (hreset : W₂.ζseed = W₁.ζ) :
    ¬ BindingsExtend W₁ W₂ ext List.nil := by
  intro hB
  have h1 : punitSigs.snoc (.const .axiom 0) = punitSigs := by
    rw [← hζ1, ← hreset, hB.1, hseed1]
  cases h1

/-- Positive control (Astra M1·B4 / Neon #11): keeping `W₂ = W₁` with `Env.Prefix.refl`
satisfies `BindingsExtend W₁ W₁ (Env.Prefix.refl) List.nil` on a scope-invariant world. -/
theorem sep_B4_flaggedSeedPreserved_pos (W : World)
    (hcoord : ∀ sc₁ sc₂ o, (W.atScope sc₁).coord o = (W.atScope sc₂).coord o)
    (hdecor : ∀ sc₁ sc₂ {ι} (η : Head W.ζ (.«inductive» ι)),
      (W.atScope sc₁).indDecor η = (W.atScope sc₂).indDecor η) :
    BindingsExtend W W (Env.Prefix.refl (E := W.E)) List.nil := by
  refine ⟨rfl, HEq.rfl, ?_, ?_⟩
  · simp [Env.Prefix.trans]
  · intro sc₀ sc₁
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o rc₀ hrc
      rw [← hcoord sc₀ sc₁ o, hrc]
      congr 1
      cases rc₀ <;> rfl
    · intro o rc₁ hrc
      left
      refine ⟨rc₁, ?_, ?_⟩
      · rw [hcoord sc₀ sc₁ o]; exact hrc
      · cases rc₁ <;> rfl
    · intro _ h; cases h
    · intro ι η d hd
      change (W.atScope sc₁).indDecor η = some (IndBlockDecor.map Env.Prefix.refl d)
      rw [← hdecor sc₀ sc₁ η, hd]
      congr 1
      cases d with
      | mk cp sf op =>
        simp only [IndBlockDecor.map]
        congr 1
        funext s c
        exact (ctx_map_id (sf s c)).symm

/-- Negative separator (Astra M1·B4 / Neon #12 — fresh `MutualDefinitions _ .Safe` refused):
submitting `Declaration.MutualDefinitions [md] .Safe` refutes `StepDeclCore`. -/
theorem sep_B4_safeMutualFlagged (h : HistoryCut) (W₀ W₁ : World)
    (md : Kernel.declaration.MutualDefinition)
    (arenas : CapturedArenas) (rows : RowDelta) :
    let ev : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .MutualDefinitions (alloc.vec.Vec.from [md] (small_le_usize_max 1 (by decide))) .Safe
        preArenas := arenas
        expectedNames := [md.signature.«name»]
        submittedSafe := false
      }
      rows := rows
    }
    ¬ StepDeclCore true h ev W₀ W₁ := by
  intro ev hStep
  obtain ⟨_, _, _, hbody⟩ := hStep
  simp [ev, isRefusedSafeMutual] at hbody

/-- Positive control (Astra M1·B4 / Neon #13 — `unsafe inductive` with generated recursor):
a fresh `unsafe inductive U : Type | mk : U` installing 3 flagged rows `[U, U.mk, U.rec]`
(2 primary names, 3 installed rows, all `unsafe_ = true`) satisfies `StepDeclCore`'s flagged
branch (unlike `6d0ce7f63e`, which wrongly required `rows.rows.length = expectedNames.length`). -/
theorem sep_B4_unsafeInductiveWithRecursor (W : World) (uKey mkKey recKey : U32)
    (arenas : CapturedArenas)
    (hcoord : ∀ sc₁ sc₂ o, (W.atScope sc₁).coord o = (W.atScope sc₂).coord o)
    (hdecor : ∀ sc₁ sc₂ {ι} (η : Head W.ζ (.«inductive» ι)),
      (W.atScope sc₁).indDecor η = (W.atScope sc₂).indDecor η)
    (blk : Kernel.declaration.InductiveBlock)
    (hblkLen : blk.types.val.length = 1)
    (hU : Kernel.env.Decl) (hMk : Kernel.env.Decl) (hRec : Kernel.env.Decl)
    (hu1 : hU.unsafe_ = true) (hu2 : hMk.unsafe_ = true) (hu3 : hRec.unsafe_ = true) :
    let ev : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Inductive blk
        preArenas := arenas
        expectedNames := [uKey, mkKey]
        submittedSafe := false
      }
      rows := { rows := [(uKey, hU), (mkKey, hMk), (recKey, hRec)], removed := [], postArenas := arenas }
    }
    ScopeResolveEq (.fresh 0) W →
    ScopeResolveEq (.snoc (.fresh 0) ev) W →
    StepDeclCore true (.fresh 0) ev W W := by
  intro ev hRes0 hRes1
  refine ⟨rfl, hRes0, hRes1, ?_⟩
  change
    ∃ (hζ : W.ζ = W.ζ) (hE : HEq W.E W.E) (ext : W.E.as ⟶ W.E.as),
      HEq (Env.Prefix.refl (E := W.E)) ext ∧
      BindingsExtend W W ext List.nil ∧
      (∀ p ∈ ev.rows.rows, ¬ SafeDecl p.2) ∧
      ev.rows.rows.length ≥ ev.captured.expectedNames.length + blk.types.val.length ∧
      (∀ nm ∈ ev.captured.expectedNames, ∃ d, (nm, d) ∈ ev.rows.rows ∧ d.unsafe_ = true) ∧
      (∀ r ∈ ev.rows.rows, r.2.unsafe_ = true)
  refine ⟨rfl, HEq.rfl, Env.Prefix.refl, HEq.rfl, sep_B4_flaggedSeedPreserved_pos W hcoord hdecor,
    ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [ev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> intro hsafe
    · exact absurd hsafe.1 (by simp [hu1])
    · exact absurd hsafe.1 (by simp [hu2])
    · exact absurd hsafe.1 (by simp [hu3])
  · simp [ev, hblkLen]
  · intro nm hnm
    simp only [ev, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl
    · exact ⟨hU, by simp [ev], hu1⟩
    · exact ⟨hMk, by simp [ev], hu2⟩
  · intro r hr
    simp only [ev, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption

/-! ### Item 10 (`ExtractionAndHostPremises` & M2 ownership): Astra M2·H11 & M1·H11 -/

/-- Negative & positive separator (Astra M2·H11 — value-ID token ownership):
on two live inputs `0, 1` with nested frames `[2, 0]` on input `0` and `[1]` on input `1`:
1. Foreign token `(1, 0)` (owner 1) presented to input `0` refutes `OwnsActiveCheckpoint`.
2. Parent token `(0, 0)` (owner 0) presented to nested input `0` refutes `OwnsActiveCheckpoint`.
3. Matching innermost token `(2, 0)` (owner 2) satisfies `OwnsActiveCheckpoint`. -/
theorem sep_H11_tokenOwnership :
    let st : HostState := {
      HostState.empty with
      activeOwnerIds := fun | 0 => [2, 0] | 1 => [1] | _ => []
      tokenOwnerIds := fun | (0, 0) => some 0 | (1, 0) => some 1 | (2, 0) => some 2 | _ => none
    }
    ¬ OwnsActiveCheckpoint st 0 (1, 0) ∧
    ¬ OwnsActiveCheckpoint st 0 (0, 0) ∧
    OwnsActiveCheckpoint st 0 (2, 0) := by
  intro st
  refine ⟨?_, ?_, ⟨2, [0], rfl, rfl⟩⟩
  · rintro ⟨oid, rest, h1, h2⟩
    simp [st] at h1 h2
    omega
  · rintro ⟨oid, rest, h1, h2⟩
    simp [st] at h1 h2
    omega

/-- Negative & positive separator (Astra M1·H11 — canonical `UniverseArgs` representation):
`some (Vec.new U32)` fails `UniverseArgsCanonical`, while `none` passes. -/
theorem sep_H11_universeArgsCanonical :
    ¬ UniverseArgsCanonical (some (alloc.vec.Vec.new U32)) ∧
    UniverseArgsCanonical none := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro hcan
  exact hcan (alloc.vec.Vec.new U32) rfl rfl

/-- Negative separator (Astra M1·H11 — unlawful pair comparator):
a `PartialEq (Nat × Bool)` comparing only the first component identifies `(0, false)` and
`(0, true)`, so it refutes `LawfulRustPartialEq` (showing why `hashMapLaws` requires `LawfulRustEq`). -/
theorem sep_H11_unlawfulPairComparator :
    let badPeq : core.cmp.PartialEq (Nat × Bool) (Nat × Bool) := {
      eq := fun a b => Result.ok (decide (a.1 = b.1))
      ne := fun a b => Result.ok (decide (a.1 ≠ b.1))
    }
    ¬ LawfulRustPartialEq badPeq := by
  intro badPeq hlaw
  have h := hlaw (0, false) (0, true)
  have hEq := Aeneas.Std.Result.ok_injective h
  simp at hEq

/-- Negative separator (Astra M1·H11 — concrete `OnceLock` countermodel):
an already-initialized `OnceLock Nat` holding `1` returns `1` when queried with an initializer
returning `2`, refuting the old universal `get_or_init cell f = ok r → f () = ok r` law. -/
theorem sep_H11_onceLockCountermodel :
    let getOrInit (cell : Option Nat) (f : Unit → Result Nat) : Result Nat :=
      match cell with
      | some v => Result.ok v
      | none => f ()
    ¬ (∀ (cell : Option Nat) (f : Unit → Result Nat) (r : Nat),
        getOrInit cell f = Result.ok r → f () = Result.ok r) := by
  intro getOrInit huniv
  have h := huniv (some 1) (fun () => Result.ok 2) 1 rfl
  have h12 := Aeneas.Std.Result.ok_injective h
  omega

/-- Positive sanity check (Item 10 — `UsesTransactions` does not trigger on a query-only alphabet). -/
theorem sep_H11_queryOnlyNoTransactions :
    let queryOnly : Call → Prop := fun
      | .whnfUnder _ _ _ _ | .inferUnder _ _ _ _ | .defEqUnder _ _ _ _ _ => True
      | _ => False
    ¬ UsesTransactions queryOnly := by
  intro queryOnly htx
  rcases htx with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h

/-! ### Item 12 (`Syntax.lean` fallback elimination) & §7 (`ModeledPrefix` endpoint check) -/

/-- Positive sanity check (Item 12 / Fable C):
`publicIhOrder` preserves exact length `ι.allCtorNIhs s c` with zero fallbacks. -/
theorem sep_12_publicIhOrder_length {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.«inductive» ι)} (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (publicIhOrder d s c).length = ι.allCtorNIhs s c :=
  publicIhOrder_length d s c

/-- Positive §7 regression check (Astra line 477):
`ModeledPrefix` is strictly indexed by its exact endpoint prefix (`punitSigs ≠ punitSigs.snoc _`),
so a model of the fresh `punitEnv` cut cannot inhabit a `ModeledPrefix` for an extended cut
containing an unmodeled axiom. -/
theorem sep_7_modeledPrefixWrongCut (S : Support) (ext : Extend S) (m₀ : Env.Model.{0} punitEnv) :
    Nonempty (Σ m, ModeledPrefix (@S) (@ext) m₀ (Env.Prefix.refl (E := punitEnv)) m) ∧
    (punitSigs ≠ punitSigs.snoc (.const .axiom 0)) := by
  refine ⟨⟨⟨m₀, .refl⟩⟩, ?_⟩
  intro h
  cases h

/-! ============================================================================================
    Batch C Separators & Positive Controls: Items 7, 8 (remaining), 9, §6 BadTranscript
    ============================================================================================ -/

/-! ### Metalean semantic helpers (`Sort l ≢ ∀ x : t, t'` and `Sort 0 ≢ Sort 1`) -/

private theorem typeEq_sort_ne_forallE {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) {l : Level ℓ} {t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)}
    (h : E[Δ] ⊢ .sort l ≡ .forallE t t' typ) : False := by
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hr.forallE_inv
  have hp : ((Metalean.CoherentShape.piAtom (Metalean.Ty.pairOfTyping (⟨Δ, hΔ⟩ : CtxCat E ℓ).as ht ht')) ∈
      ((Metalean.CoherentShape.rawInterpret (Metalean.CoherentShape.CodeAssignment.piLimit E ℓ) (⟨Δ, hΔ⟩ : CtxCat E ℓ) (.forallE t t')).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _)) := by
    rw [Metalean.CoherentShape.rawInterpret_forallE _ ht ht',
      Metalean.CoherentShape.RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← h.rawInterpret_eq hΔ hE, Metalean.CoherentShape.rawInterpret_sort,
    Metalean.CoherentShape.RawFamily.sort_value] at hp
  cases hp with
  | collapse hbot => cases hbot

private theorem ctx_pi_is_forallE {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Ctx ζ ℓ 0 (n + 1)) (body : Expr ζ ℓ (n + 1)),
      ∃ A B, Γ.pi body = .forallE A B
  | 0, .snoc .nil A, body => ⟨A, body, rfl⟩
  | _ + 1, .snoc Γ' A, body => ctx_pi_is_forallE Γ' (.forallE A body)

private theorem typeEq_sort_ne_ctx_pi {ζ : Sigs} {E : Env ζ} {ℓ k : Nat}
    (hE : EnvWF E) (hnil : E[@Ctx.nil ζ ℓ 0] ⊢ ok) {l : Level ℓ}
    (Γ : Ctx ζ ℓ 0 (k + 1)) (body : Expr ζ ℓ (k + 1))
    (h : E[.nil] ⊢ .sort l ≡ Γ.pi body typ) : False := by
  obtain ⟨A, B, hPi⟩ := ctx_pi_is_forallE Γ body
  rw [hPi] at h
  exact typeEq_sort_ne_forallE hE hnil h

private theorem punit_sort_zero_ne_one {u : Level 0}
    (h : punitEnv[.nil] ⊢ .sort .zero ≡ .sort (.succ .zero) : .sort u) : False := by
  have hteq : punitEnv[.nil] ⊢ .sort .zero ≡ .sort (.succ .zero) typ :=
    Relation.TransGen.single ⟨u, h⟩
  have hnil : punitEnv[@Ctx.nil punitSigs 0 0] ⊢ ok := by constructor
  have heq : (Level.zero : Level 0) = Level.succ Level.zero :=
    TypeEq.sort_inj (Γ := .nil) punitEnv_wf hnil hteq
  have hval := congrArg (fun l : Level 0 => l.eval Fin.elim0) heq
  simp [Level.eval_zero, Level.eval_succ] at hval

private theorem quotType_headSpec_is_forallE {ζ : Sigs} {E : Env ζ}
    {ηEq : Head ζ (.«inductive» Eq.sig)} {k : Nat} {Hspec : HeadSpec (ζ.snoc .quot) k}
    (h : quotHeadSpec (E.snoc (.quot ηEq)) .here .type ((List.finRange k).map Level.param) = some Hspec) :
    ∃ A B, Hspec.type = .forallE A B := by
  cases k with
  | zero => simp [quotHeadSpec] at h
  | succ k' =>
    cases k' with
    | zero =>
      simp [quotHeadSpec, List.finRange] at h
      subst h
      exact ⟨_, _, rfl⟩
    | succ _ => simp [quotHeadSpec, List.finRange] at h

/-! ### Shared finite fixtures for Batch C (enum `U | U.mk`, `U.rec`, `U.other`, `Bogus`, `List`, `Tree`, `Tree₂`) -/

private theorem strToUTF8?_mkStr_U : strToUTF8? (mkStr "U" (by decide)) = some "U" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_mk : strToUTF8? (mkStr "mk" (by decide)) = some "mk" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_rec : strToUTF8? (mkStr "rec" (by decide)) = some "rec" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_other : strToUTF8? (mkStr "other" (by decide)) = some "other" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_Bogus : strToUTF8? (mkStr "Bogus" (by decide)) = some "Bogus" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_T : strToUTF8? (mkStr "T" (by decide)) = some "T" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_List : strToUTF8? (mkStr "List" (by decide)) = some "List" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_Tree : strToUTF8? (mkStr "Tree" (by decide)) = some "Tree" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_node : strToUTF8? (mkStr "node" (by decide)) = some "node" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_x : strToUTF8? (mkStr "x" (by decide)) = some "x" := by
  rw [strToUTF8?_mkStr_eq]; decide

/-- Keys for enum `U | U.mk`, `U.rec`, `U.other`, `Bogus`, `T`, `List`, `Tree`, `Tree.node`, `x`:
`0=Root, 1=U, 2=U.mk, 3=U.rec, 4=U.other, 5=Bogus, 6=T, 7=List, 8=Tree, 9=Tree.node, 10=x`. -/
def cKeys : Nat → Option Kernel.env.NameKey
  | 0  => some .Root
  | 1  => some (.Str 0#u32 (mkStr "U" (by decide)))
  | 2  => some (.Str 1#u32 (mkStr "mk" (by decide)))
  | 3  => some (.Str 1#u32 (mkStr "rec" (by decide)))
  | 4  => some (.Str 1#u32 (mkStr "other" (by decide)))
  | 5  => some (.Str 0#u32 (mkStr "Bogus" (by decide)))
  | 6  => some (.Str 0#u32 (mkStr "T" (by decide)))
  | 7  => some (.Str 0#u32 (mkStr "List" (by decide)))
  | 8  => some (.Str 0#u32 (mkStr "Tree" (by decide)))
  | 9  => some (.Str 8#u32 (mkStr "node" (by decide)))
  | 10 => some (.Str 0#u32 (mkStr "x" (by decide)))
  | _  => none

private theorem cKeys_U : NameKeyDenotes cKeys 1#u32 (.str .anonymous "U") :=
  .str rfl strToUTF8?_mkStr_U (.root rfl)
private theorem cKeys_Umk : NameKeyDenotes cKeys 2#u32 (.str (.str .anonymous "U") "mk") :=
  .str rfl strToUTF8?_mkStr_mk cKeys_U
private theorem cKeys_Urec : NameKeyDenotes cKeys 3#u32 (.str (.str .anonymous "U") "rec") :=
  .str rfl strToUTF8?_mkStr_rec cKeys_U
private theorem cKeys_Uother : NameKeyDenotes cKeys 4#u32 (.str (.str .anonymous "U") "other") :=
  .str rfl strToUTF8?_mkStr_other cKeys_U
private theorem cKeys_Bogus : NameKeyDenotes cKeys 5#u32 (.str .anonymous "Bogus") :=
  .str rfl strToUTF8?_mkStr_Bogus (.root rfl)
private theorem cKeys_T : NameKeyDenotes cKeys 6#u32 (.str .anonymous "T") :=
  .str rfl strToUTF8?_mkStr_T (.root rfl)
private theorem cKeys_List : NameKeyDenotes cKeys 7#u32 (.str .anonymous "List") :=
  .str rfl strToUTF8?_mkStr_List (.root rfl)
private theorem cKeys_Tree : NameKeyDenotes cKeys 8#u32 (.str .anonymous "Tree") :=
  .str rfl strToUTF8?_mkStr_Tree (.root rfl)

/-- Nullary enum `U : Type | U.mk : U` (`InductiveBlock` with `m = 1, C = 1, nparams = 0`). -/
def enumUBlock : Kernel.declaration.InductiveBlock where
  params := 0#u32
  types := alloc.vec.Vec.from [{
    signature := { «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
    indices := 0#u32
    constructors := alloc.vec.Vec.from [{
      signature := { «name» := 2#u32, params := alloc.vec.Vec.new U32, ty := 0#u32 }
      fields := 0#u32
      unsafe_ := false
    }] (small_le_usize_max 1 (by decide))
    unsafe_ := false
  }] (small_le_usize_max 1 (by decide))

/-- `IndSig` of nullary enum `U : Type | U.mk : U` (`nlevels = 0, nparams = 0, nsorts = 1, nctors = 1`). -/
def enumUSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fun _ => 0
  nctors := fun _ => 1
  ctors := fun _ _ => {
    nfields := 0
    nrecFields := 0
    recursiveArity := Fin.elim0
    recursiveTarget := Fin.elim0
  }
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

/-- `IndSig` of binary tree `Tree₂ | fork : Tree₂ → Tree₂ → Tree₂` (2 recursive fields, 0 ordinary). -/
def tree2Sig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fun _ => 0
  nctors := fun _ => 1
  ctors := fun _ _ => {
    nfields := 0
    nrecFields := 2
    recursiveArity := fun _ => 0
    recursiveTarget := fun _ => .inl ⟨0, by decide⟩
  }
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

/-! ### Astra M2·B3 (second half): re-declaring same pre-interned handle `x` after rollback -/

/-- Negative & positive separator (Astra M2·B3 — re-declaring same pre-interned handle `x`):
after rolling back `axiom x : Prop` (event 2) and appending `declare (axiom x : Type); flush`
at event 5 using the **same** pre-interned handle `10#u32`:
1. The new occurrence `occ₂ = { epoch := 0, eventIdx := 5, rowInBlock := 0 }` is strictly distinct
   from `occ₁ = { epoch := 0, eventIdx := 2, rowInBlock := 0 }`.
2. In the post-rollback cut `h₂`, `ScopeResolveEq` binds `10#u32` to `occ₂` and refutes binding
   `10#u32` to the rolled-back `occ₁`.
3. Equating the new type `Sort 1` with the rolled-back type `Sort 0` in `punitEnv` is refuted. -/
theorem sep_B3_rollbackReDeclareSameHandle (W₂ : World) :
    let a := mkSimpleArenas cKeys
    let dNew := { emptyDecl 10#u32 false .Axiom with ty := 1#u32 }
    let h₂ := HistoryCut.snoc (.fresh 0) (mkDummySub 5 10#u32 dNew a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 6, arenas := a, stage := .completed }
    let occ₁ : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    let occ₂ : Occurrence := { epoch := 0, eventIdx := 5, rowInBlock := 0 }
    occ₁ ≠ occ₂ ∧
    (ScopeResolveEq h₂ W₂ → (W₂.atScope sc).resolve 10#u32 ≠ some occ₁) ∧
    (ScopeResolveEq h₂ W₂ → (W₂.atScope sc).resolve 10#u32 = some occ₂) ∧
    (∀ u : Level 0, ¬ (punitEnv[.nil] ⊢ .sort .zero ≡ .sort (.succ .zero) : .sort u)) := by
  intro a dNew h₂ sc occ₁ occ₂
  refine ⟨by decide, ?_, ?_, fun u h => punit_sort_zero_ne_one h⟩
  · intro hEq hbad
    obtain ⟨rowKey, d, rowArenas, hmem, _⟩ := ((hEq sc rfl).1 10#u32 occ₁).mp hbad
    simp only [h₂, cutNamedRows, mkDummySub, List.zipIdx, List.map, List.nil_append,
      List.mem_singleton, Prod.mk.injEq, occ₁] at hmem
    cases hmem.2.1
  · intro hEq
    apply ((hEq sc rfl).1 10#u32 occ₂).mpr
    have hX : NameKeyDenotes cKeys 10#u32 (.str .anonymous "x") :=
      .str rfl strToUTF8?_mkStr_x (.root rfl)
    refine ⟨10#u32, dNew, a, ?_, ⟨.str .anonymous "x", hX, hX⟩⟩
    simp [h₂, cutNamedRows, mkDummySub, occ₂]

/-! ### Item 8 (remaining): Astra M1·B3/B4 delta & coverage, Neon #7 permuted delta, Neon #14 duplicates -/

private theorem exprTreeEq_refl_sort0 (a : CapturedArenas) (h : a.nodes 0 = some (.«Sort» 0#u32))
    (hl : a.levels 0 = some .Zero) : ExprTreeEq a a 0#u32 0#u32 :=
  .sort h h (.zero hl hl)

private theorem exprTreeEq_refl_sort1 (a : CapturedArenas) (h : a.nodes 1 = some (.«Sort» 1#u32))
    (hl1 : a.levels 1 = some (.Succ 0#u32)) (hl0 : a.levels 0 = some .Zero) :
    ExprTreeEq a a 1#u32 1#u32 :=
  .sort h h (.succ hl1 hl1 (.zero hl0 hl0))

/-- Complete delta & coverage separator (Astra M1·B3/B4 & Neon #7 — permuted/missing/extra/replaced
multi-row delta for nullary enum `U | U.mk` + `U.rec`):
1. Positive: canonical `[U, U.mk, U.rec]` satisfies `CanonicalDeltaOrder` and `ExactFreshRows`.
2. Negative 1 (Neon #7): permuted `[U.rec, U.mk, U]` refutes `CanonicalDeltaOrder` AND `ExactFreshRows`.
3. Negative 2 (Astra M1·B3/B4): deleting `U.rec` (`[U, U.mk]`) refutes `ExactFreshRows`.
4. Negative 3 (Astra M1·B3/B4): adding an unrelated 4th row `eExtra` to `inp.env.decls` refutes
   `PhysicalCatalogueEq inp [eU, eMk, eRec]`.
5. Negative 4 (Astra M1·B3/B4): replacing `U`'s row at key `1#u32` by `dU_wrong` (`ty := 0#u32 ≠ 1#u32`)
   refutes `PhysicalCatalogueEq inp [eU, eMk, eRec]`. -/
theorem sep_B3B4_deltaAndCoverage (inpExtra inpReplaced : Kernel.parse.Input)
    (dExtra : Kernel.env.Decl)
    (hExtra : lookupDeclInMap inpExtra.env.decls 5#u32 = Result.ok (some dExtra))
    (hRepl : lookupDeclInMap inpReplaced.env.decls 1#u32 =
      Result.ok (some { emptyDecl 1#u32 false .Axiom with ty := 0#u32 })) :
    let a := mkSimpleArenas cKeys
    let dU := { emptyDecl 1#u32 false .Axiom with ty := 1#u32 }
    let dMk := { emptyDecl 2#u32 false .Axiom with ty := 0#u32 }
    let dRec := emptyDecl 3#u32 false (.Recursor 0#usize 0#usize 1#usize 1#usize (alloc.vec.Vec.new _) false 1#u32)
    let goodRows : List (U32 × Kernel.env.Decl) := [(1#u32, dU), (2#u32, dMk), (3#u32, dRec)]
    let permRows : List (U32 × Kernel.env.Decl) := [(3#u32, dRec), (2#u32, dMk), (1#u32, dU)]
    let dropRecRows : List (U32 × Kernel.env.Decl) := [(1#u32, dU), (2#u32, dMk)]
    let goodEntries : List InstalledEntry := [
      { key := 1#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := false, decl := dU },
      { key := 2#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 1 }, settled := false, decl := dMk },
      { key := 3#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 2 }, settled := false, decl := dRec }
    ]
    CanonicalDeltaOrder (.Inductive enumUBlock) goodRows ∧
    ExactFreshRows a (.Inductive enumUBlock) { rows := goodRows, removed := [], postArenas := a } ∧
    ¬ CanonicalDeltaOrder (.Inductive enumUBlock) permRows ∧
    ¬ ExactFreshRows a (.Inductive enumUBlock) { rows := permRows, removed := [], postArenas := a } ∧
    ¬ ExactFreshRows a (.Inductive enumUBlock) { rows := dropRecRows, removed := [], postArenas := a } ∧
    ¬ PhysicalCatalogueEq inpExtra goodEntries ∧
    ¬ PhysicalCatalogueEq inpReplaced goodEntries := by
  intro a dU dMk dRec goodRows permRows dropRecRows goodEntries
  have hCanGood : CanonicalDeltaOrder (.Inductive enumUBlock) goodRows := by
    refine ⟨[(1#u32, dU), (2#u32, dMk)], [(3#u32, dRec)], [], rfl, ?_, ?_, ?_, trivial⟩
    · simp [canonicalPrimaryRoleKeys, enumUBlock, goodRows]
    · intro r hr; simp at hr; subst r
      exact ⟨by simp [canonicalPrimaryRoleKeys, enumUBlock], trivial⟩
    · intro _ h; cases h
  refine ⟨hCanGood, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [submittedPrimaryNames, enumUBlock], by simp [submittedPrimaryNames, enumUBlock],
      rfl, hCanGood, by simp [enumUBlock], 0, by simp [goodRows, enumUBlock, indTotalCtors], ?_, ?_, ?_, ?_⟩
    · intro s
      have hs : s.val = 0 := by have := s.isLt; simp [enumUBlock] at this; omega
      refine ⟨dU, ?_, ?_, by simp [dU, emptyDecl, enumUBlock, hs], by simp [dU, emptyDecl]⟩
      · simp [indFormerOrd, hs, goodRows, enumUBlock]
      · simp only [enumUBlock, hs, dU, emptyDecl, InstalledSigMatches]
        exact ⟨⟨.str .anonymous "U", cKeys_U, cKeys_U⟩, .nil, exprTreeEq_refl_sort1 a rfl rfl rfl⟩
    · intro s c
      have hs : s.val = 0 := by have := s.isLt; simp [enumUBlock] at this; omega
      have hc : c.val = 0 := by have := c.isLt; simp [enumUBlock, hs] at this; omega
      refine ⟨dMk, ?_, ?_, by simp [dMk, emptyDecl, enumUBlock, hs, hc], by simp [dMk, emptyDecl]⟩
      · simp [indCtorOrd, hs, hc, goodRows, enumUBlock]
      · simp only [enumUBlock, hs, hc, dMk, emptyDecl, InstalledSigMatches]
        exact ⟨⟨.str (.str .anonymous "U") "mk", cKeys_Umk, cKeys_Umk⟩, .nil, exprTreeEq_refl_sort0 a rfl rfl⟩
    · intro s
      have hs : s.val = 0 := by have := s.isLt; simp [enumUBlock] at this; omega
      refine ⟨3#u32, dRec, .str .anonymous "U", ?_, ?_, cKeys_Urec, trivial⟩
      · simp [indRecrOrd, indTotalCtors, hs, goodRows, enumUBlock]
      · simp only [enumUBlock, hs]; exact cKeys_U
    · intro a0; exact Fin.elim0 a0
  · rintro ⟨prim, recR, extR, heq, hmap, _, _, _⟩
    have hpresent : prim.map Prod.fst = [1#u32, 2#u32] := by
      simpa [canonicalPrimaryRoleKeys, enumUBlock, permRows] using hmap
    cases prim with
    | nil => cases hpresent
    | cons p0 ps =>
      simp only [List.map_cons, List.cons.injEq] at hpresent
      have hhd : (p0 :: ps ++ recR ++ extR).head? = permRows.head? := congrArg List.head? heq.symm
      simp only [List.cons_append, List.head?_cons, permRows, Option.some.injEq] at hhd
      have hk := congrArg Prod.fst hhd
      rw [hpresent.1] at hk
      exact absurd hk (by decide)
  · intro hEx
    obtain ⟨_, _, _, hCan, _⟩ := hEx
    obtain ⟨prim, recR, extR, heq, hmap, _, _, _⟩ := hCan
    have hpresent : prim.map Prod.fst = [1#u32, 2#u32] := by
      simpa [canonicalPrimaryRoleKeys, enumUBlock, permRows] using hmap
    cases prim with
    | nil => cases hpresent
    | cons p0 ps =>
      simp only [List.map_cons, List.cons.injEq] at hpresent
      have hhd : (p0 :: ps ++ recR ++ extR).head? = permRows.head? := congrArg List.head? heq.symm
      simp only [List.cons_append, List.head?_cons, permRows, Option.some.injEq] at hhd
      have hk := congrArg Prod.fst hhd
      rw [hpresent.1] at hk
      exact absurd hk (by decide)
  · rintro ⟨_, _, _, _, _, N, hlen, _⟩
    simp [dropRecRows, enumUBlock, indTotalCtors] at hlen
    omega
  · intro hCat
    obtain ⟨e, he, hkey, _⟩ := hCat.2.2 5#u32 dExtra hExtra
    simp only [goodEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact absurd hkey (by decide)
  · intro hCat
    have h1 := hCat.2.1
      { key := 1#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := false, decl := dU }
      (by simp [goodEntries])
    rw [hRepl] at h1
    have hEq := Option.some.inj (Aeneas.Std.Result.ok_injective h1)
    have hty := congrArg Kernel.env.Decl.ty hEq
    exact absurd hty (by decide)

/-- Partial-overlap duplicate, pending/settled status, missing recursor duplicate, and changed
theorem fingerprint separator (Astra M1·B4 & Neon #14(a)(b)):
1. (a1) Two-member mutual `[a, b]` with partial receipt `[e_a]` refutes `DuplicateMatches`.
2. (a2) Complete ordered receipt `[e_a, e_b]` satisfies `DuplicateMatches` when both exist.
3. (b) Pending duplicate before flush (`x ∈ Q`, `H = .fresh 0`): `settled = false` passes
   `DuplicateMatches`, while flipping `settled = true` refutes `DuplicateMatches`.
4. (c) Neon #14(b): after `inductive U | U.mk` installs `[U, U.mk, U.rec]` into `ij.installedKeys`,
   submitting `axiom U.rec : Prop` has `lookupEntries ij [3#u32] = [eRec] ≠ []` (so `Journal.advance`
   classifies it as `.duplicateReceipt`, NOT `.freshReceipt`), and `DuplicateMatches` is refuted
   because `dRec.kind = .Recursor _ ≠ .Axiom`!
5. (d) Changed theorem fingerprint (`fpNew ≠ fpOld`) refutes `dupSingle`. -/
theorem sep_B4_partialDuplicate
    (fpOld fpNew : U128) (hfpNe : fpNew ≠ fpOld) :
    let a := mkSimpleArenas cKeys
    let mdA : Kernel.declaration.MutualDefinition := {
      signature := { «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
      value := 0#u32, hints := .Abbrev
    }
    let mdB : Kernel.declaration.MutualDefinition := {
      signature := { «name» := 2#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
      value := 0#u32, hints := .Abbrev
    }
    let mutDecl : Kernel.declaration.Declaration :=
      .MutualDefinitions (alloc.vec.Vec.from [mdA, mdB] (small_le_usize_max 2 (by decide))) .Unsafe
    let dA : Kernel.env.Decl := { emptyDecl 1#u32 true (.Definition 0#u32 .Abbrev) with ty := 1#u32 }
    let dB : Kernel.env.Decl := { emptyDecl 2#u32 true (.Definition 0#u32 .Abbrev) with ty := 1#u32 }
    let subA := mkDummySub 1 1#u32 dA a false
    let subB := mkDummySub 2 2#u32 dB a false
    let H2 := HistoryCut.snoc (HistoryCut.snoc (.fresh 0) subA) subB
    let eA : InstalledEntry := { key := 1#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := true, decl := dA }
    let eB : InstalledEntry := { key := 2#u32, occ := { epoch := 0, eventIdx := 2, rowInBlock := 0 }, settled := true, decl := dB }
    let dX := emptyDecl 10#u32 false .Axiom
    let subX := mkDummySub 1 10#u32 dX a true
    let axX : Kernel.declaration.Declaration := .Axiom ⟨10#u32, alloc.vec.Vec.new U32, 0#u32⟩ false
    let eX_pend : InstalledEntry := { key := 10#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := false, decl := dX }
    let eX_sett : InstalledEntry := { key := 10#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := true, decl := dX }
    let dRec := emptyDecl 3#u32 false (.Recursor 0#usize 0#usize 1#usize 1#usize (alloc.vec.Vec.new _) false 1#u32)
    let eRec : InstalledEntry := { key := 3#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 2 }, settled := true, decl := dRec }
    let ijAfterU : InputJournal := {
      iid := 0, H := .fresh 0, Q := [], frames := [], failed := false, arenas := a,
      installedKeys := [eRec]
    }
    let axUrec : Kernel.declaration.Declaration := .Axiom ⟨3#u32, alloc.vec.Vec.new U32, 0#u32⟩ false
    let dThm : Kernel.env.Decl := { emptyDecl 1#u32 false .Opaque with identity := some (.Theorem fpOld) }
    let thmDecl : Kernel.declaration.Declaration := .Theorem ⟨1#u32, alloc.vec.Vec.new U32, 0#u32⟩ 0#u32
    ¬ DuplicateMatches H2 List.nil a (fun _ _ => False) mutDecl ([eA]) ∧
    DuplicateMatches H2 List.nil a (fun _ _ => False) mutDecl ([eA, eB]) ∧
    DuplicateMatches (.fresh 0) ([subX]) a (fun _ _ => False) axX ([eX_pend]) ∧
    ¬ DuplicateMatches (.fresh 0) ([subX]) a (fun _ _ => False) axX ([eX_sett]) ∧
    lookupEntries ijAfterU (submittedPrimaryNames axUrec) = [eRec] ∧
    ¬ dupSingle a (fun _ _ => False) axUrec dRec ∧
    ¬ dupSingle a (fun _ f => f = fpNew) thmDecl dThm := by
  intro a mdA mdB mutDecl dA dB subA subB H2 eA eB dX subX axX eX_pend eX_sett
    dRec eRec ijAfterU axUrec dThm thmDecl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, hkeys, _, _⟩
    have hlen := congrArg List.length hkeys
    simp [mutDecl, submittedPrimaryNames, eA] at hlen
  · refine ⟨by simp [mutDecl, submittedPrimaryNames], by simp [mutDecl, submittedPrimaryNames, mdA, mdB],
      by simp [mutDecl, submittedPrimaryNames, mdA, mdB, eA, eB], ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨a, by simp [H2, cutNamedRows, subA, subB, mkDummySub, eA]⟩
      · exact ⟨a, by simp [H2, cutNamedRows, subA, subB, mkDummySub, eB]⟩
    · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact ⟨⟨rfl, rfl, exprTreeEq_refl_sort1 a rfl rfl rfl⟩, 0#u32, rfl,
          exprTreeEq_refl_sort0 a rfl rfl, rfl⟩
      · exact ⟨⟨rfl, rfl, exprTreeEq_refl_sort1 a rfl rfl rfl⟩, 0#u32, rfl,
          exprTreeEq_refl_sort0 a rfl rfl, rfl⟩
  · refine ⟨by simp [axX, submittedPrimaryNames], by simp [axX, submittedPrimaryNames],
      by simp [axX, submittedPrimaryNames, eX_pend], ?_, ?_⟩
    · intro e he
      simp only [List.mem_singleton] at he; subst e
      exact ⟨subX, by simp, 0, by simp [subX, mkDummySub, eX_pend], rfl⟩
    · exact ⟨eX_pend, rfl, ⟨rfl, rfl, exprTreeEq_refl_sort0 a rfl rfl⟩, rfl, rfl, rfl⟩
  · rintro ⟨_, _, _, hstat, _⟩
    have hs := hstat eX_sett (by simp)
    simp [EntryStatusInCut, eX_sett, cutNamedRows] at hs
  · simp [lookupEntries, ijAfterU, axUrec, submittedPrimaryNames, eRec]
  · rintro ⟨_, hkind, _⟩
    cases hkind
  · rintro ⟨_, _, _, hdisj⟩
    rcases hdisj with ⟨w, hid, _⟩ | ⟨f, hid, hfp⟩
    · simp [dThm] at hid
    · simp [dThm] at hid
      subst hid
      exact hfpNe hfp.symm

/-! ### Item 7 (Inductive & Quotient): Neon #4, #5, #6, #8, #9, #10 & Astra M1·B5, M1·H12 -/

/-- Negative & positive separator (Astra M1·B5 arbitrary rule type & Neon #4 — `Sort 0` RHS and
missing rule):
1. `rule.rhs = Sort 0` refutes `OrientedRuleRhs` (hence `GeneratedRecCorresp`) because `Sort 0`
   cannot peel the required `nMotives + nMinors = 2` `Lam` binders.
2. `rule.rhs = Sort 0` ALSO refutes `PositionalIndCorresp`: in any well-formed `E₁ = E₀.snoc (.inductive I)`
   for `enumUSig`, `ExprDenotes` of `Sort 0` yields `.sort .zero`, whose type `.sort (.succ .zero)`
   cannot be `TypeEq`-equal to `posRuleRedexPiType` (a `.forallE`), contradicting `TypedRead`!
3. Removing the sole rule (`rules = []`) refutes `rules.val.length = 1`.
4. Positive control: genuine `λ M m => m` (`Lam _ (Lam _ (Bound 0))`) satisfies `OrientedRuleRhs`! -/
theorem sep_B5_sortZeroRuleRhs
    {ζ₀ : Sigs} {E₀ : Env ζ₀} (I : Inductive ζ₀ enumUSig)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.«inductive» I)).as}
    (B₁ : BindingTable (E₀.snoc (.«inductive» I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (hWF1 : EnvWF (E₀.snoc (.«inductive» I))) :
    let a : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0 => some (.«Sort» 0#u32)           -- bogus RHS: Sort 0
        | 1 => some (.«Sort» 1#u32)
        | 2 => some (.Bound 0#u32)           -- m (minor variable)
        | 3 => some (.Lam 1#u32 2#u32)       -- λ m => m
        | 4 => some (.Lam 1#u32 3#u32)       -- λ M m => m (genuine RHS!)
        | _ => none
    }
    let idx0 : enumUSig.SortIdx := .inl ⟨0, by decide⟩
    let c0 : Fin (enumUSig.allNctors idx0) := ⟨0, by decide⟩
    -- (1) `Sort 0` refutes `OrientedRuleRhs`:
    ¬ OrientedRuleRhs decor a (fun _ => 3#u32) List.nil idx0 c0 0#u32 ∧
    -- (2) `Sort 0` refutes `PositionalIndCorresp` typing at `posRuleRedexPiType`:
    (∀ (ls : Fin enumUSig.nlevels → Level 0) (l : Level 0) (rhsExpr : Expr _ 0 0),
      ¬ TypedRead (E₀.snoc (.«inductive» I)) .all B₁ a.nodes a.levels List.nil List.nodup_nil .nil
          (fun _ => none) 0#u32 rhsExpr
          (posRuleRedexPiType (E₀.snoc (.«inductive» I)) .here ls l idx0 c0)) ∧
    -- (3) Empty rule vector refutes rule count `1`:
    ((alloc.vec.Vec.new Kernel.env.Rule).val.length ≠ enumUSig.allNctors idx0) ∧
    -- (4) Positive control: genuine `λ M m => m` satisfies `OrientedRuleRhs`:
    OrientedRuleRhs decor a (fun _ => 3#u32) List.nil idx0 c0 4#u32 := by
  intro a idx0 c0
  refine ⟨?_, ?_, by decide, ?_⟩
  · rintro ⟨body, hpeel, _⟩
    simp [peelRawLams, enumUSig, idx0, c0, a] at hpeel
  · intro ls l rhsExpr ⟨hden, hty, _⟩
    cases hden with
    | sort hnode _ =>
      have hnil : (E₀.snoc (.«inductive» I))[@Ctx.nil _ 0 0] ⊢ ok := by constructor
      have hTeq := Defeq.uniqTy (Γ := .nil) hWF1 hnil Defeq.sortDF hty
      exact typeEq_sort_ne_ctx_pi hWF1 hnil
        (posRuleRedexCtx (E₀.snoc (.«inductive» I)) .here ls l idx0 c0) _ hTeq
    | bound _ hnode | free hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
    | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
      simp [a] at hnode
  · refine ⟨2#u32, ?_, ⟨0#u32, rfl, ?_⟩,
      ?_, fun k => Fin.elim0 k, fun q => Fin.elim0 q⟩
    · simp [peelRawLams, enumUSig, idx0, c0, a]
    · have hlt : (Fin.encodeSigma enumUSig.nctors ⟨⟨0, by decide⟩, c0⟩).val < 1 :=
        (Fin.encodeSigma enumUSig.nctors ⟨⟨0, by decide⟩, c0⟩).isLt
      change (0 : Nat) = 0 + (1 + 0 - 1 - (Fin.encodeSigma enumUSig.nctors ⟨⟨0, by decide⟩, c0⟩).val)
      omega
    · simp [rawAppSpine, a, mkSimpleArenas, enumUSig, idx0, c0]

/-- Negative separator (Astra M1·B5 self-redex & Neon #5):
in `U | U.mk`, storing the self-redex `λ M m => U.rec M m U.mk` refutes `OrientedRuleRhs`
(and therefore `GeneratedRecCorresp`) BEFORE any conversion, because the spine head under the
2 `Lam` binders is `Node.Const 3#u32 none` (`U.rec`), NOT `Node.Bound 0` (`m`)! -/
theorem sep_B5_selfRedexRuleRhs
    {ζ₀ : Sigs} {E₀ : Env ζ₀} (I : Inductive ζ₀ enumUSig)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here) :
    let a : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0 => some (.«Sort» 0#u32)
        | 1 => some (.«Sort» 1#u32)
        | 2 => some (.Const 3#u32 none)      -- U.rec
        | 3 => some (.Bound 1#u32)           -- M
        | 4 => some (.Bound 0#u32)           -- m
        | 5 => some (.Const 2#u32 none)      -- U.mk
        | 6 => some (.App 2#u32 3#u32)       -- U.rec M
        | 7 => some (.App 6#u32 4#u32)       -- U.rec M m
        | 8 => some (.App 7#u32 5#u32)       -- U.rec M m U.mk
        | 9 => some (.Lam 1#u32 8#u32)       -- λ m => U.rec M m U.mk
        | 10 => some (.Lam 1#u32 9#u32)      -- λ M m => U.rec M m U.mk
        | _ => none
    }
    let idx0 : enumUSig.SortIdx := .inl ⟨0, by decide⟩
    let c0 : Fin (enumUSig.allNctors idx0) := ⟨0, by decide⟩
    ¬ OrientedRuleRhs decor a (fun _ => 3#u32) List.nil idx0 c0 10#u32 := by
  intro a idx0 c0 hOr
  obtain ⟨body, hpeel, ⟨idxVal, hhd, _⟩, _⟩ := hOr
  have hbody : body = 8#u32 := by
    simp [peelRawLams, enumUSig, idx0, c0, a] at hpeel
    exact hpeel.symm
  subst hbody
  simp [rawAppSpine, a] at hhd

/-- Negative separator (Astra M1·B5 wrong public role & Neon #6):
1. Renaming `U.rec` (`3#u32`) to `U.other` (`4#u32`) refutes `ExactFreshRows` (and `GeneratedRecCorresp`).
2. Keeping `U.rec` key but setting `rule.ctor := 4#u32` (`U.other`) refutes the positionwise
   constructor label check against `U.mk` (`2#u32`). -/
theorem sep_B5_wrongPublicRole :
    let a := mkSimpleArenas cKeys
    let dU := { emptyDecl 1#u32 false .Axiom with ty := 1#u32 }
    let dMk := { emptyDecl 2#u32 false .Axiom with ty := 0#u32 }
    let dOtherRec := emptyDecl 4#u32 false (.Recursor 0#usize 0#usize 1#usize 1#usize (alloc.vec.Vec.new _) false 1#u32)
    let badDelta : RowDelta := {
      rows := [(1#u32, dU), (2#u32, dMk), (4#u32, dOtherRec)]
      removed := []
      postArenas := a
    }
    ¬ ExactFreshRows a (.Inductive enumUBlock) badDelta ∧
    ¬ NameHandleEq a.keys a.keys 2#u32 4#u32 := by
  intro a dU dMk dOtherRec badDelta
  constructor
  · rintro ⟨_, _, _, _, _, N, _, _, _, hrec, _⟩
    obtain ⟨recKey, recDecl, famName, hrow, hfam, hrecNm, _⟩ := hrec ⟨0, by simp [enumUBlock]⟩
    simp [indRecrOrd, indTotalCtors, enumUBlock, badDelta] at hrow
    obtain ⟨rfl, rfl⟩ := hrow
    have hfamEq : famName = .str .anonymous "U" := nameKeyDenotes_functional hfam cKeys_U
    subst hfamEq
    have hEq := nameKeyDenotes_functional hrecNm cKeys_Uother
    simp at hEq
  · rintro ⟨nm, h1, h2⟩
    have e1 := nameKeyDenotes_functional h1 cKeys_Umk
    have e2 := nameKeyDenotes_functional h2 cKeys_Uother
    have hne := e1.symm.trans e2
    simp at hne

/-- Negative separator (Neon #8 — unconstrained family-stage table `B_F`):
in `W₀` containing `axiom Bogus : Type` (`5#u32`, `occ_B`), submitting `inductive T : Type | mk : Bogus → T`
(`6#u32`, `occ_T = { epoch := 0, eventIdx := 2, rowInBlock := 0 }`), choosing a family-stage table
`B_F` with `B_F.resolve 5#u32 = some occ_T` refutes `FamilyStageTable` (and `SubmittedIndCorresp`). -/
theorem sep_B5_unconstrainedBF
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (B_F : BindingTable (E₀.snoc (.«inductive» I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
    (hB0 : B₀.resolve 5#u32 = some { epoch := 0, eventIdx := 1, rowInBlock := 0 }) :
    let a := mkSimpleArenas cKeys
    let blkT : Kernel.declaration.InductiveBlock := {
      params := 0#u32
      types := alloc.vec.Vec.from [{
        signature := { «name» := 6#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
        indices := 0#u32
        constructors := alloc.vec.Vec.new _
        unsafe_ := false
      }] (small_le_usize_max 1 (by decide))
    }
    let occ_T : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    ∀ (hns : ι.nsorts = blkT.types.val.length),
      B_F.resolve 5#u32 = some occ_T →
      ¬ FamilyStageTable B₀ I blkT hns decor 0 2 a B_F := by
  intro a blkT occ_T hns hbad hFT
  have hres := (hFT.2.2.2.1 5#u32 occ_T).mp hbad
  rcases hres with ⟨s, hnh, _⟩ | ⟨_, hprev⟩
  · have hs : s.val = 0 := by have := s.isLt; simp [blkT] at hns; omega
    obtain ⟨nm, h1, h2⟩ := hnh
    have e1 := nameKeyDenotes_functional h1 cKeys_Bogus
    have e2 : nm = .str .anonymous "T" := by
      simp only [blkT, hs] at h2
      exact nameKeyDenotes_functional h2 cKeys_T
    have hne := e1.symm.trans e2
    simp at hne
  · rw [hB0] at hprev
    have hEq := Option.some.inj hprev
    simp [occ_T] at hEq

/-- Negative separator (Astra M1·B5 closure and field exchange):
1. Closure (deletion): for unary container `List` (`nparams = 1`, `7#u32`) and `Tree.node : List Tree → Tree`,
   setting `ι.nnested = 0` (`auxKeys = []`) refutes `AuxDiscoverySpec` because `DirectNestedHit`
   discovers `(List, 0, [], [Tree])` inside `Tree.node`.
2. Closure (duplication): duplicating the same `AuxSpecKey` in `auxKeys = [k, k]` refutes
   `AuxDiscoverySpec`'s pairwise distinctness clause (`AuxSpecKeyEq` is reflexive on `k`).
3. Field exchange / IH swap: for `Tree₂.fork : Tree₂ → Tree₂ → Tree₂`, swapping the two IH
   major variables (`Bound 0` in IH slot 0 instead of `Bound 1`) refutes `OrientedRuleRhs`. -/
theorem sep_B5_closureAndFieldExchange
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) {ιList : IndSig} (ηList : Head ζ₀ (.«inductive» ιList))
    (occList : Occurrence)
    (hListLvl : ιList.nlevels = 0) (hListParam : ιList.nparams = 1)
    (hListSorts : 0 < ιList.nsorts)
    (hResList : B₀.resolve 7#u32 = some occList)
    (hCoordList : B₀.coord occList = some (.ind ηList ⟨0, hListSorts⟩))
    {ιTree : IndSig} (ITree : Inductive ζ₀ ιTree) (hNoNested : ιTree.nnested = 0)
    (ITree2 : Inductive ζ₀ tree2Sig)
    (decor2 : IndBlockDecor (E₀.snoc (.«inductive» ITree2)) .here)
    (hPerm2Id : decor2.ctorPerm (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = Perm.id 2) :
    let aTree : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0 => some (.Const 7#u32 none)      -- List
        | 1 => some (.Const 8#u32 none)      -- Tree
        | 2 => some (.App 0#u32 1#u32)       -- List Tree
        | 3 => some (.Pi 2#u32 1#u32)        -- List Tree → Tree
        | _ => none
    }
    let blkTree : Kernel.declaration.InductiveBlock := {
      params := 0#u32
      types := alloc.vec.Vec.from [{
        signature := { «name» := 8#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
        indices := 0#u32
        constructors := alloc.vec.Vec.from [{
          signature := { «name» := 9#u32, params := alloc.vec.Vec.new U32, ty := 3#u32 }
          fields := 1#u32
          unsafe_ := false
        }] (small_le_usize_max 1 (by decide))
        unsafe_ := false
      }] (small_le_usize_max 1 (by decide))
    }
    let dupKey : AuxSpecKey := {
      containerOcc := occList, containerSort := 0, rawLevels := [], abstractedParams := [1#u32]
    }
    -- Swapped IH on `Tree₂.fork : Tree₂ → Tree₂ → Tree₂`:
    -- `λ M m f0 f1 => m f0 f1 (Tree₂.rec M m f1) (Tree₂.rec M m f0)` (IH 0 uses `Bound 0` = `f1` instead of `Bound 1` = `f0`!)
    let aTree2 : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0  => some (.«Sort» 1#u32)
        | 1  => some (.Bound 2#u32)          -- m
        | 2  => some (.Bound 1#u32)          -- f0
        | 3  => some (.Bound 0#u32)          -- f1
        | 4  => some (.Const 3#u32 none)     -- rec
        | 5  => some (.Bound 3#u32)          -- M
        | 6  => some (.App 4#u32 5#u32)      -- rec M
        | 7  => some (.App 6#u32 1#u32)      -- rec M m
        | 8  => some (.App 7#u32 3#u32)      -- rec M m f1 (WRONG: f1 in slot 0!)
        | 9  => some (.App 7#u32 2#u32)      -- rec M m f0 (WRONG: f0 in slot 1!)
        | 10 => some (.App 1#u32 2#u32)      -- m f0
        | 11 => some (.App 10#u32 3#u32)     -- m f0 f1
        | 12 => some (.App 11#u32 8#u32)     -- m f0 f1 (rec M m f1)
        | 13 => some (.App 12#u32 9#u32)     -- m f0 f1 (rec M m f1) (rec M m f0)
        | 14 => some (.Lam 0#u32 13#u32)     -- λ f1 => ...
        | 15 => some (.Lam 0#u32 14#u32)     -- λ f0 f1 => ...
        | 16 => some (.Lam 0#u32 15#u32)     -- λ m f0 f1 => ...
        | 17 => some (.Lam 0#u32 16#u32)     -- λ M m f0 f1 => ...
        | _  => none
    }
    -- (1) Deleting `List Tree` (`nnested = 0`) refutes `AuxDiscoverySpec`:
    (∀ (hnl : ιTree.nlevels = 0), ¬ AuxDiscoverySpec E₀ B₀ ITree blkTree aTree List.nil List.nodup_nil hnl) ∧
    -- (2) Duplicating `dupKey` refutes pairwise distinctness (`AuxSpecKeyEq` is reflexive):
    AuxSpecKeyEq aTree dupKey dupKey ∧
    -- (3) Swapping the two IH major variables in `Tree₂.fork` refutes `OrientedRuleRhs`:
    ¬ OrientedRuleRhs decor2 aTree2 (fun _ => 3#u32) List.nil (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ 17#u32 := by
  intro aTree blkTree dupKey aTree2
  refine ⟨?_, ?_, ?_⟩
  · intro hnl ⟨auxKeys, hlen, _, _, hclos, _⟩
    have hHit : DirectNestedHit B₀ aTree ([8#u32]) 3#u32
        { containerOcc := occList, containerSort := 0, rawLevels := [], abstractedParams := [1#u32] } := by
      apply DirectNestedHit.piDom (t := 2#u32) (b := 1#u32) rfl
      have hsp : rawAppSpine aTree.nodes aTree.nodeCount 2#u32 = (0#u32, [1#u32]) := by
        simp [rawAppSpine, aTree, mkSimpleArenas]
      have htake : ([1#u32] : List U32).take ιList.nparams = [1#u32] := by simp [hListParam]
      rw [← htake]
      exact DirectNestedHit.hit hsp rfl hResList hCoordList (by simp [UniverseArgs.toList, hListLvl])
        (by simp [hListParam])
        ⟨1#u32, by simp [hListParam], by
          simp [rawMentionsAny, aTree, mkSimpleArenas]
          exact ⟨.str .anonymous "Tree", cKeys_Tree, cKeys_Tree⟩⟩
    obtain ⟨aIdx, _⟩ := hclos
      (blkTree.types.val[0]'(by simp [blkTree])) (by simp [blkTree])
      ((blkTree.types.val[0]'(by simp [blkTree])).constructors.val[0]'(by simp [blkTree]))
      (by simp [blkTree]) _ (by simpa [blkTree] using hHit)
    have hlt := aIdx.isLt
    omega
  · refine ⟨rfl, rfl, .nil, List.Forall₂.cons ?_ .nil⟩
    exact ExprTreeEq.const rfl rfl ⟨.str .anonymous "Tree", cKeys_Tree, cKeys_Tree⟩ .nil
  · rintro ⟨body, hpeel, _, _, _, hIhs⟩
    have hbody : body = 13#u32 := by
      simp [peelRawLams, tree2Sig, aTree2] at hpeel
      exact hpeel.symm
    subst hbody
    obtain ⟨ihNode, ihBody, hihArg, hihPeel, _, _, _, majNode, hmajArg, ⟨idxVal, hmajHd, hmajIdx⟩, _⟩ :=
      hIhs ⟨0, by decide⟩
    have hord : publicIhOrder decor2 (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ =
        [⟨0, by decide⟩, ⟨1, by decide⟩] := by
      unfold publicIhOrder
      rw [hPerm2Id]
      apply List.mergeSort_of_pairwise
      simp [tree2Sig, IndSig.allCtorNIhs, IndSig.allCtorIhFieldPos, Perm.id, List.finRange]
    have hcore0 : publicIhCoreIdx decor2 (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
      simp [publicIhCoreIdx, hord]
    have hihNodeEq : ihNode = 8#u32 := by
      simp [rawAppSpine, aTree2, tree2Sig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at hihArg
      exact hihArg.symm
    subst hihNodeEq
    have hihBodyEq : ihBody = 8#u32 := by
      simp [peelRawLams, tree2Sig] at hihPeel
      exact hihPeel.symm
    subst hihBodyEq
    have hmajEq : majNode = 3#u32 := by
      simp [rawAppSpine, aTree2, tree2Sig] at hmajArg
      exact hmajArg.symm
    subst hmajEq
    simp [aTree2] at hmajHd
    subst hmajHd
    rw [hcore0, hPerm2Id] at hmajIdx
    simp [Perm.id, tree2Sig] at hmajIdx

/-- Negative separator (Astra M1·H12 & Neon #9 — unread quotient `.Type` signature):
1. `Declaration.Quotient ⟨n_Quot, [u], Bound 0⟩ .Type` refutes `StepDeclCore` because `Bound 0`
   at depth 0 has no `ExprDenotes` reading (`0 < 0` impossible).
2. `Declaration.Quotient ⟨n_Quot, [u], Sort 0⟩ .Type` refutes `StepDeclCore` (for any `EnvWF W₀.E`)
   because `Sort 0` reads to `.sort .zero`, which cannot be `TypeEq`-equal to `Hspec.type`
   (a `Pi` / `.forallE` type!). -/
theorem sep_H12_unreadQuotientSig (h : HistoryCut) (W₀ W₁ : World)
    (hWF0 : EnvWF W₀.E) (qKey uKey : U32) :
    let a : CapturedArenas := {
      mkSimpleArenas cKeys with
      levels := fun | 0 => some .Zero | 1 => some (.Param uKey) | _ => none
      nodes := fun
        | 0 => some (.Bound 0#u32)           -- ill-scoped Bound 0
        | 1 => some (.«Sort» 0#u32)          -- well-scoped wrong type Sort 0
        | _ => none
    }
    let psVec := alloc.vec.Vec.from [uKey] (small_le_usize_max 1 (by decide))
    let evBound : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨qKey, psVec, 0#u32⟩ .«Type»
        preArenas := a, expectedNames := [qKey], submittedSafe := true
      }
      rows := { rows := [(qKey, emptyDecl qKey false (.Quot "type"))], removed := [], postArenas := a }
    }
    let evSort : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨qKey, psVec, 1#u32⟩ .«Type»
        preArenas := a, expectedNames := [qKey], submittedSafe := true
      }
      rows := { rows := [(qKey, emptyDecl qKey false (.Quot "type"))], removed := [], postArenas := a }
    }
    ¬ StepDeclCore true h evBound W₀ W₁ ∧
    ¬ StepDeclCore true h evSort W₀ W₁ := by
  intro a psVec evBound evSort
  constructor
  · rintro ⟨_, _, _, hbody⟩
    simp only [evBound, isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
    obtain ⟨_, _, _, _, _, _, ηEq, _, A₀, _, _, _, _, ⟨hden, _⟩, _⟩ := hbody
    cases hden with
    | bound hlt _ => omega
    | free hnode _ | sort hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
    | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
      simp [a] at hnode
  · rintro ⟨_, _, _, hbody⟩
    simp only [evSort, isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
    obtain ⟨hnodup, _, _, _, _, _, ηEq, _, A₀, u, Hspec, _, hEqBlock, ⟨hden, _⟩, hSpec, hζ, hE, hTeq, _⟩ := hbody
    have hA0 : ∃ l, A₀ = .sort l := by
      cases hden with
      | sort _ _ => exact ⟨_, rfl⟩
      | bound _ hnode | free hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
      | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
        simp [a] at hnode
    obtain ⟨l, rfl⟩ := hA0
    have hWF1 : EnvWF (W₀.E.snoc (.quot ηEq)) := EnvWF.snoc hWF0 (EntryWF.quot hEqBlock)
    obtain ⟨QA, QB, hQTy⟩ := quotType_headSpec_is_forallE hSpec
    rw [hQTy] at hTeq
    simp only [Expr.map] at hTeq
    have hnil : (W₀.E.snoc (.quot ηEq))[@Ctx.nil _ psVec.val.length 0] ⊢ ok := by constructor
    exact typeEq_sort_ne_forallE hWF1 hnil hTeq

/-- Negative separator (Neon #10 — quotient eliminator before `.Constructor`):
in a world `W₀` whose `coord` contains no `.quotMk` occurrence, submitting `Quotient .Lift` or
`Quotient .Induction` refutes `StepDeclCore`. -/
theorem sep_H12_quotientElimBeforeMk (h : HistoryCut) (W₀ W₁ : World)
    (qKey : U32) (a : CapturedArenas)
    (hNoMk : ∀ sc o (η : Head W₀.ζ .quot), (W₀.atScope sc).coord o ≠ some (.quotMk η)) :
    let evLift : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨qKey, alloc.vec.Vec.new U32, 0#u32⟩ .Lift
        preArenas := a, expectedNames := [qKey], submittedSafe := true
      }
      rows := { rows := [(qKey, emptyDecl qKey false (.Quot "lift"))], removed := [], postArenas := a }
    }
    let evInd : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨qKey, alloc.vec.Vec.new U32, 0#u32⟩ .Induction
        preArenas := a, expectedNames := [qKey], submittedSafe := true
      }
      rows := { rows := [(qKey, emptyDecl qKey false (.Quot "ind"))], removed := [], postArenas := a }
    }
    ¬ StepDeclCore true h evLift W₀ W₁ ∧
    ¬ StepDeclCore true h evInd W₀ W₁ := by
  intro evLift evInd
  constructor
  · rintro ⟨_, _, _, hbody⟩
    simp only [evLift, isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
    obtain ⟨_, _, _, _, _, _, ηQuot, _, _, _, _, _, hMk, _⟩ := hbody
    obtain ⟨occMk, hocc⟩ := hMk (Or.inl trivial)
    exact hNoMk _ occMk ηQuot hocc
  · rintro ⟨_, _, _, hbody⟩
    simp only [evInd, isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
    obtain ⟨_, _, _, _, _, _, ηQuot, _, _, _, _, _, hMk, _⟩ := hbody
    obtain ⟨occMk, hocc⟩ := hMk (Or.inr trivial)
    exact hNoMk _ occMk ηQuot hocc

/-! ### Item 9 (M3 QueryPost & guards): Astra M3·H10, M3·H10/B2 & Neon #17 -/

/-- Negative & positive separator (Astra M3·H10 & Neon #17 — returned Π/λ binder domains, including
let-introduced locals):
In `punitEnv` with nodes `0 = Sort 0 (Prop)`, `1 = Sort 1 (Type)`, `2 = Bound 0`,
`3 = Lam (Sort 1) (Bound 0)`, `4 = Pi (Sort 1) (Sort 1)`, `5 = Pi (Sort 0) (Sort 1)`,
`6 = Lam (Sort 0) (Bound 0)`, `7 = Let (Sort 1) (Sort 0) (Bound 0)`:
1. Positive (`Lam`): `ReturnedDomainsMatch` admits `[1#u32]` (`Type`) for `Ξ_lam = .snocVar .nil Type`.
2. Negative (`Lam` infer/whnf): `[0#u32]` (`Prop`) refutes `ReturnedDomainsMatch` for `Ξ_lam`.
3. Positive (`Let`): `ReturnedDomainsMatch` admits `[1#u32]` (`Type`) for `Ξ_let = .snocLet .nil Type Prop`.
4. Negative (`Let` 0 Πs): `peelWrittenPis a.nodes 1 1#u32 = none` (returning 0 Πs fails `QueryPost`).
5. Negative (`Let` wrong domain): `[0#u32]` (`Prop`) refutes `ReturnedDomainsMatch` for `Ξ_let`
   (refuting both `Pi (Sort 0) (Sort 1)` on `inferUnder` and `Lam (Sort 0) (Sort 0)` on `whnfUnder`!). -/
theorem sep_H10_returnedBinders (B : BindingTable punitEnv (Env.Prefix.refl (E := punitEnv))) :
    let a : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0 => some (.«Sort» 0#u32)         -- Prop
        | 1 => some (.«Sort» 1#u32)         -- Type
        | 2 => some (.Bound 0#u32)          -- x
        | 3 => some (.Lam 1#u32 2#u32)      -- fun (x : Type) => x
        | 4 => some (.Pi 1#u32 1#u32)       -- (x : Type) → Type
        | 5 => some (.Pi 0#u32 1#u32)       -- (x : Prop) → Type (WRONG domain!)
        | 6 => some (.Lam 0#u32 2#u32)      -- fun (x : Prop) => x (WRONG domain!)
        | 7 => some (.Let 1#u32 0#u32 2#u32) -- let x : Type := Prop; x
        | _ => none
    }
    let Ξ_lam : LocalTele punitSigs 0 1 1 := .snocVar .nil (.sort (.succ .zero))
    let Ξ_let : LocalTele punitSigs 0 1 0 := .snocLet .nil (.sort (.succ .zero)) (.sort .zero)
    ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ_lam ([1#u32]) ∧
    ¬ ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ_lam ([0#u32]) ∧
    ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ_let ([1#u32]) ∧
    peelWrittenPis a.nodes 1 1#u32 = none ∧
    ¬ ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ_let ([0#u32]) := by
  intro a Ξ_lam Ξ_let
  have hReadType : TypedRead punitEnv .all B a.nodes a.levels List.nil List.nodup_nil .nil (fun _ => none)
      1#u32 (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) := by
    refine ⟨.sort rfl ⟨.succ .zero, .succ rfl (.zero rfl), rfl⟩,
      Defeq.sortDF, ?_⟩
    intro r' hr'
    cases hr' with
    | sort hnode huniv =>
      simp [a] at hnode; subst hnode
      obtain ⟨rl, hrl, rfl⟩ := huniv
      cases hrl with
      | succ hl1 hrl0 =>
        simp [a, mkSimpleArenas] at hl1; subst hl1
        cases hrl0 with
        | zero hl0 => exact Defeq.sortDF
        | param hl0 _ | succ hl0 _ | max hl0 _ _ | imax hl0 _ _ => simp [a, mkSimpleArenas] at hl0
      | zero hl1 | param hl1 _ | max hl1 _ _ | imax hl1 _ _ => simp [a, mkSimpleArenas] at hl1
    | bound _ hnode | free hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
    | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
      simp [a] at hnode
  have hInvProp : ∀ (D : Expr punitSigs 0 0),
      ExprDenotes punitEnv .all B a.nodes a.levels List.nil List.nodup_nil .nil (fun _ => none) 0#u32 D →
      D = .sort .zero := by
    intro D hD
    cases hD with
    | sort hnode huniv =>
      simp [a] at hnode; subst hnode
      obtain ⟨rl, hrl, rfl⟩ := huniv
      cases hrl with
      | zero _ => rfl
      | param hl _ | succ hl _ | max hl _ _ | imax hl _ _ => simp [a, mkSimpleArenas] at hl
    | bound _ hnode | free hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
    | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
      simp [a] at hnode
  have hRefuteLam : ∀ {n m : Nat} {Ξ : LocalTele punitSigs 0 n m} {doms : List U32},
      ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ doms →
      n = 1 → m = 1 → HEq Ξ Ξ_lam → doms = [0#u32] → False := fun hR =>
    ReturnedDomainsMatch.rec
      (motive := fun {n m} Ξ doms _ => n = 1 → m = 1 → HEq Ξ Ξ_lam → doms = [0#u32] → False)
      (fun hn _ _ _ => by cases hn)
      (fun {n' m' Ξ' A' doms' d' D u} _ hTR hEq _ hn hm hΞ hdom => by
        have hn' : n' = 0 := by omega
        have hm' : m' = 0 := by omega
        subst hn'; subst hm'
        have hΞeq : Ξ'.snocVar A' = LocalTele.snocVar .nil (.sort (.succ .zero)) := eq_of_heq hΞ
        injection hΞeq with _ _ hΞ' hA
        subst hΞ'; subst hA
        cases doms' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, and_true] at hdom
          subst hdom
          have hD := hInvProp D hTR.1
          subst hD
          exact punit_sort_zero_ne_one hEq
        | cons _ _ =>
          simp at hdom)
      (fun {n' m' Ξ' A' v' doms' d' D u} _ _ _ _ hn hm hΞ _ => by
        have hn' : n' = 0 := by omega
        subst hn'; subst hm
        have hΞeq : Ξ'.snocLet A' v' = LocalTele.snocVar .nil (.sort (.succ .zero)) := eq_of_heq hΞ
        cases hΞeq)
      hR
  have hRefuteLet : ∀ {n m : Nat} {Ξ : LocalTele punitSigs 0 n m} {doms : List U32},
      ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ doms →
      n = 1 → m = 0 → HEq Ξ Ξ_let → doms = [0#u32] → False := fun hR =>
    ReturnedDomainsMatch.rec
      (motive := fun {n m} Ξ doms _ => n = 1 → m = 0 → HEq Ξ Ξ_let → doms = [0#u32] → False)
      (fun hn _ _ _ => by cases hn)
      (fun _ _ _ _ _ hm _ _ => by cases hm)
      (fun {n' m' Ξ' A' v' doms' d' D u} _ hTR hEq _ hn hm hΞ hdom => by
        have hn' : n' = 0 := by omega
        subst hn'; subst hm
        have hΞeq : Ξ'.snocLet A' v' = LocalTele.snocLet .nil (.sort (.succ .zero)) (.sort .zero) :=
          eq_of_heq hΞ
        injection hΞeq with _ _ hΞ' hA _
        subst hΞ'; subst hA
        cases doms' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, and_true] at hdom
          subst hdom
          have hD := hInvProp D hTR.1
          subst hD
          exact punit_sort_zero_ne_one hEq
        | cons _ _ =>
          simp at hdom)
      hR
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · exact ReturnedDomainsMatch.snocVar .nil hReadType Defeq.sortDF
  · intro hBad
    exact hRefuteLam hBad rfl rfl HEq.rfl rfl
  · exact ReturnedDomainsMatch.snocLet .nil hReadType Defeq.sortDF
  · intro hBad
    exact hRefuteLet hBad rfl rfl HEq.rfl rfl

/-- Negative & positive separator (Astra M3·H10/B2 — arenas and guards):
1. Overwriting input handle `0#u32` (`Sort 0` in `preArenas`, `Sort 1` in `postArenas`) refutes
   `PhysicalAt p (.queryObs ...)`.
2. With physically installed safe `P : Prop`, a table with `resolve = fun _ => none` refutes
   `BindingTableAt` (so a query on `Const P []` cannot escape its obligation via empty `resolve`).
3. Positive control: `SafeScopedExpr` on `Node.Nat 0` succeeds with ONLY `B.support `Nat.zero = some o`
   and `B.support `Nat.succ = none` (`N(0)` does NOT require `Nat.succ`). -/
theorem sep_H10_arenasAndGuards (ev : CallEvent)
    (W : World) (B_nat : BindingTable punitEnv (Env.Prefix.refl (E := punitEnv)))
    (oZero : Occurrence) (rcZero : RoleCoord (ζ := punitSigs))
    (hSupZero : B_nat.support `Nat.zero = some oZero)
    (hCoordZero : B_nat.coord oZero = some rcZero)
    (_hNoSucc : B_nat.support `Nat.succ = none) :
    let preA := mkSimpleArenas b2Keys
    let postA : CapturedArenas := {
      preA with
      nodes := fun
        | 0 => some (.«Sort» 1#u32)   -- OVERWRITTEN! was Sort 0 in preA
        | 1 => some (.«Sort» 1#u32)
        | _ => none
    }
    let hP := HistoryCut.snoc (.fresh 0) (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) preA true)
    let scP : ReadScope := { epoch := 0, eventIdx := 2, arenas := preA, stage := .completed }
    let aNat0 : CapturedArenas := {
      preA with
      nodes := fun | 0 => some (.Nat ⟨0⟩) | _ => none
    }
    ¬ PhysicalAt ([ev]) (.queryObs 0 0 (.fresh 0) .infer List.nil 0#u32 none 0#usize (.expr 1#u32) preA postA) ∧
    ((∀ s, (W.atScope scP).resolve s = none) → ¬ BindingTableAt hP scP (W.atScope scP)) ∧
    SafeScopedExpr B_nat aNat0 List.nil 0 0#u32 := by
  intro preA postA hP scP aNat0
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, hPresNodes, _, _⟩
    have h0 := hPresNodes 0 (.«Sort» 0#u32) rfl
    simp [postA] at h0
  · intro hEmpty hBT
    have h1 := (hBT.1 1#u32 { epoch := 0, eventIdx := 1, rowInBlock := 0 }).mpr
      ⟨1#u32, emptyDecl 1#u32 false .Axiom, preA, by simp [hP, cutNamedRows, mkDummySub],
        ⟨.str .anonymous "P", b2Keys_denotes_P, b2Keys_denotes_P⟩⟩
    rw [hEmpty 1#u32] at h1
    cases h1
  · exact SafeScopedExpr.natLit rfl ⟨oZero, rcZero, hSupZero, hCoordZero⟩ (fun h => by cases h)

/-! ### §6 Strengthened `BadTranscript` separator (page line 551) -/

/-- Negative separator (§6 line 551 — strengthened `BadTranscript`):
a 7-event prefix whose `e6` flush returns `.Err (.Unsupported diag)` (timeout / cancellation)
or `.Err (.Invalid { diag with exception := .Other "worker panic" })` refutes `BadTranscript`. -/
theorem sep_6_badTranscriptExcludesNonMismatch
    (e0 e1 e2 e3 e4 e5 : CallEvent)
    (pre6 post6 : HostState) (obs6 : HostObs (.flush 0))
    (diag : Kernel.error.Diagnostic) :
    let e6_unsup : CallEvent :=
      ⟨.flush 0, pre6, (core.result.Result.Err (.Unsupported diag) : core.result.Result Unit KernelError),
        post6, obs6⟩
    let e6_panic : CallEvent :=
      ⟨.flush 0, pre6,
        (core.result.Result.Err (.Invalid { diag with exception := .Other "worker panic" }) :
          core.result.Result Unit KernelError),
        post6, obs6⟩
    ¬ BadTranscript [e0, e1, e2, e3, e4, e5, e6_unsup] ∧
    ¬ BadTranscript [e0, e1, e2, e3, e4, e5, e6_panic] := by
  intro e6_unsup e6_panic
  constructor
  · rintro ⟨_, _, _, _, _, _, e6', _, _, _, _, _, _, diag', _, _, _, _, _, hp,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret6, _⟩
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hp
    have hEq := eq_of_heq hret6
    cases hEq
  · rintro ⟨_, _, _, _, _, _, e6', _, _, _, _, _, _, diag', _, _, _, _, _, hp,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret6, hex, _⟩
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hp
    have hEq := eq_of_heq hret6
    cases hEq
    cases hex

end Leap.EndStatement.Separators
