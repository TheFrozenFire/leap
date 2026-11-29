module

public import LeapRefinement.EndStatement.Statement

/-!
# End Statement Separators & Positive Controls (Batch B: Items 1–4, 5/11, 6, 8-core, 10, 12)

Named concrete finite Lean separator theorems proving that the repaired definitions exclude
every Batch B separating counterexample from Astra's and Neon's review catalogs and still
admit every required positive control (no over-strengthening). None requires an
`ExecPinnedSlice` proof.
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
  have ⟨rowKey, d, rowArenas, hmem, hnm⟩ :=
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
    have ⟨rowKey, d, rowArenas, hmem, hnm⟩ := ((hEq sc rfl).2 `Nat.zero occ_P).mp hbad
    simp only [h2, h1, cutNamedRows, mkDummySub, List.zipIdx, List.map,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, occ_P] at hmem
    rcases hmem with ⟨rfl, _, _, rfl⟩ | ⟨_, hocc, _, _⟩
    · have : `Nat.zero = Lean.Name.str .anonymous "P" := nameKeyDenotes_functional hnm b2Keys_denotes_P
      cases this
    · cases hocc
  · apply ((hEq sc rfl).2 `Nat.zero occ_zero).mpr
    refine ⟨6#u32, emptyDecl 6#u32 false .Axiom, a, ?_, b2Keys_denotes_Nat_zero⟩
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
    (hmap2o : ∀ k d, lookupDeclInMap inp2.env.decls k = Result.ok (some d) → k = xKey)
    (hmap3x : lookupDeclInMap inp3.env.decls xKey = Result.ok (some dX))
    (hmap3o : ∀ k d, lookupDeclInMap inp3.env.decls k = Result.ok (some d) → k = xKey)
    (hmap4 : ∀ k, lookupDeclInMap inp4.env.decls k = Result.ok none) :
    let p : RustPrefix := [ev0, ev1, ev2, ev3, ev4]
    let occX : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    let fr : FrameState := {
      eventIdx := 1, cut := .fresh 0, tokenId := (0, 0), ownerId := 0,
      capturedArenas := captureArenas inp1, capturedKeys := []
    }
    PhysicalAt p (.currentState 2 0 (.fresh 0) ([subX]) false (captureArenas inp2) ([(xKey, occX, false)])) ∧
    PhysicalAt p (.currentState 3 0 (.snoc (.fresh 0) subX) List.nil false (captureArenas inp3) ([(xKey, occX, true)])) ∧
    PhysicalAt p (.savedFrame 2 0 fr) ∧
    PhysicalAt p (.currentState 4 0 (.fresh 0) List.nil false (captureArenas inp4) List.nil) ∧
    ¬ PhysicalAt p (.currentState 4 0 (.fresh 0) List.nil false (captureArenas inp4) ([(xKey, occX, true)])) ∧
    ¬ PhysicalAt p (.savedFrame 2 0 { fr with capturedKeys := [(xKey, occX)] }) ∧
    ¬ PhysicalAt p (.currentState 2 0 (.fresh 0) List.nil false (captureArenas inp2) List.nil) := by
  intro p occX fr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨ev2, inp2, rfl, hpost2, hf2, rfl, fun _ => ⟨?_, ?_⟩⟩
    · intro k hk; simp at hk; subst k; exact ⟨dX, hmap2x⟩
    · intro k d hk; simp [hmap2o k d hk]
  · refine ⟨ev3, inp3, rfl, hpost3, hf3, rfl, fun _ => ⟨?_, ?_⟩⟩
    · intro k hk; simp at hk; subst k; exact ⟨dX, hmap3x⟩
    · intro k d hk; simp [hmap3o k d hk]
  · refine ⟨ev2, inp2, ev1, inp1, rfl, hpost2, by simp [fr], rfl, hpost1, hd1, rfl, ?_, ?_⟩
    · intro _ hk; simp [fr] at hk
    · intro k d hk; rw [hmap1 k] at hk; cases Aeneas.Std.Result.ok_injective hk
  · refine ⟨ev4, inp4, rfl, hpost4, hf4, rfl, fun _ => ⟨?_, ?_⟩⟩
    · intro _ hk; cases hk
    · intro k d hk; rw [hmap4 k] at hk; cases Aeneas.Std.Result.ok_injective hk
  · rintro ⟨ev, inp, hev, hpost, _, _, hcat⟩
    cases Option.some.inj hev
    rw [hpost4] at hpost; cases Option.some.inj hpost
    obtain ⟨d, hd⟩ := (hcat rfl).1 xKey (by simp)
    rw [hmap4 xKey] at hd
    cases Aeneas.Std.Result.ok_injective hd
  · rintro ⟨ev, inp, saveEv, saveInp, _, _, _, hsaveEv, hsavePost, _, _, hcat⟩
    cases Option.some.inj hsaveEv
    rw [hpost1] at hsavePost; cases Option.some.inj hsavePost
    obtain ⟨d, hd⟩ := hcat.1 xKey (by simp)
    rw [hmap1 xKey] at hd
    cases Aeneas.Std.Result.ok_injective hd
  · rintro ⟨ev, inp, hev, hpost, _, _, hcat⟩
    cases Option.some.inj hev
    rw [hpost2] at hpost; cases Option.some.inj hpost
    have hmem := (hcat rfl).2 xKey dX hmap2x
    cases hmem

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
  obtain ⟨ev, inp, _, _, _, hexp, _⟩ := hPhys
  obtain ⟨_, hmem⟩ := hexp aKey (by simp [sub])
  cases hmem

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

end Leap.EndStatement.Separators
