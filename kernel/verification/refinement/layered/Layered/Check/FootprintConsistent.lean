import Layered.Check.FootprintRestrict
import Metalean.SetSemantics.Consistency.Arithmetic
import Metalean.SetSemantics.Consistency.Builtin.False
import Metalean.SetSemantics.Consistency.RelativeSoundness
import Metalean.Builtin.Blocks

/-!
# Footprint Relative Soundness, Consistency, Arithmetic Transfer, and `sorryAx` Witness (M4 Part II)

Implements Theorem II.B (`footprint_relative_soundness_and_consistency`) from
`ideas/m4-entry-points-and-footprint.md` §5 over the concrete restricted environment
`R := footprint_structural_restriction tr Keep seed' hClosed` produced by Theorem II.A,
together with a concrete, non-vacuous end-to-end `sorryAx` witness (`sorryAx_footprint_witness`)
demonstrating:
- an unfiltered operational trace `witnessTrace` containing `Bool`, `False`,
  `sorryAx.{u} : (α : Sort u) → Bool → α`, a poisoned theorem
  `bad : False := sorryAx.{0} False Bool.false` (which genuinely inhabits `False` in the full
  realized environment `R.E`), and a `sorry`-free theorem
  `good : False → False := fun x => x`;
- exact dependency closure `PreErasureClosed witnessTrace witnessKeep` keeping only `{False, good}`
  and dropping `{Bool, sorryAx, bad}`;
- full model-existence, consistency (`R.E'.Con`), `Expr.falseTy` and public `False` exclusion
  (`¬ ∃ e, R.E'[.nil] ⊢ e : Expr.false ηF'`), and exact pre-erasure proof transport
  (`v'.mapHead R.ι.toHeadRen = v`) for `good` in `R.E'`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Kernel
open Metalean Metalean.Checker.Value
open Leap.EndStatement hiding World
open Layered.Nbe

namespace Layered.Check

/-! ### 1. Per-Entry Modeled Prefix & Theorem II.B (`footprint_relative_soundness_and_consistency`) -/

/-- Per-entry semantic support predicate on a concrete restricted prefix `pre'`:
- Retained axioms are discharged either by `ClassicalAxiomOK E ty` (`Quot.sound`, `propext`,
  `Classical.choice`, or provable axioms) or by universal predecessor-model validity
  `∀ (m : Env.Model.{0} E) (ls : Fin ℓ → Level 0), ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧`
  (covering arbitrary user-chosen consistent axioms without assuming a global model `m'`).
- Non-axiom entries (`def`, `opaque`, `quot`, ordinary `SetSmall` inductives, and genuinely nested
  `NestedSupported₀` inductives) satisfy `Entry.SetSupported E e`. -/
def StepModeled : ∀ {ζ : Sigs} {sig : Sig}, Env ζ → Entry ζ sig → Prop
  | _, .const .axiom ℓ, E, .axiom ty =>
    ClassicalAxiomOK E ty ∨
    ∀ (m : Env.Model.{0} E) (ls : Fin ℓ → Level 0), ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧
  | _, _, E, e => Entry.SetSupported E e

/-- Entry-wise semantic support along a concrete environment prefix `pre : Env.Prefix E₀ E`. -/
def PreModeledOn {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ}
    (pre : Env.Prefix E₀ E) : Prop :=
  Env.Prefix.ForallEnv StepModeled pre

/-- Every `StepOK Entry.SetSupported` prefix satisfies `PreModeledOn`. -/
theorem preModeledOn_of_stepOK {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ}
    {pre : Env.Prefix E₀ E}
    (h : Env.Prefix.ForallEnv (StepOK Entry.SetSupported) pre) :
    PreModeledOn pre := by
  induction h with
  | refl => exact .refl
  | @step ζ₁ sig E₁ E₂ entry pre _ hentry ih =>
    refine .step ih ?_
    cases entry with
    | «axiom» ty => exact Or.inl hentry
    | «opaque» t => exact hentry
    | «def» t v => exact hentry
    | «inductive» I => exact hentry
    | quot ηeq => exact hentry

/-- Constructive model-extension fold along any well-formed `PreModeledOn` prefix above a modeled
seed `m₀ : Env.Model.{0} E₀`. Uses `Cardinal.exists_inaccessibles` via `Extend.setSupported`. -/
theorem model_of_preModeledOn {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ}
    (m₀ : Env.Model.{0} E₀) (pre : Env.Prefix E₀ E) (hE : EnvWF E)
    (h : PreModeledOn pre) :
    Nonempty (Env.Model.{0} E) := by
  induction pre with
  | refl => exact ⟨m₀⟩
  | @step ζ₁ sig E₁ E₂ entry pre ih =>
    have .snoc hE₂ hwf := hE
    have .step hpre hentry := h
    obtain ⟨m⟩ := ih m₀ hE₂ hpre
    cases entry with
    | «axiom» ty =>
      rcases hentry with hcl | hval
      · exact ⟨m.addAxiom (hcl.valid hE₂ m)⟩
      · exact ⟨m.addAxiom (hval m)⟩
    | «opaque» t => exact ⟨(Extend.setSupported hE₂ hwf nofun hentry m).1⟩
    | «def» t v => exact ⟨(Extend.setSupported hE₂ hwf nofun hentry m).1⟩
    | «inductive» I => exact ⟨(Extend.setSupported hE₂ hwf nofun hentry m).1⟩
    | quot ηeq => exact ⟨(Extend.setSupported hE₂ hwf nofun hentry m).1⟩

/-- **Theorem II.B (Footprint Relative Soundness, Consistency, and Arithmetic Transfer).**
Over the concrete restricted environment `(R.ζ', R.E', R.pre', R.ι, R.B')` constructed by
Theorem II.A (`footprint_structural_restriction tr Keep seed' hClosed`), given a restricted-seed
model `m₀ : Env.Model.{0} seed'.E₀'` and `PreModeledOn R.pre'`, there exists `m' : Env.Model.{0} R.E'`
establishing:
1. Consistency `R.E'.Con` and unprovability of `Expr.falseTy`;
2. Public `False` exclusion (`Metalean.False.not_inhabited`): for every `ηF : Head R.ζ' (.inductive False.sig)`,
   `¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF`;
3. Closed semantic validity for every closed typing derivable in `R.E'` (including every kept target);
4. First-order arithmetic transfer (`Metalean.arithmetic_transfer`) for every valid `ArithHeads R.ζ'`
   and closed `φ : ArithFormula H 0` sound in every model of `R.E'`. -/
theorem footprint_relative_soundness_and_consistency
    {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep)
    (m₀ : Env.Model.{0} seed'.E₀')
    (hSupp : PreModeledOn (footprint_structural_restriction tr Keep seed' hClosed).pre') :
    let R := footprint_structural_restriction tr Keep seed' hClosed
    ∃ m' : Env.Model.{0} R.E',
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ ηF : Head R.ζ' (.inductive False.sig),
        ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF) ∧
      (∀ {ℓ : Nat} {e' T' : Expr R.ζ' ℓ 0}, R.E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧) ∧
      (∀ (H : ArithHeads R.ζ'), H.Valid R.E' →
        ∀ (φ : ArithFormula H 0), (∀ m : Env.Model.{0} R.E', φ.Sound m.atoms) →
        (∃ e' : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![]) := by
  intro R
  obtain ⟨m'⟩ := model_of_preModeledOn m₀ R.pre' R.hE' hSupp
  have ⟨hCon, hNoFalseTy, hValid⟩ := Metalean.model_sound R.hE' m'
  refine ⟨m', hCon, hNoFalseTy, ?_, hValid, ?_⟩
  · intro ηF ⟨e, he⟩
    exact Metalean.False.not_inhabited m' ηF
      ⟨_, (Metalean.soundness m'.semDecls m'.semDeclRules R.hE' he ![] .nil).mem⟩
  · intro H hH φ hφ ⟨e', he'⟩
    exact Metalean.arithmetic_transfer R.hE' m' hH φ (hφ m') he'

/-- Specialization of Theorem II.B to a fresh empty run starting from `punitEnv` (`punitModel`). -/
theorem footprint_relative_soundness_from_empty
    {srcLevels : Nat → Option level_ast.Univ} {W₀ : World}
    (hDecl : ∀ n, W₀.decl n = none) (hNode : ∀ e, W₀.node e = none)
    (hSrc : ∀ l u, W₀.srcLevel l = some u → srcLevels l.val = some u)
    (hLvl : ∀ l u, W₀.level l = some u → RawUnivEval srcLevels l u)
    (hKnown : W₀.known = emptyKnown)
    {S₁ : RawState} (tr : RawOpTrace (RawState.empty srcLevels W₀) S₁)
    (Keep : Occurrence → Bool) (hClosed : PreErasureClosed tr Keep)
    (hSupp : PreModeledOn
      (footprint_structural_restriction
        (seed := SeedData.ofEmpty hDecl hNode hSrc hLvl hKnown)
        tr Keep (RestrictedSeed.ofEmpty hDecl hNode hSrc hLvl hKnown Keep) hClosed).pre') :
    let seed := SeedData.ofEmpty hDecl hNode hSrc hLvl hKnown
    let R := footprint_structural_restriction (seed := seed) tr Keep
      (RestrictedSeed.ofEmpty hDecl hNode hSrc hLvl hKnown Keep) hClosed
    ∃ m' : Env.Model.{0} R.E',
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ ηF : Head R.ζ' (.inductive False.sig),
        ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF) ∧
      (∀ {ℓ : Nat} {e' T' : Expr R.ζ' ℓ 0}, R.E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧) ∧
      (∀ (H : ArithHeads R.ζ'), H.Valid R.E' →
        ∀ (φ : ArithFormula H 0), (∀ m : Env.Model.{0} R.E', φ.Sound m.atoms) →
        (∃ e' : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![]) :=
  footprint_relative_soundness_and_consistency tr Keep
    (RestrictedSeed.ofEmpty hDecl hNode hSrc hLvl hKnown Keep) hClosed
    punitModel hSupp

private theorem head_position_inj {ζ : Sigs} {s₁ s₂ : Sig} {η₁ : Head ζ s₁} {η₂ : Head ζ s₂}
    (h : η₁.position = η₂.position) : s₁ = s₂ ∧ HEq η₁ η₂ := by
  induction η₁ with
  | here =>
    cases η₂ with
    | here => exact ⟨rfl, HEq.rfl⟩
    | there η₂' =>
      have := head_position_lt η₂'
      simp only [Head.position] at h; omega
  | there η₁' ih =>
    cases η₂ with
    | here =>
      have := head_position_lt η₁'
      simp only [Head.position] at h; omega
    | there η₂' =>
      obtain ⟨rfl, hh⟩ := ih h
      cases hh; exact ⟨rfl, HEq.rfl⟩

private theorem head_position_map {ζ₀ ζ₁ : Sigs} (p : ζ₀ ⟶ ζ₁) {sig : Sig} (η : Head ζ₀ sig) :
    (η.map p).position = η.position := by
  induction p with
  | refl => rfl
  | step _ ih => exact ih

private theorem sigs_length_le_of_prefix {ζ₀ ζ₁ : Sigs} (p : ζ₀ ⟶ ζ₁) : ζ₀.length ≤ ζ₁.length := by
  induction p with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_succ _)

private theorem sigs_trans_step_assoc
    {ζ₀ ζ₁ ζ₂ ζ₃ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}
    (p₁ : Env.Prefix E₀ E₁) (p₂ : Env.Prefix E₁ E₂) (p₃ : Env.Prefix E₂ E₃) :
    (p₁.trans (p₂.trans p₃)).sigs = ((p₁.trans p₂).trans p₃).sigs := by
  induction p₃ with
  | refl => rfl
  | step _ ih =>
    change Sigs.Prefix.step (p₁.trans (p₂.trans _)).sigs = Sigs.Prefix.step ((p₁.trans p₂).trans _).sigs
    rw [ih]

private theorem forallEnv_of_suffix
    {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop}
    {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre₁ : Env.Prefix E₀ E₁) (pre₂ : Env.Prefix E₁ E₂)
    (h : ∀ {ζ' sig} {E' : Env ζ'} (e : Entry ζ' sig) (q : Env.Prefix (E'.snoc e) E₂),
      (∀ η₀ : Head ζ₀ sig, Head.here.map q.sigs ≠ η₀.map (pre₁.trans pre₂).sigs) → p E' e) :
    Env.Prefix.ForallEnv p pre₁ := by
  induction pre₁ with
  | refl => exact .refl
  | @step ζ_mid sig _ E_mid entry pre₁' ih =>
    have hTransEq :
        (pre₁'.trans ((Env.Prefix.step Env.Prefix.refl : Env.Prefix E_mid (E_mid.snoc entry)).trans pre₂)).sigs =
        (pre₁'.step.trans pre₂).sigs :=
      sigs_trans_step_assoc pre₁' (.step .refl) pre₂
    refine .step (ih ((Env.Prefix.step Env.Prefix.refl).trans pre₂) (fun e q hne => h e q (fun η₀ => by
      simpa only [hTransEq] using hne η₀))) (h entry pre₂ ?_)
    intro η₀ hEq
    have hpos := congrArg Head.position hEq
    rw [head_position_map, head_position_map] at hpos
    have hlt : η₀.position < ζ₀.length := head_position_lt η₀
    have hle : ζ₀.length ≤ ζ_mid.length := sigs_length_le_of_prefix pre₁'.sigs
    simp only [Head.position] at hpos
    omega

/-- Black-box criterion for `PreModeledOn R.pre'` using only `FootprintRestriction.hEntriesCovered`
(never unfolding `footprint_structural_restriction`): if every kept entry strictly above `seed'.E₀'`
witnessed by `R.B'` satisfies `StepModeled` (for `.axiom` and `.inductive`; `.opaque`, `.def`, and
`.quot` are unconditionally `StepModeled`), then `PreModeledOn R.pre'` holds. -/
theorem preModeledOn_of_entriesCovered
    {S₀ S₁ : RawState} {seed : SeedData S₀} {tr : RawOpTrace S₀ S₁}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    (R : FootprintRestriction seed Keep seed' tr)
    (hKept : ∀ {sig : Sig} (η' : Head R.ζ' sig) (n : U32) (occ : Occurrence) (rc' : RoleCoord (ζ := R.ζ')),
      R.B'.resolve n = some occ → Keep occ = true → R.B'.coord occ = some rc' →
      rc'.entryIndex = η'.position →
      ∀ {ζ₁ : Sigs} {E₁ : Env ζ₁} (e : Entry ζ₁ sig) (q : Env.Prefix (E₁.snoc e) R.E'),
        η' = Head.here.map q.sigs → StepModeled E₁ e) :
    PreModeledOn R.pre' := by
  refine forallEnv_of_suffix R.pre' .refl fun {ζ₁ sig} {E₁} e q hNotSeed => ?_
  cases e with
  | «opaque» _ => trivial
  | «def» _ _ => trivial
  | quot _ => trivial
  | «axiom» ty =>
    rcases R.hEntriesCovered (Head.here.map q.sigs) with ⟨η₀, hEq⟩ | ⟨n, occ, rc', hres, hk, hco, hidx⟩
    · exact (hNotSeed η₀ (by simpa [Env.Prefix.trans] using hEq)).elim
    · exact hKept (Head.here.map q.sigs) n occ rc' hres hk hco hidx (.axiom ty) q rfl
  | «inductive» I =>
    rcases R.hEntriesCovered (Head.here.map q.sigs) with ⟨η₀, hEq⟩ | ⟨n, occ, rc', hres, hk, hco, hidx⟩
    · exact (hNotSeed η₀ (by simpa [Env.Prefix.trans] using hEq)).elim
    · exact hKept (Head.here.map q.sigs) n occ rc' hres hk hco hidx (.inductive I) q rfl

/-! ### 2. Concrete Non-Vacuous `sorryAx` Witness -/

namespace SorryAxWitness

/-! #### 2.1 Concrete Handles, Levels, Nodes, and Vectors -/

private theorem usize_max_ge_2 : 2 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h]
  · rw [U32.max_eq]; decide
  · rw [U64.max_eq]; decide

private def vec0 {α : Type} : alloc.vec.Vec α :=
  alloc.vec.Vec.from [] (by simp)

private def vec1 {α : Type} (x : α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from [x] (by have := usize_max_ge_2; simp; omega)

private def vec2 {α : Type} (x y : α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from [x, y] (by have := usize_max_ge_2; simp; omega)

-- Universe level handles
def lZero : U32 := 0#u32
def lOne : U32 := 1#u32
def lParamU : U32 := 2#u32
def pU : U32 := 10#u32

-- Declaration name handles
def nBool : U32 := 1#u32
def nBoolFalse : U32 := 2#u32
def nBoolTrue : U32 := 3#u32
def nFalse : U32 := 4#u32
def nSorry : U32 := 5#u32
def nBad : U32 := 6#u32
def nGood : U32 := 7#u32

-- Occurrence handles
def occBool : Occurrence := ⟨0, 1, 0⟩
def occBoolFalse : Occurrence := ⟨0, 2, 0⟩
def occBoolTrue : Occurrence := ⟨0, 3, 0⟩
def occFalse : Occurrence := ⟨0, 4, 0⟩
def occSorry : Occurrence := ⟨0, 5, 0⟩
def occBad : Occurrence := ⟨0, 6, 0⟩
def occGood : Occurrence := ⟨0, 7, 0⟩

-- Expression node handles
def eProp : U32 := 0#u32         -- Sort 0
def eType0 : U32 := 1#u32        -- Sort 1
def eSortU : U32 := 2#u32        -- Sort u
def eBound0 : U32 := 3#u32       -- #0
def eBound1 : U32 := 4#u32       -- #1
def eBool : U32 := 5#u32         -- Bool
def eBoolFalse : U32 := 6#u32    -- Bool.false
def eFalse : U32 := 7#u32        -- False
def eBoolToAlpha : U32 := 8#u32  -- Bool → #1
def eSorryTy : U32 := 9#u32      -- (α : Sort u) → Bool → α
def eSorryZero : U32 := 10#u32   -- sorryAx.{0}
def eSorryFalse : U32 := 11#u32  -- sorryAx.{0} False
def eBadVal : U32 := 12#u32      -- sorryAx.{0} False Bool.false
def eGoodTy : U32 := 13#u32      -- False → False
def eGoodVal : U32 := 14#u32     -- fun (x : False) => x

def wSrcLevels : Nat → Option level_ast.Univ
  | 0 => some .Zero
  | 1 => some (.Succ lZero)
  | 2 => some (.Param pU)
  | _ => none

def wLevel (l : U32) : Option Lvl :=
  if l = lZero then some Lvl.zero
  else if l = lOne then some Lvl.zero.succ
  else if l = lParamU then some (Lvl.param pU)
  else none

def wNodes : Nat → Option expr_ast.Node
  | 0 => some (.«Sort» lZero)
  | 1 => some (.«Sort» lOne)
  | 2 => some (.«Sort» lParamU)
  | 3 => some (.Bound 0#u32)
  | 4 => some (.Bound 1#u32)
  | 5 => some (.Const nBool none)
  | 6 => some (.Const nBoolFalse none)
  | 7 => some (.Const nFalse none)
  | 8 => some (.Pi eBool eBound1)
  | 9 => some (.Pi eSortU eBoolToAlpha)
  | 10 => some (.Const nSorry (some (vec1 lZero)))
  | 11 => some (.App eSorryZero eFalse)
  | 12 => some (.App eSorryFalse eBoolFalse)
  | 13 => some (.Pi eFalse eFalse)
  | 14 => some (.Lam eFalse eBound0)
  | _ => none

-- Declaration rows
def dBool : DeclInfo :=
  ⟨[], eType0, .Inductive 0#usize 0#usize (vec2 nBoolFalse nBoolTrue) false false 0#usize (vec1 nBool) lOne 0#u32, false, false⟩
def dBoolFalse : DeclInfo := ⟨[], eBool, .Constructor nBool 0#usize 0#usize, false, false⟩
def dBoolTrue : DeclInfo := ⟨[], eBool, .Constructor nBool 0#usize 0#usize, false, false⟩
def dFalse : DeclInfo :=
  ⟨[], eProp, .Inductive 0#usize 0#usize vec0 false false 0#usize (vec1 nFalse) lZero 0#u32, false, false⟩
def dSorry : DeclInfo := ⟨[pU], eSorryTy, .Axiom, false, false⟩
def dBad : DeclInfo := ⟨[], eFalse, .Opaque, false, false⟩
def dGood : DeclInfo := ⟨[], eGoodTy, .Opaque, false, false⟩

def mkWorld (hasNodes : Bool) (decl : U32 → Option DeclInfo) : World where
  node e := if hasNodes then wNodes e.val else none
  srcLevel l := wSrcLevels l.val
  level l := wLevel l
  decl := decl
  known := emptyKnown
  natOp _ := none
  authorized _ := False

def decl0 : U32 → Option DeclInfo := fun _ => none
def decl1 (n : U32) : Option DeclInfo :=
  if n = nBool then some dBool
  else if n = nBoolFalse then some dBoolFalse
  else if n = nBoolTrue then some dBoolTrue
  else none
def decl2 (n : U32) : Option DeclInfo :=
  if n = nFalse then some dFalse else decl1 n
def decl3 (n : U32) : Option DeclInfo :=
  if n = nSorry then some dSorry else decl2 n
def decl4 (n : U32) : Option DeclInfo :=
  if n = nBad then some dBad else decl3 n
def decl5 (n : U32) : Option DeclInfo :=
  if n = nGood then some dGood else decl4 n

def resOcc0 : U32 → Option Occurrence := fun _ => none
def resOcc1 (n : U32) : Option Occurrence :=
  if n = nBool then some occBool
  else if n = nBoolFalse then some occBoolFalse
  else if n = nBoolTrue then some occBoolTrue
  else none
def resOcc2 (n : U32) : Option Occurrence :=
  if n = nFalse then some occFalse else resOcc1 n
def resOcc3 (n : U32) : Option Occurrence :=
  if n = nSorry then some occSorry else resOcc2 n
def resOcc4 (n : U32) : Option Occurrence :=
  if n = nBad then some occBad else resOcc3 n
def resOcc5 (n : U32) : Option Occurrence :=
  if n = nGood then some occGood else resOcc4 n

def S0 : RawState := RawState.empty wSrcLevels (mkWorld false decl0)
def S1 : RawState := ⟨mkWorld true decl1, emptyGen, wNodes, wSrcLevels, resOcc1⟩
def S2 : RawState := ⟨mkWorld true decl2, emptyGen, wNodes, wSrcLevels, resOcc2⟩
def S3 : RawState := ⟨mkWorld true decl3, emptyGen, wNodes, wSrcLevels, resOcc3⟩
def S4 : RawState := ⟨mkWorld true decl4, emptyGen, wNodes, wSrcLevels, resOcc4⟩
def S5 : RawState := ⟨mkWorld true decl5, emptyGen, wNodes, wSrcLevels, resOcc5⟩

/-- Keep only `False` and the `sorry`-free theorem `good`; drop `Bool`, `sorryAx`, and `bad`. -/
def witnessKeep (o : Occurrence) : Bool :=
  o == occFalse || o == occGood

private theorem wLevel_eval (l : U32) (u : Lvl) (h : wLevel l = some u) :
    RawUnivEval wSrcLevels l u := by
  unfold wLevel at h
  split at h
  · next h0 => subst h0; cases h; exact .zero rfl
  · split at h
    · next h1 => subst h1; cases h; exact .succ rfl (.zero rfl)
    · split at h
      · next h2 => subst h2; cases h; exact .param rfl
      · cases h

def witnessSeed : SeedData S0 :=
  SeedData.ofEmpty (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h) wLevel_eval rfl

def witnessSeed' : RestrictedSeed witnessSeed witnessKeep :=
  RestrictedSeed.ofEmpty (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h) wLevel_eval rfl witnessKeep

/-! #### 2.2 `RawStepMono` Helpers for Each Concrete Step -/

private theorem genKnownMatch_empty (hasNodes : Bool) (decl : U32 → Option DeclInfo) :
    GenKnownMatch (mkWorld hasNodes decl) emptyGen where
  nat := rfl
  nat_zero := rfl
  nat_succ := rfl
  string := rfl
  string_of_list := rfl
  char_ := rfl
  char_of_nat := rfl
  list := rfl
  list_nil := rfl
  list_cons := rfl
  bool_true := rfl
  bool_false := rfl
  eager_reduce := rfl
  and_ := rfl

private theorem mkRawStepMono {S_a S_b : RawState} {newNames : U32 → Prop}
    (hW1 : ∀ n d, S_a.W.decl n = some d → S_b.W.decl n = some d)
    (hW2 : ∀ n d, S_b.W.decl n = some d → S_a.W.decl n = some d ∨ newNames n)
    (hFresh : ∀ n, newNames n → S_a.W.decl n = none ∧ S_a.resOcc n = none)
    (hNodes : ∀ e nd, S_a.nodes e = some nd → S_b.nodes e = some nd)
    (hSrc : S_a.srcLevels = S_b.srcLevels)
    (hNodeEq : ∀ e nd, S_b.W.node e = some nd ↔ S_b.nodes e.val = some nd)
    (hSrcEq : ∀ l u, S_b.W.srcLevel l = some u → S_b.srcLevels l.val = some u)
    (hLvlEq : ∀ l u, S_b.W.level l = some u → RawUnivEval S_b.srcLevels l u)
    (hGenA : S_a.g = emptyGen) (hGenB : S_b.g = emptyGen)
    (hKnownB : GenKnownMatch S_b.W S_b.g)
    (hNatOp : ∀ n, S_a.W.natOp n = none ∧ S_b.W.natOp n = none ∧ ¬ S_a.W.authorized n ∧ ¬ S_b.W.authorized n)
    (hResMono : ∀ n o, S_a.resOcc n = some o → S_b.resOcc n = some o)
    (hResOld : ∀ n, ¬ newNames n → S_b.resOcc n = S_a.resOcc n)
    (hResFresh : ∀ n, newNames n → ∀ m o, S_a.resOcc m = some o → S_b.resOcc n ≠ some o)
    (hResInj : ∀ n₁ n₂ o, S_b.resOcc n₁ = some o → S_b.resOcc n₂ = some o → n₁ = n₂) :
    RawStepMono S_a S_b newNames :=
  ⟨hW1, hW2, hFresh, hNodes, fun l u h => hSrc ▸ h, hNodeEq, hSrcEq, hLvlEq, hKnownB,
   (fun sp n h => by rw [hGenA] at h; cases h),
   (fun sp n h => by rw [hGenB] at h; cases h),
   (fun n _ _ => ⟨(by rw [(hNatOp n).2.1, (hNatOp n).1]),
     ⟨fun h => ((hNatOp n).2.2.2 h).elim, fun h => ((hNatOp n).2.2.1 h).elim⟩⟩),
   hResMono, hResOld, hResFresh, hResInj⟩

private theorem resOcc_extend_fresh {f : U32 → Option Occurrence} {nNew : U32} {occNew : Occurrence}
    (hNone : ∀ m, f m ≠ some occNew) :
    ∀ n, n = nNew → ∀ m o, f m = some o → (if n = nNew then some occNew else f n) ≠ some o := by
  intro n hn m o hm hEq
  subst hn
  simp only [↓reduceIte, Option.some.injEq] at hEq
  subst hEq
  exact hNone m hm

private theorem resOcc_extend_inj {f : U32 → Option Occurrence} {nNew : U32} {occNew : Occurrence}
    (hInj : ∀ n₁ n₂ o, f n₁ = some o → f n₂ = some o → n₁ = n₂)
    (hNone : ∀ m, f m ≠ some occNew) :
    ∀ n₁ n₂ o,
      (if n₁ = nNew then some occNew else f n₁) = some o →
      (if n₂ = nNew then some occNew else f n₂) = some o →
      n₁ = n₂ := by
  intro n₁ n₂ o h1 h2
  by_cases hn1 : n₁ = nNew <;> by_cases hn2 : n₂ = nNew
  · exact hn1.trans hn2.symm
  · simp only [hn1, ↓reduceIte, Option.some.injEq] at h1
    simp only [ite_eq_right hn2] at h2
    exact (hNone n₂ (h1 ▸ h2)).elim
  · simp only [ite_eq_right hn1] at h1
    simp only [hn2, ↓reduceIte, Option.some.injEq] at h2
    exact (hNone n₁ (h2 ▸ h1)).elim
  · simp only [ite_eq_right hn1] at h1
    simp only [ite_eq_right hn2] at h2
    exact hInj n₁ n₂ o h1 h2

private theorem resOcc1_inj : ∀ n₁ n₂ o, resOcc1 n₁ = some o → resOcc1 n₂ = some o → n₁ = n₂ := by
  intro n₁ n₂ o h1 h2
  unfold resOcc1 at h1 h2
  by_cases a1 : n₁ = nBool <;> by_cases a2 : n₂ = nBool
  · exact a1.trans a2.symm
  · simp only [a1, ↓reduceIte, Option.some.injEq] at h1; subst h1
    simp only [ite_eq_right a2] at h2
    by_cases b2 : n₂ = nBoolFalse
    · simp only [b2, ↓reduceIte, Option.some.injEq] at h2; cases h2
    · simp only [ite_eq_right b2] at h2
      by_cases c2 : n₂ = nBoolTrue
      · simp only [c2, ↓reduceIte, Option.some.injEq] at h2; cases h2
      · simp only [ite_eq_right c2] at h2; cases h2
  · simp only [a2, ↓reduceIte, Option.some.injEq] at h2; subst h2
    simp only [ite_eq_right a1] at h1
    by_cases b1 : n₁ = nBoolFalse
    · simp only [b1, ↓reduceIte, Option.some.injEq] at h1; cases h1
    · simp only [ite_eq_right b1] at h1
      by_cases c1 : n₁ = nBoolTrue
      · simp only [c1, ↓reduceIte, Option.some.injEq] at h1; cases h1
      · simp only [ite_eq_right c1] at h1; cases h1
  · simp only [ite_eq_right a1] at h1; simp only [ite_eq_right a2] at h2
    by_cases b1 : n₁ = nBoolFalse <;> by_cases b2 : n₂ = nBoolFalse
    · exact b1.trans b2.symm
    · simp only [b1, ↓reduceIte, Option.some.injEq] at h1; subst h1
      simp only [ite_eq_right b2] at h2
      by_cases c2 : n₂ = nBoolTrue
      · simp only [c2, ↓reduceIte, Option.some.injEq] at h2; cases h2
      · simp only [ite_eq_right c2] at h2; cases h2
    · simp only [b2, ↓reduceIte, Option.some.injEq] at h2; subst h2
      simp only [ite_eq_right b1] at h1
      by_cases c1 : n₁ = nBoolTrue
      · simp only [c1, ↓reduceIte, Option.some.injEq] at h1; cases h1
      · simp only [ite_eq_right c1] at h1; cases h1
    · simp only [ite_eq_right b1] at h1; simp only [ite_eq_right b2] at h2
      by_cases c1 : n₁ = nBoolTrue <;> by_cases c2 : n₂ = nBoolTrue
      · exact c1.trans c2.symm
      · simp only [ite_eq_right c2] at h2; cases h2
      · simp only [ite_eq_right c1] at h1; cases h1
      · simp only [ite_eq_right c1] at h1; cases h1

private theorem resOcc1_ne (o : Occurrence) (h1 : o ≠ occBool) (h2 : o ≠ occBoolFalse) (h3 : o ≠ occBoolTrue) :
    ∀ m, resOcc1 m ≠ some o := by
  intro m hm
  unfold resOcc1 at hm
  by_cases c1 : m = nBool
  · simp only [c1, ↓reduceIte, Option.some.injEq] at hm; exact h1 hm.symm
  · simp only [ite_eq_right c1] at hm
    by_cases c2 : m = nBoolFalse
    · simp only [c2, ↓reduceIte, Option.some.injEq] at hm; exact h2 hm.symm
    · simp only [ite_eq_right c2] at hm
      by_cases c3 : m = nBoolTrue
      · simp only [c3, ↓reduceIte, Option.some.injEq] at hm; exact h3 hm.symm
      · simp only [ite_eq_right c3] at hm; cases hm

private theorem resOcc2_ne (o : Occurrence) (h0 : o ≠ occFalse)
    (h1 : o ≠ occBool) (h2 : o ≠ occBoolFalse) (h3 : o ≠ occBoolTrue) :
    ∀ m, resOcc2 m ≠ some o := by
  intro m hm; unfold resOcc2 at hm
  by_cases c : m = nFalse
  · simp only [c, ↓reduceIte, Option.some.injEq] at hm; exact h0 hm.symm
  · simp only [ite_eq_right c] at hm; exact resOcc1_ne o h1 h2 h3 m hm

private theorem resOcc3_ne (o : Occurrence) (hs : o ≠ occSorry) (h0 : o ≠ occFalse)
    (h1 : o ≠ occBool) (h2 : o ≠ occBoolFalse) (h3 : o ≠ occBoolTrue) :
    ∀ m, resOcc3 m ≠ some o := by
  intro m hm; unfold resOcc3 at hm
  by_cases c : m = nSorry
  · simp only [c, ↓reduceIte, Option.some.injEq] at hm; exact hs hm.symm
  · simp only [ite_eq_right c] at hm; exact resOcc2_ne o h0 h1 h2 h3 m hm

private theorem resOcc4_ne (o : Occurrence) (hb : o ≠ occBad) (hs : o ≠ occSorry) (h0 : o ≠ occFalse)
    (h1 : o ≠ occBool) (h2 : o ≠ occBoolFalse) (h3 : o ≠ occBoolTrue) :
    ∀ m, resOcc4 m ≠ some o := by
  intro m hm; unfold resOcc4 at hm
  by_cases c : m = nBad
  · simp only [c, ↓reduceIte, Option.some.injEq] at hm; exact hb hm.symm
  · simp only [ite_eq_right c] at hm; exact resOcc3_ne o hs h0 h1 h2 h3 m hm

private theorem mono01 : RawStepMono S0 S1 (fun n => n = nBool ∨ n = nBoolFalse ∨ n = nBoolTrue) := by
  refine mkRawStepMono
    (fun _ _ h => by cases h)
    (fun n d h => by
      right; simp only [S1, mkWorld, decl1] at h
      split at h
      · exact .inl ‹_›
      · split at h
        · exact .inr (.inl ‹_›)
        · split at h
          · exact .inr (.inr ‹_›)
          · cases h)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ h => by cases h)
    rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl1)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun _ _ h => by cases h)
    (fun n hnot => by
      have h1 : n ≠ nBool := fun h => hnot (.inl h)
      have h2 : n ≠ nBoolFalse := fun h => hnot (.inr (.inl h))
      have h3 : n ≠ nBoolTrue := fun h => hnot (.inr (.inr h))
      simp [S0, S1, RawState.empty, resOcc1, h1, h2, h3])
    (fun _ _ _ _ h => by cases h)
    resOcc1_inj

private theorem mono12 : RawStepMono S1 S2 (fun n => n = nFalse) := by
  have hnf := resOcc1_ne occFalse (by decide) (by decide) (by decide)
  refine mkRawStepMono
    (fun n d h => by
      simp only [S1, mkWorld] at h
      simp only [S2, mkWorld, decl2]
      by_cases hn : n = nFalse
      · subst hn; simp [decl1, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n d h => by
      simp only [S2, mkWorld, decl2] at h
      by_cases hn : n = nFalse
      · exact .inr hn
      · simp only [ite_eq_right hn] at h; exact .inl h)
    (fun n hn => by subst hn; simp [S1, mkWorld, decl1, resOcc1, nFalse, nBool, nBoolFalse, nBoolTrue])
    (fun _ _ h => h) rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl2)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun n o h => by
      simp only [S1] at h
      simp only [S2, resOcc2]
      by_cases hn : n = nFalse
      · subst hn; simp [resOcc1, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n hne => by simp [S1, S2, resOcc2, hne])
    (resOcc_extend_fresh hnf)
    (resOcc_extend_inj resOcc1_inj hnf)

private theorem resOcc2_inj : ∀ n₁ n₂ o, resOcc2 n₁ = some o → resOcc2 n₂ = some o → n₁ = n₂ :=
  resOcc_extend_inj resOcc1_inj (resOcc1_ne occFalse (by decide) (by decide) (by decide))

private theorem mono23 : RawStepMono S2 S3 (· = nSorry) := by
  have hnf := resOcc2_ne occSorry (by decide) (by decide) (by decide) (by decide)
  refine mkRawStepMono
    (fun n d h => by
      simp only [S2, mkWorld] at h
      simp only [S3, mkWorld, decl3]
      by_cases hn : n = nSorry
      · subst hn; simp [decl2, decl1, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n d h => by
      simp only [S3, mkWorld, decl3] at h
      by_cases hn : n = nSorry
      · exact .inr hn
      · simp only [ite_eq_right hn] at h; exact .inl h)
    (fun n hn => by subst hn; simp [S2, mkWorld, decl2, decl1, resOcc2, resOcc1, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue])
    (fun _ _ h => h) rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl3)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun n o h => by
      simp only [S2] at h
      simp only [S3, resOcc3]
      by_cases hn : n = nSorry
      · subst hn; simp [resOcc2, resOcc1, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n hne => by simp [S2, S3, resOcc3, hne])
    (resOcc_extend_fresh hnf)
    (resOcc_extend_inj resOcc2_inj hnf)

private theorem resOcc3_inj : ∀ n₁ n₂ o, resOcc3 n₁ = some o → resOcc3 n₂ = some o → n₁ = n₂ :=
  resOcc_extend_inj resOcc2_inj (resOcc2_ne occSorry (by decide) (by decide) (by decide) (by decide))

private theorem mono34 : RawStepMono S3 S4 (· = nBad) := by
  have hnf := resOcc3_ne occBad (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkRawStepMono
    (fun n d h => by
      simp only [S3, mkWorld] at h
      simp only [S4, mkWorld, decl4]
      by_cases hn : n = nBad
      · subst hn; simp [decl3, decl2, decl1, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n d h => by
      simp only [S4, mkWorld, decl4] at h
      by_cases hn : n = nBad
      · exact .inr hn
      · simp only [ite_eq_right hn] at h; exact .inl h)
    (fun n hn => by subst hn; simp [S3, mkWorld, decl3, decl2, decl1, resOcc3, resOcc2, resOcc1, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue])
    (fun _ _ h => h) rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl4)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun n o h => by
      simp only [S3] at h
      simp only [S4, resOcc4]
      by_cases hn : n = nBad
      · subst hn; simp [resOcc3, resOcc2, resOcc1, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n hne => by simp [S3, S4, resOcc4, hne])
    (resOcc_extend_fresh hnf)
    (resOcc_extend_inj resOcc3_inj hnf)

private theorem resOcc4_inj : ∀ n₁ n₂ o, resOcc4 n₁ = some o → resOcc4 n₂ = some o → n₁ = n₂ :=
  resOcc_extend_inj resOcc3_inj (resOcc3_ne occBad (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem mono45 : RawStepMono S4 S5 (· = nGood) := by
  have hnf := resOcc4_ne occGood (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mkRawStepMono
    (fun n d h => by
      simp only [S4, mkWorld] at h
      simp only [S5, mkWorld, decl5]
      by_cases hn : n = nGood
      · subst hn; simp [decl4, decl3, decl2, decl1, nGood, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n d h => by
      simp only [S5, mkWorld, decl5] at h
      by_cases hn : n = nGood
      · exact .inr hn
      · simp only [ite_eq_right hn] at h; exact .inl h)
    (fun n hn => by subst hn; simp [S4, mkWorld, decl4, decl3, decl2, decl1, resOcc4, resOcc3, resOcc2, resOcc1, nGood, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue])
    (fun _ _ h => h) rfl (fun _ _ => Iff.rfl) (fun _ _ h => h) wLevel_eval rfl rfl (genKnownMatch_empty true decl5)
    (fun _ => ⟨rfl, rfl, id, id⟩)
    (fun n o h => by
      simp only [S4] at h
      simp only [S5, resOcc5]
      by_cases hn : n = nGood
      · subst hn; simp [resOcc4, resOcc3, resOcc2, resOcc1, nGood, nBad, nSorry, nFalse, nBool, nBoolFalse, nBoolTrue] at h
      · simpa [hn] using h)
    (fun n hne => by simp [S4, S5, resOcc5, hne])
    (resOcc_extend_fresh hnf)
    (resOcc_extend_inj resOcc4_inj hnf)

/-! #### 2.3 Concrete `Bool` and `False` Admission Steps (`tr1`, `tr2`) -/

def boolRows : List (U32 × DeclInfo × Occurrence × IndBlockRole Bool.sig) :=
  [(nBool, dBool, occBool, .ind ⟨0, by decide⟩),
   (nBoolFalse, dBoolFalse, occBoolFalse, .ctor ⟨0, by decide⟩ ⟨0, by decide⟩),
   (nBoolTrue, dBoolTrue, occBoolTrue, .ctor ⟨0, by decide⟩ ⟨1, by decide⟩)]

def falseRows : List (U32 × DeclInfo × Occurrence × IndBlockRole False.sig) :=
  [(nFalse, dFalse, occFalse, .ind ⟨0, by decide⟩)]

private def decBool {ζ : Sigs} {E : Env ζ} :
    IndBlockDecor (E.snoc (.inductive (Metalean.Bool.block (ζ := ζ)))) .here where
  ctorPerm
    | .inl ⟨0, _⟩, ⟨0, _⟩ => Perm.id 0
    | .inl ⟨0, _⟩, ⟨1, _⟩ => Perm.id 0
    | .inr a, _ => Fin.elim0 a
  srcFields
    | .inl ⟨0, _⟩, ⟨0, _⟩ => .nil
    | .inl ⟨0, _⟩, ⟨1, _⟩ => .nil
    | .inr a, _ => Fin.elim0 a
  onlyProp := false

private def decFalse {ζ : Sigs} {E : Env ζ} :
    IndBlockDecor (E.snoc (.inductive (Metalean.False.block (ζ := ζ)))) .here where
  ctorPerm
    | .inl _, c => Fin.elim0 c
    | .inr a, _ => Fin.elim0 a
  srcFields
    | .inl _, c => Fin.elim0 c
    | .inr a, _ => Fin.elim0 a
  onlyProp := false

private theorem bool_block_wf {ζ : Sigs} (E : Env ζ) :
    InductiveBlockWF E (Metalean.Bool.block (ζ := ζ)) :=
  ⟨.nil, fun _ => .nil,
   fun s c => by
     fin_cases s; fin_cases c <;>
       exact ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩,
   fun a => Fin.elim0 a⟩

private theorem ctx_lam_zero {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) (Δ : Ctx ζ ℓ 0 0) :
    Ctx.lam e Δ = e := by
  cases Δ; rfl

private theorem ind_sort0_ty {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ : Nat}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (hp : ι.nparams = 0) (hi : ι.nindices s = 0) (hl : ι.nlevels = 0) :
    let ls : Fin ι.nlevels → Level ℓ := fun p => (Fin.cast hl p).elim0
    (E[.nil] ⊢ .ind η s ls
      (fun p => (Fin.cast hp p).elim0) (fun i => (Fin.cast hi i).elim0) :
      .sort ((E.get η).block.level{ls})) :=
  DefeqR.indDF (K := .all) (hK := trivial)
    (fun p => (Fin.cast hp p).elim0) (fun i => (Fin.cast hi i).elim0)

private theorem ctor_nullary_ty {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ : Nat}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hp : ι.nparams = 0) (hi : ι.nindices s = 0) (hl : ι.nlevels = 0)
    (hf : (ι.ctors s c).nfields = 0) (hr : (ι.ctors s c).nrecFields = 0) :
    let ls : Fin ι.nlevels → Level ℓ := fun p => (Fin.cast hl p).elim0
    (E[.nil] ⊢ .ctor η s c ls
      (fun p => (Fin.cast hp p).elim0)
      (fun f => (Fin.cast hf f).elim0)
      (fun r => (Fin.cast hr r).elim0) :
      .ind η s ls
        (fun p => (Fin.cast hp p).elim0) (fun i => (Fin.cast hi i).elim0)) := by
  intro ls
  have h := DefeqR.ctorDF (K := .all) (hK := trivial) (E := E) (Γ := .nil) (η := η) (s := s) (c := c) (ℓ := ℓ)
    (ls := ls)
    (ps₁ := fun p => (Fin.cast hp p).elim0) (ps₂ := fun p => (Fin.cast hp p).elim0)
    (fds₁ := fun f => (Fin.cast hf f).elim0) (fds₂ := fun f => (Fin.cast hf f).elim0)
    (recFds₁ := fun r => (Fin.cast hr r).elim0) (recFds₂ := fun r => (Fin.cast hr r).elim0)
    (fieldLevels := fun f => (Fin.cast hf f).elim0)
    (recFieldLevels := fun r => (Fin.cast hr r).elim0)
    (fun p => (Fin.cast hp p).elim0)
    (fun f => (Fin.cast hf f).elim0)
    (fun r => (Fin.cast hr r).elim0)
    (fun f => (Fin.cast hf f).elim0)
    (fun r => (Fin.cast hr r).elim0)
    (DefeqR.indDF (K := .all) (hK := trivial) (fun p => (Fin.cast hp p).elim0) (fun i => (Fin.cast hi i).elim0))
  convert h using 2
  funext i; exact (Fin.cast hi i).elim0

private theorem empty_reserved_post {ζ : Sigs} {ι : IndSig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {I : Inductive ζ ι} {W₁ : World}
    {B₁ : BindingTable (E.snoc (.inductive I)) pre.step}
    (hSup : B₁.support = supportOf emptyGen W₁ B₁.resolve) :
    (∀ n d, emptyGen.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
      ∃ natT : Expr (ζ.snoc (.inductive ι)) 0 0,
        litC (E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr (ζ.snoc (.inductive ι)) 0 0,
          litN (E.snoc (.inductive I)) B₁ k = some t ∧
          ((E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
    (∀ n d, emptyGen.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
      ∃ t : Expr (ζ.snoc (.inductive ι)) 0 0,
        litC (E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
    (∀ n d, emptyGen.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
      ∃ t : Expr (ζ.snoc (.inductive ι)) 0 0,
        litC (E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
    (∀ n d, emptyGen.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
      ∃ boolT bt bf : Expr (ζ.snoc (.inductive ι)) 0 0,
        litC (E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
        litC (E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
        litC (E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
        ((E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧
        ((E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) ∧
    (∀ ofL : Expr (ζ.snoc (.inductive ι)) 0 0,
      litC (E.snoc (.inductive I)) B₁ `String.ofList List.nil = some ofL →
      ∃ strT A : Expr (ζ.snoc (.inductive ι)) 0 0,
        litC (E.snoc (.inductive I)) B₁ `String List.nil = some strT ∧
        ((E.snoc (.inductive I))[.nil] ⊢ ofL : .forallE A strT.wk)) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ h => by cases h), (fun ofL h => by
    simp only [litC, hSup, supportOf, emptyGen, Bind.bind] at h; cases h)⟩

private theorem expr_instL_bool {ζ : Sigs} {ℓ : Nat}
    {η : Head ζ (.inductive Bool.sig)} (ls : Fin 0 → Level ℓ) :
    (Expr.ind η ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζ 0 0){ls} =
    (Expr.ind η ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζ ℓ 0) := by
  dsimp [InstLevel.inst, Expr.instL]
  congr 1 <;> (funext i; exact Fin.elim0 i)

private theorem lookupNewOcc_bool : lookupNewOcc boolRows nBool = some occBool := rfl
private theorem lookupNewOcc_boolFalse : lookupNewOcc boolRows nBoolFalse = some occBoolFalse := rfl
private theorem lookupNewOcc_boolTrue : lookupNewOcc boolRows nBoolTrue = some occBoolTrue := rfl
private theorem lookupNewRole_bool : lookupNewRole boolRows occBool = some (.ind ⟨0, by decide⟩) := rfl
private theorem lookupNewRole_boolFalse : lookupNewRole boolRows occBoolFalse = some (.ctor ⟨0, by decide⟩ ⟨0, by decide⟩) := rfl
private theorem lookupNewRole_boolTrue : lookupNewRole boolRows occBoolTrue = some (.ctor ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem lookupNewRole_false : lookupNewRole falseRows occFalse = some (.ind ⟨0, by decide⟩) := rfl

private theorem tr1_row_bool (S_drop : U32 → Bool) (L₀ : LogicalWorld)
    (hRoleInj : ∀ o₁ o₂ role, lookupNewRole boolRows o₁ = some role → lookupNewRole boolRows o₂ = some role → o₁ = o₂)
    (hBlock : InductiveBlockWF L₀.E Metalean.Bool.block) :
    let W₁ := maskWorld S1.W (fun n => if (boolRows.any fun r => r.1 == n) then false else S_drop n)
    let B₁ := extendBindingSnocInd L₀.B Metalean.Bool.block decBool emptyGen W₁ boolRows hRoleInj
    let L₁ := LogicalWorld.mk _ (L₀.E.snoc (.inductive Metalean.Bool.block))
      (.snoc L₀.hE (.inductive hBlock)) L₀.pre.step B₁ S1.nodes S1.srcLevels List.nil .nil false false
    RowReadsAsC L₁ dBool occBool := by
  intro W₁ B₁ L₁
  let E₁ := L₀.E.snoc (.inductive Metalean.Bool.block)
  have hBoolTy : ∀ {ℓ : Nat}, E₁[.nil] ⊢
      (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr _ ℓ 0) : .sort (.succ .zero) :=
    fun {ℓ} => ind_sort0_ty (E := E₁) (ℓ := ℓ) (η := .here) ⟨0, by decide⟩ rfl rfl rfl
  have hDenBool : ∀ {ℓ : Nat}, denoteCoord E₁ B₁ (.ind .here ⟨0, by decide⟩) (List.nil : List (Level ℓ)) =
      some (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0) := by
    intro ℓ
    dsimp only [denoteCoord]
    have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
      unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
      congr 1; funext i; exact Fin.elim0 i
    rw [hlf, Option.map_some]
    congr 1
    dsimp [indHeadSpec, HeadSpec.term]
    rw [ctx_lam_zero]
    congr 1 <;> (funext i; exact Fin.elim0 i)
  have hResBF : B₁.resolve nBoolFalse = some occBoolFalse := by
    dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewOcc_boolFalse]
  have hResBT : B₁.resolve nBoolTrue = some occBoolTrue := by
    dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewOcc_boolTrue]
  have hCoB : B₁.coord occBool = some (.ind .here ⟨0, by decide⟩) := by
    dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_bool]; rfl
  have hCoBF : B₁.coord occBoolFalse = some (.ctor .here ⟨0, by decide⟩ ⟨0, by decide⟩) := by
    dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_boolFalse]; rfl
  have hCoBT : B₁.coord occBoolTrue = some (.ctor .here ⟨0, by decide⟩ ⟨1, by decide⟩) := by
    dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_boolTrue]; rfl
  refine ⟨.ind .here ⟨0, by decide⟩, List.nodup_nil, .sort (.succ .zero), .succ (.succ .zero),
    hCoB,
    .sort (by rfl) ⟨.succ .zero, .succ (by rfl) (.zero (by rfl)), rfl⟩,
    .sort (by rfl), .sortDF,
    (fun {ℓ} ls hlen => by
      cases ls with
      | nil => exact ⟨_, hDenBool, by simpa [Expr.instL_param] using hBoolTy (ℓ := ℓ)⟩
      | cons _ _ => cases hlen),
    (fun _ _ hk => by cases hk),
    (fun np ni ctors rec refl nst all res idx hk => by
      cases hk
      refine ⟨Bool.sig, .here, ⟨0, by decide⟩, decBool, rfl, rfl, rfl, rfl, rfl,
        ⟨rfl, fun j hj => by
          have hj2 : j = 0 ∨ j = 1 := by simp [vec2] at hj; omega
          rcases hj2 with rfl | rfl
          · exact ⟨occBoolFalse, hResBF, hCoBF⟩
          · exact ⟨occBoolTrue, hResBT, hCoBT⟩⟩,
        (fun _ => ⟨rfl, fun s c => by fin_cases s; fin_cases c <;> rfl⟩),
        (fun c => by fin_cases c <;> exact fun j => Fin.elim0 j),
        (fun _ => ⟨fun s c f => by fin_cases s; fin_cases c <;> exact Fin.elim0 f,
          fun s c r => by fin_cases s; fin_cases c <;> exact Fin.elim0 r⟩),
        ⟨Lvl.zero.succ, rfl, .succ rfl (.zero rfl), .succ .zero⟩⟩),
    (fun _ _ _ hk => by cases hk),
    (fun _ _ _ _ _ _ _ hk => by cases hk),
    (fun _ hk => by cases hk)⟩

private theorem tr1_row_boolCtor (S_drop : U32 → Bool) (L₀ : LogicalWorld)
    (hRoleInj : ∀ o₁ o₂ role, lookupNewRole boolRows o₁ = some role → lookupNewRole boolRows o₂ = some role → o₁ = o₂)
    (hBlock : InductiveBlockWF L₀.E Metalean.Bool.block)
    (c : Fin 2) (dC : DeclInfo) (occC : Occurrence)
    (hRow : (dC = dBoolFalse ∧ occC = occBoolFalse ∧ c = ⟨0, by decide⟩) ∨
            (dC = dBoolTrue ∧ occC = occBoolTrue ∧ c = ⟨1, by decide⟩)) :
    let W₁ := maskWorld S1.W (fun n => if (boolRows.any fun r => r.1 == n) then false else S_drop n)
    let B₁ := extendBindingSnocInd L₀.B Metalean.Bool.block decBool emptyGen W₁ boolRows hRoleInj
    let L₁ := LogicalWorld.mk _ (L₀.E.snoc (.inductive Metalean.Bool.block))
      (.snoc L₀.hE (.inductive hBlock)) L₀.pre.step B₁ S1.nodes S1.srcLevels List.nil .nil false false
    RowReadsAsC L₁ dC occC := by
  intro W₁ B₁ L₁
  let E₁ := L₀.E.snoc (.inductive Metalean.Bool.block)
  have hBoolTy : ∀ {ℓ : Nat}, E₁[.nil] ⊢
      (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr _ ℓ 0) : .sort (.succ .zero) :=
    fun {ℓ} => ind_sort0_ty (E := E₁) (ℓ := ℓ) (η := .here) ⟨0, by decide⟩ rfl rfl rfl
  have hDenBool : ∀ {ℓ : Nat}, denoteCoord E₁ B₁ (.ind .here ⟨0, by decide⟩) (List.nil : List (Level ℓ)) =
      some (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0) := by
    intro ℓ
    dsimp only [denoteCoord]
    have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
      unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
      congr 1; funext i; exact Fin.elim0 i
    rw [hlf, Option.map_some]
    congr 1
    dsimp [indHeadSpec, HeadSpec.term]
    rw [ctx_lam_zero]
    congr 1 <;> (funext i; exact Fin.elim0 i)
  have hResB : B₁.resolve nBool = some occBool := by
    dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewOcc_bool]
  have hCoB : B₁.coord occBool = some (.ind .here ⟨0, by decide⟩) := by
    dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_bool]; rfl
  have hGo : ∀ (c' : Fin 2) (hCoC : B₁.coord occC = some (.ctor .here ⟨0, by decide⟩ c'))
      (hDC : dC.params = List.nil ∧ dC.ty = eBool ∧ dC.kind = .Constructor nBool 0#usize 0#usize)
      (hDenC : ∀ {ℓ : Nat}, denoteCoord E₁ B₁ (.ctor .here ⟨0, by decide⟩ c') (List.nil : List (Level ℓ)) =
        some (.ctor .here ⟨0, by decide⟩ c' Fin.elim0 Fin.elim0 (fun f => Fin.elim0 (Fin.cast (by fin_cases c' <;> rfl) f))
          (fun r => Fin.elim0 (Fin.cast (by fin_cases c' <;> rfl) r)))),
      RowReadsAsC L₁ dC occC := by
    intro c' hCoC ⟨hPs, hTy, hK⟩ hDenC
    refine ⟨.ctor .here ⟨0, by decide⟩ c', hPs ▸ List.nodup_nil,
      hPs ▸ (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 : Expr _ 0 0),
      hPs ▸ (.succ .zero : Level 0),
      hCoC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTy]; cases dC; dsimp only at hPs; subst hPs
      exact .const (occ := occBool) (rc := .ind .here ⟨0, by decide⟩) (ls := List.nil)
        rfl hResB hCoB (by simp [UniverseArgs.toList]) hDenBool
    · rw [hTy]; cases dC; dsimp only at hPs; subst hPs; exact .const rfl
    · cases dC; dsimp only at hPs; subst hPs; exact hBoolTy
    · intro ℓ ls hlen
      cases dC; dsimp only at hPs; subst hPs
      cases ls with
      | nil =>
        have hC := ctor_nullary_ty (E := E₁) (ℓ := ℓ) (η := .here) ⟨0, by decide⟩ c'
          rfl rfl rfl (by fin_cases c' <;> rfl) (by fin_cases c' <;> rfl)
        refine ⟨_, hDenC, ?_⟩
        have hEq : (Expr.ind (ι := Bool.sig) .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 :
            Expr (L₀.ζ.snoc (.inductive Bool.sig)) 0 0){fun i : Fin 0 => (List.nil : List (Level ℓ))[i.val]} =
            (Expr.ind (ι := Bool.sig) .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0 :
            Expr (L₀.ζ.snoc (.inductive Bool.sig)) ℓ 0) :=
          expr_instL_bool _
        exact hEq.symm ▸ hC
      | cons _ _ => cases hlen
    · intro _ _ hk; rw [hK] at hk; cases hk
    · intro _ _ _ _ _ _ _ _ _ hk; rw [hK] at hk; cases hk
    · intro ind np nf hk
      rw [hK] at hk; cases hk
      refine ⟨Bool.sig, .here, ⟨0, by decide⟩, c', occBool, rfl, hResB, hCoB, rfl,
        (by fin_cases c' <;> rfl), fun h0 _ _ _ _ => by
          change Level.zero.succ = Level.zero at h0
          have h10 : (1 : Nat) = 0 := congrArg (fun l : Level 0 => l.eval Fin.elim0) h0
          cases h10⟩
    · intro _ _ _ _ _ _ _ hk; rw [hK] at hk; cases hk
    · intro _ hk; rw [hK] at hk; cases hk
  rcases hRow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine hGo ⟨0, by decide⟩
      (by dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_boolFalse]; rfl)
      ⟨rfl, rfl, rfl⟩ (fun {ℓ} => by
        dsimp only [denoteCoord]
        have hdec : B₁.indDecor .here = some decBool := rfl
        have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
          unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
          congr 1; funext i; exact Fin.elim0 i
        simp only [hdec, hlf, Option.bind_eq_bind, Option.bind_some, pure]
        congr 1; dsimp [ctorHeadSpec, HeadSpec.term, decBool, Perm.id]
        rw [ctx_lam_zero]; congr 1 <;> (funext i; exact Fin.elim0 i))
  · refine hGo ⟨1, by decide⟩
      (by dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_boolTrue]; rfl)
      ⟨rfl, rfl, rfl⟩ (fun {ℓ} => by
        dsimp only [denoteCoord]
        have hdec : B₁.indDecor .here = some decBool := rfl
        have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
          unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
          congr 1; funext i; exact Fin.elim0 i
        simp only [hdec, hlf, Option.bind_eq_bind, Option.bind_some, pure]
        congr 1; dsimp [ctorHeadSpec, HeadSpec.term, decBool, Perm.id]
        rw [ctx_lam_zero]; congr 1 <;> (funext i; exact Fin.elim0 i))

private def tr1 : RawOpTrace S0 S1 :=
  RawOpTrace.snocInductive (.nil S0) Bool.sig boolRows
    (by decide)
    (by simp [boolRows, nBool, nBoolFalse, nBoolTrue])
    (by simp [boolRows, occBool, occBoolFalse, occBoolTrue])
    (by simp [boolRows])
    (fun r hr => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        exact ⟨⟨rfl, rfl⟩, List.nodup_nil, by simp [S1, mkWorld, decl1, nBool, nBoolFalse, nBoolTrue],
          by simp [S1, resOcc1, nBool, nBoolFalse, nBoolTrue]⟩)
    (fun r hr s c hrc => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · cases hrc
      · exact ⟨nBool, 0#usize, 0#usize, rfl⟩
      · exact ⟨nBool, 0#usize, 0#usize, rfl⟩)
    (fun r hr val hints hk => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> cases hk)
    (fun _ _ _ _ hauth => hauth.elim)
    (by
      have hPred : (fun n => ∃ r ∈ boolRows, r.1 = n) = (fun n => n = nBool ∨ n = nBoolFalse ∨ n = nBoolTrue) := by
        funext n; simp [boolRows, eq_comm]
      rw [hPred]; exact mono01)
    (fun S_drop _ L₀ _ _ _ _ =>
      ⟨Metalean.Bool.block, decBool, bool_block_wf L₀.E,
       propProjMotiveOKMapStable_of_level_ne_zero Metalean.Bool.block
         (fun h => by have := congrArg (fun l : Level 0 => l.eval Fin.elim0) h; simp at this),
       fun hRoleInj hBlock =>
         ⟨fun r hr => by
            simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact tr1_row_bool S_drop L₀ hRoleInj hBlock
            · exact tr1_row_boolCtor S_drop L₀ hRoleInj hBlock ⟨0, by decide⟩ dBoolFalse occBoolFalse (.inl ⟨rfl, rfl, rfl⟩)
            · exact tr1_row_boolCtor S_drop L₀ hRoleInj hBlock ⟨1, by decide⟩ dBoolTrue occBoolTrue (.inr ⟨rfl, rfl, rfl⟩),
          empty_reserved_post rfl⟩⟩)

private def tr2 : RawOpTrace S0 S2 :=
  RawOpTrace.snocInductive tr1 False.sig falseRows
    (by decide)
    (by simp [falseRows])
    (by simp [falseRows])
    (by simp [falseRows])
    (fun r hr => by
      simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ⟨⟨rfl, rfl⟩, List.nodup_nil, by simp [S2, mkWorld, decl2], by simp [S2, resOcc2]⟩)
    (fun r hr _ _ hrc => by
      simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; cases hrc)
    (fun r hr _ _ hk => by
      simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; cases hk)
    (fun _ _ _ _ hauth => hauth.elim)
    (by
      have hPred : (fun n => ∃ r ∈ falseRows, r.1 = n) = (fun n => n = nFalse) := by
        funext n; simp [falseRows, eq_comm]
      rw [hPred]; exact mono12)
    (fun S_drop _ L₀ _ _ _ _ =>
      ⟨Metalean.False.block, decFalse, Metalean.False.wf L₀.E,
       propProjMotiveOKMapStable_of_not_single_unindexed Metalean.False.block (fun _ c _ _ => Fin.elim0 c),
       fun hRoleInj hBlock => by
         refine ⟨fun r hr => ?_, empty_reserved_post rfl⟩
         simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
         let W₁ := maskWorld S2.W (fun n => if (falseRows.any fun r => r.1 == n) then false else S_drop n)
         let B₁ := extendBindingSnocInd L₀.B Metalean.False.block decFalse emptyGen W₁ falseRows hRoleInj
         let E₁ := L₀.E.snoc (.inductive Metalean.False.block)
         let eFalseM : ∀ {ℓ : Nat}, Expr (L₀.ζ.snoc (.inductive False.sig)) ℓ 0 :=
           .ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0
         have hFalseTy : ∀ {ℓ : Nat}, E₁[.nil] ⊢ (eFalseM (ℓ := ℓ)) : .sort .zero := by
           intro ℓ
           exact ind_sort0_ty (E := E₁) (ℓ := ℓ) (η := .here) ⟨0, by decide⟩ rfl rfl rfl
         have hDenFalse : ∀ {ℓ : Nat}, denoteCoord E₁ B₁ (.ind .here ⟨0, by decide⟩) (List.nil : List (Level ℓ)) =
             some (.ind .here ⟨0, by decide⟩ Fin.elim0 Fin.elim0 Fin.elim0) := by
           intro ℓ
           dsimp only [denoteCoord]
           have hlf : listToFinFun (List.nil : List (Level ℓ)) 0 = some Fin.elim0 := by
             unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
             congr 1; funext i; exact Fin.elim0 i
           rw [hlf, Option.map_some]
           congr 1
           dsimp [indHeadSpec, HeadSpec.term]
           rw [ctx_lam_zero]
           congr 1 <;> (funext i; exact Fin.elim0 i)
         have hCoF : B₁.coord occFalse = some (.ind .here ⟨0, by decide⟩) := by
           dsimp only [B₁, extendBindingSnocInd]; rw [lookupNewRole_false]; rfl
         refine ⟨.ind .here ⟨0, by decide⟩, List.nodup_nil, .sort .zero, .succ .zero,
           hCoF,
           .sort (by rfl) ⟨.zero, .zero (by rfl), rfl⟩,
           .sort (by rfl), .sortDF,
           (fun ls hlen => by
             cases ls with
             | nil => exact ⟨_, hDenFalse, by simpa [eFalseM, Expr.instL_param] using hFalseTy (ℓ := _)⟩
             | cons _ _ => cases hlen),
           (fun _ _ hk => by cases hk),
           (fun np ni ctors rec refl nst all res idx hk => by
             cases hk
             refine ⟨False.sig, .here, ⟨0, by decide⟩, decFalse, rfl, rfl, rfl, rfl, rfl,
               ⟨rfl, fun j hj => by simp [vec0] at hj⟩,
               (fun _ => ⟨rfl, fun _ c => Fin.elim0 c⟩),
               (fun c => Fin.elim0 c),
               (fun hne => (hne rfl).elim),
               ⟨Lvl.zero, rfl, .zero rfl, .zero⟩⟩),
           (fun _ _ _ hk => by cases hk),
           (fun _ _ _ _ _ _ _ hk => by cases hk),
           (fun _ hk => by cases hk)⟩⟩)

/-! #### 2.4 Concrete `Derives` Certificates for `sorryAx`, `bad`, and `good` (`tr3`, `tr4`, `tr5`) -/

private def emptyCtx (ps : List U32) : Ctx where
  depth := 0
  params := ps
  scope := 0
  unsafe_ := false
  partial_ := false
  locals _ := none
  context := 0

private theorem cenv_empty_below (k : Nat) : CEnv.empty.Below k :=
  CEnv.Below.mk fun _ h => nomatch h

private theorem cval_sort_below (u : Lvl) (k : Nat) : (CVal.sort u).Below k :=
  .sort

private theorem cval_const_nil_below (n : U32) (us : List Lvl) (c : nbe.Class) (k : Nat) :
    (CVal.neutral (.const n us c) List.nil).Below k :=
  .neutral .const (fun _ h => nomatch h)

private theorem cenv_push_below {σ : CEnv} {v : CVal} {k : Nat}
    (hσ : σ.Below k) (hv : v.Below k) : (σ.push v).Below k := by
  cases hσ with
  | mk hc =>
    exact .mk fun a ha => by
      simp only [List.mem_cons, Option.some.injEq] at ha
      rcases ha with rfl | ha'
      · exact hv
      · exact hc a ha'

private theorem lvl_under_empty (u : Lvl) : u.under CEnv.empty = u := rfl

private theorem allows_param (p : U32) : (emptyCtx [p]).Allows (Lvl.param p) :=
  fun _ _ h => h p (List.mem_singleton.mpr rfl)

private theorem allows_zero (ps : List U32) : (emptyCtx ps).Allows Lvl.zero :=
  fun _ _ _ => rfl

private theorem cenv_empty_isRoot : CEnv.empty.IsRoot List.nil List.nil :=
  ⟨rfl, by funext φ x; rfl⟩

private theorem infer_const_bool (W : World) (Δ : Ctx) (σ : CEnv)
    (hNode : ∀ e, W.node e = wNodes e.val) (hLvl : ∀ l, W.level l = wLevel l)
    (hDecl : W.decl nBool = some dBool) :
    Derives W Δ (.infer .full σ eBool (.sort Lvl.zero.succ)) :=
  .inferConst (ls := List.nil) (hNode eBool) (by simp [World.args, UniverseArgs.toList]) hDecl rfl
    (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩)
    (.constType (σ₀ := CEnv.empty) hDecl rfl cenv_empty_isRoot
      (.sort (hNode eType0) (hLvl lOne) rfl))

private theorem infer_const_false (W : World) (Δ : Ctx) (σ : CEnv)
    (hNode : ∀ e, W.node e = wNodes e.val) (hLvl : ∀ l, W.level l = wLevel l)
    (hDecl : W.decl nFalse = some dFalse) :
    Derives W Δ (.infer .full σ eFalse (.sort Lvl.zero)) :=
  .inferConst (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList]) hDecl rfl
    (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩)
    (.constType (σ₀ := CEnv.empty) hDecl rfl cenv_empty_isRoot
      (.sort (hNode eProp) (hLvl lZero) rfl))

private theorem infer_sorryTy :
    Derives S2.W (emptyCtx [pU])
      (.infer .full CEnv.empty eSorryTy (.sort ((Lvl.param pU).succ.imax (Lvl.zero.succ.imax (Lvl.param pU))))) := by
  let Δ := emptyCtx [pU]
  have hNode : ∀ e, S2.W.node e = wNodes e.val := fun _ => rfl
  have hLvl : ∀ l, S2.W.level l = wLevel l := fun _ => rfl
  have hDeclBool : S2.W.decl nBool = some dBool := by simp [S2, mkWorld, decl2, decl1, nBool, nFalse]
  have hDom1 : Derives S2.W Δ (.infer .full CEnv.empty eSortU (.sort (Lvl.param pU).succ)) :=
    .inferSort (hNode eSortU) (hLvl lParamU)
      (fun _ => ⟨by rw [lvl_under_empty]; exact allows_param pU, fun _ => .param rfl (by simp [Δ, emptyCtx])⟩)
  have hEv1 : Derives S2.W Δ (.eval CEnv.empty eSortU (.sort (Lvl.param pU))) :=
    .sort (hNode eSortU) (hLvl lParamU) (by simp [lvl_under_empty])
  let σ₁ := CEnv.empty.push (.rigidVar 0 (.sort (Lvl.param pU)))
  have hEvBool : Derives S2.W Δ (.eval σ₁ eBool (.neutral (.const nBool List.nil .Inductive) List.nil)) :=
    .const (ls := List.nil) (hNode eBool) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclBool, classOf, dBool])) rfl
  let σ₂ := σ₁.push (.rigidVar 1 (.neutral (.const nBool List.nil .Inductive) List.nil))
  have hInfBound1 : Derives S2.W Δ (.infer .full σ₂ eBound1 (.sort (Lvl.param pU))) :=
    .inferBound (hNode eBound1) (by rfl)
      (.vNeutral .headRigid .spineNil)
  have hInfBody : Derives S2.W Δ (.infer .full σ₁ eBoolToAlpha (.sort (Lvl.zero.succ.imax (Lvl.param pU)))) :=
    .inferPi (hNode eBoolToAlpha)
      (infer_const_bool S2.W Δ σ₁ hNode hLvl hDeclBool) .whnfRefl hEvBool
      (cenv_push_below (cenv_empty_below 1)
        (.neutral (.rigid (by omega) (cval_sort_below _ 1)) (fun _ h => nomatch h)))
      (cval_const_nil_below _ _ _ 1)
      hInfBound1 .whnfRefl
  exact .inferPi (hNode eSorryTy) hDom1 .whnfRefl hEv1
    (cenv_empty_below 0) (cval_sort_below _ 0) hInfBody .whnfRefl

private def tr3 : RawOpTrace S0 S3 :=
  RawOpTrace.snocAxiom tr2 nSorry dSorry occSorry
    (List.nodup_singleton pU) ⟨rfl, rfl⟩ rfl
    (by simp [S3, mkWorld, decl3]) (by simp [S3, resOcc3])
    mono23
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx [pU]) (fun _ => rfl) rfl rfl
    (.sort ((Lvl.param pU).succ.imax (Lvl.zero.succ.imax (Lvl.param pU))))
    ((Lvl.param pU).succ.imax (Lvl.zero.succ.imax (Lvl.param pU)))
    infer_sorryTy .whnfRefl

private theorem check_badVal :
    Derives S3.W (emptyCtx List.nil) (.checkValue true CEnv.empty eBadVal eFalse) := by
  let Δ := emptyCtx List.nil
  have hNode : ∀ e, S3.W.node e = wNodes e.val := fun _ => rfl
  have hLvl : ∀ l, S3.W.level l = wLevel l := fun _ => rfl
  have hDeclBool : S3.W.decl nBool = some dBool := by simp [S3, mkWorld, decl3, decl2, decl1, nBool, nFalse, nSorry]
  have hDeclBoolFalse : S3.W.decl nBoolFalse = some dBoolFalse := by
    simp [S3, mkWorld, decl3, decl2, decl1, nBoolFalse, nBool, nFalse, nSorry]
  have hDeclFalse : S3.W.decl nFalse = some dFalse := by simp [S3, mkWorld, decl3, decl2, nFalse, nSorry]
  have hDeclSorry : S3.W.decl nSorry = some dSorry := by simp [S3, mkWorld, decl3]
  let σRoot : CEnv := CEnv.root (List.singleton pU) (List.singleton Lvl.zero)
  have hRoot : σRoot.IsRoot (List.singleton pU) (List.singleton Lvl.zero) := CEnv.IsRoot.root _ _
  have hSorryTyVal : Derives S3.W Δ (.constType nSorry (List.singleton Lvl.zero) (.pi eSortU σRoot eBoolToAlpha)) :=
    .constType hDeclSorry rfl hRoot
      (.pi (hNode eSorryTy) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩)
  have hInfSorryZero : Derives S3.W Δ (.infer .full CEnv.empty eSorryZero (.pi eSortU σRoot eBoolToAlpha)) :=
    .inferConst (ls := List.singleton Lvl.zero) (hNode eSorryZero)
      (by simp [World.args, UniverseArgs.toList, vec1, hLvl, wLevel, lZero, List.singleton])
      hDeclSorry rfl
      (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩),
        (fun u hu => by simp [lvl_under_empty, List.singleton] at hu; subst hu; exact allows_zero List.nil),
        (fun _ j hj => by simp [UniverseArgs.toList, vec1] at hj; subst hj; exact .zero rfl)⟩)
      (by simpa [lvl_under_empty] using hSorryTyVal)
  let vFalse : CVal := .neutral (.const nFalse List.nil .Inductive) List.nil
  have hEvFalse : Derives S3.W Δ (.eval CEnv.empty eFalse vFalse) :=
    .const (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclFalse, classOf, dFalse])) rfl
  have hInfSorryFalse :
      Derives S3.W Δ (.infer .full CEnv.empty eSorryFalse (.pi eBool (σRoot.push vFalse) eBound1)) :=
    .appFullUses (dir := true) (hNode eSorryFalse) hInfSorryZero .whnfRefl trivial
      (.domPi (.sort (hNode eSortU) (hLvl lParamU) (by
        have hEq : (Lvl.param pU).under σRoot = Lvl.zero := by
          funext φ; rfl
        rw [hEq])))
      (infer_const_false S3.W Δ CEnv.empty hNode hLvl hDeclFalse)
      (fun _ => .convRefl) (fun h => by cases h)
      hEvFalse
      (.instPi (.pi (hNode eBoolToAlpha) ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩))
  let vBool : CVal := .neutral (.const nBool List.nil .Inductive) List.nil
  let vBoolFalse : CVal := .neutral (.const nBoolFalse List.nil .Constructor) List.nil
  have hInfBoolFalse : Derives S3.W Δ (.infer .full CEnv.empty eBoolFalse vBool) :=
    .inferConst (ls := List.nil) (hNode eBoolFalse) (by simp [World.args, UniverseArgs.toList]) hDeclBoolFalse rfl
      (fun _ => ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩)
      (.constType (σ₀ := CEnv.empty) hDeclBoolFalse rfl cenv_empty_isRoot
        (.const (ls := List.nil) (hNode eBool) (by simp [World.args, UniverseArgs.toList])
          (.inl (by simp [World.cls, hDeclBool, classOf, dBool])) rfl))
  have hEvBoolFalse : Derives S3.W Δ (.eval CEnv.empty eBoolFalse vBoolFalse) :=
    .const (ls := List.nil) (hNode eBoolFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclBoolFalse, classOf, dBoolFalse])) rfl
  have hInfBadVal : Derives S3.W Δ (.infer .full CEnv.empty eBadVal vFalse) :=
    .appFullUses (dir := true) (hNode eBadVal) hInfSorryFalse .whnfRefl trivial
      (.domPi (.const (ls := List.nil) (hNode eBool) (by simp [World.args, UniverseArgs.toList])
        (.inl (by simp [World.cls, hDeclBool, classOf, dBool])) rfl))
      hInfBoolFalse
      (fun _ => .convRefl) (fun h => by cases h)
      hEvBoolFalse
      (.instPi (.bound (hNode eBound1) (by rfl)))
  exact .checkValueBase (dir := true) hInfBadVal hEvFalse (fun _ => .convRefl) (fun h => by cases h)

private def tr4 : RawOpTrace S0 S4 :=
  RawOpTrace.snocOpaque tr3 nBad dBad occBad eBadVal true
    List.nodup_nil ⟨rfl, rfl⟩ rfl
    (by simp [S4, mkWorld, decl4]) (by simp [S4, resOcc4])
    mono34
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx List.nil) (fun _ => rfl) rfl rfl
    (.sort Lvl.zero) Lvl.zero
    (infer_const_false S3.W (emptyCtx List.nil) CEnv.empty (fun _ => rfl) (fun _ => rfl)
      (by simp [S3, mkWorld, decl3, decl2, nFalse, nSorry]))
    .whnfRefl (fun _ => rfl) check_badVal

private theorem infer_goodTy :
    Derives S4.W (emptyCtx List.nil) (.infer .full CEnv.empty eGoodTy (.sort (Lvl.zero.imax Lvl.zero))) := by
  let Δ := emptyCtx List.nil
  have hNode : ∀ e, S4.W.node e = wNodes e.val := fun _ => rfl
  have hLvl : ∀ l, S4.W.level l = wLevel l := fun _ => rfl
  have hDeclFalse : S4.W.decl nFalse = some dFalse := by simp [S4, mkWorld, decl4, decl3, decl2, nFalse, nSorry, nBad]
  let vFalse : CVal := .neutral (.const nFalse List.nil .Inductive) List.nil
  have hEvFalse : Derives S4.W Δ (.eval CEnv.empty eFalse vFalse) :=
    .const (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclFalse, classOf, dFalse])) rfl
  exact .inferPi (hNode eGoodTy)
    (infer_const_false S4.W Δ CEnv.empty hNode hLvl hDeclFalse) .whnfRefl hEvFalse
    (cenv_empty_below 0) (cval_const_nil_below _ _ _ 0)
    (infer_const_false S4.W Δ (CEnv.empty.push (.rigidVar 0 vFalse)) hNode hLvl hDeclFalse) .whnfRefl

private theorem check_goodVal :
    Derives S4.W (emptyCtx List.nil) (.checkValue true CEnv.empty eGoodVal eGoodTy) := by
  let Δ := emptyCtx List.nil
  have hNode : ∀ e, S4.W.node e = wNodes e.val := fun _ => rfl
  have hDeclFalse : S4.W.decl nFalse = some dFalse := by simp [S4, mkWorld, decl4, decl3, decl2, nFalse, nSorry, nBad]
  let vFalse : CVal := .neutral (.const nFalse List.nil .Inductive) List.nil
  have hEvFalse : Derives S4.W Δ (.eval CEnv.empty eFalse vFalse) :=
    .const (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclFalse, classOf, dFalse])) rfl
  let σ₁ := CEnv.empty.push (.rigidVar 0 vFalse)
  have hEvFalse1 : Derives S4.W Δ (.eval σ₁ eFalse vFalse) :=
    .const (ls := List.nil) (hNode eFalse) (by simp [World.args, UniverseArgs.toList])
      (.inl (by simp [World.cls, hDeclFalse, classOf, dFalse])) rfl
  have hInf0 : Derives S4.W Δ (.infer .full σ₁ eBound0 vFalse) :=
    .inferBound (hNode eBound0) (by rfl)
      (.vNeutral .headRigid .spineNil)
  exact .checkValueLamSame (hNode eGoodVal) (hNode eGoodTy) hEvFalse
    (cenv_empty_below 0) (cval_const_nil_below _ _ _ 0)
    (.checkValueBase (dir := true) hInf0 hEvFalse1 (fun _ => .convRefl) (fun h => by cases h))

/-- Concrete 5-step unfiltered operational trace:
`∅ → Bool → False → sorryAx → (bad : False := sorryAx.{0} False Bool.false) → (good : False → False := fun x => x)`. -/
def witnessTrace : RawOpTrace S0 S5 :=
  RawOpTrace.snocOpaque tr4 nGood dGood occGood eGoodVal true
    List.nodup_nil ⟨rfl, rfl⟩ rfl
    (by simp [S5, mkWorld, decl5]) (by simp [S5, resOcc5])
    mono45
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    (emptyCtx List.nil) (fun _ => rfl) rfl rfl
    (.sort (Lvl.zero.imax Lvl.zero)) Lvl.zero
    infer_goodTy (by
      have himax : Lvl.zero.imax Lvl.zero = Lvl.zero := by funext φ; rfl
      rw [himax]; exact .whnfRefl)
    (fun _ => rfl) check_goodVal

/-! #### 2.5 Pre-Erasure Closure (`PreErasureClosed witnessTrace witnessKeep`) -/

private theorem emptyKnown_clean (W : World) (S_drop : U32 → Bool) (hk : W.known = emptyKnown) :
    KnownClean W S_drop := by
  simp only [KnownClean, hk, emptyKnown]
  exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem cleanTerm_eProp (W : World) (S_drop : U32 → Bool) (hNode : W.node eProp = some (.«Sort» lZero)) :
    CleanTerm W S_drop (fun _ => False) eProp :=
  ⟨(fun m h => by cases h <;> simp [hNode] at *),
   (fun k h => by cases h <;> simp [hNode] at *),
   (fun h => by cases h <;> simp [hNode] at *)⟩

private theorem cleanTerm_eFalse (W : World) (S_drop : U32 → Bool)
    (hNode : W.node eFalse = some (.Const nFalse none)) (hKeepF : S_drop nFalse = false) :
    CleanTerm W S_drop (fun _ => False) eFalse :=
  ⟨(fun m h => by cases h with
    | const hc => rw [hNode] at hc; cases hc; exact hKeepF
    | _ => simp [hNode] at *),
   (fun k h => by cases h <;> simp [hNode] at *),
   (fun h => by cases h <;> simp [hNode] at *)⟩

private theorem cleanTerm_eBound0 (W : World) (S_drop : U32 → Bool)
    (hNode : W.node eBound0 = some (.Bound 0#u32)) :
    CleanTerm W S_drop (fun _ => False) eBound0 :=
  ⟨(fun m h => by cases h <;> simp [hNode] at *),
   (fun k h => by cases h <;> simp [hNode] at *),
   (fun h => by cases h <;> simp [hNode] at *)⟩

private theorem cleanTerm_eGoodTy (W : World) (S_drop : U32 → Bool)
    (hNodePi : W.node eGoodTy = some (.Pi eFalse eFalse))
    (hNodeF : W.node eFalse = some (.Const nFalse none)) (hKeepF : S_drop nFalse = false) :
    CleanTerm W S_drop (fun _ => False) eGoodTy :=
  have hF := cleanTerm_eFalse W S_drop hNodeF hKeepF
  ⟨(fun m h => by cases h with
    | piDom hp h' => rw [hNodePi] at hp; cases hp; exact hF.1 m h'
    | piBody hp h' => rw [hNodePi] at hp; cases hp; exact hF.1 m h'
    | _ => simp [hNodePi] at *),
   (fun k h => by cases h with
    | piDom hp h' => rw [hNodePi] at hp; cases hp; exact hF.2.1 k h'
    | piBody hp h' => rw [hNodePi] at hp; cases hp; exact hF.2.1 k h'
    | _ => simp [hNodePi] at *),
   (fun h => by cases h with
    | piDom hp h' => rw [hNodePi] at hp; cases hp; exact hF.2.2 h'
    | piBody hp h' => rw [hNodePi] at hp; cases hp; exact hF.2.2 h'
    | _ => simp [hNodePi] at *)⟩

private theorem cleanTerm_eGoodVal (W : World) (S_drop : U32 → Bool)
    (hNodeLam : W.node eGoodVal = some (.Lam eFalse eBound0))
    (hNodeF : W.node eFalse = some (.Const nFalse none))
    (hNodeB : W.node eBound0 = some (.Bound 0#u32)) (hKeepF : S_drop nFalse = false) :
    CleanTerm W S_drop (fun _ => False) eGoodVal :=
  have hF := cleanTerm_eFalse W S_drop hNodeF hKeepF
  have hB := cleanTerm_eBound0 W S_drop hNodeB
  ⟨(fun m h => by cases h with
    | lamDom hl h' => rw [hNodeLam] at hl; cases hl; exact hF.1 m h'
    | lamBody hl h' => rw [hNodeLam] at hl; cases hl; exact hB.1 m h'
    | _ => simp [hNodeLam] at *),
   (fun k h => by cases h with
    | lamDom hl h' => rw [hNodeLam] at hl; cases hl; exact hF.2.1 k h'
    | lamBody hl h' => rw [hNodeLam] at hl; cases hl; exact hB.2.1 k h'
    | _ => simp [hNodeLam] at *),
   (fun h => by cases h with
    | lamDom hl h' => rw [hNodeLam] at hl; cases hl; exact hF.2.2 h'
    | lamBody hl h' => rw [hNodeLam] at hl; cases hl; exact hB.2.2 h'
    | _ => simp [hNodeLam] at *)⟩

private theorem statePreErasureClosed_S0 : StatePreErasureClosed S0 witnessKeep :=
  fun _ _ hd => by cases hd

private theorem statePreErasureClosed_S1 : StatePreErasureClosed S1 witnessKeep := by
  intro n d hd hdrop
  simp only [S1, mkWorld, decl1] at hd
  by_cases hB : n = nBool
  · subst hB; simp [dropOfKeep, KeepName, S1, resOcc1, witnessKeep, occBool, occFalse, occGood] at hdrop
  · simp only [ite_eq_right hB] at hd
    by_cases hBF : n = nBoolFalse
    · subst hBF; simp [dropOfKeep, KeepName, S1, resOcc1, witnessKeep, nBool, nBoolFalse, occBoolFalse, occFalse, occGood] at hdrop
    · simp only [ite_eq_right hBF] at hd
      by_cases hBT : n = nBoolTrue
      · subst hBT; simp [dropOfKeep, KeepName, S1, resOcc1, witnessKeep, nBool, nBoolFalse, nBoolTrue, occBoolTrue, occFalse, occGood] at hdrop
      · simp [ite_eq_right hBT] at hd

private theorem statePreErasureClosed_onlyFalse {S : RawState}
    (hOnly : ∀ n d, S.W.decl n = some d → dropOfKeep S.resOcc witnessKeep n = false → n = nFalse ∧ d = dFalse)
    (hNode : S.W.node eProp = some (.«Sort» lZero))
    (hKeepF : dropOfKeep S.resOcc witnessKeep nFalse = false) :
    StatePreErasureClosed S witnessKeep := by
  intro n d hd hdrop
  obtain ⟨rfl, rfl⟩ := hOnly n d hd hdrop
  have hP := cleanTerm_eProp S.W (dropOfKeep S.resOcc witnessKeep) hNode
  refine ⟨fun m hedge => ?_, hP.1, hP.2.1, hP.2.2,
    (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ hk => by cases hk)⟩
  cases hedge with
  | ty h1 h2 => rw [hd] at h1; cases h1; exact hP.1 m h2
  | defVal h1 _ h2 _ => rw [hd] at h1; cases h1; cases h2
  | recRuleCtor h1 h2 _ => rw [hd] at h1; cases h1; cases h2
  | recRuleRhs h1 h2 _ _ => rw [hd] at h1; cases h1; cases h2
  | ctorInduct h1 h2 => rw [hd] at h1; cases h1; cases h2
  | recInduct h1 h2 => rw [hd] at h1; cases h1; cases h2
  | indCtor h1 h2 h3 => rw [hd] at h1; cases h1; cases h2; simp [vec0] at h3
  | indAll h1 h2 h3 => rw [hd] at h1; cases h1; cases h2; simp [vec1] at h3; subst h3; exact hKeepF

private theorem statePreErasureClosed_S2 : StatePreErasureClosed S2 witnessKeep :=
  statePreErasureClosed_onlyFalse
    (fun n d hd hdrop => by
      simp only [S2, mkWorld, decl2, decl1] at hd
      by_cases hF : n = nFalse
      · simp only [hF, ↓reduceIte, Option.some.injEq] at hd; exact ⟨hF, hd.symm⟩
      · simp only [ite_eq_right hF] at hd
        by_cases hB : n = nBool
        · subst hB; simp [dropOfKeep, KeepName, S2, resOcc2, resOcc1, witnessKeep, nBool, nFalse, occBool, occFalse, occGood] at hdrop
        · simp only [ite_eq_right hB] at hd
          by_cases hBF : n = nBoolFalse
          · subst hBF; simp [dropOfKeep, KeepName, S2, resOcc2, resOcc1, witnessKeep, nBoolFalse, nBool, nFalse, occBoolFalse, occFalse, occGood] at hdrop
          · simp only [ite_eq_right hBF] at hd
            by_cases hBT : n = nBoolTrue
            · subst hBT; simp [dropOfKeep, KeepName, S2, resOcc2, resOcc1, witnessKeep, nBoolTrue, nBoolFalse, nBool, nFalse, occBoolTrue, occFalse, occGood] at hdrop
            · simp [ite_eq_right hBT] at hd)
    rfl (by simp [dropOfKeep, KeepName, S2, resOcc2, witnessKeep])

private theorem statePreErasureClosed_S3 : StatePreErasureClosed S3 witnessKeep :=
  statePreErasureClosed_onlyFalse
    (fun n d hd hdrop => by
      simp only [S3, mkWorld, decl3, decl2, decl1] at hd
      by_cases hS : n = nSorry
      · subst hS; simp [dropOfKeep, KeepName, S3, resOcc3, witnessKeep, occSorry, occFalse, occGood] at hdrop
      · simp only [ite_eq_right hS] at hd
        by_cases hF : n = nFalse
        · simp only [hF, ↓reduceIte, Option.some.injEq] at hd; exact ⟨hF, hd.symm⟩
        · simp only [ite_eq_right hF] at hd
          by_cases hB : n = nBool
          · subst hB; simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, witnessKeep, nBool, nFalse, nSorry, occBool, occFalse, occGood] at hdrop
          · simp only [ite_eq_right hB] at hd
            by_cases hBF : n = nBoolFalse
            · subst hBF; simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, witnessKeep, nBoolFalse, nBool, nFalse, nSorry, occBoolFalse, occFalse, occGood] at hdrop
            · simp only [ite_eq_right hBF] at hd
              by_cases hBT : n = nBoolTrue
              · subst hBT; simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, resOcc1, witnessKeep, nBoolTrue, nBoolFalse, nBool, nFalse, nSorry, occBoolTrue, occFalse, occGood] at hdrop
              · simp [ite_eq_right hBT] at hd)
    rfl (by simp [dropOfKeep, KeepName, S3, resOcc3, resOcc2, witnessKeep, nFalse, nSorry])

private theorem statePreErasureClosed_S4 : StatePreErasureClosed S4 witnessKeep :=
  statePreErasureClosed_onlyFalse
    (fun n d hd hdrop => by
      simp only [S4, mkWorld, decl4, decl3, decl2, decl1] at hd
      by_cases hBad : n = nBad
      · subst hBad; simp [dropOfKeep, KeepName, S4, resOcc4, witnessKeep, occBad, occFalse, occGood] at hdrop
      · simp only [ite_eq_right hBad] at hd
        by_cases hS : n = nSorry
        · subst hS; simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, witnessKeep, nSorry, nBad, occSorry, occFalse, occGood] at hdrop
        · simp only [ite_eq_right hS] at hd
          by_cases hF : n = nFalse
          · simp only [hF, ↓reduceIte, Option.some.injEq] at hd; exact ⟨hF, hd.symm⟩
          · simp only [ite_eq_right hF] at hd
            by_cases hB : n = nBool
            · subst hB; simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, resOcc1, witnessKeep, nBool, nFalse, nSorry, nBad, occBool, occFalse, occGood] at hdrop
            · simp only [ite_eq_right hB] at hd
              by_cases hBF : n = nBoolFalse
              · subst hBF; simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, resOcc1, witnessKeep, nBoolFalse, nBool, nFalse, nSorry, nBad, occBoolFalse, occFalse, occGood] at hdrop
              · simp only [ite_eq_right hBF] at hd
                by_cases hBT : n = nBoolTrue
                · subst hBT; simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, resOcc1, witnessKeep, nBoolTrue, nBoolFalse, nBool, nFalse, nSorry, nBad, occBoolTrue, occFalse, occGood] at hdrop
                · simp [ite_eq_right hBT] at hd)
    rfl (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, witnessKeep, nFalse, nSorry, nBad])

theorem witness_preErasureClosed : PreErasureClosed witnessTrace witnessKeep := by
  refine ⟨⟨⟨⟨⟨statePreErasureClosed_S0, statePreErasureClosed_S0,
    fun r₁ hr₁ r₂ hr₂ => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
      rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl <;> rfl,
    fun r₀ hr₀ hk => by
      simp only [boolRows, List.mem_cons, List.not_mem_nil, or_false] at hr₀
      rcases hr₀ with rfl | rfl | rfl <;>
        simp [witnessKeep, occBool, occBoolFalse, occBoolTrue, occFalse, occGood] at hk⟩,
    statePreErasureClosed_S1,
    fun r₁ hr₁ r₂ hr₂ => by
      simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
      subst hr₁; subst hr₂; rfl,
    fun r₀ hr₀ _ =>
      ⟨fun r hr => by
        simp only [falseRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact ⟨cleanTerm_eProp _ _ rfl, fun _ _ _ _ _ _ _ hk => by cases hk⟩,
       .inl (emptyKnown_clean _ _ rfl)⟩⟩,
    statePreErasureClosed_S2,
    fun hk => by simp [witnessKeep, occSorry, occFalse, occGood] at hk⟩,
    statePreErasureClosed_S3,
    fun hk => by simp [witnessKeep, occBad, occFalse, occGood] at hk⟩,
    statePreErasureClosed_S4,
    fun _ =>
      ⟨cleanTerm_eGoodTy _ _ rfl rfl (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, witnessKeep, nFalse, nSorry, nBad]),
       cleanTerm_eGoodVal _ _ rfl rfl rfl (by simp [dropOfKeep, KeepName, S4, resOcc4, resOcc3, resOcc2, witnessKeep, nFalse, nSorry, nBad]),
       .inl (emptyKnown_clean _ _ rfl)⟩⟩

/-! #### 2.6 Headline Non-Vacuous `sorryAx` Witness Theorem -/

private theorem exprDenotes_eFalse_eq {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ηF : Head ζ (.inductive False.sig)} {T : Expr ζ 0 0}
    (hF : nodes eFalse.val = some (.Const nFalse none))
    (hRes : B.resolve nFalse = some occFalse)
    (hCo : B.coord occFalse = some (.ind ηF ⟨0, by decide⟩))
    (hden : ExprDenotes E .all B nodes srcLevels List.nil List.nodup_nil .nil (fun _ => none) eFalse T) :
    T = Expr.false ηF := by
  cases hden with
  | const hnd hres hco hus hdc =>
    rw [hF] at hnd; cases hnd
    rw [hRes] at hres; cases hres
    rw [hCo] at hco; cases hco
    simp only [UniverseArgs.toList] at hus; cases hus
    dsimp only [denoteCoord] at hdc
    have hlf : listToFinFun (List.nil : List (Level 0)) 0 = some Fin.elim0 := by
      unfold listToFinFun; simp only [List.length_nil, ↓reduceDIte]
      congr 1; funext i; exact Fin.elim0 i
    rw [hlf, Option.map_some, Option.some.injEq] at hdc
    subst hdc
    dsimp [Expr.false, Expr.wkClosed, indHeadSpec, HeadSpec.term]
    rw [ctx_lam_zero]
    congr 1 <;> (funext i; exact Fin.elim0 i)
  | _ => simp [hF] at *

private theorem exprDenotes_eGoodTy_unique {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {T₁ T₂ : Expr ζ 0 0}
    (hPi : nodes eGoodTy.val = some (.Pi eFalse eFalse))
    (hF : nodes eFalse.val = some (.Const nFalse none))
    (h1 : ExprDenotes E .all B nodes srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodTy T₁)
    (h2 : ExprDenotes E .all B nodes srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodTy T₂) :
    T₁ = T₂ := by
  cases h1 with
  | pi hnd1 hd1 hb1 =>
    cases h2 with
    | pi hnd2 hd2 hb2 =>
      rw [hPi] at hnd1 hnd2; cases hnd1; cases hnd2
      cases hd1 with
      | const hnd1 hres1 hco1 hus1 hdc1 =>
        cases hd2 with
        | const hnd2 hres2 hco2 hus2 hdc2 =>
          rw [hF] at hnd1 hnd2; cases hnd1; cases hnd2
          rw [hres1] at hres2; cases hres2
          rw [hco1] at hco2; cases hco2
          simp only [UniverseArgs.toList] at hus1 hus2; cases hus1; cases hus2
          rw [hdc1] at hdc2; cases hdc2
          cases hb1 with
          | const hnd1' hres1' hco1' hus1' hdc1' =>
            cases hb2 with
            | const hnd2' hres2' hco2' hus2' hdc2' =>
              rw [hF] at hnd1' hnd2'; cases hnd1'; cases hnd2'
              rw [hres1'] at hres2'; cases hres2'
              rw [hco1'] at hco2'; cases hco2'
              simp only [UniverseArgs.toList] at hus1' hus2'; cases hus1'; cases hus2'
              rw [hdc1'] at hdc2'; cases hdc2'; rfl
            | _ => simp [hF] at *
          | _ => simp [hF] at *
        | _ => simp [hF] at *
      | _ => simp [hF] at *
    | _ => simp [hPi] at *
  | _ => simp [hPi] at *

private theorem indSig_eq_falseSig {ι : IndSig}
    (hnl : ι.nlevels = 0) (hnp : ι.nparams = 0) (hns : ι.nsorts = 1) (hnn : ι.nnested = 0)
    (hni : ∀ s : Fin ι.nsorts, ι.nindices s = 0) (hnc : ∀ s : Fin ι.nsorts, ι.nctors s = 0) :
    ι = False.sig := by
  cases ι with
  | mk nlevels nparams nsorts nnested nindices nctors ctors auxNindices auxNctors auxCtors =>
    dsimp only at hnl hnp hns hnn hni hnc
    subst hnl; subst hnp; subst hns; subst hnn
    have hni' : nindices = fun _ => 0 := funext hni
    have hnc' : nctors = fun _ => 0 := funext hnc
    have hauxNi : auxNindices = Fin.elim0 := funext fun a => Fin.elim0 a
    have hauxNc : auxNctors = Fin.elim0 := funext fun a => Fin.elim0 a
    subst hni'; subst hnc'; subst hauxNi; subst hauxNc
    dsimp [False.sig]
    congr 1
    · funext s c; exact Fin.elim0 c
    · funext a; exact Fin.elim0 a

private theorem roleCoord_sig_eq_of_entryIndex {ζ : Sigs} {sig : Sig}
    {rc : RoleCoord (ζ := ζ)} {η : Head ζ sig} (h : rc.entryIndex = η.position) :
    (match rc with
     | .const k nl _ => sig = .const k nl
     | .ind (ι := ι) _ _ => sig = .inductive ι
     | .ctor (ι := ι) _ _ _ => sig = .inductive ι
     | .recr (ι := ι) _ _ => sig = .inductive ι
     | .quotTy _ => sig = .quot
     | .quotMk _ => sig = .quot
     | .quotLift _ => sig = .quot
     | .quotInd _ => sig = .quot) := by
  cases rc with
  | const k nl η' => exact (head_position_inj h).1.symm
  | ind η' s => exact (head_position_inj h).1.symm
  | ctor η' s c => exact (head_position_inj h).1.symm
  | recr η' s => exact (head_position_inj h).1.symm
  | quotTy η' => exact (head_position_inj h).1.symm
  | quotMk η' => exact (head_position_inj h).1.symm
  | quotLift η' => exact (head_position_inj h).1.symm
  | quotInd η' => exact (head_position_inj h).1.symm

private theorem witness_kept_cases {n : U32} {occ : Occurrence}
    (hro : S5.resOcc n = some occ) (hk : witnessKeep occ = true) :
    (n = nFalse ∧ occ = occFalse) ∨ (n = nGood ∧ occ = occGood) := by
  simp only [S5, resOcc5, resOcc4, resOcc3, resOcc2, resOcc1] at hro
  by_cases hG : n = nGood
  · subst hG; simp at hro; exact .inr ⟨rfl, hro.symm⟩
  · simp only [ite_eq_right hG] at hro
    by_cases hBad : n = nBad
    · subst hBad; simp at hro; subst hro; simp [witnessKeep, occBad, occFalse, occGood] at hk
    · simp only [ite_eq_right hBad] at hro
      by_cases hS : n = nSorry
      · subst hS; simp at hro; subst hro; simp [witnessKeep, occSorry, occFalse, occGood] at hk
      · simp only [ite_eq_right hS] at hro
        by_cases hF : n = nFalse
        · subst hF; simp at hro; exact .inl ⟨rfl, hro.symm⟩
        · simp only [ite_eq_right hF] at hro
          by_cases hB : n = nBool
          · subst hB; simp at hro; subst hro; simp [witnessKeep, occBool, occFalse, occGood] at hk
          · simp only [ite_eq_right hB] at hro
            by_cases hBF : n = nBoolFalse
            · subst hBF; simp at hro; subst hro; simp [witnessKeep, occBoolFalse, occFalse, occGood] at hk
            · simp only [ite_eq_right hBF] at hro
              by_cases hBT : n = nBoolTrue
              · subst hBT; simp at hro; subst hro; simp [witnessKeep, occBoolTrue, occFalse, occGood] at hk
              · simp [ite_eq_right hBT] at hro

/-- **Non-vacuous `sorryAx` Footprint Witness (`sorryAx_footprint_witness`):**
On the concrete 5-step trace `witnessTrace` (`Bool`, `False`, `sorryAx`, `bad : False`, `good : False → False`)
with `witnessKeep = {False, good}`:
1. `sorryAx` and `bad` are dropped (`witnessKeep occSorry = false`, `witnessKeep occBad = false`,
   `R.B'.resolve nSorry = none`, `R.B'.resolve nBad = none`);
2. The **full** realized environment `R.E` IS genuinely inconsistent (`∃ ηF_full e_bad, R.E[.nil] ⊢ e_bad : Expr.false ηF_full`,
   witnessed by the admitted `bad : False`);
3. The **restricted** realized environment `R.E'` satisfies `PreModeledOn R.pre'` and IS provably
   consistent (`R.E'.Con`, `¬ ∃ e, R.E'[.nil] ⊢ e : Expr.falseTy`, AND
   `¬ ∃ e, R.E'[.nil] ⊢ e : Expr.false ηF'` for the kept `False` head `ηF'`);
4. The `sorry`-free theorem `good : False → False := fun x => x` IS kept (`R.B'.resolve nGood = some occGood`),
   inhabits its restricted type `T_good'` in `R.E'`, and its pre-erasure proof `v_good'` transports
   identically along `R.ι.toHeadRen` to a well-typed proof of `T_good'.mapHead R.ι.toHeadRen` in `R.E`. -/
theorem sorryAx_footprint_witness :
    let R := footprint_structural_restriction witnessTrace witnessKeep witnessSeed' witness_preErasureClosed
    -- 1. `sorryAx` and `bad` are absent from the restricted world
    witnessKeep occSorry = false ∧
    witnessKeep occBad = false ∧
    R.B'.resolve nSorry = none ∧
    R.B'.resolve nBad = none ∧
    -- 2. The full world `R.E` IS literally inconsistent (inhabits `False` via `bad`)
    (∃ (ηF_full : Head R.ζ (.inductive False.sig)) (e_bad : Expr R.ζ 0 0),
      R.B.coord occFalse = some (.ind ηF_full ⟨0, by decide⟩) ∧
      (R.E[.nil] ⊢ e_bad : Expr.false ηF_full)) ∧
    -- 3. The restricted world `R.E'` IS provably consistent and excludes both `Expr.falseTy` and `False`
    (∃ (_m' : Env.Model.{0} R.E') (ηF' : Head R.ζ' (.inductive False.sig)),
      R.B'.coord occFalse = some (.ind ηF' ⟨0, by decide⟩) ∧
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF')) ∧
    -- 4. `good` is kept, typed in `R.E'`, and its pre-erasure proof transports cleanly along `R.ι`
    (R.B'.resolve nGood = some occGood ∧
     ∃ (T_good' v_good' e_good' : Expr R.ζ' 0 0),
       ExprDenotes R.E' .all R.B' S5.nodes S5.srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodTy T_good' ∧
       ExprDenotes R.E' .all R.B' S5.nodes S5.srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodVal v_good' ∧
       (R.E'[.nil] ⊢ e_good' : T_good') ∧
       (R.E'[.nil] ⊢ v_good' : T_good') ∧
       ExprDenotes R.E .all R.B S5.nodes S5.srcLevels List.nil List.nodup_nil .nil (fun _ => none) eGoodVal
         (v_good'.mapHead R.ι.toHeadRen) ∧
       (R.E[.nil] ⊢ v_good'.mapHead R.ι.toHeadRen : T_good'.mapHead R.ι.toHeadRen)) := by
  intro R
  have hDropSorry : witnessKeep occSorry = false := by decide
  have hDropBad : witnessKeep occBad = false := by decide
  have hKeepFalse : witnessKeep occFalse = true := by decide
  have hKeepGood : witnessKeep occGood = true := by decide
  have hResSorryNone : R.B'.resolve nSorry = none := by
    cases h : R.B'.resolve nSorry with
    | none => rfl
    | some o =>
      have ⟨hFull, hKo⟩ := (R.hResKeep nSorry o).mp h
      have hro := ((R.hResOcc nSorry o).mp hFull).1
      simp [S5, resOcc5, resOcc4, resOcc3, nSorry, nGood, nBad] at hro
      subst hro; rw [hDropSorry] at hKo; cases hKo
  have hResBadNone : R.B'.resolve nBad = none := by
    cases h : R.B'.resolve nBad with
    | none => rfl
    | some o =>
      have ⟨hFull, hKo⟩ := (R.hResKeep nBad o).mp h
      have hro := ((R.hResOcc nBad o).mp hFull).1
      simp [S5, resOcc5, resOcc4, nBad, nGood] at hro
      subst hro; rw [hDropBad] at hKo; cases hKo
  have hResFalseFull : R.B.resolve nFalse = some occFalse :=
    (R.hResOcc nFalse occFalse).mpr
      ⟨by simp [S5, resOcc5, resOcc4, resOcc3, resOcc2, nFalse, nSorry, nBad, nGood],
       dFalse, by simp [S5, mkWorld, decl5, decl4, decl3, decl2, nFalse, nSorry, nBad, nGood], ⟨rfl, rfl⟩⟩
  have hResFalse' : R.B'.resolve nFalse = some occFalse :=
    (R.hResKeep nFalse occFalse).mpr ⟨hResFalseFull, hKeepFalse⟩
  -- Extract kept `False` coordinate in `R.B'` directly from `R.hAgrees'.declSound` (zero unfolding of `R`)
  have hDeclFalse' : (maskWorld S5.W (dropOfKeep S5.resOcc witnessKeep)).decl nFalse = some dFalse := by
    simp [maskWorld, dropOfKeep, KeepName, S5, resOcc5, resOcc4, resOcc3, resOcc2, witnessKeep,
      mkWorld, decl5, decl4, decl3, decl2, nFalse, nSorry, nBad, nGood]
  have hRowFalse' := R.hAgrees'.declSound nFalse dFalse occFalse hDeclFalse' hResFalse'
  obtain ⟨rcF', _, _, _, hcoF', _, _, _, _, _, hIndF', _, _, _⟩ := hRowFalse'
  obtain ⟨ιF, ηF0', sF', _, hrcF', _, hnpF, hniF, hnsF, ⟨hctF, _⟩, hrecF, _, _, ⟨_, hnlF, _, _⟩⟩ :=
    hIndF' 0#usize 0#usize vec0 false false 0#usize (vec1 nFalse) lZero 0#u32 rfl
  subst hrcF'
  have hιF : ιF = False.sig :=
    indSig_eq_falseSig hnlF hnpF.symm (by simpa [vec1] using hnsF.symm) (hrecF rfl).1
      (fun s => by
        have hs : s = sF' := by
          apply Fin.ext; have h1 := s.isLt; have h2 := sF'.isLt
          have hns1 : ιF.nsorts = 1 := by simpa [vec1] using hnsF.symm
          omega
        subst hs; exact hniF.symm)
      (fun s => by
        have hs : s = sF' := by
          apply Fin.ext; have h1 := s.isLt; have h2 := sF'.isLt
          have hns1 : ιF.nsorts = 1 := by simpa [vec1] using hnsF.symm
          omega
        subst hs; simpa [vec0] using hctF.symm)
  subst hιF
  have hsF0 : sF' = ⟨0, by decide⟩ := by
    have hlt := sF'.isLt
    change sF'.val < 1 at hlt
    exact Fin.ext (by dsimp only; omega)
  subst hsF0
  -- Full-world inconsistency witness via `bad : False`
  have hFullInconsistent :
      ∃ (ηF_full : Head R.ζ (.inductive False.sig)) (e_bad : Expr R.ζ 0 0),
        R.B.coord occFalse = some (.ind ηF_full ⟨0, by decide⟩) ∧
        (R.E[.nil] ⊢ e_bad : Expr.false ηF_full) := by
    have hResBadFull : R.B.resolve nBad = some occBad :=
      (R.hResOcc nBad occBad).mpr
        ⟨by simp [S5, resOcc5, resOcc4, nBad, nGood],
         dBad, by simp [S5, mkWorld, decl5, decl4, nBad, nGood], ⟨rfl, rfl⟩⟩
    have hCoFFull : R.B.coord occFalse = some (.ind (R.ι.toHeadRen.apply ηF0') ⟨0, by decide⟩) :=
      R.hCoordMap occFalse (.ind ηF0' ⟨0, by decide⟩) hcoF'
    have hRowBad := R.hAgrees.declSound nBad dBad occBad
      (by simp [S5, mkWorld, decl5, decl4, nBad, nGood]) hResBadFull
    obtain ⟨rcB, _, tyB, _, _, hdenB, _, _, hdenCB, _⟩ := hRowBad
    obtain ⟨e_bad, _, hty_bad⟩ := hdenCB List.nil rfl
    have hTyEq : tyB = Expr.false (R.ι.toHeadRen.apply ηF0') :=
      exprDenotes_eFalse_eq rfl hResFalseFull hCoFFull hdenB
    subst hTyEq
    exact ⟨R.ι.toHeadRen.apply ηF0', e_bad, hCoFFull, by simpa [Expr.instL_param] using hty_bad⟩
  -- `PreModeledOn R.pre'` via black-box `preModeledOn_of_entriesCovered` (zero unfolding of `R`)
  have hResGoodFull : R.B.resolve nGood = some occGood :=
    (R.hResOcc nGood occGood).mpr
      ⟨by simp [S5, resOcc5], dGood, by simp [S5, mkWorld, decl5], ⟨rfl, rfl⟩⟩
  have hResGood' : R.B'.resolve nGood = some occGood :=
    (R.hResKeep nGood occGood).mpr ⟨hResGoodFull, hKeepGood⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, kG, ηG', hkG, hcoG'⟩ :=
    R.hPreBody nGood dGood eGoodVal (.inl ⟨rfl, rfl, rfl⟩) occGood hResGoodFull hKeepGood
  have hSupp' : PreModeledOn R.pre' :=
    preModeledOn_of_entriesCovered R fun {sig} η' n occ rc' hres hk hco hidx {ζ₁} {E₁} e q _ => by
      have hro := ((R.hResOcc n occ).mp ((R.hResKeep n occ).mp hres).1).1
      rcases witness_kept_cases hro hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hcoF'] at hco; cases hco
        have hsig : sig = .inductive False.sig := roleCoord_sig_eq_of_entryIndex hidx
        subst hsig
        cases e with
        | «inductive» I => exact Or.inl ⟨rfl, fun _ c => Fin.elim0 c, fun _ c => Fin.elim0 c⟩
      · rw [hcoG'] at hco; cases hco
        have hsig : sig = .const kG 0 := roleCoord_sig_eq_of_entryIndex hidx
        subst hsig
        rcases hkG with rfl | rfl <;> cases e <;> trivial
  obtain ⟨m', hCon', hNoFalseTy', hNoFalse', _, _⟩ :=
    footprint_relative_soundness_and_consistency witnessTrace witnessKeep witnessSeed'
      witness_preErasureClosed punitModel hSupp'
  have hTarget := footprint_target_entry_and_body witnessTrace witnessKeep witnessSeed'
    witness_preErasureClosed (th := nGood) (d := dGood) (occ := occGood)
    (by simp [S5, mkWorld, decl5]) hResGoodFull hKeepGood
  obtain ⟨_, _, _, _, T_good', e_good', _, _, _, _, hdenT', _, _, _, heTy', hPB⟩ := hTarget
  obtain ⟨_, _, T₂', v_good', hdenT2', hdenV', _, hvTy', hdenVFull, hvTyFull⟩ := hPB eGoodVal (.inl ⟨rfl, rfl, rfl⟩)
  have hTeq : T₂' = T_good' := exprDenotes_eGoodTy_unique rfl rfl hdenT2' hdenT'
  subst hTeq
  exact ⟨hDropSorry, hDropBad, hResSorryNone, hResBadNone, hFullInconsistent,
    ⟨m', ηF0', hcoF', hCon', hNoFalseTy', hNoFalse' ηF0'⟩,
    ⟨hResGood', T₂', v_good', e_good', hdenT2', hdenV', heTy', hvTy', hdenVFull, hvTyFull⟩⟩

end SorryAxWitness

#print axioms model_of_preModeledOn
#print axioms footprint_relative_soundness_and_consistency
#print axioms footprint_relative_soundness_from_empty
#print axioms SorryAxWitness.sorryAx_footprint_witness

end Layered.Check
