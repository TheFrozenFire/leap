import Layered.Check.QuoteInv
import Layered.Nbe.Motives
import Metalean.Builtin.Blocks
import Metalean.SetSemantics.Environment.Inductive.Constructor

/-!
# Stage-1 Operational Bridges for Inductive Admission (`B2-2`, `B3-Opt1`, and `Nat`/`Bool`)

Bridges physical Stage-1 `Derives` trees (where newly declared inductive formers `S_new` have
`Kind::Inductive` with undeclared constructors, and constructor checks run in `W` with mixed
earlier recursive fields) to `rekindWorld` (`Kind::Axiom` for `famAxEnv`) and to the predecessor
world `(W₀, Δ₀)` (for `E₀`-level `InductiveBlockWF`, `SetSmall`, and `NestedSupported₀` obligations),
with zero edits to `kernel/src/`, `Metalean/`, or `Layered/Nbe/{Judgments,Motives,Sound/*}.lean`:

1. **B2-2 (`derives_rekind_stage1`):** `rekindWorld S_new W` re-kinds every `n ∈ S_new` to `.Axiom`,
   and `retagVal S_new` erases ONLY `.const n us .Inductive ↦ .const n us .Opaque` on `n ∈ S_new`.
   Under `Stage1World W S_new` (no constructors of `S_new` are declared yet), every Stage-1
   `Derives W Δ f` replays in `rekindWorld S_new W` (with `.projProp .full (.neutral (.const n _ _) _) _`
   gated on `S_new n = false`).
2. **B3-Opt1 (`derives_strengthen_stage1`):** Under `WorldSubClosed W₀ W S_new`, `KnownClean W₀ S_new`,
   and `LocalsSubClosed W₀ S_new F_ok Δ₀ Δ`, any `Derives W Δ f` on clean inputs produces clean outputs
   and replays verbatim as `Derives W₀ Δ₀ f` — simultaneously dropping `S_new` from `W → W₀` and
   earlier recursive fields from `Δ.locals → Δ₀.locals`.
3. **Sub-derivation extractors** (`derives_inferFull_pi_inv`, `derives_inferFull_app_inv`,
   `derives_inferFull_let_inv`) for extracting `hrecTele`, `htgt`, and `SetRegular` indices from
   `minor_premise` and `check_ctor`.
4. **Direct `Nat` / `Bool` self-declaration witnesses** (`nat_inductiveBlockWF`, `nat_setSmall`,
   `bool_inductiveBlockWF`, `bool_setSmall`), bypassing Stage-1 `WorldAgreesC.reservedBuiltins`
   when `Nat` or `Bool` itself is being declared.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. Re-kinded World (`rekindWorld`) and Tag Erasure (`retagVal`) -/

/-- Re-kind every newly declared former `n ∈ S_new` to `.Axiom`, leaving all other rows intact. -/
def rekindDecl (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) : DeclInfo :=
  if S_new n then { d with kind := .Axiom } else d

/-- Stage-1 family-axiom physical world: identical to `W` except `n ∈ S_new` have `kind := .Axiom`. -/
def rekindWorld (S_new : Std.U32 → Bool) (W : World) : World :=
  { W with decl := fun n => (W.decl n).map (rekindDecl S_new n) }

/-- Erase `.Inductive ↦ .Opaque` on `n ∈ S_new`, leaving all other classes untouched. -/
def retagClass (S_new : Std.U32 → Bool) (n : Std.U32) : nbe.Class → nbe.Class
  | .Inductive => if S_new n then .Opaque else .Inductive
  | c => c

mutual
def retagHead (S_new : Std.U32 → Bool) : CHead → CHead
  | .rigid k ty => .rigid k (retagVal S_new ty)
  | .loc id i ty val => .loc id i (retagVal S_new ty) val
  | .const n us c => .const n us (retagClass S_new n c)
  | .proj o f r => .proj o f (retagVal S_new r)

def retagVal (S_new : Std.U32 → Bool) : CVal → CVal
  | .neutral h args => .neutral (retagHead S_new h) (retagSpine S_new args)
  | .lam d σ b => .lam d (retagEnv S_new σ) b
  | .pi d σ b => .pi d (retagEnv S_new σ) b
  | .lamType d σ b => .lamType (retagVal S_new d) (retagEnv S_new σ) b
  | .sort u => .sort u
  | .nat k => .nat k
  | .str e => .str e
  | .unused => .unused

def retagSpine (S_new : Std.U32 → Bool) : List CVal → List CVal
  | [] => []
  | a :: rest => retagVal S_new a :: retagSpine S_new rest

def retagEnv (S_new : Std.U32 → Bool) : CEnv → CEnv
  | .mk s cs => .mk s (retagCells S_new cs)

def retagCells (S_new : Std.U32 → Bool) : List (Option CVal) → List (Option CVal)
  | [] => []
  | none :: cs => none :: retagCells S_new cs
  | some a :: cs => some (retagVal S_new a) :: retagCells S_new cs
end

def retagLocal (S_new : Std.U32 → Bool) (l : LocalCode) : LocalCode :=
  { l with ty := retagVal S_new l.ty }

def retagLocals (S_new : Std.U32 → Bool) (L : Nat → Option LocalCode) : Nat → Option LocalCode :=
  fun lid => (L lid).map (retagLocal S_new)

def retagLocalTable (S_new : Std.U32 → Bool) (T : LocalTable) : LocalTable :=
  fun c => retagLocals S_new (T c)

def retagCtx (S_new : Std.U32 → Bool) (Δ : Ctx) : Ctx :=
  { Δ with locals := retagLocals S_new Δ.locals }

def retagForm (S_new : Std.U32 → Bool) : Form → Form
  | .eval σ e v => .eval (retagEnv S_new σ) e (retagVal S_new v)
  | .apply f a r => .apply (retagVal S_new f) (retagVal S_new a) (retagVal S_new r)
  | .applySpine f args r => .applySpine (retagVal S_new f) (retagSpine S_new args) (retagVal S_new r)
  | .project s n i r => .project (retagVal S_new s) n i (retagVal S_new r)
  | .strList ch cs r => .strList ch cs (retagVal S_new r)
  | .strCtor s r => .strCtor (retagVal S_new s) (retagVal S_new r)
  | .stringType g s τ => .stringType g (retagVal S_new s) (retagVal S_new τ)
  | .asNat v k => .asNat (retagVal S_new v) k
  | .whnf v r => .whnf (retagVal S_new v) (retagVal S_new r)
  | .step v r => .step (retagVal S_new v) (retagVal S_new r)
  | .iotaK k ind np m m' => .iotaK k ind np (retagVal S_new m) (retagVal S_new m')
  | .iotaEta ind m m' => .iotaEta ind (retagVal S_new m) (retagVal S_new m')
  | .iotaLit m m' => .iotaLit (retagVal S_new m) (retagVal S_new m')
  | .iotaCheck k mk n us pre m => .iotaCheck k mk n us (retagSpine S_new pre) (retagVal S_new m)
  | .quotCheck n us pre m => .quotCheck n us (retagSpine S_new pre) (retagVal S_new m)
  | .kCtor ind np m c => .kCtor ind np (retagVal S_new m) (retagVal S_new c)
  | .structEta ind m r => .structEta ind (retagVal S_new m) (retagVal S_new r)
  | .etaProp ty ind us targs p => .etaProp (retagVal S_new ty) ind us (retagSpine S_new targs) p
  | .etaFields m ind f fs acc r => .etaFields (retagVal S_new m) ind f fs (retagVal S_new acc) (retagVal S_new r)
  | .proofOnly ind us targs => .proofOnly ind us (retagSpine S_new targs)
  | .fieldsProofs T => .fieldsProofs (retagVal S_new T)
  | .instMany T args R => .instMany (retagVal S_new T) (retagSpine S_new args) (retagVal S_new R)
  | .majorPremise n us pre D => .majorPremise n us (retagSpine S_new pre) (retagVal S_new D)
  | .sameFamily a e => .sameFamily (retagVal S_new a) (retagVal S_new e)
  | .convArgs xs ys => .convArgs (retagSpine S_new xs) (retagSpine S_new ys)
  | .conv x y => .conv (retagVal S_new x) (retagVal S_new y)
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx =>
      .bodiesTyped d₁ (retagEnv S_new σ₁) b₁ d₂ (retagEnv S_new σ₂) b₂ k (retagVal S_new dx)
  | .cong x y => .cong (retagVal S_new x) (retagVal S_new y)
  | .congBody x y => .congBody (retagVal S_new x) (retagVal S_new y)
  | .congArgs xs ys => .congArgs (retagSpine S_new xs) (retagSpine S_new ys)
  | .spines h xs ys => .spines (retagHead S_new h) (retagSpine S_new xs) (retagSpine S_new ys)
  | .sigArg n k => .sigArg n k
  | .teleArg T j k => .teleArg (retagVal S_new T) j k
  | .etaConv x y => .etaConv (retagVal S_new x) (retagVal S_new y)
  | .etaConvFields x ind f args => .etaConvFields (retagVal S_new x) ind f (retagSpine S_new args)
  | .dom v D => .dom (retagVal S_new v) (retagVal S_new D)
  | .constType n us T => .constType n us (retagVal S_new T)
  | .headTy g h τ => .headTy g (retagHead S_new h) (retagVal S_new τ)
  | .infer g σ e τ => .infer g (retagEnv S_new σ) e (retagVal S_new τ)
  | .vtype g v τ => .vtype g (retagVal S_new v) (retagVal S_new τ)
  | .inst p a τ => .inst (retagVal S_new p) (retagVal S_new a) (retagVal S_new τ)
  | .spine g c T args τ => .spine g (retagVal S_new c) (retagVal S_new T) (retagSpine S_new args) (retagVal S_new τ)
  | .level T u => .level (retagVal S_new T) u
  | .isProp T b => .isProp (retagVal S_new T) b
  | .propGuard p D => .propGuard p (retagVal S_new D)
  | .projProp g st p => .projProp g (retagVal S_new st) p
  | .projType g s st n i τ => .projType g (retagVal S_new s) (retagVal S_new st) n i (retagVal S_new τ)
  | .projFields s n p f i T R => .projFields (retagVal S_new s) n p f i (retagVal S_new T) (retagVal S_new R)
  | .checkValue a σ v t => .checkValue a (retagEnv S_new σ) v t

/-! #### Algebraic and structural lemmas for `rekindWorld` and `retag*` -/

@[simp] theorem rekindWorld_node (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).node = W.node := rfl
@[simp] theorem rekindWorld_srcLevel (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).srcLevel = W.srcLevel := rfl
@[simp] theorem rekindWorld_level (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).level = W.level := rfl
@[simp] theorem rekindWorld_known (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).known = W.known := rfl
@[simp] theorem rekindWorld_natOp (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).natOp = W.natOp := rfl
@[simp] theorem rekindWorld_authorized (S_new : Std.U32 → Bool) (W : World) :
    (rekindWorld S_new W).authorized = W.authorized := rfl

@[simp] theorem rekindDecl_params (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).params = d.params := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_ty (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).ty = d.ty := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_unsafe (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).unsafe_ = d.unsafe_ := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_partial (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).partial_ = d.partial_ := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_safe (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).Safe ↔ d.Safe := by
  simp [DeclInfo.Safe, rekindDecl_unsafe, rekindDecl_partial]

theorem rekindWorld_decl_false {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} (h : S_new n = false) :
    (rekindWorld S_new W).decl n = W.decl n := by
  simp only [rekindWorld]
  cases hd : W.decl n <;> simp [rekindDecl, h]

theorem rekindWorld_cls_false {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} (h : S_new n = false) :
    (rekindWorld S_new W).cls n = W.cls n := by
  simp [World.cls, rekindWorld_decl_false h]

theorem rekindWorld_cls_true {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} (h : S_new n = true) :
    (rekindWorld S_new W).cls n = .Opaque := by
  simp only [World.cls, rekindWorld]
  cases hd : W.decl n <;> simp [classOf, rekindDecl, h]

@[simp] theorem rekindWorld_args (S_new : Std.U32 → Bool) (W : World) (us : expr_ast.universe_args.UniverseArgs) :
    (rekindWorld S_new W).args us = W.args us := rfl
@[simp] theorem rekindWorld_schemaDomain (S_new : Std.U32 → Bool) (W : World) (e u : Std.U32) :
    (rekindWorld S_new W).SchemaDomain e u = W.SchemaDomain e u := rfl
@[simp] theorem rekindWorld_schemaListType (S_new : Std.U32 → Bool) (W : World) (l e u : Std.U32) (i : Nat) :
    (rekindWorld S_new W).SchemaListType l e u i = W.SchemaListType l e u i := rfl

theorem rekindWorld_decl_isSome {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} :
    ((rekindWorld S_new W).decl n).isSome = (W.decl n).isSome := by
  simp [rekindWorld]

theorem rekindWorld_known_iff {S_new : Std.U32 → Bool} {W : World} {k : Option Std.U32} {n : Std.U32} :
    (rekindWorld S_new W).Known k n ↔ W.Known k n := by
  simp [World.Known, rekindWorld_decl_isSome]

theorem rekindWorld_reservedSafe_iff {S_new : Std.U32 → Bool} {W : World} {k : Option Std.U32} {n : Std.U32} :
    (rekindWorld S_new W).ReservedSafe k n ↔ W.ReservedSafe k n := by
  constructor
  · rintro ⟨hk, d', hd', hs⟩
    simp only [rekindWorld, Option.map_eq_some_iff] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    exact ⟨hk, d, hd, (rekindDecl_safe S_new n d).mp hs⟩
  · rintro ⟨hk, d, hd, hs⟩
    exact ⟨hk, rekindDecl S_new n d, by simp [rekindWorld, hd], (rekindDecl_safe S_new n d).mpr hs⟩

theorem rekindWorld_levelUsesOnly_iff {S_new : Std.U32 → Bool} {W : World} {l : Std.U32} {ps : List Std.U32} :
    (rekindWorld S_new W).LevelUsesOnly l ps ↔ W.LevelUsesOnly l ps := by
  constructor
  · intro h; induction h with
    | zero h1 => exact .zero h1
    | param h1 h2 => exact .param h1 h2
    | succ h1 _ ih => exact .succ h1 ih
    | max h1 _ _ ih1 ih2 => exact .max h1 ih1 ih2
    | imax h1 _ _ ih1 ih2 => exact .imax h1 ih1 ih2
  · intro h; induction h with
    | zero h1 => exact .zero h1
    | param h1 h2 => exact .param h1 h2
    | succ h1 _ ih => exact .succ h1 ih
    | max h1 _ _ ih1 ih2 => exact .max h1 ih1 ih2
    | imax h1 _ _ ih1 ih2 => exact .imax h1 ih1 ih2

theorem rekindWorld_stringTypeSchema_of {S_new : Std.U32 → Bool} {W : World} {e : Std.U32}
    (h : W.StringTypeSchema e) : (rekindWorld S_new W).StringTypeSchema e := by
  rcases h with ⟨hstr, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    h1, hd1, hs1, h2, hd2, hs2, h3, hd3, hs3, h4, hd4, hs4, h5, hd5, hs5,
    h6, hd6, hs6, h7, hd7, hs7, h8, hd8, hs8, h9, hd9, hs9, h10, hd10, hs10,
    s1, s2, s3, s4, s5, s6, s7⟩
  refine ⟨hstr, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    rekindDecl S_new nStr dStr, rekindDecl S_new nOfList dOfList,
    rekindDecl S_new nChar dChar, rekindDecl S_new nOfNat dOfNat,
    rekindDecl S_new nList dList, rekindDecl S_new nNil dNil,
    rekindDecl S_new nCons dCons, rekindDecl S_new nNat dNat,
    rekindDecl S_new nZero dZero, rekindDecl S_new nSucc dSucc, ?_⟩
  refine ⟨h1, by simp [rekindWorld, hd1], by simpa using hs1,
    h2, by simp [rekindWorld, hd2], by simpa using hs2,
    h3, by simp [rekindWorld, hd3], by simpa using hs3,
    h4, by simp [rekindWorld, hd4], by simpa using hs4,
    h5, by simp [rekindWorld, hd5], by simpa using hs5,
    h6, by simp [rekindWorld, hd6], by simpa using hs6,
    h7, by simp [rekindWorld, hd7], by simpa using hs7,
    h8, by simp [rekindWorld, hd8], by simpa using hs8,
    h9, by simp [rekindWorld, hd9], by simpa using hs9,
    h10, by simp [rekindWorld, hd10], by simpa using hs10, ?_⟩
  refine ⟨by simpa [World.SchemaTypeOne] using s1, by simpa using s2,
    by simpa [World.SchemaTypeOne] using s3, by simpa using s4,
    by simpa using s5, by simpa using s6, by simpa using s7⟩

theorem retagSpine_eq_map (S_new : Std.U32 → Bool) (xs : List CVal) :
    retagSpine S_new xs = xs.map (retagVal S_new) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [retagSpine, ih]

theorem retagCells_eq_map (S_new : Std.U32 → Bool) (cs : List (Option CVal)) :
    retagCells S_new cs = cs.map (Option.map (retagVal S_new)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [retagCells, ih]

@[simp] theorem retagSpine_length (S_new : Std.U32 → Bool) (xs : List CVal) :
    (retagSpine S_new xs).length = xs.length := by
  rw [retagSpine_eq_map, List.length_map]

@[simp] theorem retagSpine_append (S_new : Std.U32 → Bool) (xs ys : List CVal) :
    retagSpine S_new (xs ++ ys) = retagSpine S_new xs ++ retagSpine S_new ys := by
  simp [retagSpine_eq_map]

@[simp] theorem retagSpine_take (S_new : Std.U32 → Bool) (n : Nat) (xs : List CVal) :
    retagSpine S_new (xs.take n) = (retagSpine S_new xs).take n := by
  simp [retagSpine_eq_map]

@[simp] theorem retagSpine_drop (S_new : Std.U32 → Bool) (n : Nat) (xs : List CVal) :
    retagSpine S_new (xs.drop n) = (retagSpine S_new xs).drop n := by
  simp [retagSpine_eq_map]

@[simp] theorem retagSpine_getElem? (S_new : Std.U32 → Bool) (xs : List CVal) (i : Nat) :
    (retagSpine S_new xs)[i]? = xs[i]?.map (retagVal S_new) := by
  simp [retagSpine_eq_map]

@[simp] theorem retagEnv_substOpt (S_new : Std.U32 → Bool) (σ : CEnv) :
    (retagEnv S_new σ).substOpt = σ.substOpt := by cases σ; rfl
@[simp] theorem retagEnv_subst (S_new : Std.U32 → Bool) (σ : CEnv) :
    (retagEnv S_new σ).subst = σ.subst := by cases σ; rfl
@[simp] theorem retagEnv_noSubst (S_new : Std.U32 → Bool) (σ : CEnv) :
    (retagEnv S_new σ).noSubst = σ.noSubst := by cases σ; rfl
@[simp] theorem retagEnv_empty (S_new : Std.U32 → Bool) :
    retagEnv S_new CEnv.empty = CEnv.empty := rfl
@[simp] theorem retagEnv_push (S_new : Std.U32 → Bool) (σ : CEnv) (a : CVal) :
    retagEnv S_new (σ.push a) = (retagEnv S_new σ).push (retagVal S_new a) := by
  cases σ; rfl
@[simp] theorem retagEnv_cell (S_new : Std.U32 → Bool) (σ : CEnv) (i : Nat) :
    (retagEnv S_new σ).cell i = (σ.cell i).map (retagVal S_new) := by
  cases σ with | mk s cs =>
  simp only [retagEnv, CEnv.cell, CEnv.cells, retagCells_eq_map, List.getElem?_map]
  cases cs[i]? with
  | none => rfl
  | some oc => cases oc <;> rfl
@[simp] theorem retagVal_rigidVar (S_new : Std.U32 → Bool) (k : Nat) (d : CVal) :
    retagVal S_new (.rigidVar k d) = .rigidVar k (retagVal S_new d) := rfl
@[simp] theorem retagHead_bare (S_new : Std.U32 → Bool) (h : CHead) :
    retagVal S_new h.bare = (retagHead S_new h).bare := rfl
@[simp] theorem retagVal_snocApp (S_new : Std.U32 → Bool) (v a : CVal) :
    retagVal S_new (v.snocApp a) = (retagVal S_new v).snocApp (retagVal S_new a) := by
  cases v <;> simp [CVal.snocApp, retagVal, retagSpine_eq_map]
@[simp] theorem retagLocal_code (S_new : Std.U32 → Bool) (l : LocalCode) (lid : Nat) :
    retagVal S_new (l.code lid) = (retagLocal S_new l).code lid := rfl
@[simp] theorem retagCtx_rescope (S_new : Std.U32 → Bool) (Δ : Ctx) (ps : List Std.U32) (sc : Nat) (u p : Bool) :
    retagCtx S_new (Δ.rescope ps sc u p) = (retagCtx S_new Δ).rescope ps sc u p := rfl
@[simp] theorem retagCtx_params (S_new : Std.U32 → Bool) (Δ : Ctx) : (retagCtx S_new Δ).params = Δ.params := rfl
@[simp] theorem retagCtx_unsafe (S_new : Std.U32 → Bool) (Δ : Ctx) : (retagCtx S_new Δ).unsafe_ = Δ.unsafe_ := rfl
@[simp] theorem retagCtx_allows (S_new : Std.U32 → Bool) (Δ : Ctx) (u : Lvl) :
    (retagCtx S_new Δ).Allows u ↔ Δ.Allows u := Iff.rfl

theorem retagEnv_isRoot {S_new : Std.U32 → Bool} {σ : CEnv} {ps : List Std.U32} {us : List Lvl}
    (h : σ.IsRoot ps us) : (retagEnv S_new σ).IsRoot ps us := by
  cases σ with | mk s cs =>
  rcases h with ⟨hcs, hsub⟩
  dsimp [CEnv.cells] at hcs
  subst hcs
  exact ⟨rfl, hsub⟩

theorem retagEnv_restricts {S_new : Std.U32 → Bool} {σ' σ : CEnv} (h : σ'.Restricts σ) :
    (retagEnv S_new σ').Restricts (retagEnv S_new σ) := by
  refine ⟨by simpa using h.1, fun i a ha => ?_⟩
  rw [retagEnv_cell, Option.map_eq_some_iff] at ha
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  rw [retagEnv_cell, h.2 i a₀ ha₀]; rfl

theorem avoids_world_eq {W₁ W₂ : World} (hn : W₁.node = W₂.node) {e : Std.U32} {i : Nat} :
    Avoids W₁ e i ↔ Avoids W₂ e i := by
  constructor
  · intro h; induction h with
    | bound h1 h2 => exact .bound (hn ▸ h1) h2
    | free h1 => exact .free (hn ▸ h1)
    | sort h1 => exact .sort (hn ▸ h1)
    | const h1 => exact .const (hn ▸ h1)
    | nat h1 => exact .nat (hn ▸ h1)
    | str h1 => exact .str (hn ▸ h1)
    | app h1 _ _ ih1 ih2 => exact .app (hn ▸ h1) ih1 ih2
    | lam h1 _ _ ih1 ih2 => exact .lam (hn ▸ h1) ih1 ih2
    | pi h1 _ _ ih1 ih2 => exact .pi (hn ▸ h1) ih1 ih2
    | letE h1 _ _ _ ih1 ih2 ih3 => exact .letE (hn ▸ h1) ih1 ih2 ih3
    | proj h1 _ ih => exact .proj (hn ▸ h1) ih
  · intro h; induction h with
    | bound h1 h2 => exact .bound (hn.symm ▸ h1) h2
    | free h1 => exact .free (hn.symm ▸ h1)
    | sort h1 => exact .sort (hn.symm ▸ h1)
    | const h1 => exact .const (hn.symm ▸ h1)
    | nat h1 => exact .nat (hn.symm ▸ h1)
    | str h1 => exact .str (hn.symm ▸ h1)
    | app h1 _ _ ih1 ih2 => exact .app (hn.symm ▸ h1) ih1 ih2
    | lam h1 _ _ ih1 ih2 => exact .lam (hn.symm ▸ h1) ih1 ih2
    | pi h1 _ _ ih1 ih2 => exact .pi (hn.symm ▸ h1) ih1 ih2
    | letE h1 _ _ _ ih1 ih2 ih3 => exact .letE (hn.symm ▸ h1) ih1 ih2 ih3
    | proj h1 _ ih => exact .proj (hn.symm ▸ h1) ih

theorem lamsTo_world_eq {W₁ W₂ : World} (hn : W₁.node = W₂.node) {e r : Std.U32} {k : Nat} :
    LamsTo W₁ e k r ↔ LamsTo W₂ e k r := by
  constructor
  · intro h; induction h with
    | zero => exact .zero
    | succ h1 _ ih => exact .succ (hn ▸ h1) ih
  · intro h; induction h with
    | zero => exact .zero
    | succ h1 _ ih => exact .succ (hn.symm ▸ h1) ih

theorem pisTo_world_eq {W₁ W₂ : World} (hn : W₁.node = W₂.node) {e r : Std.U32} {k : Nat} :
    PisTo W₁ e k r ↔ PisTo W₂ e k r := by
  constructor
  · intro h; induction h with
    | zero => exact .zero
    | succ h1 _ ih => exact .succ (hn ▸ h1) ih
  · intro h; induction h with
    | zero => exact .zero
    | succ h1 _ ih => exact .succ (hn.symm ▸ h1) ih

@[simp] theorem lvl_under_retag (S_new : Std.U32 → Bool) (u : Lvl) (σ : CEnv) :
    u.under (retagEnv S_new σ) = u.under σ := by
  funext φ; simp [Lvl.under]

theorem avoids_rekind_iff {S_new : Std.U32 → Bool} {W : World} {e : Std.U32} {i : Nat} :
    Avoids (rekindWorld S_new W) e i ↔ Avoids W e i :=
  avoids_world_eq (W₁ := rekindWorld S_new W) (W₂ := W) rfl

theorem agree_retag {S_new : Std.U32 → Bool} {W : World} {e : Std.U32} {σ σ' : CEnv}
    (h : Agree W e σ σ') : Agree (rekindWorld S_new W) e (retagEnv S_new σ) (retagEnv S_new σ') :=
  ⟨by simpa using h.1, fun i hna => by
    rw [retagEnv_cell, retagEnv_cell, h.2 i (fun ha => hna (avoids_rekind_iff.mpr ha))]⟩

theorem piAvoids_retag {S_new : Std.U32 → Bool} {W : World} {v : CVal} (h : PiAvoids W v) :
    PiAvoids (rekindWorld S_new W) (retagVal S_new v) := by
  cases v <;> simp [PiAvoids, retagVal] at h ⊢
  all_goals exact avoids_rekind_iff.mpr h

theorem sameClosure_retag {S_new : Std.U32 → Bool} {W : World} {x y : CVal} (h : SameClosure W x y) :
    SameClosure (rekindWorld S_new W) (retagVal S_new x) (retagVal S_new y) := by
  cases x <;> cases y <;> simp [SameClosure, retagVal] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl, h1, h2, h3⟩
    exact ⟨rfl, rfl,
      fun i hna => by rw [h1 i (fun ha => hna (avoids_rekind_iff.mpr ha))],
      fun i hna => by rw [h2 i (fun ha => hna (avoids_rekind_iff.mpr ha))], h3⟩

theorem isPi_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsPi (retagVal S_new v) ↔ IsPi v := by
  cases v <;> simp [IsPi, retagVal]
theorem isLam_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsLam (retagVal S_new v) ↔ IsLam v := by
  cases v <;> simp [IsLam, retagVal]
theorem isTypeV_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsTypeV (retagVal S_new v) ↔ IsTypeV v := by
  cases v <;> simp [IsTypeV, retagVal]
theorem isTypeOrLit_retag_iff (S_new : Std.U32 → Bool) (v : CVal) :
    IsTypeOrLit (retagVal S_new v) ↔ IsTypeOrLit v := by
  cases v <;> simp [IsTypeOrLit, retagVal]
theorem isCtorV_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsCtorV (retagVal S_new v) ↔ IsCtorV v := by
  cases v with
  | neutral h args =>
    cases h with
    | const n us c =>
      cases c with
      | Inductive => cases hs : S_new n <;> simp [IsCtorV, retagVal, retagHead, retagClass, hs]
      | _ => simp [IsCtorV, retagVal, retagHead, retagClass]
    | _ => simp [IsCtorV, retagVal, retagHead]
  | _ => simp [IsCtorV, retagVal]

theorem etaGrade_retag {S_new : Std.U32 → Bool} {m : CVal} {g : Grade} (h : m.EtaGrade g) :
    (retagVal S_new m).EtaGrade g := by
  rcases h with ⟨hd, args, rfl, rfl⟩
  refine ⟨retagHead S_new hd, retagSpine S_new args, rfl, ?_⟩
  cases hd <;> rfl

mutual
theorem retagVal_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ v : CVal, v.Below k → (retagVal S_new v).Below k
  | .neutral h args, .neutral hh ha =>
      .neutral (retagHead_below S_new k h hh) (retagSpine_below S_new k args ha)
  | .lam _ σ _, .lam hσ => .lam (retagEnv_below S_new k σ hσ)
  | .pi _ σ _, .pi hσ => .pi (retagEnv_below S_new k σ hσ)
  | .lamType d σ _, .lamType hd hσ =>
      .lamType (retagVal_below S_new k d hd) (retagEnv_below S_new k σ hσ)
  | .sort _, .sort => .sort
  | .nat _, .nat => .nat
  | .str _, .str => .str
  | .unused, .unused => .unused

theorem retagHead_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ h : CHead, h.Below k → (retagHead S_new h).Below k
  | .rigid _ ty, .rigid hlt hty => .rigid hlt (retagVal_below S_new k ty hty)
  | .loc _ _ ty _, .loc hty => .loc (retagVal_below S_new k ty hty)
  | .const _ _ _, .const => .const
  | .proj _ _ recv, .proj hr => .proj (retagVal_below S_new k recv hr)

theorem retagSpine_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ xs : List CVal, (∀ a ∈ xs, a.Below k) → ∀ a ∈ retagSpine S_new xs, a.Below k
  | [], _, _, h => by cases h
  | x :: xs, hx, a, ha => by
    simp only [retagSpine, List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact retagVal_below S_new k x (hx x (List.mem_cons_self ..))
    · exact retagSpine_below S_new k xs (fun b hb => hx b (List.mem_cons_of_mem _ hb)) a hmem

theorem retagEnv_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ σ : CEnv, σ.Below k → (retagEnv S_new σ).Below k
  | .mk _ cs, .mk hcs => .mk (retagCells_below S_new k cs hcs)

theorem retagCells_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ cs : List (Option CVal), (∀ a, some a ∈ cs → a.Below k) →
      ∀ a, some a ∈ retagCells S_new cs → a.Below k
  | [], _, _, h => by cases h
  | none :: cs, hcs, a, ha => by
    simp only [retagCells, List.mem_cons, reduceCtorEq, false_or] at ha
    exact retagCells_below S_new k cs (fun b hb => hcs b (List.mem_cons_of_mem _ hb)) a ha
  | some x :: cs, hcs, a, ha => by
    simp only [retagCells, List.mem_cons, Option.some.injEq] at ha
    rcases ha with rfl | hmem
    · exact retagVal_below S_new k x (hcs x (List.mem_cons_self ..))
    · exact retagCells_below S_new k cs (fun b hb => hcs b (List.mem_cons_of_mem _ hb)) a hmem
end

/- `retagVal` preserves all declaration names (`CValNames`, `CHeadNames`, `CEnvNames`). -/
mutual
theorem retagHead_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (h : CHead) (c : Std.U32), CHeadNames node (retagHead S_new h) c ↔ CHeadNames node h c
  | .rigid _ ty, c => ⟨fun h => by cases h with | rigid h1 => exact .rigid ((retagVal_names_iff node S_new ty c).mp h1),
      fun h => by cases h with | rigid h1 => exact .rigid ((retagVal_names_iff node S_new ty c).mpr h1)⟩
  | .loc _ _ ty _, c =>
      ⟨fun h => by cases h with
        | locTy h1 => exact .locTy ((retagVal_names_iff node S_new ty c).mp h1)
        | locVal h1 => exact .locVal h1,
       fun h => by cases h with
        | locTy h1 => exact .locTy ((retagVal_names_iff node S_new ty c).mpr h1)
        | locVal h1 => exact .locVal h1⟩
  | .const _ _ _, _ => ⟨fun h => by cases h; exact .const, fun h => by cases h; exact .const⟩
  | .proj _ _ recv, c =>
      ⟨fun h => by cases h with
        | projOwner => exact .projOwner
        | projRecv h1 => exact .projRecv ((retagVal_names_iff node S_new recv c).mp h1),
       fun h => by cases h with
        | projOwner => exact .projOwner
        | projRecv h1 => exact .projRecv ((retagVal_names_iff node S_new recv c).mpr h1)⟩

theorem retagVal_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (v : CVal) (c : Std.U32), CValNames node (retagVal S_new v) c ↔ CValNames node v c
  | .neutral h args, c =>
      ⟨fun hv => by cases hv with
        | neuHead h1 => exact .neuHead ((retagHead_names_iff node S_new h c).mp h1)
        | neuSpine hm h1 =>
          obtain ⟨a, ha, haN⟩ := (retagSpine_names_iff node S_new args c).mp ⟨_, hm, h1⟩
          exact .neuSpine ha haN,
       fun hv => by cases hv with
        | neuHead h1 => exact .neuHead ((retagHead_names_iff node S_new h c).mpr h1)
        | neuSpine hm h1 =>
          obtain ⟨a, ha, haN⟩ := (retagSpine_names_iff node S_new args c).mpr ⟨_, hm, h1⟩
          exact .neuSpine ha haN⟩
  | .lam _ σ _, c =>
      ⟨fun hv => by cases hv with
        | lamDom h1 => exact .lamDom h1
        | lamBody h1 => exact .lamBody h1
        | lamEnv h1 => exact .lamEnv ((retagEnv_names_iff node S_new σ c).mp h1),
       fun hv => by cases hv with
        | lamDom h1 => exact .lamDom h1
        | lamBody h1 => exact .lamBody h1
        | lamEnv h1 => exact .lamEnv ((retagEnv_names_iff node S_new σ c).mpr h1)⟩
  | .pi _ σ _, c =>
      ⟨fun hv => by cases hv with
        | piDom h1 => exact .piDom h1
        | piBody h1 => exact .piBody h1
        | piEnv h1 => exact .piEnv ((retagEnv_names_iff node S_new σ c).mp h1),
       fun hv => by cases hv with
        | piDom h1 => exact .piDom h1
        | piBody h1 => exact .piBody h1
        | piEnv h1 => exact .piEnv ((retagEnv_names_iff node S_new σ c).mpr h1)⟩
  | .lamType d σ _, c =>
      ⟨fun hv => by cases hv with
        | lamTypeDom h1 => exact .lamTypeDom ((retagVal_names_iff node S_new d c).mp h1)
        | lamTypeBody h1 => exact .lamTypeBody h1
        | lamTypeEnv h1 => exact .lamTypeEnv ((retagEnv_names_iff node S_new σ c).mp h1),
       fun hv => by cases hv with
        | lamTypeDom h1 => exact .lamTypeDom ((retagVal_names_iff node S_new d c).mpr h1)
        | lamTypeBody h1 => exact .lamTypeBody h1
        | lamTypeEnv h1 => exact .lamTypeEnv ((retagEnv_names_iff node S_new σ c).mpr h1)⟩
  | .sort _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .nat _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .str _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .unused, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)

theorem retagSpine_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (xs : List CVal) (c : Std.U32), CValListNames node (retagSpine S_new xs) c ↔ CValListNames node xs c
  | [], _ => Iff.intro (fun ⟨_, h, _⟩ => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | x :: xs, c =>
      ⟨fun ⟨v, hv, hvN⟩ => by
        simp only [retagSpine, List.mem_cons] at hv
        rcases hv with rfl | hmem
        · exact ⟨x, List.mem_cons_self .., (retagVal_names_iff node S_new x c).mp hvN⟩
        · obtain ⟨a, ha, haN⟩ := (retagSpine_names_iff node S_new xs c).mp ⟨v, hmem, hvN⟩
          exact ⟨a, List.mem_cons_of_mem _ ha, haN⟩,
       fun ⟨v, hv, hvN⟩ => by
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hmem
        · exact ⟨retagVal S_new v, List.mem_cons_self .., (retagVal_names_iff node S_new v c).mpr hvN⟩
        · obtain ⟨a, ha, haN⟩ := (retagSpine_names_iff node S_new xs c).mpr ⟨v, hmem, hvN⟩
          exact ⟨a, List.mem_cons_of_mem _ ha, haN⟩⟩

theorem retagEnv_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (σ : CEnv) (c : Std.U32), CEnvNames node (retagEnv S_new σ) c ↔ CEnvNames node σ c
  | .mk _ cs, c =>
      ⟨fun h => by cases h with
        | cell hm hN =>
          obtain ⟨a, ha, haN⟩ := (retagCells_names_iff node S_new cs c).mp ⟨_, hm, hN⟩
          exact .cell ha haN,
       fun h => by cases h with
        | cell hm hN =>
          obtain ⟨a, ha, haN⟩ := (retagCells_names_iff node S_new cs c).mpr ⟨_, hm, hN⟩
          exact .cell ha haN⟩

theorem retagCells_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (cs : List (Option CVal)) (c : Std.U32),
      (∃ a, some a ∈ retagCells S_new cs ∧ CValNames node a c) ↔
      (∃ a, some a ∈ cs ∧ CValNames node a c)
  | [], _ => Iff.intro (fun ⟨_, h, _⟩ => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | none :: cs, c =>
      ⟨fun ⟨a, ha, haN⟩ => by
        simp only [retagCells, List.mem_cons, reduceCtorEq, false_or] at ha
        obtain ⟨b, hb, hbN⟩ := (retagCells_names_iff node S_new cs c).mp ⟨a, ha, haN⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩,
       fun ⟨a, ha, haN⟩ => by
        simp only [List.mem_cons, reduceCtorEq, false_or] at ha
        obtain ⟨b, hb, hbN⟩ := (retagCells_names_iff node S_new cs c).mpr ⟨a, ha, haN⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩⟩
  | some x :: cs, c =>
      ⟨fun ⟨a, ha, haN⟩ => by
        simp only [retagCells, List.mem_cons, Option.some.injEq] at ha
        rcases ha with rfl | hmem
        · exact ⟨x, List.mem_cons_self .., (retagVal_names_iff node S_new x c).mp haN⟩
        · obtain ⟨b, hb, hbN⟩ := (retagCells_names_iff node S_new cs c).mp ⟨a, hmem, haN⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩,
       fun ⟨a, ha, haN⟩ => by
        simp only [List.mem_cons, Option.some.injEq] at ha
        rcases ha with rfl | hmem
        · exact ⟨retagVal S_new a, List.mem_cons_self .., (retagVal_names_iff node S_new a c).mpr haN⟩
        · obtain ⟨b, hb, hbN⟩ := (retagCells_names_iff node S_new cs c).mpr ⟨a, hmem, haN⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩⟩
end

theorem retagCtx_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (Δ : Ctx) (c : Std.U32) : CCtxNames node (retagCtx S_new Δ) c ↔ CCtxNames node Δ c := by
  constructor
  · rintro ⟨i, l', hl', h⟩
    simp only [retagCtx, retagLocals, Option.map_eq_some_iff] at hl'
    obtain ⟨l, hl, rfl⟩ := hl'
    refine ⟨i, l, hl, ?_⟩
    rcases h with hty | hval
    · exact .inl ((retagVal_names_iff node S_new l.ty c).mp hty)
    · exact .inr hval
  · rintro ⟨i, l, hl, h⟩
    refine ⟨i, retagLocal S_new l, by simp [retagCtx, retagLocals, hl], ?_⟩
    rcases h with hty | hval
    · exact .inl ((retagVal_names_iff node S_new l.ty c).mpr hty)
    · exact .inr hval

/-! ### 2. B2-2: Stage-1 `Derives` Transfer (`derives_rekind_stage1`) -/

/-- Stage-1 physical world invariant for newly declared inductive formers `S_new`:
every `n ∈ S_new` is declared as `.Inductive` whose constructors are NOT yet declared, and no
existing `.Constructor` points to any `n ∈ S_new`. -/
structure Stage1World (W : World) (S_new : Std.U32 → Bool) : Prop where
  isIndNoCtor : ∀ n, S_new n = true →
    ∃ d np ni ctors rec refl nst all res idx,
      W.decl n = some d ∧ d.kind = .Inductive np ni ctors rec refl nst all res idx ∧
      ∀ c ∈ ctors.val, W.decl c = none
  noCtorParent : ∀ c cd ind np nf,
    W.decl c = some cd → cd.kind = .Constructor ind np nf → S_new ind = false

namespace Stage1World

theorem not_new_of_nonInd {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {d : DeclInfo} (hd : W.decl n = some d)
    (hni : ∀ np ni ctors rec refl nst all res idx, d.kind ≠ .Inductive np ni ctors rec refl nst all res idx) :
    S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, hd', hk', _⟩ := hS1.isIndNoCtor n h
    rw [hd] at hd'; cases hd'
    exact (hni np ni ctors rec refl nst all res idx hk').elim

theorem not_new_of_cls_ne_ind {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {c : nbe.Class} (hc : W.ClassIs n c) (hne : c ≠ .Inductive) :
    S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, hd, hk, _⟩ := hS1.isIndNoCtor n h
    have hcls : W.cls n = .Inductive := by simp [World.cls, classOf, hd, hk]
    exact (hne (hc.1.symm.trans hcls)).elim

theorem not_new_of_ind_ctor_decl {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n c : Std.U32} {d : DeclInfo} {np ni ctors rec refl nst all res idx}
    (hd : W.decl n = some d) (hk : d.kind = .Inductive np ni ctors rec refl nst all res idx)
    (hmem : c ∈ ctors.val) (hc : (W.decl c).isSome) : S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d', _, _, ctors', _, _, _, _, _, _, hd', hk', hnone⟩ := hS1.isIndNoCtor n h
    rw [hd] at hd'; cases hd'
    rw [hk] at hk'; cases hk'
    rw [hnone c hmem] at hc
    simp at hc

theorem classFits_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {c : nbe.Class} (hf : W.ClassFits n c) :
    (rekindWorld S_new W).ClassFits n (retagClass S_new n c) := by
  cases h : S_new n
  · have hrc : retagClass S_new n c = c := by cases c <;> simp [retagClass, h]
    rw [hrc, World.ClassFits, rekindWorld_cls_false h]
    exact hf
  · obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, hd, hk, _⟩ := hS1.isIndNoCtor n h
    have hcls : W.cls n = .Inductive := by simp [World.cls, classOf, hd, hk]
    rcases hf with rfl | rfl
    · rw [hcls]; simp [retagClass, h, World.ClassFits]
    · simp [retagClass, World.ClassFits]

theorem named_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {us : List Lvl} {v : CVal} (hn : W.Named n us v) :
    (rekindWorld S_new W).Named n us (retagVal S_new v) := by
  rcases hn with ⟨c, hf, rfl⟩
  exact ⟨retagClass S_new n c, hS1.classFits_retag hf, rfl⟩

theorem sameHead_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {h₁ h₂ : CHead} (hs : SameHead W h₁ h₂) :
    SameHead (rekindWorld S_new W) (retagHead S_new h₁) (retagHead S_new h₂) := by
  cases h₁ <;> cases h₂ <;> simp [SameHead, retagHead] at hs ⊢
  · rcases hs with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases hs with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases hs with ⟨rfl, rfl, hf1, hf2⟩
    exact ⟨rfl, rfl, hS1.classFits_retag hf1, hS1.classFits_retag hf2⟩
  · rcases hs with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

theorem neutralApp_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {h : CHead} {args : List CVal} {a : CVal} (hna : NeutralApplication W h args a) :
    NeutralApplication (rekindWorld S_new W) (retagHead S_new h) (retagSpine S_new args) (retagVal S_new a) := by
  have hctor_inv : ∀ {hd : CHead} {n us}, retagHead S_new hd = .const n us .Constructor →
      hd = .const n us .Constructor := by
    intro hd n us heq
    cases hd with
    | const n' us' c =>
      cases c with
      | Inductive =>
        simp only [retagHead, retagClass] at heq
        cases hs : S_new n' <;> simp [hs] at heq
      | Constructor =>
        simp only [retagHead, retagClass, CHead.const.injEq] at heq
        rcases heq with ⟨rfl, rfl, _⟩; rfl
      | _ => simp [retagHead, retagClass] at heq
    | _ => simp [retagHead] at heq
  refine ⟨?_, ?_⟩
  · rintro ⟨n, us, k, hkn, hhd, hsp, ha⟩
    have hh := hctor_inv hhd
    have hargs : args = [] := by cases args <;> simp [retagSpine] at hsp; rfl
    have ha' : a = .nat k := by cases a <;> simp [retagVal] at ha; subst ha; rfl
    exact hna.1 ⟨n, us, k, hkn, hh, hargs, ha'⟩
  · intro n us k hhd hsp ha
    have hh := hctor_inv hhd
    have hargs : args = [] := by cases args <;> simp [retagSpine] at hsp; rfl
    have ha' : a = .nat k := by cases a <;> simp [retagVal] at ha; subst ha; rfl
    have hci := hna.2 n us k hh hargs ha'
    have hfn := hS1.not_new_of_cls_ne_ind hci (fun h => by cases h)
    exact ⟨by rw [rekindWorld_cls_false hfn]; exact hci.1, hci.2⟩

theorem projStuck_retag {W : World} {S_new : Std.U32 → Bool}
    {s : CVal} {n : Std.U32} {i : Nat} (hp : ProjStuck W s n i) :
    ProjStuck (rekindWorld S_new W) (retagVal S_new s) n i := by
  cases s with
  | neutral h args =>
    cases h with
    | const c us cls =>
      cases cls with
      | Constructor =>
        simp only [ProjStuck, retagVal, retagHead, retagClass] at hp ⊢
        obtain ⟨d, hd, hbad⟩ := hp
        cases hs : S_new c
        · refine ⟨d, by rw [rekindWorld_decl_false hs]; exact hd, fun n' p f hk => ?_⟩
          simpa only [retagSpine_length] using hbad n' p f hk
        · refine ⟨rekindDecl S_new c d, by simp [rekindWorld, hd], fun n' p f hk => ?_⟩
          simp [rekindDecl, hs] at hk
      | Inductive =>
        simp only [retagVal, retagHead, retagClass]
        cases S_new c <;> trivial
      | _ => trivial
    | _ => trivial
  | str _ => trivial
  | _ => cases hp

theorem natZeroV_retag {W : World} {S_new : Std.U32 → Bool} {v : CVal} (h : NatZeroV W v) :
    NatZeroV (rekindWorld S_new W) (retagVal S_new v) := by
  cases v with
  | nat k => cases k with | zero => trivial | succ _ => cases h
  | neutral hd args =>
    cases hd with
    | const z us cls =>
      cases cls with
      | Constructor =>
        cases args with
        | nil => exact h
        | cons _ _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem natPredV_retag {W : World} {S_new : Std.U32 → Bool} {v p : CVal} (h : NatPredV W v p) :
    NatPredV (rekindWorld S_new W) (retagVal S_new v) (retagVal S_new p) := by
  cases v with
  | nat k =>
    cases k with
    | zero => cases h
    | succ k' => simp [NatPredV] at h; subst h; rfl
  | neutral hd args =>
    cases hd with
    | const s us cls =>
      cases cls with
      | Constructor =>
        cases args with
        | cons a rest =>
          cases rest with
          | nil =>
            rcases h with ⟨hkn, rfl⟩
            exact ⟨hkn, rfl⟩
          | cons _ _ => cases h
        | nil => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem natCtor_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {k : Nat} {c : CVal} (h : NatCtor W k c) :
    NatCtor (rekindWorld S_new W) k (retagVal S_new c) := by
  cases k with
  | zero =>
    obtain ⟨z, hrs, hnm⟩ := h
    exact ⟨z, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
  | succ k' =>
    obtain ⟨s, hrs, cls, hf, rfl⟩ := h
    exact ⟨s, rekindWorld_reservedSafe_iff.mpr hrs, retagClass S_new s cls, hS1.classFits_retag hf, rfl⟩

theorem nativeResult_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {op : nbe.NatOp} {x y : Nat} {r : CVal} (h : NativeResult W op x y r) :
    NativeResult (rekindWorld S_new W) op x y (retagVal S_new r) := by
  cases op with
  | Beq =>
    simp only [NativeResult] at h ⊢
    by_cases hxy : (x == y) = true
    · simp only [hxy] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
    · simp only [hxy] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
  | Ble =>
    simp only [NativeResult] at h ⊢
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
    · simp only [hxy, ↓reduceIte] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
  | _ => simp only [NativeResult] at h ⊢; subst h; rfl

theorem stringWrapper_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {ol : Std.U32} (h : W.StringWrapper ol) : (rekindWorld S_new W).StringWrapper ol := by
  obtain ⟨hkn, d, value, hints, dom, body, hd, hk, hs, hval⟩ := h
  have hfn := hS1.not_new_of_nonInd hd (by intro _ _ _ _ _ _ _ _ _ h'; rw [hk] at h'; cases h')
  exact ⟨hkn, d, value, hints, dom, body, by rw [rekindWorld_decl_false hfn]; exact hd, hk, hs, hval⟩

theorem absentArg_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {i : Nat} (h : AbsentArg W n i) : AbsentArg (rekindWorld S_new W) n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, hd, hk, hs, hl, hlt, hav, hp, hnt, hav2⟩ := h
  have hfn := hS1.not_new_of_nonInd hd (by intro _ _ _ _ _ _ _ _ _ h'; rw [hk] at h'; cases h')
  exact ⟨d, value, hints, k, body, t, dom, rest, by rw [rekindWorld_decl_false hfn]; exact hd, hk, hs,
    (lamsTo_world_eq (W₁ := rekindWorld S_new W) (W₂ := W) rfl).mpr hl, hlt,
    avoids_rekind_iff.mpr hav,
    (pisTo_world_eq (W₁ := rekindWorld S_new W) (W₂ := W) rfl).mpr hp, hnt,
    avoids_rekind_iff.mpr hav2⟩

theorem tagRel_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {k : TagKind} {x y : k.Code} (ht : TagRel W.ClassFits k x y) :
    match k, x, y with
    | .val, x, y => TagRel (rekindWorld S_new W).ClassFits .val (retagVal S_new x) (retagVal S_new y)
    | .head, x, y => TagRel (rekindWorld S_new W).ClassFits .head (retagHead S_new x) (retagHead S_new y)
    | .spine, x, y => TagRel (rekindWorld S_new W).ClassFits .spine (retagSpine S_new x) (retagSpine S_new y)
    | .env, x, y => TagRel (rekindWorld S_new W).ClassFits .env (retagEnv S_new x) (retagEnv S_new y)
    | .cells, x, y => TagRel (rekindWorld S_new W).ClassFits .cells (retagCells S_new x) (retagCells S_new y) := by
  induction ht with
  | neutral _ _ ih1 ih2 => exact .neutral ih1 ih2
  | lam _ ih => exact .lam ih
  | pi _ ih => exact .pi ih
  | lamType _ _ ih1 ih2 => exact .lamType ih1 ih2
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | unused => exact .unused
  | rigid _ ih => exact .rigid ih
  | loc _ ih => exact .loc ih
  | const hf1 hf2 => exact .const (hS1.classFits_retag hf1) (hS1.classFits_retag hf2)
  | proj _ ih => exact .proj ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | env _ ih => exact .env ih
  | cellsNil => exact .cellsNil
  | none _ ih => exact .none ih
  | some _ _ ih1 ih2 => exact .some ih1 ih2

end Stage1World

/-- Helper: `.constType n us T` implies `(W.decl n).isSome`. -/
theorem derives_constType_decl {W : World} {Δ : Ctx} {n : Std.U32} {us : List Lvl} {T : CVal}
    (h : Derives W Δ (.constType n us T)) : (W.decl n).isSome := by
  cases h with
  | constType hd _ _ _ => simp [hd]

/-- Helper: applying a spine to an `.Opaque` constant neutral preserves the head `.const n us .Opaque`. -/
theorem derives_applySpine_neutral_opaque {W : World} {Δ : Ctx} {n : Std.U32} {us : List Lvl}
    {args xs : List CVal} {r : CVal}
    (h : Derives W Δ (.applySpine (.neutral (.const n us .Opaque) args) xs r)) :
    ∃ args', r = .neutral (.const n us .Opaque) args' := by
  generalize hf : Form.applySpine (.neutral (.const n us .Opaque) args) xs r = fm at h
  induction h generalizing args xs with
  | applySpineNil =>
    cases hf; exact ⟨args, rfl⟩
  | applySpineCons ha _ _ ih2 =>
    cases hf
    cases ha with
    | neutralApp _ => exact ih2 rfl
  | _ => cases hf

/-- Helper: `.vtype g (.neutral (.const n us cls) args) τ` requires `(W.decl n).isSome`. -/
theorem derives_vtype_const_decl {W : World} {Δ : Ctx} {g : Grade} {n : Std.U32} {us : List Lvl}
    {cls : nbe.Class} {args : List CVal} {τ : CVal}
    (h : Derives W Δ (.vtype g (.neutral (.const n us cls) args) τ)) :
    (W.decl n).isSome := by
  generalize hf : Form.vtype g (.neutral (.const n us cls) args) τ = fm at h
  induction h generalizing g cls args τ with
  | vPiIO hpi _ _ => cases hf; cases hpi
  | vNeutral hhd _ _ _ =>
    cases hf
    cases hhd with
    | headConst hd _ _ _ => simp [hd]
  | vtypeVariant htv _ ih =>
    cases hf
    cases htv with
    | neutral hhd _ =>
      cases hhd with
      | const _ _ => exact ih rfl
  | vtypeIOOfFull _ ih =>
    cases hf
    exact ih rfl
  | _ => cases hf

/-- Induction motive for `derives_rekind_stage1`: unconditional on every form except
`.projProp .full (.neutral (.const n _ _) _) _`, which is gated on `S_new n = false` (always
discharged at its unique consumer `projType` via `constType ctor`). -/
def RekindMotive (S_new : Std.U32 → Bool) (W : World) (Δ : Ctx) (f : Form) : Prop :=
  match f with
  | .projProp .full (.neutral (.const n _ _) _) _ =>
      S_new n = false → Derives (rekindWorld S_new W) (retagCtx S_new Δ) (retagForm S_new f)
  | _ =>
      Derives (rekindWorld S_new W) (retagCtx S_new Δ) (retagForm S_new f)

private theorem retagVal_isStr (S_new : Std.U32 → Bool) (m : CVal) :
    (match retagVal S_new m with | .str _ => true | _ => false) =
    (match m with | .str _ => true | _ => false) := by
  cases m <;> rfl

/-- **Main B2-2 Transfer Theorem:** every Stage-1 `Derives W Δ f` replays in `rekindWorld S_new W`
(where newly declared formers `S_new` have `kind := .Axiom`) under tag erasure `retagVal S_new`. -/
theorem derives_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    RekindMotive S_new W Δ f := by
  let W' := rekindWorld S_new W
  induction h with
  | bound h1 h2 =>
    exact .bound h1 (by simp [retagEnv_cell, h2])
  | free h1 h2 h3 =>
    exact .free (l := retagLocal S_new _) h1 (by simp [retagCtx, retagLocals, h2]) h3
  | sort h1 h2 h3 =>
    subst h3; exact .sort h1 h2 (by simp [retagVal, lvl_under_retag])
  | const h1 h2 h3 h4 =>
    subst h4
    exact .const h1 h2 (hS1.classFits_retag h3) (by simp [retagVal, retagHead, retagSpine, lvl_under_retag])
  | nat h1 => exact .nat h1
  | str h1 => exact .str h1
  | lam h1 h2 h3 => exact .lam h1 (agree_retag h2) (retagEnv_restricts h3)
  | pi h1 h2 h3 => exact .pi h1 (agree_retag h2) (retagEnv_restricts h3)
  | app h1 _ _ _ ih1 ih2 ih3 => exact .app h1 ih1 ih2 ih3
  | letE h1 _ _ ih1 ih2 =>
    exact .letE h1 ih1 (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2)
  | proj h1 _ _ ih1 ih2 => exact .proj h1 ih1 ih2
  | beta _ ih =>
    exact .beta (by simpa [RekindMotive, retagForm, retagEnv_push] using ih)
  | succLit h1 => exact .succLit h1
  | neutralApp h1 =>
    dsimp only [RekindMotive, retagForm, retagVal]
    rw [retagSpine_append]
    exact .neutralApp (hS1.neutralApp_retag h1)
  | applySpineNil => exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 => exact .applySpineCons ih1 ih2
  | @ctorProjNever _ c us args n i d p f r h1 h2 h3 h4 h5 =>
    have hfc := hS1.not_new_of_nonInd h1 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    have hfn := hS1.noCtorParent _ _ _ _ _ h1 h2
    have h5' : NeverZeroOwner W' n := by
      obtain ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, u, hdn, hkn, hlv, hpos⟩ := h5
      exact ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, u,
        by rw [rekindWorld_decl_false hfn]; exact hdn, hkn, hlv, hpos⟩
    exact .ctorProjNever (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (by simpa using h3) (by simp [h4]) h5'
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    have hfc := hS1.not_new_of_nonInd h1 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    exact .ctorProjChecked (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (by simpa using h3) (by simp [h4]) ih1 ih2
  | neutralProj h1 => exact .neutralProj (Stage1World.projStuck_retag h1)
  | strProj _ _ _ ih1 ih2 ih3 => exact .strProj ih1 ih2 ih3
  | strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    exact .strNil (rekindWorld_known_iff.mpr h1) (rekindWorld_known_iff.mpr h2) h3 h4
      (rekindWorld_known_iff.mpr h5) (hS1.named_retag h6) (hS1.named_retag h7) ih1 ih2
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .strCons ih1 (rekindWorld_known_iff.mpr h2) (rekindWorld_known_iff.mpr h3)
      (rekindWorld_known_iff.mpr h4) (hS1.named_retag h5) (hS1.named_retag h6)
      (hS1.named_retag h7) ih2 ih3 ih4 ih5 ih6
  | strCtor h1 _ h3 h4 _ ih1 ih2 =>
    exact .strCtor h1 ih1 (hS1.stringWrapper_retag h3) (hS1.named_retag h4) ih2
  | stringIO h1 h2 => exact .stringIO (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2)
  | stringFullSchema h1 h2 h3 =>
    exact .stringFullSchema (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2)
      (rekindWorld_stringTypeSchema_of h3)
  | @stringFull Δ e s L ol olC ctor actual n d_str τ dir h1 h2 h3 h4 h5 h6 _ h8 h9 _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .stringFull (d_str := rekindDecl S_new n d_str) h1 (rekindWorld_known_iff.mpr h2)
      (hS1.named_retag h3) (by simp [rekindWorld, h4]) (by simpa using h5)
      (fun hu => (rekindDecl_safe S_new n d_str).mpr (h6 hu))
      ih1 (rekindWorld_known_iff.mpr h8) (hS1.named_retag h9) ih2 ih3 ih4 ih5
  | asNatLit _ ih => exact .asNatLit ih
  | asNatZero _ h2 ih => exact .asNatZero ih (rekindWorld_reservedSafe_iff.mpr h2)
  | asNatSucc _ h2 _ ih1 ih2 => exact .asNatSucc ih1 (rekindWorld_reservedSafe_iff.mpr h2) ih2
  | whnfRefl => exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => exact .whnfStep ih1 ih2
  | stepLocal _ _ h3 ih1 ih2 =>
    exact .stepLocal ih1 ih2 (by simp [retagCtx, retagLocals, h3, retagLocal])
  | stepProj _ _ _ ih1 ih2 ih3 => exact .stepProj ih1 ih2 ih3
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    have hfn := hS1.not_new_of_cls_ne_ind h1 (fun h => by cases h)
    exact .stepNative ⟨by rw [rekindWorld_cls_false hfn]; exact h1.1, h1.2⟩ h2 h3
      ih1 ih2 (hS1.nativeResult_retag h6)
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    have hfn := hS1.not_new_of_nonInd h1 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    exact .stepDelta (by rw [rekindWorld_decl_false hfn]; exact h1) h2 h3 h4
      (retagEnv_isRoot h5) ih1 ih2
  | @stepIota Δ n us args d np ni nm nmin rules k induct m0 m1 m2 m3 c cus cargs rule cd
      cparent cparams fields σ₀ rhs r h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    have hfn := hS1.not_new_of_nonInd h1 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    have hfc := hS1.not_new_of_nonInd h10 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h11] at h'; cases h')
    have ih5' : Derives (rekindWorld S_new W) (retagCtx S_new Δ)
        (.iotaCheck k (match retagVal S_new m3 with | .str _ => true | _ => false) n us
          ((retagSpine S_new args).take (np.val + nm.val + nmin.val + ni.val))
          (.neutral (.const c cus .Constructor) (retagSpine S_new cargs))) := by
      dsimp only [RekindMotive, retagForm, retagVal, retagHead, retagClass] at ih5
      rw [retagSpine_take] at ih5
      rw [retagVal_isStr]
      exact ih5
    have ih7' : Derives (rekindWorld S_new W) (retagCtx S_new Δ)
        (.applySpine (retagVal S_new rhs)
          ((retagSpine S_new args).take (np.val + nm.val + nmin.val) ++
            (retagSpine S_new cargs).drop ((retagSpine S_new cargs).length - rule.nfields.val) ++
            (retagSpine S_new args).drop (np.val + nm.val + nmin.val + ni.val + 1))
          (retagVal S_new r)) := by
      simpa [RekindMotive, retagForm, retagSpine_append, retagSpine_take, retagSpine_drop, retagSpine_length] using ih7
    exact .stepIota (by rw [rekindWorld_decl_false hfn]; exact h1) h2 h3
      (by simp [h4]) ih1 ih2 ih3 ih4 h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11 h12
      (by simpa using h13) ih5' (retagEnv_isRoot h15) ih6 ih7'
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    have hfmc := hS1.not_new_of_cls_ne_ind h9 (fun h => by cases h)
    rcases h1 with rfl | rfl
    · have hfn := hS1.not_new_of_cls_ne_ind h2 (fun h => by cases h)
      dsimp only [RekindMotive, retagForm, retagVal, retagHead, retagClass]
      exact .stepQuot (.inl rfl) ⟨by rw [rekindWorld_cls_false hfn]; exact h2.1, h2.2⟩
        (by simp [h3]) ih1
        (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, retagSpine,
          retagSpine_take] using ih2)
        (by simp [h6]) ih3
        (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih4)
        ⟨by rw [rekindWorld_cls_false hfmc]; exact h9.1, h9.2⟩
    · have hfn := hS1.not_new_of_cls_ne_ind h2 (fun h => by cases h)
      dsimp only [RekindMotive, retagForm, retagVal, retagHead, retagClass]
      exact .stepQuot (.inr rfl) ⟨by rw [rekindWorld_cls_false hfn]; exact h2.1, h2.2⟩
        (by simp [h3]) ih1
        (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, retagSpine,
          retagSpine_take] using ih2)
        (by simp [h6]) ih3
        (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih4)
        ⟨by rw [rekindWorld_cls_false hfmc]; exact h9.1, h9.2⟩
  | iotaPlain => exact .iotaPlain
  | iotaKLike _ ih => exact .iotaKLike ih
  | etaSame => exact .etaSame
  | etaExpand h1 _ ih => exact .etaExpand (fun hc => h1 ((isCtorV_retag_iff S_new _).mp hc)) ih
  | litSame => exact .litSame
  | litNat h1 => exact .litNat (hS1.natCtor_retag h1)
  | litStr _ _ ih1 ih2 => exact .litStr ih1 ih2
  | checkK => exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc := hS1.not_new_of_nonInd h5 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h6] at h'; cases h')
    exact .checkPositive ih1 ih2 ih3 h4
      (by rw [rekindWorld_decl_false hfc]; exact h5) h6
      ⟨by simpa using h7.1, h7.2⟩ ih4
      (by simpa using h9)
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih5)
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => exact .checkFamily ih1 ih2 ih3 ih4 ih5
  | quotPositive h1 h2 h3 _ ih =>
    exact .quotPositive h1 (by simp [h2]) (by simp [h3]) ih
  | quotFamily _ _ _ ih1 ih2 ih3 => exact .quotFamily ih1 ih2 ih3
  | @kCtor Δ induct np m ty i ls ci targs id inp ini ctors rec refl nst all res idx ctor cc c ct dir
      _ _ h3 h4 h5 h6 h7 h8 hsp hvt _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    have hmem : ctor ∈ ctors.val := List.mem_of_head? h7
    have hfi : S_new i = false := by
      cases hsi : S_new i
      · rfl
      · exfalso
        obtain ⟨id', _, _, ctors', _, _, _, _, _, _, hd', hk', hnone⟩ := hS1.isIndNoCtor i hsi
        rw [h5] at hd'; cases hd'
        rw [h6] at hk'; cases hk'
        have hcNone : W.decl ctor = none := hnone ctor hmem
        obtain ⟨cls, hfit, rfl⟩ := h8
        have hcls : cls = .Opaque := by
          rcases hfit with rfl | rfl
          · simp [World.cls, classOf, hcNone]
          · rfl
        subst hcls
        obtain ⟨args', rfl⟩ := derives_applySpine_neutral_opaque hsp
        have hisSome := derives_vtype_const_decl hvt
        rw [hcNone] at hisSome
        simp at hisSome
    exact .kCtor ih1 ih2 h3 (by simpa using h4)
      (by rw [rekindWorld_decl_false hfi]; exact h5) h6 h7
      (hS1.named_retag h8)
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih3)
      ih4 ih5 ih6
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hmem : _ ∈ _ := List.mem_of_getElem? h9
    have hfi := hS1.not_new_of_ind_ctor_decl h6 h7 hmem (by simp [h10])
    have hfc := hS1.not_new_of_nonInd h10 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h11] at h'; cases h')
    exact .structEta
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk, hlen⟩ := h1
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, by rw [rekindWorld_decl_false hfi]; exact hd, hk, hlen⟩)
      (etaGrade_retag h2) ih1 ih2 ih3
      (by rw [rekindWorld_decl_false hfi]; exact h6) h7 h8 h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11
      (by simpa using h12) (hS1.named_retag h13)
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih4) ih5
  | etaNotProp _ ih => exact .etaNotProp ih
  | etaProofOnly _ _ ih1 ih2 => exact .etaProofOnly ih1 ih2
  | etaFieldsDone => exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => exact .etaFieldsNext h1 ih1 ih2 ih3
  | proofOnly h1 h2 h3 h4 hct _ _ ih1 ih2 ih3 =>
    have hfi := hS1.not_new_of_ind_ctor_decl h1 h2 (List.mem_of_getElem? h3) (derives_constType_decl hct)
    exact .proofOnly (by rw [rekindWorld_decl_false hfi]; exact h1) h2 h3
      (by simpa using h4) ih1 (by simpa [RekindMotive, retagForm, retagSpine_take] using ih2) ih3
  | fieldsEnd _ h2 ih => exact .fieldsEnd ih (fun hp => h2 ((isPi_retag_iff S_new _).mp hp))
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .fieldsStep ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | instManyNil => exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    exact .instManyCons ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    exact .majorPremise ih1 ih2 ih3 ((isPi_retag_iff S_new _).mpr h4) ih4
  | sameFamily _ _ h3 _ ih1 ih2 ih3 => exact .sameFamily ih1 ih2 (by simpa using h3) ih3
  | convArgsNil => exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 => exact .convArgsCons ih1 ih2 ih3
  | convRefl => exact .convRefl
  | convCong _ ih => exact .convCong ih
  | convStepL _ _ _ ih1 ih2 ih3 => exact .convStepL ih1 ih2 ih3
  | convStepR _ _ _ ih1 ih2 ih3 => exact .convStepR ih1 ih2 ih3
  | convWhnfL _ _ _ ih1 ih2 ih3 => exact .convWhnfL ih1 ih2 ih3
  | convWhnfR _ _ _ ih1 ih2 ih3 => exact .convWhnfR ih1 ih2 ih3
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    exact .convLam ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6 ih7 ih8 ih9
  | convLamNested _ _ _ _ h5 h6 h7 h8 _ _ h11 h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convLamNested ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6
      ((isLam_retag_iff S_new _).mpr h11) ((isLam_retag_iff S_new _).mpr h12) ih7 ih8
  | bodiesTyped _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact .bodiesTyped
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih1)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2) ih3 ih4
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convPi ((isPi_retag_iff S_new _).mpr h1) ((isPi_retag_iff S_new _).mpr h2) ih1 ih2 ih3 ih4
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8)
      (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10) ih5 ih6 ih7 ih8
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convPiUnused ((isPi_retag_iff S_new _).mpr h1) ((isPi_retag_iff S_new _).mpr h2)
      (piAvoids_retag h3) (piAvoids_retag h4) ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | convNeutral h1 _ ih => exact .convNeutral (hS1.sameHead_retag h1) ih
  | convProj _ _ _ ih1 ih2 ih3 => exact .convProj ih1 ih2 ih3
  | convStrEq h1 h2 => exact .convStrEq h1 h2
  | convNatZero h1 h2 => exact .convNatZero (Stage1World.natZeroV_retag h1) (Stage1World.natZeroV_retag h2)
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    exact .convNatPred (Stage1World.natPredV_retag h1) (Stage1World.natPredV_retag h2) ih1 ih2
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .convProof (fun h => h1 ((isTypeOrLit_retag_iff S_new _).mp h))
      (fun h => h2 ((isTypeOrLit_retag_iff S_new _).mp h)) ih1 ih2 ih3 ih4 ih5
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    exact .convEta ih1 ih2 ((isPi_retag_iff S_new _).mpr h3) ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h8) (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10)
      (retagVal_below S_new _ _ h11) (retagVal_below S_new _ _ h12)
      ih7 ih8 (by dsimp only [RekindMotive, retagForm] at ih9; rw [retagEnv_push] at ih9; exact ih9)
      ih10 ih11 ih12 ih13 ih14
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    exact .convEtaR ih1 ih2 ((isPi_retag_iff S_new _).mpr h3) ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h8) (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10)
      (retagVal_below S_new _ _ h11) (retagVal_below S_new _ _ h12)
      ih7 ih8 (by dsimp only [RekindMotive, retagForm] at ih9; rw [retagEnv_push] at ih9; exact ih9)
      ih10 ih11 ih12 ih13 ih14
  | convNatL h1 _ ih => exact .convNatL (hS1.natCtor_retag h1) ih
  | convNatR h1 _ ih => exact .convNatR (hS1.natCtor_retag h1) ih
  | convStrL _ _ _ ih1 ih2 ih3 => exact .convStrL ih1 ih2 ih3
  | convStrR _ _ _ ih1 ih2 ih3 => exact .convStrR ih1 ih2 ih3
  | convStructEta _ ih => exact .convStructEta ih
  | convStructEtaR _ ih => exact .convStructEtaR ih
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfi := hS1.not_new_of_ind_ctor_decl h6 h7 (List.mem_of_getElem? h9) (by simp [h10])
    have hfc := hS1.not_new_of_nonInd h10 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h11] at h'; cases h')
    exact .convUnit (fun h => h1 ((isTypeV_retag_iff S_new _).mp h))
      (fun h => h2 ((isTypeV_retag_iff S_new _).mp h)) ih1
      (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfi] using ih2)
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk, hlen⟩ := h5
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, by rw [rekindWorld_decl_false hfi]; exact hd, hk, hlen⟩)
      (by rw [rekindWorld_decl_false hfi]; exact h6) h7 (by simpa using h8) h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11 ih3
      (fun hd => by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfi] using ih4 hd)
      (fun hd => by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfi] using ih5 hd)
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc := hS1.not_new_of_nonInd h2 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h3] at h'; cases h')
    have hfi := hS1.noCtorParent _ _ _ _ _ h2 h3
    exact .etaConv (fun h => h1 ((isTypeV_retag_iff S_new _).mp h))
      (by rw [rekindWorld_decl_false hfc]; exact h2) h3
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk, hlen⟩ := h4
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, by rw [rekindWorld_decl_false hfi]; exact hd, hk, hlen⟩)
      (by simpa using h5)
      ih1 ih2 ih3 ih4 (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih5)
  | etaConvFieldsNil => exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 => exact .etaConvFieldsCons ih1 ih2 ih3 ih4
  | spinesNil => exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    dsimp only [RekindMotive, retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact .spinesApp ih1 ih2 ih3
  | spinesProof _ h2 _ ih1 ih2 =>
    dsimp only [RekindMotive, retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact .spinesProof ih1 (by simpa using h2) (by simpa [RekindMotive, retagForm, retagSpine_length] using ih2)
  | spinesAbsent _ h2 h3 ih =>
    dsimp only [RekindMotive, retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact .spinesAbsent ih (by simpa using h2) (by simpa [retagSpine_length] using hS1.absentArg_retag h3)
  | @sigArg Δ n k d T h1 _ _ ih1 ih2 =>
    exact .sigArg (d := rekindDecl S_new n d) (by simp [rekindWorld, h1])
      (by simpa [RekindMotive, retagForm] using ih1) ih2
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    exact .teleHere ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3 h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    exact .teleNext h1 ih1 ((isPi_retag_iff S_new _).mpr h3) ih2
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih3 ih4
  | congRefl => exact .congRefl
  | congClosure h1 => exact .congClosure (sameClosure_retag h1)
  | congConv _ _ ih1 ih2 => exact .congConv ih1 ih2
  | congOfBody _ ih => exact .congOfBody ih
  | congNeutral h1 _ ih => exact .congNeutral (hS1.sameHead_retag h1) ih
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .congPi ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6 ih7 ih8
  | congArgsNil => exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => exact .congArgsCons ih1 ih2 ih3
  | congBodyRefl => exact .congBodyRefl
  | congBodyClosure h1 => exact .congBodyClosure (sameClosure_retag h1)
  | congBodyNeutral h1 _ ih => exact .congBodyNeutral (hS1.sameHead_retag h1) ih
  | congBodyProj _ _ _ ih1 ih2 ih3 => exact .congBodyProj ih1 ih2 ih3
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .congBodyLam ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6 ih7 ih8
  | congBodyPi _ ih => exact .congBodyPi ih
  | domLam _ ih => exact .domLam ih
  | domPi _ ih => exact .domPi ih
  | domLamType => exact .domLamType
  | @constType Δ n us d σ₀ T h1 h2 h3 _ ih =>
    exact .constType (d := rekindDecl S_new n d) (by simp [rekindWorld, h1]) (by simpa using h2)
      (retagEnv_isRoot (S_new := S_new) (by simpa using h3))
      (by simpa [RekindMotive, retagForm] using ih)
  | headRigid => exact .headRigid
  | headLoc => exact .headLoc
  | @headConst Δ g n us c d T h1 h2 h3 _ ih =>
    exact .headConst (d := rekindDecl S_new n d) (by simp [rekindWorld, h1]) (by simpa using h2)
      (fun hg => ⟨fun hu => (rekindDecl_safe S_new n d).mpr ((h3 hg).1 hu), (h3 hg).2⟩) ih
  | headProj _ _ ih1 ih2 => exact .headProj ih1 ih2
  | inferBound h1 h2 _ ih => exact .inferBound h1 (by simp [retagEnv_cell, h2]) ih
  | @inferFree Δ g σ e i lid l h1 h2 h3 =>
    exact .inferFree (lid := lid) (l := retagLocal S_new l) h1 (by simp [retagCtx, retagLocals, h2]) h3
  | inferSort h1 h2 h3 =>
    dsimp only [RekindMotive, retagForm, retagVal]
    rw [← lvl_under_retag S_new]
    exact .inferSort h1 h2 (fun hg => ⟨by simpa [lvl_under_retag] using (h3 hg).1,
      fun hns => rekindWorld_levelUsesOnly_iff.mpr ((h3 hg).2 (by simpa using hns))⟩)
  | @inferConst Δ g σ e n us ls d T h1 h2 h3 h4 h5 _ ih =>
    exact .inferConst (d := rekindDecl S_new n d) h1 h2 (by simp [rekindWorld, h3]) (by simpa using h4)
      (fun hg => ⟨fun hu => (rekindDecl_safe S_new n d).mpr ((h5 hg).1 hu),
        by simpa [lvl_under_retag] using (h5 hg).2.1,
        fun hns j hj => rekindWorld_levelUsesOnly_iff.mpr ((h5 hg).2.2 (by simpa using hns) j hj)⟩)
      (by simpa [RekindMotive, retagForm, lvl_under_retag] using ih)
  | inferNat h1 h2 h3 =>
    exact .inferNat h1 (rekindWorld_reservedSafe_iff.mpr h2) (hS1.named_retag h3)
  | inferStr h1 _ ih => exact .inferStr h1 ih
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    exact .appIOUses h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    exact .appIOAvoids h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) (piAvoids_retag h5) ih3
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .appFullUses h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4 ih5 ih6 ih7 ih8
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .appFullAvoids h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4 ih5 ih6
      (piAvoids_retag h9) ih7
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .appFullLamClosed h1 h2 ih1 ih2 ih3 (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4)
      ih5 ih6 ih7 (retagVal_below S_new _ _ h12)
  | inferAgree h1 h2 _ ih => exact .inferAgree (agree_retag h1) (retagEnv_restricts h2) ih
  | lamIO h1 _ h3 h4 ih => exact .lamIO h1 ih (agree_retag h3) (retagEnv_restricts h4)
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    exact .lamFull h1 ih1 ih2 ih3 (retagEnv_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4) (agree_retag h8) (retagEnv_restricts h9)
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .inferPi h1 ih1 ih2 ih3 (retagEnv_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4) ih5
  | letIO h1 _ _ ih1 ih2 =>
    exact .letIO h1 ih1 (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .letFull h1 ih1 ih2 ih3 ih4 ih5 ih6 ih7 (by simpa [RekindMotive, retagForm, retagEnv_push] using ih8)
  | inferProj h1 _ _ _ ih1 ih2 ih3 => exact .inferProj h1 ih1 ih2 ih3
  | ioOfFull _ ih => exact .ioOfFull ih
  | vSortIO => exact .vSortIO
  | vSortFull h1 => exact .vSortFull h1
  | vNat h1 h2 => exact .vNat (rekindWorld_reservedSafe_iff.mpr h1) (hS1.named_retag h2)
  | vStr _ ih => exact .vStr ih
  | vLamIO _ ih => exact .vLamIO ih
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 =>
    exact .vLamFull ih1 ih2 ih3 (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4)
  | vPiIO h1 _ ih => exact .vPiIO ((isPi_retag_iff S_new _).mpr h1) ih
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .vPiFull ih1 ih2 ih3 (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4) ih5
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .vLamTypeFull ih1 ih2 (retagVal_below S_new _ _ h3) (retagEnv_below S_new _ _ h4) ih3 ih4 ih5
  | vNeutral _ _ ih1 ih2 => exact .vNeutral ih1 ih2
  | vtypeVariant h1 _ ih => exact .vtypeVariant (hS1.tagRel_retag h1) ih
  | vtypeIOOfFull _ ih => exact .vtypeIOOfFull ih
  | spineNil => exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    exact .spineAppIO ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 (by simpa [RekindMotive, retagForm] using ih3)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .spineAppFull ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3 ih4 ih5 ih6
      (by simpa [RekindMotive, retagForm] using ih7)
  | instPi _ ih => exact .instPi (by simpa [RekindMotive, retagForm, retagEnv_push] using ih)
  | instLamType _ ih => exact .instLamType (by simpa [RekindMotive, retagForm, retagEnv_push] using ih)
  | levelSort _ ih => exact .levelSort ih
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .levelPi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | levelNeutral _ _ _ ih1 ih2 ih3 => exact .levelNeutral ih1 ih2 ih3
  | propSort _ ih => exact .propSort ih
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    exact .propPi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (retagVal_below S_new _ _ h4) (retagVal_below S_new _ _ h5) ih3 ih4
  | propYes _ _ _ h4 ih1 ih2 ih3 => exact .propYes ih1 ih2 ih3 h4
  | propNo _ _ _ h4 ih1 ih2 ih3 => exact .propNo ih1 ih2 ih3 h4
  | propGuardSkip => exact .propGuardSkip
  | propGuardCheck _ ih => exact .propGuardCheck ih
  | projPropIO => exact .projPropIO
  | projPropDeclared h1 =>
    intro hfn
    obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk, hlv, hiff⟩ := h1
    exact .projPropDeclared ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u,
      by rw [rekindWorld_decl_false hfn]; exact hd, hk, hlv, hiff⟩
  | projPropCheck h1 _ ih =>
    intro hfn
    obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk, hlv, hiff⟩ := h1
    exact .projPropCheck ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u,
      by rw [rekindWorld_decl_false hfn]; exact hd, hk, hlv, hiff⟩ ih
  | @projType Δ g s st n i τ ls cs sargs d params indices ctors rec refl nst all res idx
      ctor prop T0 T1 T2 P _ h2 h3 h4 h5 _ hct _ _ _ h11 _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    have hmem : ctor ∈ ctors.val := by rw [h4]; exact List.mem_cons_self ..
    have hfn := hS1.not_new_of_ind_ctor_decl h2 h3 hmem (derives_constType_decl hct)
    have ih2' : Derives W' (retagCtx S_new Δ)
        (.projProp g (.neutral (.const n ls (retagClass S_new n cs)) (retagSpine S_new sargs)) prop) := by
      cases g with
      | full => exact ih2 hfn
      | io => exact ih2
    exact .projType ih1 (by rw [rekindWorld_decl_false hfn]; exact h2) h3 h4
      ⟨h5.1, by simpa using h5.2⟩ ih2' ih3
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih4)
      ih5 ih6 ((isPi_retag_iff S_new _).mpr h11) ih7 ih8
  | projFieldsDone => exact .projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .projFieldsUses h1 ih1 ((isPi_retag_iff S_new _).mpr h3) ih2 ih3 ih4 ih5 ih6
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    exact .projFieldsAvoids h1 ih1 ((isPi_retag_iff S_new _).mpr h3) (piAvoids_retag h4) ih2 ih3
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 => exact .checkValueBase ih1 ih2 ih3 ih4
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    exact .checkValueLamSame h1 h2 ih1 (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2)
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .checkValueLamDiff h1 h2 h3 ih1 ih2 ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h10) (retagVal_below S_new _ _ h11)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih7)

/-! #### `Replays`, `ConvReplays`, and `WhnfCert` wrappers for B2-2 -/

private theorem oframe_retag_pre {S_new : Std.U32 → Bool} {T : LocalTable} {Δ Δ' : Ctx}
    (hf : OFrame (retagLocalTable S_new T) (retagCtx S_new Δ) (.dependent (retagCtx S_new Δ).context) Δ') :
    OFrame T Δ (.dependent Δ.context) { Δ' with locals := T Δ'.context } ∧
    retagCtx S_new { Δ' with locals := T Δ'.context } = Δ' := by
  refine ⟨⟨fun _ => rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩, ?_⟩
  cases Δ' with | mk dep ps sc u pa locs ctx =>
  simp only [retagCtx]
  congr 1
  funext i
  exact (hf.1 i).symm

theorem replays_infer_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {g : Grade} {σ : CEnv} {e : Std.U32} {τ : CVal}
    (h : Replays W T Δ (.infer g σ e τ)) :
    Replays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (.infer g (retagEnv S_new σ) e (retagVal S_new τ)) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  have hd : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
      (.infer g (retagEnv S_new σ) e (retagVal S_new τ)) := derives_rekind_stage1 hS1 (h _ hf0)
  rw [heq] at hd
  exact hd

theorem replays_whnf_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {v r : CVal}
    (h : Replays W T Δ (.whnf v r)) :
    Replays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (.whnf (retagVal S_new v) (retagVal S_new r)) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  have hd : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
      (.whnf (retagVal S_new v) (retagVal S_new r)) := derives_rekind_stage1 hS1 (h _ hf0)
  rw [heq] at hd
  exact hd

theorem replays_eval_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {σ : CEnv} {e : Std.U32} {v : CVal}
    (h : Replays W T Δ (.eval σ e v)) :
    Replays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (.eval (retagEnv S_new σ) e (retagVal S_new v)) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  have hd : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
      (.eval (retagEnv S_new σ) e (retagVal S_new v)) := derives_rekind_stage1 hS1 (h _ hf0)
  rw [heq] at hd
  exact hd

theorem convReplays_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {a b : CVal}
    (h : ConvReplays W T Δ a b) :
    ConvReplays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (retagVal S_new a) (retagVal S_new b) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  rcases h _ hf0 with hd | hd
  · left
    have hd' : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
        (.conv (retagVal S_new a) (retagVal S_new b)) := derives_rekind_stage1 hS1 hd
    rw [heq] at hd'; exact hd'
  · right
    have hd' : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
        (.conv (retagVal S_new b) (retagVal S_new a)) := derives_rekind_stage1 hS1 hd
    rw [heq] at hd'; exact hd'

theorem whnfCert_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {e w : Std.U32}
    (h : WhnfCert W T Δ e w) :
    WhnfCert (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ) e w := by
  obtain ⟨τe, ue, τw, uw, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨retagVal S_new τe, ue, retagVal S_new τw, uw, retagVal S_new a, retagVal S_new b,
    replays_infer_rekind_stage1 hS1 h1,
    replays_whnf_rekind_stage1 hS1 h2,
    replays_infer_rekind_stage1 hS1 h3,
    replays_whnf_rekind_stage1 hS1 h4,
    replays_eval_rekind_stage1 hS1 h5,
    replays_eval_rekind_stage1 hS1 h6,
    convReplays_rekind_stage1 hS1 h7⟩

/-! ### 3. B3-Opt1: Operational `Derives` Strengthening (`derives_strengthen_stage1`) -/

/-- Free-variable indices reachable in a term DAG `e`. -/
inductive CTermFrees (node : Std.U32 → Option expr_ast.Node) : Std.U32 → Nat → Prop where
  | free {e i} : node e = some (.Free i) → CTermFrees node e i.val
  | projRecv {e owner idx recv i} : node e = some (.Proj owner idx recv) →
      CTermFrees node recv i → CTermFrees node e i
  | appL {e f a i} : node e = some (.App f a) → CTermFrees node f i → CTermFrees node e i
  | appR {e f a i} : node e = some (.App f a) → CTermFrees node a i → CTermFrees node e i
  | lamDom {e d b i} : node e = some (.Lam d b) → CTermFrees node d i → CTermFrees node e i
  | lamBody {e d b i} : node e = some (.Lam d b) → CTermFrees node b i → CTermFrees node e i
  | piDom {e d b i} : node e = some (.Pi d b) → CTermFrees node d i → CTermFrees node e i
  | piBody {e d b i} : node e = some (.Pi d b) → CTermFrees node b i → CTermFrees node e i
  | letTy {e t v b i} : node e = some (.Let t v b) → CTermFrees node t i → CTermFrees node e i
  | letVal {e t v b i} : node e = some (.Let t v b) → CTermFrees node v i → CTermFrees node e i
  | letBody {e t v b i} : node e = some (.Let t v b) → CTermFrees node b i → CTermFrees node e i

/-- Whether a string literal `.Str` occurs in a term DAG `e`. -/
inductive CTermHasStr (node : Std.U32 → Option expr_ast.Node) : Std.U32 → Prop where
  | str {e s} : node e = some (.Str s) → CTermHasStr node e
  | projRecv {e owner idx recv} : node e = some (.Proj owner idx recv) →
      CTermHasStr node recv → CTermHasStr node e
  | appL {e f a} : node e = some (.App f a) → CTermHasStr node f → CTermHasStr node e
  | appR {e f a} : node e = some (.App f a) → CTermHasStr node a → CTermHasStr node e
  | lamDom {e d b} : node e = some (.Lam d b) → CTermHasStr node d → CTermHasStr node e
  | lamBody {e d b} : node e = some (.Lam d b) → CTermHasStr node b → CTermHasStr node e
  | piDom {e d b} : node e = some (.Pi d b) → CTermHasStr node d → CTermHasStr node e
  | piBody {e d b} : node e = some (.Pi d b) → CTermHasStr node b → CTermHasStr node e
  | letTy {e t v b} : node e = some (.Let t v b) → CTermHasStr node t → CTermHasStr node e
  | letVal {e t v b} : node e = some (.Let t v b) → CTermHasStr node v → CTermHasStr node e
  | letBody {e t v b} : node e = some (.Let t v b) → CTermHasStr node b → CTermHasStr node e

/-- Cleanliness of `Nat`/`Bool` builtin slots (`S_new` does not contain `Nat`/`Bool` builtins;
`Nat` and `Bool` self-declaration use the Section 5 direct witnesses). -/
def KnownClean (W : World) (S_new : Std.U32 → Bool) : Prop :=
  (∀ n, W.known.nat = some n → S_new n = false) ∧
  (∀ n, W.known.nat_zero = some n → S_new n = false) ∧
  (∀ n, W.known.nat_succ = some n → S_new n = false) ∧
  (∀ n, W.known.bool_true = some n → S_new n = false) ∧
  (∀ n, W.known.bool_false = some n → S_new n = false)

/-- Cleanliness of string-expansion builtin slots (required only when a `.Str` literal occurs). -/
def StringKnownClean (W : World) (S_new : Std.U32 → Bool) : Prop :=
  (∀ n, W.known.string = some n → S_new n = false) ∧
  (∀ n, W.known.string_of_list = some n → S_new n = false) ∧
  (∀ n, W.known.char_ = some n → S_new n = false) ∧
  (∀ n, W.known.char_of_nat = some n → S_new n = false) ∧
  (∀ n, W.known.list = some n → S_new n = false) ∧
  (∀ n, W.known.list_nil = some n → S_new n = false) ∧
  (∀ n, W.known.list_cons = some n → S_new n = false)

/-- A term DAG `e` avoids `S_new`, uses only allowed free-variable indices `F_ok`, and only uses
`.Str` when `StringKnownClean W S_new` holds. -/
def CleanTerm (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (e : Std.U32) : Prop :=
  (∀ c, CTermNames W.node e c → S_new c = false) ∧
  (∀ i, CTermFrees W.node e i → F_ok i) ∧
  (CTermHasStr W.node e → StringKnownClean W S_new)

theorem CleanTerm.mono_free {W : World} {S_new : Std.U32 → Bool} {F₁ F₂ : Nat → Prop} {e : Std.U32}
    (hsub : ∀ i, F₁ i → F₂ i) (h : CleanTerm W S_new F₁ e) : CleanTerm W S_new F₂ e :=
  ⟨h.1, fun i hi => hsub i (h.2.1 i hi), h.2.2⟩

mutual
def CleanHead (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CHead → Prop
  | .rigid _ ty => CleanVal W S_new F_ok ty
  | .loc _ idx ty val => F_ok idx ∧ CleanVal W S_new F_ok ty ∧ (∀ e, val = some e → CleanTerm W S_new F_ok e)
  | .const n _ _ => S_new n = false
  | .proj owner _ recv => S_new owner = false ∧ CleanVal W S_new F_ok recv

def CleanVal (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CVal → Prop
  | .neutral h args => CleanHead W S_new F_ok h ∧ CleanSpine W S_new F_ok args
  | .lam d σ b =>
      CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b ∧
      CleanEnvFor W S_new F_ok d σ ∧ CleanEnvForBody W S_new F_ok b σ
  | .pi d σ b =>
      CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b ∧
      CleanEnvFor W S_new F_ok d σ ∧ CleanEnvForBody W S_new F_ok b σ
  | .lamType d σ b =>
      CleanVal W S_new F_ok d ∧ CleanTerm W S_new F_ok b ∧
      CleanEnvForBody W S_new F_ok b σ
  | .sort _ => True
  | .nat _ => True
  | .str _ => StringKnownClean W S_new
  | .unused => True

def CleanSpine (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : List CVal → Prop
  | [] => True
  | a :: rest => CleanVal W S_new F_ok a ∧ CleanSpine W S_new F_ok rest

def CleanCellsFor (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (P : Nat → Prop) : Nat → List (Option CVal) → Prop
  | _, [] => True
  | k, none :: cs => CleanCellsFor W S_new F_ok P (k + 1) cs
  | k, some a :: cs => (P k → CleanVal W S_new F_ok a) ∧ CleanCellsFor W S_new F_ok P (k + 1) cs

def CleanEnvFor (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (e : Std.U32) : CEnv → Prop
  | .mk _ cs => CleanCellsFor W S_new F_ok (fun i => ¬ Avoids W e i) 0 cs

def CleanEnvForBody (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (b : Std.U32) : CEnv → Prop
  | .mk _ cs => CleanCellsFor W S_new F_ok (fun i => ¬ Avoids W b (i + 1)) 0 cs
end

/-- All-cells environment cleanliness (stronger than `CleanEnvFor`/`CleanEnvForBody`). -/
def CleanEnv (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (σ : CEnv) : Prop :=
  CleanCellsFor W S_new F_ok (fun _ => True) 0 σ.cells

theorem cleanSpine_iff {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {xs : List CVal} :
    CleanSpine W S_new F_ok xs ↔ ∀ a ∈ xs, CleanVal W S_new F_ok a := by
  induction xs with
  | nil => simp [CleanSpine]
  | cons a rest ih => simp [CleanSpine, ih]

theorem cleanCellsFor_iff {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {P : Nat → Prop} : ∀ {k : Nat} {cs : List (Option CVal)},
    CleanCellsFor W S_new F_ok P k cs ↔
      ∀ i v, cs[i]? = some (some v) → P (k + i) → CleanVal W S_new F_ok v
  | k, [] => by simp [CleanCellsFor]
  | k, none :: cs => by
    simp only [CleanCellsFor, cleanCellsFor_iff]
    constructor
    · intro h i v hg hp
      cases i with
      | zero => simp at hg
      | succ i => exact h i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h i v hg hp
      exact h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
  | k, some a :: cs => by
    simp only [CleanCellsFor, cleanCellsFor_iff]
    constructor
    · rintro ⟨ha, hcs⟩ i v hg hp
      cases i with
      | zero => simp at hg; subst hg; exact ha (by simpa using hp)
      | succ i => exact hcs i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h
      refine ⟨fun hp => h 0 a rfl (by simpa using hp), fun i v hg hp =>
        h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)⟩

theorem cleanEnvFor_iff {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e : Std.U32} {σ : CEnv} :
    CleanEnvFor W S_new F_ok e σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W e i → CleanVal W S_new F_ok v := by
  cases σ with | mk s cs =>
  simp only [CleanEnvFor, cleanCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
  constructor
  · intro h i v hc hna
    cases hg : cs[i]? with
    | none => simp [hg] at hc
    | some oc =>
      cases oc with
      | none => simp [hg] at hc
      | some w => simp [hg] at hc; subst hc; exact h i w hg hna
  · intro h i v hg hna
    exact h i v (by simp [hg]) hna

theorem cleanEnvForBody_iff {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {b : Std.U32} {σ : CEnv} :
    CleanEnvForBody W S_new F_ok b σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W b (i + 1) → CleanVal W S_new F_ok v := by
  cases σ with | mk s cs =>
  simp only [CleanEnvForBody, cleanCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
  constructor
  · intro h i v hc hna
    cases hg : cs[i]? with
    | none => simp [hg] at hc
    | some oc =>
      cases oc with
      | none => simp [hg] at hc
      | some w => simp [hg] at hc; subst hc; exact h i w hg hna
  · intro h i v hg hna
    exact h i v (by simp [hg]) hna

theorem cleanEnv_empty (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    CleanEnv W S_new F_ok CEnv.empty := trivial

theorem cleanEnvFor_empty (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (e : Std.U32) :
    CleanEnvFor W S_new F_ok e CEnv.empty := trivial

theorem cleanEnvFor_of_isRoot {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e : Std.U32} {σ : CEnv} {ps : List Std.U32} {us : List Lvl} (h : σ.IsRoot ps us) :
    CleanEnvFor W S_new F_ok e σ := by
  cases σ with | mk s cs =>
  have : cs = [] := h.1
  subst this; trivial

theorem cleanEnvFor_of_cleanEnv {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e : Std.U32} {σ : CEnv} (h : CleanEnv W S_new F_ok σ) :
    CleanEnvFor W S_new F_ok e σ := by
  cases σ with | mk s cs =>
  rw [CleanEnv, cleanCellsFor_iff] at h
  rw [CleanEnvFor, cleanCellsFor_iff]
  intro i v hg _; exact h i v hg trivial

theorem cleanEnvForBody_of_cleanEnv {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {b : Std.U32} {σ : CEnv} (h : CleanEnv W S_new F_ok σ) :
    CleanEnvForBody W S_new F_ok b σ := by
  cases σ with | mk s cs =>
  rw [CleanEnv, cleanCellsFor_iff] at h
  rw [CleanEnvForBody, cleanCellsFor_iff]
  intro i v hg _; exact h i v hg trivial

theorem cleanEnvFor_bound {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e idx : Std.U32} {σ : CEnv} {v : CVal}
    (h1 : W.node e = some (.Bound idx)) (h2 : σ.cell idx.val = some v)
    (hσ : CleanEnvFor W S_new F_ok e σ) :
    CleanVal W S_new F_ok v :=
  (cleanEnvFor_iff.mp hσ) idx.val v h2 fun hav => by
    cases hav with
    | bound hb hne => rw [h1] at hb; cases hb; exact hne rfl
    | _ => simp_all

theorem cleanEnvFor_appL {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e f a : Std.U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok f σ :=
  cleanEnvFor_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | app hb hf _ => rw [h1] at hb; cases hb; exact hf
      | _ => simp_all)

theorem cleanEnvFor_appR {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e f a : Std.U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok a σ :=
  cleanEnvFor_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | app hb _ ha => rw [h1] at hb; cases hb; exact ha
      | _ => simp_all)

theorem cleanEnvFor_lamDom {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok d σ :=
  cleanEnvFor_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | lam hb hd _ => rw [h1] at hb; cases hb; exact hd
      | _ => simp_all)

theorem cleanEnvFor_lamBody {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvForBody W S_new F_ok b σ :=
  cleanEnvForBody_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | lam hb _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem cleanEnvFor_piDom {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok d σ :=
  cleanEnvFor_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | pi hb hd _ => rw [h1] at hb; cases hb; exact hd
      | _ => simp_all)

theorem cleanEnvFor_piBody {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvForBody W S_new F_ok b σ :=
  cleanEnvForBody_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | pi hb _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem cleanEnvFor_letTy {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok t σ :=
  cleanEnvFor_iff.mpr fun i x hc hna =>
    (cleanEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb ht _ _ => rw [h1] at hb; cases hb; exact ht
      | _ => simp_all)

theorem cleanEnvFor_letVal {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok v σ :=
  cleanEnvFor_iff.mpr fun i x hc hna =>
    (cleanEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb _ hv _ => rw [h1] at hb; cases hb; exact hv
      | _ => simp_all)

theorem cleanEnvFor_letBody {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvForBody W S_new F_ok b σ :=
  cleanEnvForBody_iff.mpr fun i x hc hna =>
    (cleanEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb _ _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem cleanEnvFor_projRecv {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e owner idx s : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Proj owner idx s))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok s σ :=
  cleanEnvFor_iff.mpr fun i x hc hna =>
    (cleanEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | proj hb hs => rw [h1] at hb; cases hb; exact hs
      | _ => simp_all)

theorem cleanEnvFor_push {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {b : Std.U32} {σ : CEnv} {a : CVal}
    (hσ : CleanEnvForBody W S_new F_ok b σ) (ha : CleanVal W S_new F_ok a) :
    CleanEnvFor W S_new F_ok b (σ.push a) :=
  cleanEnvFor_iff.mpr fun i v hc hna => by
    cases i with
    | zero =>
      cases σ; simp [CEnv.push, CEnv.cell, CEnv.cells] at hc; subst hc; exact ha
    | succ i =>
      cases σ
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
      exact (cleanEnvForBody_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) hna

theorem cleanEnvFor_agree {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {e : Std.U32} {σ' σ : CEnv}
    (ha : Agree W e σ' σ) (hσ : CleanEnvFor W₀ S_new F_ok e σ) :
    CleanEnvFor W₀ S_new F_ok e σ' :=
  cleanEnvFor_iff.mpr fun i v hc hna => by
    have heq := ha.2 i (fun hav => hna ((avoids_world_eq hn).mpr hav))
    exact (cleanEnvFor_iff.mp hσ) i v (heq.symm.trans hc) hna

theorem cleanEnvFor_agree_symm {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {e : Std.U32} {σ σ' : CEnv}
    (ha : Agree W e σ σ') (hσ : CleanEnvFor W₀ S_new F_ok e σ) :
    CleanEnvFor W₀ S_new F_ok e σ' :=
  cleanEnvFor_iff.mpr fun i v hc hna => by
    have heq := ha.2 i (fun hav => hna ((avoids_world_eq hn).mpr hav))
    exact (cleanEnvFor_iff.mp hσ) i v (heq.trans hc) hna

theorem cleanSpine_append {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs ys : List CVal} (hx : CleanSpine W S_new F_ok xs) (hy : CleanSpine W S_new F_ok ys) :
    CleanSpine W S_new F_ok (xs ++ ys) := by
  rw [cleanSpine_iff] at hx hy ⊢
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hx a h
  · exact hy a h

theorem cleanSpine_take {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} (hx : CleanSpine W S_new F_ok xs) (n : Nat) :
    CleanSpine W S_new F_ok (xs.take n) := by
  rw [cleanSpine_iff] at hx ⊢
  intro a ha; exact hx a (List.mem_of_mem_take ha)

theorem cleanSpine_drop {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} (hx : CleanSpine W S_new F_ok xs) (n : Nat) :
    CleanSpine W S_new F_ok (xs.drop n) := by
  rw [cleanSpine_iff] at hx ⊢
  intro a ha; exact hx a (List.mem_of_mem_drop ha)

theorem cleanSpine_getElem? {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} {i : Nat} {a : CVal} (hx : CleanSpine W S_new F_ok xs) (hg : xs[i]? = some a) :
    CleanVal W S_new F_ok a :=
  (cleanSpine_iff.mp hx) a (List.mem_of_getElem? hg)

theorem cleanVal_snocApp {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {v a : CVal} (hv : CleanVal W S_new F_ok v) (ha : CleanVal W S_new F_ok a) :
    CleanVal W S_new F_ok (v.snocApp a) := by
  cases v with
  | neutral h args => exact ⟨hv.1, cleanSpine_append hv.2 ⟨ha, trivial⟩⟩
  | _ => exact hv

/-! #### Avoided-Cell Masking (`maskVal`, `maskEnv`, `maskForm`) -/

mutual
/-- Mask every non-`CleanVal` cell in captured `CEnv`s inside a `CHead` to `none`. -/
noncomputable def maskHead (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CHead → CHead
  | .rigid k ty => .rigid k (maskVal W₀ S_new F_ok ty)
  | .loc lid idx ty val => .loc lid idx (maskVal W₀ S_new F_ok ty) val
  | .const n us cls => .const n us cls
  | .proj owner idx recv => .proj owner idx (maskVal W₀ S_new F_ok recv)

/-- Mask every non-`CleanVal` cell in captured `CEnv`s inside a `CVal` to `none`. -/
noncomputable def maskVal (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CVal → CVal
  | .neutral h args => .neutral (maskHead W₀ S_new F_ok h) (maskSpine W₀ S_new F_ok args)
  | .lam d σ b => .lam d (maskEnv W₀ S_new F_ok σ) b
  | .pi d σ b => .pi d (maskEnv W₀ S_new F_ok σ) b
  | .lamType d σ b => .lamType (maskVal W₀ S_new F_ok d) (maskEnv W₀ S_new F_ok σ) b
  | .sort u => .sort u
  | .nat k => .nat k
  | .str s => .str s
  | .unused => .unused

noncomputable def maskSpine (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    List CVal → List CVal
  | [] => []
  | a :: rest => maskVal W₀ S_new F_ok a :: maskSpine W₀ S_new F_ok rest

noncomputable def maskCells (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    List (Option CVal) → List (Option CVal)
  | [] => []
  | none :: cs => none :: maskCells W₀ S_new F_ok cs
  | some a :: cs =>
      (if @Decidable.decide (CleanVal W₀ S_new F_ok a) (Classical.propDecidable _)
       then some (maskVal W₀ S_new F_ok a) else none) :: maskCells W₀ S_new F_ok cs

/-- Mask every non-`CleanVal` cell in `σ.cells` to `none`, keeping all clean cells masked recursively. -/
noncomputable def maskEnv (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CEnv → CEnv
  | .mk sub cs => .mk sub (maskCells W₀ S_new F_ok cs)
end

noncomputable def maskLocal (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (l : LocalCode) :
    LocalCode :=
  { l with ty := maskVal W₀ S_new F_ok l.ty }

/-- Mask all values and environments inside a `Form` by dropping dirty avoided cells in `CEnv`s. -/
noncomputable def maskForm (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : Form → Form
  | .eval σ e v => .eval (maskEnv W₀ S_new F_ok σ) e (maskVal W₀ S_new F_ok v)
  | .apply fn a r => .apply (maskVal W₀ S_new F_ok fn) (maskVal W₀ S_new F_ok a) (maskVal W₀ S_new F_ok r)
  | .applySpine fn args r =>
      .applySpine (maskVal W₀ S_new F_ok fn) (maskSpine W₀ S_new F_ok args) (maskVal W₀ S_new F_ok r)
  | .project s n i r => .project (maskVal W₀ S_new F_ok s) n i (maskVal W₀ S_new F_ok r)
  | .strList g bytes r => .strList g bytes (maskVal W₀ S_new F_ok r)
  | .strCtor s r => .strCtor (maskVal W₀ S_new F_ok s) (maskVal W₀ S_new F_ok r)
  | .stringType g s τ => .stringType g (maskVal W₀ S_new F_ok s) (maskVal W₀ S_new F_ok τ)
  | .asNat v k => .asNat (maskVal W₀ S_new F_ok v) k
  | .whnf v r => .whnf (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok r)
  | .step v r => .step (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok r)
  | .iotaK k ind us m m' => .iotaK k ind us (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok m')
  | .iotaEta ind m m' => .iotaEta ind (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok m')
  | .iotaLit m m' => .iotaLit (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok m')
  | .iotaCheck k ind n us pre m =>
      .iotaCheck k ind n us (maskSpine W₀ S_new F_ok pre) (maskVal W₀ S_new F_ok m)
  | .quotCheck n us pre m =>
      .quotCheck n us (maskSpine W₀ S_new F_ok pre) (maskVal W₀ S_new F_ok m)
  | .kCtor ind us m c => .kCtor ind us (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok c)
  | .structEta ind m r => .structEta ind (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok r)
  | .etaProp ty ind us targs b =>
      .etaProp (maskVal W₀ S_new F_ok ty) ind us (maskSpine W₀ S_new F_ok targs) b
  | .etaFields m ind i nf acc r =>
      .etaFields (maskVal W₀ S_new F_ok m) ind i nf (maskVal W₀ S_new F_ok acc) (maskVal W₀ S_new F_ok r)
  | .proofOnly ind us targs => .proofOnly ind us (maskSpine W₀ S_new F_ok targs)
  | .fieldsProofs T => .fieldsProofs (maskVal W₀ S_new F_ok T)
  | .instMany T args R =>
      .instMany (maskVal W₀ S_new F_ok T) (maskSpine W₀ S_new F_ok args) (maskVal W₀ S_new F_ok R)
  | .majorPremise n us pre D =>
      .majorPremise n us (maskSpine W₀ S_new F_ok pre) (maskVal W₀ S_new F_ok D)
  | .sameFamily a e => .sameFamily (maskVal W₀ S_new F_ok a) (maskVal W₀ S_new F_ok e)
  | .convArgs xs ys => .convArgs (maskSpine W₀ S_new F_ok xs) (maskSpine W₀ S_new F_ok ys)
  | .conv x y => .conv (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y)
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx =>
      .bodiesTyped d₁ (maskEnv W₀ S_new F_ok σ₁) b₁ d₂ (maskEnv W₀ S_new F_ok σ₂) b₂ k
        (maskVal W₀ S_new F_ok dx)
  | .cong x y => .cong (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y)
  | .congBody x y => .congBody (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y)
  | .congArgs xs ys => .congArgs (maskSpine W₀ S_new F_ok xs) (maskSpine W₀ S_new F_ok ys)
  | .spines h xs ys =>
      .spines (maskHead W₀ S_new F_ok h) (maskSpine W₀ S_new F_ok xs) (maskSpine W₀ S_new F_ok ys)
  | .sigArg n k => .sigArg n k
  | .teleArg T j k => .teleArg (maskVal W₀ S_new F_ok T) j k
  | .etaConv x y => .etaConv (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y)
  | .etaConvFields x ind f args =>
      .etaConvFields (maskVal W₀ S_new F_ok x) ind f (maskSpine W₀ S_new F_ok args)
  | .dom v D => .dom (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok D)
  | .constType n us T => .constType n us (maskVal W₀ S_new F_ok T)
  | .headTy g h τ => .headTy g (maskHead W₀ S_new F_ok h) (maskVal W₀ S_new F_ok τ)
  | .infer g σ e τ => .infer g (maskEnv W₀ S_new F_ok σ) e (maskVal W₀ S_new F_ok τ)
  | .vtype g v τ => .vtype g (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok τ)
  | .inst p a τ => .inst (maskVal W₀ S_new F_ok p) (maskVal W₀ S_new F_ok a) (maskVal W₀ S_new F_ok τ)
  | .spine g c T args τ =>
      .spine g (maskVal W₀ S_new F_ok c) (maskVal W₀ S_new F_ok T)
        (maskSpine W₀ S_new F_ok args) (maskVal W₀ S_new F_ok τ)
  | .level T u => .level (maskVal W₀ S_new F_ok T) u
  | .isProp T b => .isProp (maskVal W₀ S_new F_ok T) b
  | .propGuard g D => .propGuard g (maskVal W₀ S_new F_ok D)
  | .projProp g st b => .projProp g (maskVal W₀ S_new F_ok st) b
  | .projType g s st n i τ =>
      .projType g (maskVal W₀ S_new F_ok s) (maskVal W₀ S_new F_ok st) n i (maskVal W₀ S_new F_ok τ)
  | .projFields s n us nf i T R =>
      .projFields (maskVal W₀ S_new F_ok s) n us nf i (maskVal W₀ S_new F_ok T) (maskVal W₀ S_new F_ok R)
  | .checkValue g σ v t => .checkValue g (maskEnv W₀ S_new F_ok σ) v t

theorem maskSpine_eq_map (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs : List CVal) : maskSpine W₀ S_new F_ok xs = xs.map (maskVal W₀ S_new F_ok) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [maskSpine, ih]

theorem maskSpine_append (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs ys : List CVal) :
    maskSpine W₀ S_new F_ok (xs ++ ys) =
      maskSpine W₀ S_new F_ok xs ++ maskSpine W₀ S_new F_ok ys := by
  simp [maskSpine_eq_map]

theorem maskSpine_take (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs : List CVal) (n : Nat) :
    maskSpine W₀ S_new F_ok (xs.take n) = (maskSpine W₀ S_new F_ok xs).take n := by
  simp [maskSpine_eq_map, List.map_take]

theorem maskSpine_drop (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs : List CVal) (n : Nat) :
    maskSpine W₀ S_new F_ok (xs.drop n) = (maskSpine W₀ S_new F_ok xs).drop n := by
  simp [maskSpine_eq_map, List.map_drop]

theorem maskSpine_getElem? (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    {xs : List CVal} {i : Nat} {a : CVal} (h : xs[i]? = some a) :
    (maskSpine W₀ S_new F_ok xs)[i]? = some (maskVal W₀ S_new F_ok a) := by
  simp [maskSpine_eq_map, h]

theorem maskSpine_length (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs : List CVal) : (maskSpine W₀ S_new F_ok xs).length = xs.length := by
  simp [maskSpine_eq_map]

theorem maskVal_snocApp (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (v a : CVal) :
    maskVal W₀ S_new F_ok (v.snocApp a) = (maskVal W₀ S_new F_ok v).snocApp (maskVal W₀ S_new F_ok a) := by
  cases v with
  | neutral h args => simp [CVal.snocApp, maskVal, maskSpine_append, maskSpine]
  | _ => rfl

theorem maskEnv_empty (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    maskEnv W₀ S_new F_ok CEnv.empty = CEnv.empty := rfl

theorem maskEnv_subst (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (σ : CEnv) :
    (maskEnv W₀ S_new F_ok σ).subst = σ.subst := by
  cases σ; rfl

theorem maskEnv_noSubst (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (σ : CEnv) :
    (maskEnv W₀ S_new F_ok σ).noSubst = σ.noSubst := by
  cases σ; rfl

theorem maskEnv_isRoot {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ : CEnv} {ps : List Std.U32} {us : List Lvl} (h : σ.IsRoot ps us) :
    (maskEnv W₀ S_new F_ok σ).IsRoot ps us := by
  cases σ with | mk s cs =>
  rcases h with ⟨hcs, hs⟩
  subst hcs
  exact ⟨rfl, hs⟩

theorem maskEnv_push_clean {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ : CEnv} {a : CVal} (ha : CleanVal W₀ S_new F_ok a) :
    maskEnv W₀ S_new F_ok (σ.push a) = (maskEnv W₀ S_new F_ok σ).push (maskVal W₀ S_new F_ok a) := by
  cases σ with | mk s cs =>
  have hdec : @Decidable.decide (CleanVal W₀ S_new F_ok a) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) ha
  simp [CEnv.push, maskEnv, maskCells, hdec]
  exact ⟨rfl, rfl⟩

theorem maskCells_getElem? (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    ∀ (cs : List (Option CVal)) (i : Nat),
      (maskCells W₀ S_new F_ok cs)[i]? =
        (cs[i]?).map (fun oc => match oc with
          | none => none
          | some a =>
            if @Decidable.decide (CleanVal W₀ S_new F_ok a) (Classical.propDecidable _)
            then some (maskVal W₀ S_new F_ok a) else none)
  | [], _ => rfl
  | none :: _, 0 => rfl
  | none :: cs, i + 1 => maskCells_getElem? W₀ S_new F_ok cs i
  | some _ :: _, 0 => rfl
  | some _ :: cs, i + 1 => maskCells_getElem? W₀ S_new F_ok cs i

theorem maskEnv_cell_apply (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (σ : CEnv) (i : Nat) :
    (maskEnv W₀ S_new F_ok σ).cell i =
      match σ.cell i with
      | none => none
      | some a =>
        if @Decidable.decide (CleanVal W₀ S_new F_ok a) (Classical.propDecidable _)
        then some (maskVal W₀ S_new F_ok a) else none := by
  cases σ with | mk s cs =>
  simp only [CEnv.cell, CEnv.cells, maskEnv, maskCells_getElem?]
  cases cs[i]? with
  | none => rfl
  | some oc => cases oc <;> rfl

theorem maskEnv_cell_some {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ : CEnv} {i : Nat} {v : CVal} (hc : σ.cell i = some v) (hv : CleanVal W₀ S_new F_ok v) :
    (maskEnv W₀ S_new F_ok σ).cell i = some (maskVal W₀ S_new F_ok v) := by
  have hdec : @Decidable.decide (CleanVal W₀ S_new F_ok v) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) hv
  rw [maskEnv_cell_apply, hc]
  simp [hdec]

theorem maskEnv_cell_eq {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ₁ σ₂ : CEnv} {i : Nat} (h : σ₁.cell i = σ₂.cell i) :
    (maskEnv W₀ S_new F_ok σ₁).cell i = (maskEnv W₀ S_new F_ok σ₂).cell i := by
  rw [maskEnv_cell_apply, maskEnv_cell_apply, h]

theorem maskEnv_substOpt (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (σ : CEnv) :
    (maskEnv W₀ S_new F_ok σ).substOpt = σ.substOpt := by
  cases σ; rfl

theorem maskEnv_agree {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {e : Std.U32} {σ₁ σ₂ : CEnv} (ha : Agree W e σ₁ σ₂) :
    Agree W₀ e (maskEnv W₀ S_new F_ok σ₁) (maskEnv W₀ S_new F_ok σ₂) :=
  ⟨by rw [maskEnv_subst, maskEnv_subst]; exact ha.1,
    fun i hna => maskEnv_cell_eq (ha.2 i (fun hav => hna ((avoids_world_eq hn).mpr hav)))⟩

theorem maskEnv_restricts {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ₁ σ₂ : CEnv} (hr : σ₁.Restricts σ₂) :
    (maskEnv W₀ S_new F_ok σ₁).Restricts (maskEnv W₀ S_new F_ok σ₂) := by
  refine ⟨by rw [maskEnv_substOpt, maskEnv_substOpt]; exact hr.1, fun i w hw => ?_⟩
  rw [maskEnv_cell_apply] at hw ⊢
  cases hc : σ₁.cell i with
  | none => simp [hc] at hw
  | some v =>
    rw [hc] at hw
    rw [hr.2 i v hc]
    exact hw

theorem maskCells_mem_some {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {cs : List (Option CVal)} {a : CVal} (h : some a ∈ maskCells W₀ S_new F_ok cs) :
    ∃ b, some b ∈ cs ∧ a = maskVal W₀ S_new F_ok b := by
  induction cs with
  | nil => simp [maskCells] at h
  | cons c cs ih =>
    cases c with
    | none =>
      simp only [maskCells, List.mem_cons] at h
      rcases h with h | h
      · cases h
      · obtain ⟨b, hb, rfl⟩ := ih h
        exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩
    | some b =>
      simp only [maskCells, List.mem_cons] at h
      rcases h with h | h
      · split at h
        · cases h; exact ⟨b, List.mem_cons_self .., rfl⟩
        · cases h
      · obtain ⟨b', hb', rfl⟩ := ih h
        exact ⟨b', List.mem_cons_of_mem _ hb', rfl⟩

theorem mask_below {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {k : Nat} :
    (∀ {v : CVal}, v.Below k → (maskVal W₀ S_new F_ok v).Below k) ∧
    (∀ {h : CHead}, h.Below k → (maskHead W₀ S_new F_ok h).Below k) ∧
    (∀ {σ : CEnv}, σ.Below k → (maskEnv W₀ S_new F_ok σ).Below k) := by
  have hv : ∀ {v : CVal}, v.Below k → (maskVal W₀ S_new F_ok v).Below k := by
    intro v hb
    refine @CVal.Below.rec k
      (fun v _ => (maskVal W₀ S_new F_ok v).Below k)
      (fun h _ => (maskHead W₀ S_new F_ok h).Below k)
      (fun σ _ => (maskEnv W₀ S_new F_ok σ).Below k)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v hb
    · intro h args _ _ ihh iha
      exact .neutral ihh (fun a ha => by
        rw [maskSpine_eq_map] at ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact iha b hb)
    · intro d σ b _ ih; exact .lam ih
    · intro d σ b _ ih; exact .pi ih
    · intro d σ b _ _ ihd ihσ; exact .lamType ihd ihσ
    · intro _; exact .sort
    · intro _; exact .nat
    · intro _; exact .str
    · exact .unused
    · intro j ty hlt _ ih; exact .rigid hlt ih
    · intro lid idx ty val _ ih; exact .loc ih
    · intro n us cls; exact .const
    · intro owner idx recv _ ih; exact .proj ih
    · intro s cs _ ih
      refine .mk (fun a ha => ?_)
      obtain ⟨b, hb, rfl⟩ := maskCells_mem_some ha
      exact ih b hb
  have hh : ∀ {h : CHead}, h.Below k → (maskHead W₀ S_new F_ok h).Below k := by
    intro h hb
    cases hb with
    | rigid hlt hty => exact .rigid hlt (hv hty)
    | loc hty => exact .loc (hv hty)
    | const => exact .const
    | proj hr => exact .proj (hv hr)
  have hσ : ∀ {σ : CEnv}, σ.Below k → (maskEnv W₀ S_new F_ok σ).Below k := by
    intro σ hb
    cases hb with
    | mk hcells =>
      refine .mk (fun a ha => ?_)
      obtain ⟨b, hb, rfl⟩ := maskCells_mem_some ha
      exact hv (hcells b hb)
  exact ⟨hv, hh, hσ⟩

/-- Predecessor-world sub-closure relation between `W₀` (before `S_new`) and `W` (after declaring `S_new`):
`W₀` agrees with `W` on everything outside `S_new`, has `W₀.decl n = none` on `S_new`, and every
existing declaration in `W₀` has closed terms (`F_ok := False`) avoiding `S_new` and closed under `CRowEdge`. -/
structure WorldSubClosed (W₀ W : World) (S_new : Std.U32 → Bool) : Prop where
  node_eq : W₀.node = W.node
  srcLevel_eq : W₀.srcLevel = W.srcLevel
  level_eq : W₀.level = W.level
  known_eq : W₀.known = W.known
  natOp_eq : W₀.natOp = W.natOp
  authorized_eq : W₀.authorized = W.authorized
  decl_clean : ∀ n, S_new n = false → W₀.decl n = W.decl n
  decl_new : ∀ n, S_new n = true → W₀.decl n = none
  row_closed : ∀ n d m, W₀.decl n = some d → CRowEdge W₀ n m → S_new m = false
  decl_ty_clean : ∀ n d, W₀.decl n = some d → CleanTerm W₀ S_new (fun _ => False) d.ty
  decl_def_clean : ∀ n d val hints, W₀.decl n = some d → d.Safe → d.kind = .Definition val hints →
    CleanTerm W₀ S_new (fun _ => False) val
  decl_rec_clean : ∀ n d np ni nm nmin rules k ind r, W₀.decl n = some d →
    d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val →
    CleanTerm W₀ S_new (fun _ => False) r.rhs

/-- Frame sub-closure relation between `Δ₀` (masked ordinary-only locals) and `Δ` (mixed locals
with earlier recursive fields dropped). -/
structure LocalsSubClosed (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (Δ₀ Δ : Ctx) : Prop where
  depth_eq : Δ₀.depth = Δ.depth
  params_eq : Δ₀.params = Δ.params
  scope_eq : Δ₀.scope = Δ.scope
  unsafe_eq : Δ₀.unsafe_ = Δ.unsafe_
  partial_eq : Δ₀.partial_ = Δ.partial_
  context_eq : Δ₀.context = Δ.context
  index_closed : ∀ lid l, Δ.locals lid = some l → F_ok l.index →
    Δ₀.locals lid = some (maskLocal W₀ S_new F_ok l)
  clean_ty : ∀ lid l, Δ.locals lid = some l → F_ok l.index → CleanVal W₀ S_new F_ok l.ty
  clean_val : ∀ lid l e, Δ.locals lid = some l → F_ok l.index → l.value = some e →
    CleanTerm W₀ S_new F_ok e

theorem LocalsSubClosed.rescope {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {Δ₀ Δ : Ctx}
    (h : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ) (ps : List Std.U32) (sc : Nat) (u pa : Bool) :
    LocalsSubClosed W₀ S_new F_ok (Δ₀.rescope ps sc u pa) (Δ.rescope ps sc u pa) :=
  ⟨h.depth_eq, rfl, rfl, rfl, rfl, h.context_eq, h.index_closed, h.clean_ty, h.clean_val⟩

namespace WorldSubClosed

theorem decl_eq_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {n : Std.U32} (hfn : S_new n = false) : W₀.decl n = W.decl n := hSub.decl_clean n hfn

theorem cls_eq_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {n : Std.U32} (hfn : S_new n = false) : W₀.cls n = W.cls n := by
  simp [World.cls, hSub.decl_clean n hfn]

theorem classFits_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {n : Std.U32} {c : nbe.Class} (hfn : S_new n = false) (hf : W.ClassFits n c) : W₀.ClassFits n c := by
  simpa [World.ClassFits, hSub.cls_eq_of_clean hfn] using hf

theorem classIs_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {n : Std.U32} {c : nbe.Class} (hfn : S_new n = false) (hc : W.ClassIs n c) : W₀.ClassIs n c := by
  simpa [World.ClassIs, hSub.cls_eq_of_clean hfn] using hc

theorem args_eq {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {us : expr_ast.universe_args.UniverseArgs} : W₀.args us = W.args us := by
  simp [World.args, hSub.level_eq]

theorem levelUsesOnly_of {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {l : Std.U32} {ps : List Std.U32} (h : W.LevelUsesOnly l ps) : W₀.LevelUsesOnly l ps := by
  induction h with
  | zero h1 => exact .zero (hSub.srcLevel_eq ▸ h1)
  | param h1 h2 => exact .param (hSub.srcLevel_eq ▸ h1) h2
  | succ h1 _ ih => exact .succ (hSub.srcLevel_eq ▸ h1) ih
  | max h1 _ _ ih1 ih2 => exact .max (hSub.srcLevel_eq ▸ h1) ih1 ih2
  | imax h1 _ _ ih1 ih2 => exact .imax (hSub.srcLevel_eq ▸ h1) ih1 ih2

theorem known_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {k : Option Std.U32} {n : Std.U32} (hfn : S_new n = false) (h : W.Known k n) : W₀.Known k n :=
  ⟨h.1, by rw [hSub.decl_clean n hfn]; exact h.2⟩

theorem reservedSafe_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {k : Option Std.U32} {n : Std.U32} (hfn : S_new n = false) (h : W.ReservedSafe k n) : W₀.ReservedSafe k n := by
  obtain ⟨hk, d, hd, hs⟩ := h
  exact ⟨hk, d, by rw [hSub.decl_clean n hfn]; exact hd, hs⟩

theorem named_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) {n : Std.U32} {us : List Lvl} {v : CVal}
    (hfn : S_new n = false) (h : W.Named n us v) :
    W₀.Named n us (maskVal W₀ S_new F_ok v) ∧ CleanVal W₀ S_new F_ok v := by
  obtain ⟨c, hf, rfl⟩ := h
  exact ⟨⟨c, hSub.classFits_of_clean hfn hf, rfl⟩, ⟨hfn, trivial⟩⟩

theorem stringTypeSchema_of {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    (hK : KnownClean W₀ S_new) (hSK : StringKnownClean W₀ S_new) {e : Std.U32}
    (h : W.StringTypeSchema e) : W₀.StringTypeSchema e := by
  rcases h with ⟨hstr, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    h1, hd1, hs1, h2, hd2, hs2, h3, hd3, hs3, h4, hd4, hs4, h5, hd5, hs5,
    h6, hd6, hs6, h7, hd7, hs7, h8, hd8, hs8, h9, hd9, hs9, h10, hd10, hs10,
    s1, s2, s3, s4, s5, s6, s7⟩
  have hk := hSub.known_eq
  have hn := hSub.node_eq
  have hl := hSub.level_eq
  refine ⟨by rwa [hn], nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc, ?_⟩
  refine ⟨by rwa [hk], by rw [hSub.decl_clean _ (hSK.1 _ (hk ▸ h1))]; exact hd1, hs1,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.1 _ (hk ▸ h2))]; exact hd2, hs2,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.1 _ (hk ▸ h3))]; exact hd3, hs3,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.2.1 _ (hk ▸ h4))]; exact hd4, hs4,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.2.2.1 _ (hk ▸ h5))]; exact hd5, hs5,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.2.2.2.1 _ (hk ▸ h6))]; exact hd6, hs6,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.2.2.2.2 _ (hk ▸ h7))]; exact hd7, hs7,
    by rwa [hk], by rw [hSub.decl_clean _ (hK.1 _ (hk ▸ h8))]; exact hd8, hs8,
    by rwa [hk], by rw [hSub.decl_clean _ (hK.2.1 _ (hk ▸ h9))]; exact hd9, hs9,
    by rwa [hk], by rw [hSub.decl_clean _ (hK.2.2.1 _ (hk ▸ h10))]; exact hd10, hs10, ?_⟩
  simp only [World.SchemaTypeOne, World.SchemaDomain, World.SchemaListType, World.args, hn, hl] at *
  exact ⟨s1, s2, s3, s4, s5, s6, s7⟩

/-- `TagRel` preserves cleanliness unconditionally in both directions (since `CleanVal` never inspects
constant `Class` tags), and preserves `TagRel` after masking clean cells. -/
theorem tagRel_clean_and_mask {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) {k : TagKind} {x y : k.Code}
    (ht : TagRel W.ClassFits k x y) :
    match k, x, y with
    | .val, x, y =>
        (CleanVal W₀ S_new F_ok x ↔ CleanVal W₀ S_new F_ok y) ∧
        (CleanVal W₀ S_new F_ok x →
          TagRel W₀.ClassFits .val (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y))
    | .head, x, y =>
        (CleanHead W₀ S_new F_ok x ↔ CleanHead W₀ S_new F_ok y) ∧
        (CleanHead W₀ S_new F_ok x →
          TagRel W₀.ClassFits .head (maskHead W₀ S_new F_ok x) (maskHead W₀ S_new F_ok y))
    | .spine, x, y =>
        (CleanSpine W₀ S_new F_ok x ↔ CleanSpine W₀ S_new F_ok y) ∧
        (CleanSpine W₀ S_new F_ok x →
          TagRel W₀.ClassFits .spine (maskSpine W₀ S_new F_ok x) (maskSpine W₀ S_new F_ok y))
    | .env, x, y =>
        (∀ P k, CleanCellsFor W₀ S_new F_ok P k x.cells ↔ CleanCellsFor W₀ S_new F_ok P k y.cells) ∧
        TagRel W₀.ClassFits .env (maskEnv W₀ S_new F_ok x) (maskEnv W₀ S_new F_ok y)
    | .cells, x, y =>
        (∀ P k, CleanCellsFor W₀ S_new F_ok P k x ↔ CleanCellsFor W₀ S_new F_ok P k y) ∧
        TagRel W₀.ClassFits .cells (maskCells W₀ S_new F_ok x) (maskCells W₀ S_new F_ok y) := by
  induction ht with
  | neutral _ _ ih1 ih2 =>
    exact ⟨⟨fun ⟨h1, h2⟩ => ⟨ih1.1.mp h1, ih2.1.mp h2⟩, fun ⟨h1, h2⟩ => ⟨ih1.1.mpr h1, ih2.1.mpr h2⟩⟩,
      fun ⟨h1, h2⟩ => .neutral (ih1.2 h1) (ih2.2 h2)⟩
  | lam _ ih =>
    rename_i dom body σ σ'
    cases σ; cases σ'
    exact ⟨⟨fun ⟨hd, hb, h1, h2⟩ => ⟨hd, hb, (ih.1 _ 0).mp h1, (ih.1 _ 0).mp h2⟩,
      fun ⟨hd, hb, h1, h2⟩ => ⟨hd, hb, (ih.1 _ 0).mpr h1, (ih.1 _ 0).mpr h2⟩⟩,
      fun _ => .lam ih.2⟩
  | pi _ ih =>
    rename_i dom body σ σ'
    cases σ; cases σ'
    exact ⟨⟨fun ⟨hd, hb, h1, h2⟩ => ⟨hd, hb, (ih.1 _ 0).mp h1, (ih.1 _ 0).mp h2⟩,
      fun ⟨hd, hb, h1, h2⟩ => ⟨hd, hb, (ih.1 _ 0).mpr h1, (ih.1 _ 0).mpr h2⟩⟩,
      fun _ => .pi ih.2⟩
  | lamType h1 h2 ih1 ih2 =>
    rename_i d d' σ σ' body
    cases σ; cases σ'
    exact ⟨⟨fun ⟨hd, hb, hσ⟩ => ⟨ih1.1.mp hd, hb, (ih2.1 _ 0).mp hσ⟩,
      fun ⟨hd, hb, hσ⟩ => ⟨ih1.1.mpr hd, hb, (ih2.1 _ 0).mpr hσ⟩⟩,
      fun ⟨hd, _, _⟩ => .lamType (ih1.2 hd) ih2.2⟩
  | sort => exact ⟨Iff.rfl, fun _ => .sort⟩
  | nat => exact ⟨Iff.rfl, fun _ => .nat⟩
  | str => exact ⟨Iff.rfl, fun _ => .str⟩
  | unused => exact ⟨Iff.rfl, fun _ => .unused⟩
  | rigid _ ih => exact ⟨ih.1, fun h => .rigid (ih.2 h)⟩
  | loc _ ih =>
    exact ⟨⟨fun ⟨hf, ht, hv⟩ => ⟨hf, ih.1.mp ht, hv⟩, fun ⟨hf, ht, hv⟩ => ⟨hf, ih.1.mpr ht, hv⟩⟩,
      fun ⟨_, ht, _⟩ => .loc (ih.2 ht)⟩
  | const hf1 hf2 =>
    exact ⟨Iff.rfl, fun hfn => .const (hSub.classFits_of_clean hfn hf1) (hSub.classFits_of_clean hfn hf2)⟩
  | proj _ ih =>
    exact ⟨⟨fun ⟨hf, hr⟩ => ⟨hf, ih.1.mp hr⟩, fun ⟨hf, hr⟩ => ⟨hf, ih.1.mpr hr⟩⟩,
      fun ⟨_, hr⟩ => .proj (ih.2 hr)⟩
  | nil => exact ⟨Iff.rfl, fun _ => .nil⟩
  | cons _ _ ih1 ih2 =>
    exact ⟨⟨fun ⟨h1, h2⟩ => ⟨ih1.1.mp h1, ih2.1.mp h2⟩, fun ⟨h1, h2⟩ => ⟨ih1.1.mpr h1, ih2.1.mpr h2⟩⟩,
      fun ⟨h1, h2⟩ => .cons (ih1.2 h1) (ih2.2 h2)⟩
  | env _ ih => exact ⟨ih.1, .env ih.2⟩
  | cellsNil => exact ⟨fun _ _ => Iff.rfl, .cellsNil⟩
  | none _ ih => exact ⟨fun P k => ih.1 P (k + 1), .none ih.2⟩
  | some _ _ ih1 ih2 =>
    rename_i v₁ v₂ _ _ _ _
    refine ⟨fun P k => ⟨fun ⟨h1, h2⟩ => ⟨fun hp => ih1.1.mp (h1 hp), (ih2.1 P (k + 1)).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun hp => ih1.1.mpr (h1 hp), (ih2.1 P (k + 1)).mpr h2⟩⟩, ?_⟩
    simp only [maskCells]
    by_cases hv : CleanVal W₀ S_new F_ok v₁
    · have hv2 : CleanVal W₀ S_new F_ok v₂ := ih1.1.mp hv
      rw [@decide_eq_true _ (Classical.propDecidable _) hv, @decide_eq_true _ (Classical.propDecidable _) hv2]
      exact .some (ih1.2 hv) ih2.2
    · have hv2 : ¬ CleanVal W₀ S_new F_ok v₂ := fun h => hv (ih1.1.mpr h)
      rw [@decide_eq_false _ (Classical.propDecidable _) hv, @decide_eq_false _ (Classical.propDecidable _) hv2]
      exact .none ih2.2

theorem tagRel_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) {x y : CVal}
    (ht : TagRel W.ClassFits .val x y) (hx : CleanVal W₀ S_new F_ok x) :
    CleanVal W₀ S_new F_ok y ∧
      TagRel W₀.ClassFits .val (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y) :=
  let h := hSub.tagRel_clean_and_mask (F_ok := F_ok) ht
  ⟨h.1.mp hx, h.2 hx⟩

end WorldSubClosed

/-- Cleanliness precondition on the inputs of a `Derives` judgment form (avoided-aware on `CEnv`). -/
def CleanInputs (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : Form → Prop
  | .eval σ e _ => CleanEnvFor W₀ S_new F_ok e σ ∧ CleanTerm W₀ S_new F_ok e
  | .apply fn a _ => CleanVal W₀ S_new F_ok fn ∧ CleanVal W₀ S_new F_ok a
  | .applySpine fn args _ => CleanVal W₀ S_new F_ok fn ∧ CleanSpine W₀ S_new F_ok args
  | .project s n _ _ => CleanVal W₀ S_new F_ok s ∧ S_new n = false
  | .strList _ _ _ => StringKnownClean W₀ S_new
  | .strCtor s _ => CleanVal W₀ S_new F_ok s
  | .stringType _ s _ => CleanVal W₀ S_new F_ok s
  | .asNat v _ => CleanVal W₀ S_new F_ok v
  | .whnf v _ => CleanVal W₀ S_new F_ok v
  | .step v _ => CleanVal W₀ S_new F_ok v
  | .iotaK _ ind _ m _ => S_new ind = false ∧ CleanVal W₀ S_new F_ok m
  | .iotaEta ind m _ => S_new ind = false ∧ CleanVal W₀ S_new F_ok m
  | .iotaLit m _ => CleanVal W₀ S_new F_ok m
  | .iotaCheck _ _ n _ pre m => S_new n = false ∧ CleanSpine W₀ S_new F_ok pre ∧ CleanVal W₀ S_new F_ok m
  | .quotCheck n _ pre m => S_new n = false ∧ CleanSpine W₀ S_new F_ok pre ∧ CleanVal W₀ S_new F_ok m
  | .kCtor ind _ m _ => S_new ind = false ∧ CleanVal W₀ S_new F_ok m
  | .structEta ind m _ => S_new ind = false ∧ CleanVal W₀ S_new F_ok m
  | .etaProp ty ind _ targs _ => CleanVal W₀ S_new F_ok ty ∧ S_new ind = false ∧ CleanSpine W₀ S_new F_ok targs
  | .etaFields m ind _ _ acc _ => CleanVal W₀ S_new F_ok m ∧ S_new ind = false ∧ CleanVal W₀ S_new F_ok acc
  | .proofOnly ind _ targs => S_new ind = false ∧ CleanSpine W₀ S_new F_ok targs
  | .fieldsProofs T => CleanVal W₀ S_new F_ok T
  | .instMany T args _ => CleanVal W₀ S_new F_ok T ∧ CleanSpine W₀ S_new F_ok args
  | .majorPremise n _ pre _ => S_new n = false ∧ CleanSpine W₀ S_new F_ok pre
  | .sameFamily a e => CleanVal W₀ S_new F_ok a ∧ CleanVal W₀ S_new F_ok e
  | .convArgs xs ys => CleanSpine W₀ S_new F_ok xs ∧ CleanSpine W₀ S_new F_ok ys
  | .conv x y => CleanVal W₀ S_new F_ok x ∧ CleanVal W₀ S_new F_ok y
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ _ dx =>
      CleanTerm W₀ S_new F_ok d₁ ∧ CleanTerm W₀ S_new F_ok b₁ ∧ CleanEnvForBody W₀ S_new F_ok b₁ σ₁ ∧
      CleanTerm W₀ S_new F_ok d₂ ∧ CleanTerm W₀ S_new F_ok b₂ ∧ CleanEnvForBody W₀ S_new F_ok b₂ σ₂ ∧
      CleanVal W₀ S_new F_ok dx
  | .cong x y => CleanVal W₀ S_new F_ok x ∧ CleanVal W₀ S_new F_ok y
  | .congBody x y => CleanVal W₀ S_new F_ok x ∧ CleanVal W₀ S_new F_ok y
  | .congArgs xs ys => CleanSpine W₀ S_new F_ok xs ∧ CleanSpine W₀ S_new F_ok ys
  | .spines h xs ys => CleanHead W₀ S_new F_ok h ∧ CleanSpine W₀ S_new F_ok xs ∧ CleanSpine W₀ S_new F_ok ys
  | .sigArg n _ => S_new n = false
  | .teleArg T _ _ => CleanVal W₀ S_new F_ok T
  | .etaConv x y => CleanVal W₀ S_new F_ok x ∧ CleanVal W₀ S_new F_ok y
  | .etaConvFields x ind _ args => CleanVal W₀ S_new F_ok x ∧ S_new ind = false ∧ CleanSpine W₀ S_new F_ok args
  | .dom v _ => CleanVal W₀ S_new F_ok v
  | .constType n _ _ => S_new n = false
  | .headTy _ h _ => CleanHead W₀ S_new F_ok h
  | .infer _ σ e _ => CleanEnvFor W₀ S_new F_ok e σ ∧ CleanTerm W₀ S_new F_ok e
  | .vtype _ v _ => CleanVal W₀ S_new F_ok v
  | .inst p a _ => CleanVal W₀ S_new F_ok p ∧ CleanVal W₀ S_new F_ok a
  | .spine _ c T args _ => CleanVal W₀ S_new F_ok c ∧ CleanVal W₀ S_new F_ok T ∧ CleanSpine W₀ S_new F_ok args
  | .level T _ => CleanVal W₀ S_new F_ok T
  | .isProp T _ => CleanVal W₀ S_new F_ok T
  | .propGuard _ D => CleanVal W₀ S_new F_ok D
  | .projProp _ st _ => CleanVal W₀ S_new F_ok st
  | .projType _ s st n _ _ => CleanVal W₀ S_new F_ok s ∧ CleanVal W₀ S_new F_ok st ∧ S_new n = false
  | .projFields s n _ _ _ T _ => CleanVal W₀ S_new F_ok s ∧ S_new n = false ∧ CleanVal W₀ S_new F_ok T
  | .checkValue _ σ v t =>
      CleanEnvFor W₀ S_new F_ok v σ ∧ CleanEnvFor W₀ S_new F_ok t σ ∧
      CleanTerm W₀ S_new F_ok v ∧ CleanTerm W₀ S_new F_ok t

/-- Cleanliness postcondition on the outputs of a `Derives` judgment form. -/
def CleanOutputs (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : Form → Prop
  | .eval _ _ v => CleanVal W₀ S_new F_ok v
  | .apply _ _ r => CleanVal W₀ S_new F_ok r
  | .applySpine _ _ r => CleanVal W₀ S_new F_ok r
  | .project _ _ _ r => CleanVal W₀ S_new F_ok r
  | .strList _ _ r => CleanVal W₀ S_new F_ok r
  | .strCtor _ r => CleanVal W₀ S_new F_ok r
  | .stringType _ _ τ => CleanVal W₀ S_new F_ok τ
  | .asNat _ _ => True
  | .whnf _ r => CleanVal W₀ S_new F_ok r
  | .step _ r => CleanVal W₀ S_new F_ok r
  | .iotaK _ _ _ _ m' => CleanVal W₀ S_new F_ok m'
  | .iotaEta _ _ m' => CleanVal W₀ S_new F_ok m'
  | .iotaLit _ m' => CleanVal W₀ S_new F_ok m'
  | .iotaCheck .. => True
  | .quotCheck .. => True
  | .kCtor _ _ _ c => CleanVal W₀ S_new F_ok c
  | .structEta _ _ r => CleanVal W₀ S_new F_ok r
  | .etaProp .. => True
  | .etaFields _ _ _ _ _ r => CleanVal W₀ S_new F_ok r
  | .proofOnly .. => True
  | .fieldsProofs .. => True
  | .instMany _ _ R => CleanVal W₀ S_new F_ok R
  | .majorPremise _ _ _ D => CleanVal W₀ S_new F_ok D
  | .sameFamily .. => True
  | .convArgs .. => True
  | .conv .. => True
  | .bodiesTyped .. => True
  | .cong .. => True
  | .congBody .. => True
  | .congArgs .. => True
  | .spines .. => True
  | .sigArg .. => True
  | .teleArg .. => True
  | .etaConv .. => True
  | .etaConvFields .. => True
  | .dom _ D => CleanVal W₀ S_new F_ok D
  | .constType _ _ T => CleanVal W₀ S_new F_ok T
  | .headTy _ _ τ => CleanVal W₀ S_new F_ok τ
  | .infer _ _ _ τ => CleanVal W₀ S_new F_ok τ
  | .vtype _ _ τ => CleanVal W₀ S_new F_ok τ
  | .inst _ _ τ => CleanVal W₀ S_new F_ok τ
  | .spine _ _ _ _ τ => CleanVal W₀ S_new F_ok τ
  | .level .. => True
  | .isProp .. => True
  | .propGuard .. => True
  | .projProp .. => True
  | .projType _ _ _ _ _ τ => CleanVal W₀ S_new F_ok τ
  | .projFields _ _ _ _ _ _ R => CleanVal W₀ S_new F_ok R
  | .checkValue .. => True

private theorem piAvoids_mask_world_eq {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {v : CVal} (h : PiAvoids W v) :
    PiAvoids W₀ (maskVal W₀ S_new F_ok v) := by
  cases v <;> simp [PiAvoids, maskVal] at h ⊢
  all_goals exact (avoids_world_eq hn).mpr h

private theorem sameHead_mask_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) {hx hy : CHead}
    (chx : CleanHead W₀ S_new F_ok hx) (h : SameHead W hx hy) :
    SameHead W₀ (maskHead W₀ S_new F_ok hx) (maskHead W₀ S_new F_ok hy) := by
  cases hx <;> cases hy <;> simp [SameHead, maskHead] at h ⊢
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases h with ⟨rfl, rfl, hf1, hf2⟩
    exact ⟨rfl, rfl, hSub.classFits_of_clean chx hf1, hSub.classFits_of_clean chx hf2⟩
  · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

private theorem sameClosure_mask_world_eq {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {x y : CVal} (h : SameClosure W x y) :
    SameClosure W₀ (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y) := by
  cases x <;> cases y <;> simp [SameClosure, maskVal] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl, ha, hb, hs⟩
    exact ⟨rfl, rfl,
      fun i hna => maskEnv_cell_eq (ha i (fun h' => hna ((avoids_world_eq hn).mpr h'))),
      fun i hna => maskEnv_cell_eq (hb i (fun h' => hna ((avoids_world_eq hn).mpr h'))),
      by rw [maskEnv_subst, maskEnv_subst]; exact hs⟩

private theorem mask_isPi {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : IsPi v) : IsPi (maskVal W₀ S_new F_ok v) := by
  cases v <;> exact h

private theorem mask_not_isPi {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : ¬ IsPi v) : ¬ IsPi (maskVal W₀ S_new F_ok v) := fun hp => h (by cases v <;> exact hp)

private theorem mask_isLam {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : IsLam v) : IsLam (maskVal W₀ S_new F_ok v) := by
  cases v <;> exact h

private theorem mask_not_isTypeV {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : ¬ IsTypeV v) : ¬ IsTypeV (maskVal W₀ S_new F_ok v) := fun hp => h (by cases v <;> exact hp)

private theorem mask_not_isTypeOrLit {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : ¬ IsTypeOrLit v) : ¬ IsTypeOrLit (maskVal W₀ S_new F_ok v) := fun hp => h (by cases v <;> exact hp)

private theorem mask_not_isCtorV {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : ¬ IsCtorV v) : ¬ IsCtorV (maskVal W₀ S_new F_ok v) := fun hp => h (by
  cases v with
  | neutral hd args =>
    cases hd with
    | const _ _ cls => cases cls <;> exact hp
    | _ => exact hp
  | _ => exact hp)

private theorem mask_etaGrade {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {v : CVal} {g : Grade} (h : v.EtaGrade g) : (maskVal W₀ S_new F_ok v).EtaGrade g := by
  obtain ⟨head, args, rfl, rfl⟩ := h
  exact ⟨maskHead W₀ S_new F_ok head, maskSpine W₀ S_new F_ok args, rfl, by cases head <;> rfl⟩

private theorem absentArg_of_clean {W₀ W : World} {S_new : Std.U32 → Bool}
    (hSub : WorldSubClosed W₀ W S_new) {n : Std.U32} {k : Nat}
    (hfn : S_new n = false) (h : AbsentArg W n k) : AbsentArg W₀ n k := by
  obtain ⟨d, value, hints, k', body, t, dom, rest, hd, hdk, hs, hl_, hlt, hav, hp, hnt, hav2⟩ := h
  exact ⟨d, value, hints, k', body, t, dom, rest, (hSub.decl_clean _ hfn).trans hd, hdk, hs,
    (lamsTo_world_eq hSub.node_eq).mpr hl_, hlt, (avoids_world_eq hSub.node_eq).mpr hav,
    (pisTo_world_eq hSub.node_eq).mpr hp, hSub.node_eq.symm ▸ hnt,
    (avoids_world_eq hSub.node_eq).mpr hav2⟩

private theorem natCtor_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new) {k : Nat} {v : CVal}
    (h : NatCtor W k v) : NatCtor W₀ k (maskVal W₀ S_new F_ok v) ∧ CleanVal W₀ S_new F_ok v := by
  have hk := hSub.known_eq
  cases k with
  | zero =>
    obtain ⟨z, hrs, hnm⟩ := h
    have hfz := hKnown.2.1 z (hk ▸ hrs.1)
    obtain ⟨hnm', cc⟩ := hSub.named_of_clean (F_ok := F_ok) hfz hnm
    exact ⟨⟨z, hSub.reservedSafe_of_clean hfz ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cc⟩
  | succ k' =>
    obtain ⟨s, hrs, cls, hf, rfl⟩ := h
    have hfs := hKnown.2.2.1 s (hk ▸ hrs.1)
    exact ⟨⟨s, hSub.reservedSafe_of_clean hfs ⟨hk.symm ▸ hrs.1, hrs.2⟩,
      cls, hSub.classFits_of_clean hfs hf, rfl⟩, ⟨hfs, ⟨trivial, trivial⟩⟩⟩

private theorem cleanSpine_append_left {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs ys : List CVal} (h : CleanSpine W S_new F_ok (xs ++ ys)) : CleanSpine W S_new F_ok xs :=
  cleanSpine_iff.mpr fun v hv => (cleanSpine_iff.mp h) v (List.mem_append_left ys hv)

private theorem cleanSpine_append_single {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} {a : CVal} (h : CleanSpine W S_new F_ok (xs ++ [a])) : CleanVal W S_new F_ok a :=
  (cleanSpine_iff.mp h) a (List.mem_append_right xs (List.mem_singleton_self a))

private theorem maskEnv_under (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (σ : CEnv) (u : Lvl) : u.under (maskEnv W₀ S_new F_ok σ) = u.under σ := by
  cases σ; rfl

/-- **Main B3-Opt1 Strengthening Theorem (avoided-aware `CleanEnvFor` + `maskForm`):**
any Stage-1 `Derives W Δ f` on clean inputs (allowing arbitrary dirty cells in `σ` at indices
avoided by the term) produces clean outputs and replays as `Derives W₀ Δ₀ (maskForm W₀ S_new F_ok f)`
in the predecessor world `W₀` and ordinary-only local frame `Δ₀` (simultaneously dropping `S_new`,
earlier recursive-field locals, and avoided dirty `σ` cells). -/
theorem derives_strengthen_stage1 {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hKnown : KnownClean W₀ S_new)
    {Δ Δ₀ : Ctx} {f : Form} (h : Derives W Δ f)
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok f) :
    CleanOutputs W₀ S_new F_ok f ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok f) := by
  have hn := hSub.node_eq
  have hl := hSub.level_eq
  have hk := hSub.known_eq
  induction h generalizing Δ₀ with
  | bound h1 h2 =>
    have cv := cleanEnvFor_bound (hn.symm ▸ h1) h2 hin.1
    exact ⟨cv, .bound (hn.symm ▸ h1) (maskEnv_cell_some h2 cv)⟩
  | free h1 h2 h3 =>
    have hfok : F_ok _ := hin.2.2.1 _ (.free (hn.symm ▸ h1))
    have hloc0 := hLoc.index_closed _ _ h2 (h3 ▸ hfok)
    exact ⟨⟨⟨h3 ▸ hfok, hLoc.clean_ty _ _ h2 (h3 ▸ hfok), fun e he => hLoc.clean_val _ _ e h2 (h3 ▸ hfok) he⟩, trivial⟩,
      .free (hn.symm ▸ h1) hloc0 h3⟩
  | sort h1 h2 h3 =>
    subst h3
    exact ⟨trivial, .sort (hn.symm ▸ h1) (hl.symm ▸ h2)
      (congrArg CVal.sort (maskEnv_under W₀ S_new F_ok _ _).symm)⟩
  | const h1 h2 h3 h4 =>
    subst h4
    have hfn := hin.2.1 _ (.const (hn.symm ▸ h1))
    exact ⟨⟨hfn, trivial⟩, .const (hn.symm ▸ h1) (hSub.args_eq.trans h2)
      (hSub.classFits_of_clean hfn h3)
      (by simp only [maskVal, maskHead, maskSpine, CVal.neutral.injEq, CHead.const.injEq, and_true, true_and]; congr 1; funext u; exact (maskEnv_under W₀ S_new F_ok _ u).symm)⟩
  | nat h1 => exact ⟨trivial, .nat (hn.symm ▸ h1)⟩
  | str h1 =>
    exact ⟨hin.2.2.2 (.str (hn.symm ▸ h1)), .str (hn.symm ▸ h1)⟩
  | lam h1 h2 h3 =>
    have h1' := hn.symm ▸ h1
    have hd : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1 i (.lamDom h1' hi),
        fun hs => hin.2.2.2 (.lamDom h1' hs)⟩
    have hb : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1 i (.lamBody h1' hi),
        fun hs => hin.2.2.2 (.lamBody h1' hs)⟩
    have hσ' := cleanEnvFor_agree_symm hn h2 hin.1
    exact ⟨⟨hd, hb, cleanEnvFor_lamDom h1' hσ', cleanEnvFor_lamBody h1' hσ'⟩,
      .lam h1' (maskEnv_agree hn h2) (maskEnv_restricts h3)⟩
  | pi h1 h2 h3 =>
    have h1' := hn.symm ▸ h1
    have hd : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.piDom h1' hc), fun i hi => hin.2.2.1 i (.piDom h1' hi),
        fun hs => hin.2.2.2 (.piDom h1' hs)⟩
    have hb : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.piBody h1' hc), fun i hi => hin.2.2.1 i (.piBody h1' hi),
        fun hs => hin.2.2.2 (.piBody h1' hs)⟩
    have hσ' := cleanEnvFor_agree_symm hn h2 hin.1
    exact ⟨⟨hd, hb, cleanEnvFor_piDom h1' hσ', cleanEnvFor_piBody h1' hσ'⟩,
      .pi h1' (maskEnv_agree hn h2) (maskEnv_restricts h3)⟩
  | app h1 _ _ _ ih1 ih2 ih3 =>
    have h1' := hn.symm ▸ h1
    have hf : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
        fun hs => hin.2.2.2 (.appL h1' hs)⟩
    have ha : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
        fun hs => hin.2.2.2 (.appR h1' hs)⟩
    obtain ⟨cF, dF⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
    obtain ⟨cA, dA⟩ := ih2 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
    obtain ⟨cR, dR⟩ := ih3 hLoc ⟨cF, cA⟩
    exact ⟨cR, .app h1' dF dA dR⟩
  | letE h1 _ _ ih1 ih2 =>
    have h1' := hn.symm ▸ h1
    have hv : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.letVal h1' hc), fun i hi => hin.2.2.1 i (.letVal h1' hi),
        fun hs => hin.2.2.2 (.letVal h1' hs)⟩
    have hb : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.letBody h1' hc), fun i hi => hin.2.2.1 i (.letBody h1' hi),
        fun hs => hin.2.2.2 (.letBody h1' hs)⟩
    obtain ⟨cx, dx⟩ := ih1 hLoc ⟨cleanEnvFor_letVal h1' hin.1, hv⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨cleanEnvFor_push (cleanEnvFor_letBody h1' hin.1) cx, hb⟩
    rw [maskForm, maskEnv_push_clean cx] at dr
    exact ⟨cr, .letE h1' dx dr⟩
  | proj h1 _ _ ih1 ih2 =>
    have h1' := hn.symm ▸ h1
    have hfn := hin.2.1 _ (.projOwner h1')
    have hs : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.projRecv h1' hc), fun i hi => hin.2.2.1 i (.projRecv h1' hi),
        fun hst => hin.2.2.2 (.projRecv h1' hst)⟩
    obtain ⟨cS, dS⟩ := ih1 hLoc ⟨cleanEnvFor_projRecv h1' hin.1, hs⟩
    obtain ⟨cR, dR⟩ := ih2 hLoc ⟨cS, hfn⟩
    exact ⟨cR, .proj h1' dS dR⟩
  | beta _ ih =>
    obtain ⟨cr, dr⟩ := ih hLoc ⟨cleanEnvFor_push hin.1.2.2.2 hin.2, hin.1.2.1⟩
    rw [maskForm, maskEnv_push_clean hin.2] at dr
    exact ⟨cr, .beta dr⟩
  | succLit h1 => exact ⟨trivial, .succLit (hk.symm ▸ h1)⟩
  | @neutralApp _ h_ args a h1 =>
    refine ⟨⟨hin.1.1, cleanSpine_append hin.1.2 ⟨hin.2, trivial⟩⟩, ?_⟩
    change Derives W₀ Δ₀ (.apply (.neutral (maskHead W₀ S_new F_ok h_) (maskSpine W₀ S_new F_ok args))
      (maskVal W₀ S_new F_ok a)
      (.neutral (maskHead W₀ S_new F_ok h_) (maskSpine W₀ S_new F_ok (args ++ [a]))))
    rw [maskSpine_append, maskSpine, maskSpine]
    refine .neutralApp ⟨?_, ?_⟩
    · rintro ⟨n, us, k, hkn, hhd, hsp, ha⟩
      have hhd0 : h_ = .const n us .Constructor := by cases h_ <;> simp [maskHead] at hhd; rcases hhd with ⟨rfl, rfl, rfl⟩; rfl
      have hsp0 : args = [] := by cases args <;> simp [maskSpine] at hsp; rfl
      have ha0 : a = .nat k := by cases a <;> simp [maskVal] at ha; subst ha; rfl
      exact h1.1 ⟨n, us, k, hk ▸ hkn, hhd0, hsp0, ha0⟩
    · intro n us k hhd hsp ha
      have hhd0 : h_ = .const n us .Constructor := by cases h_ <;> simp [maskHead] at hhd; rcases hhd with ⟨rfl, rfl, rfl⟩; rfl
      have hsp0 : args = [] := by cases args <;> simp [maskSpine] at hsp; rfl
      have ha0 : a = .nat k := by cases a <;> simp [maskVal] at ha; subst ha; rfl
      subst hhd0
      exact hSub.classIs_of_clean hin.1.1 (h1.2 n us k rfl hsp0 ha0)
  | applySpineNil => exact ⟨hin.1, .applySpineNil⟩
  | applySpineCons _ _ ih1 ih2 =>
    obtain ⟨cf', df'⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨cf', hin.2.2⟩
    exact ⟨cr, .applySpineCons df' dr⟩
  | @ctorProjNever _ c us args n i d p f r h1 h2 h3 h4 h5 =>
    have hfc : S_new c = false := hin.1.1
    have hd0 : W₀.decl c = some d := (hSub.decl_clean c hfc).trans h1
    have hfn : S_new n = false := hin.2
    have h5' : NeverZeroOwner W₀ n := by
      obtain ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, u, hdn, hkn, hlv, hpos⟩ := h5
      exact ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, u,
        (hSub.decl_clean n hfn).trans hdn, hkn, hl.symm ▸ hlv, hpos⟩
    exact ⟨cleanSpine_getElem? hin.1.2 h4, .ctorProjNever hd0 h2 (by rw [maskSpine_length]; exact h3) (maskSpine_getElem? W₀ S_new F_ok h4) h5'⟩
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    have hfc : S_new _ = false := hin.1.1
    have hd0 : W₀.decl _ = some _ := (hSub.decl_clean _ hfc).trans h1
    obtain ⟨cA, dA⟩ := ih1 (hLoc.rescope _ _ _ _) hin.1
    obtain ⟨_, dT⟩ := ih2 hLoc ⟨hin.1, cA, hin.2⟩
    exact ⟨cleanSpine_getElem? hin.1.2 h4, .ctorProjChecked hd0 h2 (by rw [maskSpine_length]; exact h3) (maskSpine_getElem? W₀ S_new F_ok h4) dA dT⟩
  | @neutralProj _ s n i h1 =>
    refine ⟨⟨⟨hin.2, hin.1⟩, trivial⟩, .neutralProj ?_⟩
    cases s with
    | neutral hd args =>
      cases hd with
      | const c us cls =>
        cases cls with
        | Constructor =>
          obtain ⟨d, hd, hbad⟩ := h1
          exact ⟨d, (hSub.decl_clean c hin.1.1).trans hd, fun n' p f hdk => by
            rw [maskSpine_length]; exact hbad n' p f hdk⟩
        | _ => trivial
      | _ => trivial
    | str _ => trivial
    | _ => cases h1
  | strProj _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cc, dc⟩ := ih1 hLoc hin.1
    obtain ⟨cc', dc'⟩ := ih2 hLoc cc
    obtain ⟨cr, dr⟩ := ih3 hLoc ⟨cc', hin.2⟩
    exact ⟨cr, .strProj dc dc' dr⟩
  | strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    have hSK := hin
    have hfCh := hSK.2.2.1 _ (hk ▸ h1.1)
    have hfNi := hSK.2.2.2.2.2.1 _ (hk ▸ h2.1)
    have hfOl := hSK.2.1 _ (hk ▸ h5.1)
    obtain ⟨h6', cCh⟩ := hSub.named_of_clean (F_ok := F_ok) hfCh h6
    obtain ⟨h7', cNi⟩ := hSub.named_of_clean (F_ok := F_ok) hfNi h7
    obtain ⟨cr, dr⟩ := ih1 hLoc ⟨cNi, cCh⟩
    exact ⟨cr, .strNil (hSub.known_of_clean hfCh ⟨hk.symm ▸ h1.1, h1.2⟩)
      (hSub.known_of_clean hfNi ⟨hk.symm ▸ h2.1, h2.2⟩)
      (hk.symm ▸ h3) (hk.symm ▸ h4)
      (hSub.known_of_clean hfOl ⟨hk.symm ▸ h5.1, h5.2⟩)
      h6' h7' dr (fun hc => (ih2 hc hLoc cr).2)⟩
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    have hSK := hin
    have hfCh := hSK.2.2.1 _ (hk ▸ h2.1)
    have hfCo := hSK.2.2.2.2.2.2 _ (hk ▸ h3.1)
    have hfCn := hSK.2.2.2.1 _ (hk ▸ h4.1)
    obtain ⟨cL, dL⟩ := ih1 hLoc hSK
    obtain ⟨h5', cCh⟩ := hSub.named_of_clean (F_ok := F_ok) hfCh h5
    obtain ⟨h6', cCo⟩ := hSub.named_of_clean (F_ok := F_ok) hfCo h6
    obtain ⟨h7', cCn⟩ := hSub.named_of_clean (F_ok := F_ok) hfCn h7
    obtain ⟨c1, d1⟩ := ih2 hLoc ⟨cCo, cCh⟩
    obtain ⟨c2, d2⟩ := ih3 hLoc ⟨cCn, trivial⟩
    obtain ⟨c3, d3⟩ := ih4 hLoc ⟨c1, c2⟩
    obtain ⟨cr, dr⟩ := ih5 hLoc ⟨c3, cL⟩
    exact ⟨cr, .strCons dL
      (hSub.known_of_clean hfCh ⟨hk.symm ▸ h2.1, h2.2⟩)
      (hSub.known_of_clean hfCo ⟨hk.symm ▸ h3.1, h3.2⟩)
      (hSub.known_of_clean hfCn ⟨hk.symm ▸ h4.1, h4.2⟩)
      h5' h6' h7' d1 d2 d3 dr (fun hc => (ih6 hc hLoc cr).2)⟩
  | strCtor h1 _ h3 h4 _ ih1 ih2 =>
    have hSK := hin
    obtain ⟨hkn, d, value, hints, dom, body, hd, hdk, hs, hval⟩ := h3
    have hfOl := hSK.2.1 _ (hk ▸ hkn)
    obtain ⟨cL, dL⟩ := ih1 hLoc hSK
    obtain ⟨h4', cOl⟩ := hSub.named_of_clean (F_ok := F_ok) hfOl h4
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨cOl, cL⟩
    exact ⟨cr, .strCtor (hn.symm ▸ h1) dL
      ⟨hk.symm ▸ hkn, d, value, hints, dom, body, (hSub.decl_clean _ hfOl).trans hd, hdk, hs, hn.symm ▸ hval⟩
      h4' dr⟩
  | stringIO h1 h2 =>
    have hfStr := hin.1 _ (hk ▸ h1.1)
    obtain ⟨h2', cτ⟩ := hSub.named_of_clean (F_ok := F_ok) hfStr h2
    exact ⟨cτ, .stringIO (hSub.known_of_clean hfStr ⟨hk.symm ▸ h1.1, h1.2⟩) h2'⟩
  | stringFullSchema h1 h2 h3 =>
    have hfStr := hin.1 _ (hk ▸ h1.1)
    obtain ⟨h2', cτ⟩ := hSub.named_of_clean (F_ok := F_ok) hfStr h2
    exact ⟨cτ, .stringFullSchema (hSub.known_of_clean hfStr ⟨hk.symm ▸ h1.1, h1.2⟩) h2'
      (hSub.stringTypeSchema_of hKnown hin h3)⟩
  | stringFull h1 h2 h3 h4 h5 h6 _ h8 h9 _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hSK := hin
    have hfStr := hSK.1 _ (hk ▸ h2.1)
    have hfOl := hSK.2.1 _ (hk ▸ h8.1)
    obtain ⟨h3', cτ⟩ := hSub.named_of_clean (F_ok := F_ok) hfStr h3
    obtain ⟨h9', cOl⟩ := hSub.named_of_clean (F_ok := F_ok) hfOl h9
    obtain ⟨cL, dL⟩ := ih1 hLoc hSK
    obtain ⟨cCt, dCt⟩ := ih2 hLoc ⟨cOl, cL⟩
    obtain ⟨cAct, dAct⟩ := ih3 hLoc cCt
    exact ⟨cτ, .stringFull (hn.symm ▸ h1)
      (hSub.known_of_clean hfStr ⟨hk.symm ▸ h2.1, h2.2⟩) h3'
      ((hSub.decl_clean _ hfStr).trans h4) h5 (fun hu => h6 (hLoc.unsafe_eq ▸ hu))
      dL (hSub.known_of_clean hfOl ⟨hk.symm ▸ h8.1, h8.2⟩) h9' dCt dAct
      (fun hd => (ih4 hd hLoc ⟨cAct, cτ⟩).2) (fun hd => (ih5 hd hLoc ⟨cτ, cAct⟩).2)⟩
  | asNatLit _ ih => exact ⟨trivial, .asNatLit (ih hLoc hin).2⟩
  | asNatZero _ h2 ih =>
    obtain ⟨_, d1⟩ := ih hLoc hin
    have hfz := hKnown.2.1 _ (hk ▸ h2.1)
    exact ⟨trivial, .asNatZero d1 (hSub.reservedSafe_of_clean hfz ⟨hk.symm ▸ h2.1, h2.2⟩)⟩
  | asNatSucc _ h2 _ ih1 ih2 =>
    obtain ⟨cw, d1⟩ := ih1 hLoc hin
    have hfs := hKnown.2.2.1 _ (hk ▸ h2.1)
    exact ⟨trivial, .asNatSucc d1 (hSub.reservedSafe_of_clean hfs ⟨hk.symm ▸ h2.1, h2.2⟩)
      (ih2 hLoc cw.2.1).2⟩
  | whnfRefl => exact ⟨hin, .whnfRefl⟩
  | whnfStep _ _ ih1 ih2 =>
    obtain ⟨cv', d1⟩ := ih1 hLoc hin
    obtain ⟨cr, d2⟩ := ih2 hLoc cv'
    exact ⟨cr, .whnfStep d1 d2⟩
  | stepLocal _ _ h3 ih1 ih2 =>
    have hloc0 := hLoc.index_closed _ _ h3 hin.1.1
    have hct := hin.1.2.2 _ rfl
    obtain ⟨ch, dh⟩ := ih1 hLoc ⟨cleanEnvFor_empty _ _ _ _, hct⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨ch, hin.2⟩
    exact ⟨cr, .stepLocal dh dr hloc0⟩
  | stepProj _ _ _ ih1 ih2 ih3 =>
    obtain ⟨crv', d1⟩ := ih1 hLoc hin.1.2
    obtain ⟨cg, d2⟩ := ih2 hLoc ⟨crv', hin.1.1⟩
    obtain ⟨cr, d3⟩ := ih3 hLoc ⟨cg, hin.2⟩
    exact ⟨cr, .stepProj d1 d2 d3⟩
  | @stepNative _ n us a b op x y r h1 h2 h3 _ _ h6 ih1 ih2 =>
    have hfn : S_new n = false := hin.1
    obtain ⟨_, d1⟩ := ih1 hLoc hin.2.1
    obtain ⟨_, d2⟩ := ih2 hLoc hin.2.2.1
    have h6' : NativeResult W₀ op x y (maskVal W₀ S_new F_ok r) ∧ CleanVal W₀ S_new F_ok r := by
      cases op with
      | Beq =>
        simp only [NativeResult] at h6 ⊢
        by_cases hxy : (x == y) = true
        · simp only [hxy] at h6 ⊢
          obtain ⟨b', hrs, hnm⟩ := h6
          have hfb := hKnown.2.2.2.1 b' (hk ▸ hrs.1)
          obtain ⟨hnm', cb⟩ := hSub.named_of_clean (F_ok := F_ok) hfb hnm
          exact ⟨⟨b', hSub.reservedSafe_of_clean hfb ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cb⟩
        · simp only [hxy] at h6 ⊢
          obtain ⟨b', hrs, hnm⟩ := h6
          have hfb := hKnown.2.2.2.2 b' (hk ▸ hrs.1)
          obtain ⟨hnm', cb⟩ := hSub.named_of_clean (F_ok := F_ok) hfb hnm
          exact ⟨⟨b', hSub.reservedSafe_of_clean hfb ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cb⟩
      | Ble =>
        simp only [NativeResult] at h6 ⊢
        by_cases hxy : x ≤ y
        · simp only [hxy, ↓reduceIte] at h6 ⊢
          obtain ⟨b', hrs, hnm⟩ := h6
          have hfb := hKnown.2.2.2.1 b' (hk ▸ hrs.1)
          obtain ⟨hnm', cb⟩ := hSub.named_of_clean (F_ok := F_ok) hfb hnm
          exact ⟨⟨b', hSub.reservedSafe_of_clean hfb ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cb⟩
        · simp only [hxy, ↓reduceIte] at h6 ⊢
          obtain ⟨b', hrs, hnm⟩ := h6
          have hfb := hKnown.2.2.2.2 b' (hk ▸ hrs.1)
          obtain ⟨hnm', cb⟩ := hSub.named_of_clean (F_ok := F_ok) hfb hnm
          exact ⟨⟨b', hSub.reservedSafe_of_clean hfb ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cb⟩
      | _ => simp only [NativeResult] at h6 ⊢; subst h6; exact ⟨rfl, trivial⟩
    exact ⟨h6'.2, .stepNative (hSub.classIs_of_clean hfn h1) (hSub.natOp_eq.symm ▸ h2)
      (hSub.authorized_eq.symm ▸ h3) d1 d2 h6'.1⟩
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    have hfn : S_new _ = false := hin.1
    have hd0 := (hSub.decl_clean _ hfn).trans h1
    have hval : CleanTerm W₀ S_new F_ok _ :=
      (hSub.decl_def_clean _ _ _ _ hd0 h3 h2).mono_free (fun _ h => False.elim h)
    obtain ⟨ch, dh⟩ := ih1 hLoc ⟨cleanEnvFor_of_isRoot h5, hval⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨ch, hin.2⟩
    exact ⟨cr, .stepDelta hd0 h2 h3 h4 (maskEnv_isRoot h5) dh dr⟩
  | stepIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rename_i m3 _ _ _ _ _ _ _ _ _ _ _
    have hfn : S_new _ = false := hin.1
    have hd0 := (hSub.decl_clean _ hfn).trans h1
    have hfi := hSub.row_closed _ _ _ hd0 (.recInduct hd0 h2)
    have cm0 := cleanSpine_getElem? hin.2 h4
    obtain ⟨cm1, d1⟩ := ih1 hLoc ⟨hfi, cm0⟩
    obtain ⟨cm2, d2⟩ := ih2 hLoc ⟨hfi, cm1⟩
    obtain ⟨cm3, d3⟩ := ih3 hLoc cm2
    obtain ⟨cc, d4⟩ := ih4 hLoc cm3
    have hfc : S_new _ = false := cc.1
    have hcd0 := (hSub.decl_clean _ hfc).trans h10
    have hruleMem : _ ∈ _ := List.mem_of_find?_eq_some h9
    have hrhs : CleanTerm W₀ S_new F_ok _ :=
      (hSub.decl_rec_clean _ _ _ _ _ _ _ _ _ _ hd0 h2 hruleMem).mono_free (fun _ h => False.elim h)
    obtain ⟨_, d5⟩ := ih5 hLoc ⟨hfn, cleanSpine_take hin.2 _, cc⟩
    obtain ⟨crhs, d6⟩ := ih6 hLoc ⟨cleanEnvFor_of_isRoot h15, hrhs⟩
    obtain ⟨cr, d7⟩ := ih7 hLoc ⟨crhs, cleanSpine_append (cleanSpine_append (cleanSpine_take hin.2 _) (cleanSpine_drop cc.2 _))
      (cleanSpine_drop hin.2 _)⟩
    rw [maskForm, maskSpine_take] at d5
    rw [maskForm, maskSpine_append, maskSpine_append, maskSpine_take, maskSpine_drop, maskSpine_drop] at d7
    exact ⟨cr, .stepIota hd0 h2 h3 (maskSpine_getElem? W₀ S_new F_ok h4) d1 d2 d3 d4 h9 hcd0 h11
      h12 (by rw [maskSpine_length]; exact h13) (by cases m3 <;> exact d5) (maskEnv_isRoot h15) d6
      (by rw [maskSpine_length]; exact d7)⟩
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    have hfn : S_new _ = false := hin.1
    have cm0 := cleanSpine_getElem? hin.2 h3
    obtain ⟨cmk, d1⟩ := ih1 hLoc cm0
    have hfmc : S_new _ = false := cmk.1
    obtain ⟨_, d2⟩ := ih2 hLoc ⟨hfn, cleanSpine_take hin.2 _, cmk⟩
    have cf := cleanSpine_getElem? hin.2 h6
    have crep := cmk.2.2.2.1
    obtain ⟨cr1, d3⟩ := ih3 hLoc ⟨cf, crep⟩
    obtain ⟨cr, d4⟩ := ih4 hLoc ⟨cr1, cleanSpine_drop hin.2 _⟩
    rw [maskForm, maskSpine_take] at d2
    rw [maskForm, maskSpine_drop] at d4
    exact ⟨cr, .stepQuot h1 (hSub.classIs_of_clean hfn h2) (maskSpine_getElem? W₀ S_new F_ok h3)
      d1 d2 (maskSpine_getElem? W₀ S_new F_ok h6) d3 d4 (hSub.classIs_of_clean hfmc h9)⟩
  | iotaPlain => exact ⟨hin.2, .iotaPlain⟩
  | iotaKLike _ ih =>
    obtain ⟨cc, dc⟩ := ih hLoc hin
    exact ⟨cc, .iotaKLike dc⟩
  | etaSame => exact ⟨hin.2, .etaSame⟩
  | etaExpand h1 _ ih =>
    obtain ⟨cr, dr⟩ := ih hLoc hin
    exact ⟨cr, .etaExpand (mask_not_isCtorV h1) dr⟩
  | litSame => exact ⟨hin, .litSame⟩
  | @litNat _ k c h1 =>
    cases k with
    | zero =>
      obtain ⟨z, hrs, hnm⟩ := h1
      have hfz := hKnown.2.1 z (hk ▸ hrs.1)
      obtain ⟨hnm', cc⟩ := hSub.named_of_clean (F_ok := F_ok) hfz hnm
      exact ⟨cc, .litNat ⟨z, hSub.reservedSafe_of_clean hfz ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩⟩
    | succ k' =>
      obtain ⟨s, hrs, cls, hf, rfl⟩ := h1
      have hfs := hKnown.2.2.1 s (hk ▸ hrs.1)
      exact ⟨⟨hfs, ⟨trivial, trivial⟩⟩,
        .litNat ⟨s, hSub.reservedSafe_of_clean hfs ⟨hk.symm ▸ hrs.1, hrs.2⟩,
          cls, hSub.classFits_of_clean hfs hf, rfl⟩⟩
  | litStr _ _ ih1 ih2 =>
    obtain ⟨cc, dc⟩ := ih1 hLoc hin
    obtain ⟨cc', dc'⟩ := ih2 hLoc cc
    exact ⟨cc', .litStr dc dc'⟩
  | checkK => exact ⟨trivial, .checkK⟩
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cE, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cS, d2⟩ := ih2 hLoc cE
    obtain ⟨_, d3⟩ := ih3 hLoc cS
    have hfc : S_new _ = false := hin.2.2.1
    have hcd0 := (hSub.decl_clean _ hfc).trans h5
    obtain ⟨cI, d4⟩ := ih4 hLoc cE
    obtain ⟨_, d5⟩ := ih5 hLoc ⟨cleanSpine_take hin.2.2.2 _, cleanSpine_take cI.2 _⟩
    rw [maskForm, maskSpine_take, maskSpine_take] at d5
    exact ⟨trivial, .checkPositive d1 d2 d3 h4 hcd0 h6 (by rw [maskSpine_length]; exact h7) d4
      (by rw [maskSpine_length]; exact h9) d5⟩
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cE, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cS, d2⟩ := ih2 hLoc cE
    obtain ⟨_, d3⟩ := ih3 hLoc cS
    obtain ⟨cA, d4⟩ := ih4 (hLoc.rescope _ _ _ _) hin.2.2
    obtain ⟨_, d5⟩ := ih5 hLoc ⟨cA, cE⟩
    exact ⟨trivial, .checkFamily d1 d2 d3 d4 d5⟩
  | quotPositive h1 h2 h3 _ ih =>
    have ca := cleanSpine_getElem? hin.2.1 h2
    have cr := cleanSpine_getElem? hin.2.1 h3
    have cx0 := hin.2.2.2.1
    have cx1 := hin.2.2.2.2.1
    obtain ⟨_, d1⟩ := ih hLoc ⟨⟨cx0, cx1, trivial⟩, ⟨ca, cr, trivial⟩⟩
    exact ⟨trivial, .quotPositive h1 (maskSpine_getElem? W₀ S_new F_ok h2)
      (maskSpine_getElem? W₀ S_new F_ok h3) d1⟩
  | quotFamily _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cE, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cA, d2⟩ := ih2 (hLoc.rescope _ _ _ _) hin.2.2
    obtain ⟨_, d3⟩ := ih3 hLoc ⟨cA, cE⟩
    exact ⟨trivial, .quotFamily d1 d2 d3⟩
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    subst h3
    have hfi : S_new _ = false := hin.1
    have hd0 := (hSub.decl_clean _ hfi).trans h5
    have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h6 (List.mem_of_head? h7))
    obtain ⟨cty, d1⟩ := ih1 hLoc hin.2
    obtain ⟨cI, d2⟩ := ih2 hLoc cty
    obtain ⟨h8', ccc⟩ := hSub.named_of_clean (F_ok := F_ok) hfc h8
    obtain ⟨cc, d3⟩ := ih3 hLoc ⟨ccc, cleanSpine_take cI.2 _⟩
    obtain ⟨cct, d4⟩ := ih4 hLoc cc
    rw [maskForm, maskSpine_take] at d3
    exact ⟨cc, .kCtor d1 d2 rfl (by rw [maskSpine_length]; exact h4) hd0 h6 h7 h8' d3 d4
      (fun hd => (ih5 hd hLoc ⟨cct, cI⟩).2) (fun hd => (ih6 hd hLoc ⟨cI, cct⟩).2)⟩
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfi : S_new _ = false := hin.1
    have hd0 := (hSub.decl_clean _ hfi).trans h6
    have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h7 (List.mem_of_getElem? h9))
    have hcd0 := (hSub.decl_clean _ hfc).trans h10
    obtain ⟨cty, d1⟩ := ih1 (hLoc.rescope _ _ _ _) hin.2
    obtain ⟨cI, d2⟩ := ih2 hLoc cty
    obtain ⟨_, d3⟩ := ih3 hLoc ⟨cI, hfi, cI.2⟩
    obtain ⟨h13', ccc⟩ := hSub.named_of_clean (F_ok := F_ok) hfc h13
    obtain ⟨cr0, d4⟩ := ih4 hLoc ⟨ccc, cleanSpine_take cI.2 _⟩
    obtain ⟨cr, d5⟩ := ih5 hLoc ⟨hin.2, hfi, cr0⟩
    rw [maskForm, maskSpine_take] at d4
    exact ⟨cr, .structEta
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk_, hlen⟩ := h1
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, (hSub.decl_clean _ hfi).trans hd, hk_, hlen⟩)
      (mask_etaGrade h2) d1 d2 d3 hd0 h7
      (by rcases h8 with h | ⟨lv, hlv, hpos⟩
          · exact .inl h
          · exact .inr ⟨lv, hl.symm ▸ hlv, hpos⟩)
      h9 hcd0 h11 (by rw [maskSpine_length]; exact h12) h13' d4 d5⟩
  | etaNotProp _ ih => exact ⟨trivial, .etaNotProp (ih hLoc hin.1).2⟩
  | etaProofOnly _ _ ih1 ih2 =>
    exact ⟨trivial, .etaProofOnly (ih1 hLoc hin.1).2 (ih2 hLoc ⟨hin.2.1, hin.2.2⟩).2⟩
  | etaFieldsDone => exact ⟨hin.2.2, .etaFieldsDone⟩
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cp, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨ca', d2⟩ := ih2 hLoc ⟨hin.2.2, cp⟩
    obtain ⟨cr, d3⟩ := ih3 hLoc ⟨hin.1, hin.2.1, ca'⟩
    exact ⟨cr, .etaFieldsNext h1 d1 d2 d3⟩
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 =>
    have hfi : S_new _ = false := hin.1
    have hd0 := (hSub.decl_clean _ hfi).trans h1
    have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h2 (List.mem_of_getElem? h3))
    obtain ⟨cT0, d1⟩ := ih1 hLoc hfc
    obtain ⟨cT, d2⟩ := ih2 hLoc ⟨cT0, cleanSpine_take hin.2 _⟩
    obtain ⟨_, d3⟩ := ih3 hLoc cT
    rw [maskForm, maskSpine_take] at d2
    exact ⟨trivial, .proofOnly hd0 h2 h3 (by rw [maskSpine_length]; exact h4) d1 d2 d3⟩
  | fieldsEnd _ h2 ih =>
    exact ⟨trivial, .fieldsEnd (ih hLoc hin).2 (mask_not_isPi h2)⟩
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨_, d3⟩ := ih3 hLoc cD
    obtain ⟨cB, d4⟩ := ih4 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    obtain ⟨_, d5⟩ := ih5 hLoc cB
    exact ⟨trivial, .fieldsStep d1 (mask_isPi h2) d2 d3 (mask_below.1 h5) (mask_below.1 h6) d4 d5⟩
  | instManyNil => exact ⟨hin.1, .instManyNil⟩
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cT', d2⟩ := ih2 hLoc ⟨cP, hin.2.1⟩
    obtain ⟨cR, d3⟩ := ih3 hLoc ⟨cT', hin.2.2⟩
    exact ⟨cR, .instManyCons d1 (mask_isPi h2) d2 d3⟩
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cT0, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cT, d2⟩ := ih2 hLoc ⟨cT0, hin.2⟩
    obtain ⟨cP, d3⟩ := ih3 hLoc cT
    obtain ⟨cD, d4⟩ := ih4 hLoc cP
    exact ⟨cD, .majorPremise d1 d2 d3 (mask_isPi h4) d4⟩
  | sameFamily _ _ h3 _ ih1 ih2 ih3 =>
    obtain ⟨c1, d1⟩ := ih1 hLoc hin.1
    obtain ⟨c2, d2⟩ := ih2 hLoc hin.2
    obtain ⟨_, d3⟩ := ih3 hLoc ⟨c1.2, c2.2⟩
    exact ⟨trivial, .sameFamily d1 d2 (by rw [maskSpine_length, maskSpine_length]; exact h3) d3⟩
  | convArgsNil => exact ⟨trivial, .convArgsNil⟩
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .convArgsCons (fun hd => (ih1 hd hLoc ⟨hin.1.1, hin.2.1⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1, hin.1.1⟩).2) (ih3 hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | convRefl => exact ⟨trivial, .convRefl⟩
  | convCong _ ih => exact ⟨trivial, .convCong (ih hLoc hin).2⟩
  | convStepL _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cx', d1⟩ := ih1 hLoc hin.1
    exact ⟨trivial, .convStepL d1 (fun hd => (ih2 hd hLoc ⟨cx', hin.2⟩).2)
      (fun hd => (ih3 hd hLoc ⟨hin.2, cx'⟩).2)⟩
  | convStepR _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cy', d1⟩ := ih1 hLoc hin.2
    exact ⟨trivial, .convStepR d1 (fun hd => (ih2 hd hLoc ⟨hin.1, cy'⟩).2)
      (fun hd => (ih3 hd hLoc ⟨cy', hin.1⟩).2)⟩
  | convWhnfL _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cx', d1⟩ := ih1 hLoc hin.1
    exact ⟨trivial, .convWhnfL d1 (fun hd => (ih2 hd hLoc ⟨cx', hin.2⟩).2)
      (fun hd => (ih3 hd hLoc ⟨hin.2, cx'⟩).2)⟩
  | convWhnfR _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cy', d1⟩ := ih1 hLoc hin.2
    exact ⟨trivial, .convWhnfR d1 (fun hd => (ih2 hd hLoc ⟨hin.1, cy'⟩).2)
      (fun hd => (ih3 hd hLoc ⟨cy', hin.1⟩).2)⟩
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    obtain ⟨_, d7⟩ := ih7 hLoc ⟨hin.1.1, hin.1.2.1, hin.1.2.2.2, hin.2.1, hin.2.2.1, hin.2.2.2.2, cdx⟩
    exact ⟨trivial, .convLam d1 d2
      (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
      (mask_below.2.2 h5) (mask_below.2.2 h6) (mask_below.1 h7) (mask_below.1 h8) d5 d6 d7
      (fun hd => (ih8 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih9 hd hLoc ⟨cby, cbx⟩).2)⟩
  | convLamNested _ _ _ _ h5 h6 h7 h8 _ _ h11 h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    exact ⟨trivial, .convLamNested d1 d2
      (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
      (mask_below.2.2 h5) (mask_below.2.2 h6) (mask_below.1 h7) (mask_below.1 h8) d5 d6
      (mask_isLam h11) (mask_isLam h12)
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | bodiesTyped _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨hd1, hb1, hσ1, hd2, hb2, hσ2, hdx⟩ := hin
    obtain ⟨ct1, d1⟩ := ih1 (hLoc.rescope _ _ _ _) ⟨cleanEnvFor_push hσ1 ⟨hdx, trivial⟩, hb1⟩
    obtain ⟨ct2, d2⟩ := ih2 (hLoc.rescope _ _ _ _) ⟨cleanEnvFor_push hσ2 ⟨hdx, trivial⟩, hb2⟩
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨hdx, trivial⟩] at d1 d2
    exact ⟨trivial, .bodiesTyped d1 d2
      (fun hd => (ih3 hd hLoc ⟨ct1, ct2⟩).2) (fun hd => (ih4 hd hLoc ⟨ct2, ct1⟩).2)⟩
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    exact ⟨trivial, .convPi (mask_isPi h1) (mask_isPi h2) d1 d2
      (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
      (mask_below.1 h7) (mask_below.1 h8) (mask_below.1 h9) (mask_below.1 h10) d5 d6
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, trivial⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, trivial⟩
    exact ⟨trivial, .convPiUnused (mask_isPi h1) (mask_isPi h2)
      (piAvoids_mask_world_eq hn h3) (piAvoids_mask_world_eq hn h4) d1 d2
      (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
      d5 d6
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | convNeutral h1 _ ih =>
    exact ⟨trivial, .convNeutral (sameHead_mask_of_clean hSub hin.1.1 h1) (ih hLoc ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  | convProj _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .convProj
      (fun hd => (ih1 hd hLoc ⟨hin.1.1.2, hin.2.1.2⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1.2, hin.1.1.2⟩).2)
      (ih3 hLoc ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  | convStrEq h1 h2 => exact ⟨trivial, .convStrEq (hn.symm ▸ h1) (hn.symm ▸ h2)⟩
  | convNatZero h1 h2 =>
    have hz : ∀ v, NatZeroV W v → NatZeroV W₀ (maskVal W₀ S_new F_ok v) := fun v hv => by
      cases v with
      | nat k => cases k <;> exact hv
      | neutral hd args =>
        cases hd with
        | const z us cls => cases cls <;> cases args <;> (simp [NatZeroV, maskVal, maskHead, maskSpine, hk] at hv ⊢; try exact hv)
        | _ => cases hv
      | _ => cases hv
    exact ⟨trivial, .convNatZero (hz _ h1) (hz _ h2)⟩
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    have hp : ∀ v p, CleanVal W₀ S_new F_ok v → NatPredV W v p →
        NatPredV W₀ (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok p) ∧ CleanVal W₀ S_new F_ok p := by
      intro v p cv hnp
      cases v with
      | nat k =>
        cases k with
        | zero => cases hnp
        | succ k' => simp [NatPredV] at hnp; subst hnp; exact ⟨rfl, trivial⟩
      | neutral hd args =>
        cases hd with
        | const s us cls =>
          cases cls with
          | Constructor =>
            cases args with
            | cons a rest =>
              cases rest with
              | nil => rcases hnp with ⟨hkn, rfl⟩; exact ⟨⟨hk.symm ▸ hkn, rfl⟩, cv.2.1⟩
              | cons _ _ => cases hnp
            | nil => cases hnp
          | _ => cases hnp
        | _ => cases hnp
      | _ => cases hnp
    obtain ⟨h1', cpx⟩ := hp _ _ hin.1 h1
    obtain ⟨h2', cpy⟩ := hp _ _ hin.2 h2
    exact ⟨trivial, .convNatPred h1' h2'
      (fun hd => (ih1 hd hLoc ⟨cpx, cpy⟩).2) (fun hd => (ih2 hd hLoc ⟨cpy, cpx⟩).2)⟩
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨ctx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨_, d2⟩ := ih2 hLoc ctx
    obtain ⟨cty, d3⟩ := ih3 hLoc hin.2
    exact ⟨trivial, .convProof (mask_not_isTypeOrLit h1) (mask_not_isTypeOrLit h2)
      d1 d2 d3 (fun hd => (ih4 hd hLoc ⟨ctx, cty⟩).2) (fun hd => (ih5 hd hLoc ⟨cty, ctx⟩).2)⟩
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    obtain ⟨ct, d1⟩ := ih1 hLoc hin.2
    obtain ⟨cP, d2⟩ := ih2 hLoc ct
    obtain ⟨cdl, d3⟩ := ih3 hLoc hin.1
    obtain ⟨cdt, d4⟩ := ih4 hLoc cP
    obtain ⟨cbl, d7⟩ := ih7 hLoc ⟨hin.1, ⟨cdl, trivial⟩⟩
    obtain ⟨cbo, d8⟩ := ih8 hLoc ⟨hin.2, ⟨cdl, trivial⟩⟩
    obtain ⟨ctl, d9⟩ := ih9 (hLoc.rescope _ _ _ _) ⟨cleanEnvFor_push hin.1.2.2.2 ⟨cdl, trivial⟩, hin.1.2.1⟩
    obtain ⟨ctb, d10⟩ := ih10 (hLoc.rescope _ _ _ _) cbo
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cdl, trivial⟩] at d9
    exact ⟨trivial, .convEta d1 d2 (mask_isPi h3) d3 d4
      (fun hd => (ih5 hd hLoc ⟨cdl, cdt⟩).2) (fun hd => (ih6 hd hLoc ⟨cdt, cdl⟩).2)
      (mask_below.2.2 h8) (mask_below.1 h9) (mask_below.1 h10) (mask_below.1 h11)
      (mask_below.1 h12) d7 d8 d9 d10
      (fun hd => (ih11 hd hLoc ⟨ctl, ctb⟩).2) (fun hd => (ih12 hd hLoc ⟨ctb, ctl⟩).2)
      (fun hd => (ih13 hd hLoc ⟨cbl, cbo⟩).2) (fun hd => (ih14 hd hLoc ⟨cbo, cbl⟩).2)⟩
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    obtain ⟨ct, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cP, d2⟩ := ih2 hLoc ct
    obtain ⟨cdl, d3⟩ := ih3 hLoc hin.2
    obtain ⟨cdt, d4⟩ := ih4 hLoc cP
    obtain ⟨cbl, d7⟩ := ih7 hLoc ⟨hin.2, ⟨cdl, trivial⟩⟩
    obtain ⟨cbo, d8⟩ := ih8 hLoc ⟨hin.1, ⟨cdl, trivial⟩⟩
    obtain ⟨ctl, d9⟩ := ih9 (hLoc.rescope _ _ _ _) ⟨cleanEnvFor_push hin.2.2.2.2 ⟨cdl, trivial⟩, hin.2.2.1⟩
    obtain ⟨ctb, d10⟩ := ih10 (hLoc.rescope _ _ _ _) cbo
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cdl, trivial⟩] at d9
    exact ⟨trivial, .convEtaR d1 d2 (mask_isPi h3) d3 d4
      (fun hd => (ih5 hd hLoc ⟨cdl, cdt⟩).2) (fun hd => (ih6 hd hLoc ⟨cdt, cdl⟩).2)
      (mask_below.2.2 h8) (mask_below.1 h9) (mask_below.1 h10) (mask_below.1 h11)
      (mask_below.1 h12) d7 d8 d9 d10
      (fun hd => (ih11 hd hLoc ⟨ctl, ctb⟩).2) (fun hd => (ih12 hd hLoc ⟨ctb, ctl⟩).2)
      (fun hd => (ih13 hd hLoc ⟨cbl, cbo⟩).2) (fun hd => (ih14 hd hLoc ⟨cbo, cbl⟩).2)⟩
  | convNatL h1 _ ih =>
    have hc := natCtor_of_clean (F_ok := F_ok) hSub hKnown h1
    exact ⟨trivial, .convNatL hc.1 (ih hLoc ⟨hc.2, hin.2⟩).2⟩
  | convNatR h1 _ ih =>
    have hc := natCtor_of_clean (F_ok := F_ok) hSub hKnown h1
    exact ⟨trivial, .convNatR hc.1 (ih hLoc ⟨hin.1, hc.2⟩).2⟩
  | convStrL _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cc, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cc', d2⟩ := ih2 hLoc cc
    exact ⟨trivial, .convStrL d1 d2 (ih3 hLoc ⟨cc', hin.2⟩).2⟩
  | convStrR _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cc, d1⟩ := ih1 hLoc hin.2
    obtain ⟨cc', d2⟩ := ih2 hLoc cc
    exact ⟨trivial, .convStrR d1 d2 (ih3 hLoc ⟨hin.1, cc'⟩).2⟩
  | convStructEta _ ih => exact ⟨trivial, .convStructEta (ih hLoc hin).2⟩
  | convStructEtaR _ ih => exact ⟨trivial, .convStructEtaR (ih hLoc ⟨hin.2, hin.1⟩).2⟩
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨ct, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cI, d2⟩ := ih2 hLoc ct
    have hfi : S_new _ = false := cI.1
    have hd0 := (hSub.decl_clean _ hfi).trans h6
    have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h7 (List.mem_of_getElem? h9))
    have hcd0 := (hSub.decl_clean _ hfc).trans h10
    obtain ⟨cty, d3⟩ := ih3 hLoc hin.2
    exact ⟨trivial, .convUnit (mask_not_isTypeV h1) (mask_not_isTypeV h2)
      d1 d2
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk_, hlen⟩ := h5
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, (hSub.decl_clean _ hfi).trans hd, hk_, hlen⟩)
      hd0 h7 (by rw [maskSpine_length]; exact h8) h9 hcd0 h11 d3
      (fun hd => (ih4 hd hLoc ⟨cI, cty⟩).2) (fun hd => (ih5 hd hLoc ⟨cty, cI⟩).2)⟩
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc : S_new _ = false := hin.2.1
    have hcd0 := (hSub.decl_clean _ hfc).trans h2
    have hfi := hSub.row_closed _ _ _ hcd0 (.ctorInduct hcd0 h3)
    obtain ⟨ctx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cty, d2⟩ := ih2 hLoc hin.2
    have d5 := (ih5 hLoc ⟨hin.1, hfi, cleanSpine_drop hin.2.2 _⟩).2
    rw [maskForm, maskSpine_drop] at d5
    exact ⟨trivial, .etaConv (mask_not_isTypeV h1) hcd0 h3
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk_, hlen⟩ := h4
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, (hSub.decl_clean _ hfi).trans hd, hk_, hlen⟩)
      (by rw [maskSpine_length]; exact h5) d1 d2
      (fun hd => (ih3 hd hLoc ⟨ctx, cty⟩).2) (fun hd => (ih4 hd hLoc ⟨cty, ctx⟩).2) d5⟩
  | etaConvFieldsNil => exact ⟨trivial, .etaConvFieldsNil⟩
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cp, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    exact ⟨trivial, .etaConvFieldsCons d1
      (fun hd => (ih2 hd hLoc ⟨cp, hin.2.2.1⟩).2)
      (fun hd => (ih3 hd hLoc ⟨hin.2.2.1, cp⟩).2)
      (ih4 hLoc ⟨hin.1, hin.2.1, hin.2.2.2⟩).2⟩
  | spinesNil => exact ⟨trivial, .spinesNil⟩
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    refine ⟨trivial, ?_⟩
    rw [maskForm, maskSpine_append, maskSpine_append, maskSpine, maskSpine, maskSpine, maskSpine]
    exact .spinesApp (ih1 hLoc ⟨hin.1, cleanSpine_append_left hin.2.1, cleanSpine_append_left hin.2.2⟩).2
      (fun hd => (ih2 hd hLoc ⟨cleanSpine_append_single hin.2.1, cleanSpine_append_single hin.2.2⟩).2)
      (fun hd => (ih3 hd hLoc ⟨cleanSpine_append_single hin.2.2, cleanSpine_append_single hin.2.1⟩).2)
  | spinesProof _ h2 _ ih1 ih2 =>
    refine ⟨trivial, ?_⟩
    rw [maskForm, maskSpine_append, maskSpine_append, maskSpine, maskSpine, maskSpine, maskSpine]
    exact .spinesProof (ih1 hLoc ⟨hin.1, cleanSpine_append_left hin.2.1, cleanSpine_append_left hin.2.2⟩).2
      (by rw [maskSpine_length]; exact h2) (by rw [maskSpine_length]; exact (ih2 hLoc hin.1).2)
  | spinesAbsent _ h2 h3 ih =>
    refine ⟨trivial, ?_⟩
    rw [maskForm, maskSpine_append, maskSpine_append, maskSpine, maskSpine, maskSpine, maskSpine]
    exact .spinesAbsent (ih hLoc ⟨hin.1, cleanSpine_append_left hin.2.1, cleanSpine_append_left hin.2.2⟩).2
      (by rw [maskSpine_length]; exact h2) (by rw [maskSpine_length]; exact absentArg_of_clean hSub hin.1 h3)
  | sigArg h1 _ _ ih1 ih2 =>
    have hd0 := (hSub.decl_clean _ hin).trans h1
    obtain ⟨cT, d1⟩ := ih1 hLoc hin
    exact ⟨trivial, .sigArg hd0 d1 (ih2 hLoc cT).2⟩
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    exact ⟨trivial, .teleHere d1 (mask_isPi h2) d2 (ih3 hLoc cD).2 h5⟩
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨cB, d3⟩ := ih3 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .teleNext h1 d1 (mask_isPi h3) d2 (mask_below.1 h5) (mask_below.1 h6) d3 (ih4 hLoc cB).2⟩
  | congRefl => exact ⟨trivial, .congRefl⟩
  | congClosure h1 =>
    exact ⟨trivial, .congClosure (sameClosure_mask_world_eq hn h1)⟩
  | congConv _ _ ih1 ih2 =>
    exact ⟨trivial, .congConv (fun hd => (ih1 hd hLoc hin).2) (fun hd => (ih2 hd hLoc ⟨hin.2, hin.1⟩).2)⟩
  | congOfBody _ ih => exact ⟨trivial, .congOfBody (ih hLoc hin).2⟩
  | congNeutral h1 _ ih =>
    exact ⟨trivial, .congNeutral (sameHead_mask_of_clean hSub hin.1.1 h1) (ih hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    exact ⟨trivial, .congPi d1 d2
      (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
      (mask_below.2.2 h5) (mask_below.2.2 h6) (mask_below.1 h7) (mask_below.1 h8) d5 d6
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | congArgsNil => exact ⟨trivial, .congArgsNil⟩
  | congArgsCons _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .congArgsCons (fun hd => (ih1 hd hLoc ⟨hin.1.1, hin.2.1⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1, hin.1.1⟩).2) (ih3 hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congBodyRefl => exact ⟨trivial, .congBodyRefl⟩
  | congBodyClosure h1 =>
    exact ⟨trivial, .congBodyClosure (sameClosure_mask_world_eq hn h1)⟩
  | congBodyNeutral h1 _ ih =>
    exact ⟨trivial, .congBodyNeutral (sameHead_mask_of_clean hSub hin.1.1 h1) (ih hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .congBodyProj
      (fun hd => (ih1 hd hLoc ⟨hin.1.1.2, hin.2.1.2⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1.2, hin.1.1.2⟩).2)
      (ih3 hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    exact ⟨trivial, .congBodyLam d1 d2
      (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
      (mask_below.2.2 h5) (mask_below.2.2 h6) (mask_below.1 h7) (mask_below.1 h8) d5 d6
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | congBodyPi _ ih => exact ⟨trivial, .congBodyPi (ih hLoc hin).2⟩
  | domLam _ ih =>
    obtain ⟨cD, d1⟩ := ih hLoc ⟨hin.2.2.1, hin.1⟩
    exact ⟨cD, .domLam d1⟩
  | domPi _ ih =>
    obtain ⟨cD, d1⟩ := ih hLoc ⟨hin.2.2.1, hin.1⟩
    exact ⟨cD, .domPi d1⟩
  | domLamType => exact ⟨hin.1, .domLamType⟩
  | constType h1 h2 h3 _ ih =>
    have hd0 := (hSub.decl_clean _ hin).trans h1
    have hty : CleanTerm W₀ S_new F_ok _ :=
      (hSub.decl_ty_clean _ _ hd0).mono_free (fun _ h => False.elim h)
    obtain ⟨cT, d1⟩ := ih hLoc ⟨cleanEnvFor_of_isRoot h3, hty⟩
    exact ⟨cT, .constType hd0 h2 (maskEnv_isRoot h3) d1⟩
  | headRigid => exact ⟨hin, .headRigid⟩
  | headLoc => exact ⟨hin.2.1, .headLoc⟩
  | headConst h1 h2 h3 _ ih =>
    have hd0 := (hSub.decl_clean _ hin).trans h1
    obtain ⟨cT, d1⟩ := ih hLoc hin
    exact ⟨cT, .headConst hd0 h2
      (fun hg => ⟨fun hu => (h3 hg).1 (hLoc.unsafe_eq ▸ hu),
        fun u hu => by rw [Ctx.Allows, hLoc.params_eq]; exact (h3 hg).2 u hu⟩) d1⟩
  | headProj _ _ ih1 ih2 =>
    obtain ⟨cst, d1⟩ := ih1 hLoc hin.2
    obtain ⟨cτ, d2⟩ := ih2 hLoc ⟨hin.2, cst, hin.1⟩
    exact ⟨cτ, .headProj d1 d2⟩
  | inferBound h1 h2 _ ih =>
    have cv := cleanEnvFor_bound (hn.symm ▸ h1) h2 hin.1
    obtain ⟨cτ, d1⟩ := ih hLoc cv
    exact ⟨cτ, .inferBound (hn.symm ▸ h1) (maskEnv_cell_some h2 cv) d1⟩
  | inferFree h1 h2 h3 =>
    have hfok : F_ok _ := hin.2.2.1 _ (.free (hn.symm ▸ h1))
    have hloc0 := hLoc.index_closed _ _ h2 (h3 ▸ hfok)
    exact ⟨hLoc.clean_ty _ _ h2 (h3 ▸ hfok), .inferFree (hn.symm ▸ h1) hloc0 h3⟩
  | inferSort h1 h2 h3 =>
    have hsub := maskEnv_under W₀ S_new F_ok
    change CleanOutputs W₀ S_new F_ok _ ∧
      Derives W₀ Δ₀ (.infer _ (maskEnv W₀ S_new F_ok _) _ (.sort (Lvl.succ (Lvl.under _ _))))
    rw [← hsub]
    exact ⟨trivial, .inferSort (hn.symm ▸ h1) (hl.symm ▸ h2)
      (fun hg => ⟨by rw [Ctx.Allows, hLoc.params_eq, hsub]; exact (h3 hg).1,
        fun hns => by rw [hLoc.params_eq]; exact hSub.levelUsesOnly_of ((h3 hg).2 (by rwa [maskEnv_noSubst] at hns))⟩)⟩
  | inferConst h1 h2 h3 h4 h5 _ ih =>
    have hfn := hin.2.1 _ (.const (hn.symm ▸ h1))
    have hd0 := (hSub.decl_clean _ hfn).trans h3
    obtain ⟨cT, d1⟩ := ih hLoc hfn
    have hmap : ∀ (σ : CEnv) (ls : List Lvl),
        ls.map (·.under (maskEnv W₀ S_new F_ok σ)) = ls.map (·.under σ) :=
      fun σ ls => List.map_congr_left fun u _ => maskEnv_under W₀ S_new F_ok σ u
    exact ⟨cT, .inferConst (hn.symm ▸ h1) (hSub.args_eq.trans h2) hd0 h4
      (fun hg => ⟨fun hu => (h5 hg).1 (hLoc.unsafe_eq ▸ hu),
        fun u hu => by rw [Ctx.Allows, hLoc.params_eq]; rw [hmap] at hu; exact (h5 hg).2.1 u hu,
        fun hns j hj => by rw [hLoc.params_eq]; exact hSub.levelUsesOnly_of ((h5 hg).2.2 (by rwa [maskEnv_noSubst] at hns) j hj)⟩)
      (by rw [hmap]; exact d1)⟩
  | inferNat h1 h2 h3 =>
    have hfn := hKnown.1 _ (hk ▸ h2.1)
    obtain ⟨h3', cτ⟩ := hSub.named_of_clean (F_ok := F_ok) hfn h3
    exact ⟨cτ, .inferNat (hn.symm ▸ h1) (hSub.reservedSafe_of_clean hfn ⟨hk.symm ▸ h2.1, h2.2⟩) h3'⟩
  | inferStr h1 _ ih =>
    have hSK := hin.2.2.2 (.str (hn.symm ▸ h1))
    obtain ⟨cτ, d1⟩ := ih hLoc hSK
    exact ⟨cτ, .inferStr (hn.symm ▸ h1) d1⟩
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    have h1' := hn.symm ▸ h1
    have hf : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
        fun hs => hin.2.2.2 (.appL h1' hs)⟩
    have ha : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
        fun hs => hin.2.2.2 (.appR h1' hs)⟩
    obtain ⟨cT, d1⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
    obtain ⟨cP, d2⟩ := ih2 hLoc cT
    obtain ⟨cA, d3⟩ := ih3 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
    obtain ⟨cτ, d4⟩ := ih4 hLoc ⟨cP, cA⟩
    exact ⟨cτ, .appIOUses h1' d1 d2 (mask_isPi h4) d3 d4⟩
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    have h1' := hn.symm ▸ h1
    have hf : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
        fun hs => hin.2.2.2 (.appL h1' hs)⟩
    obtain ⟨cT, d1⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
    obtain ⟨cP, d2⟩ := ih2 hLoc cT
    obtain ⟨cτ, d3⟩ := ih3 hLoc ⟨cP, trivial⟩
    exact ⟨cτ, .appIOAvoids h1' d1 d2 (mask_isPi h4) (piAvoids_mask_world_eq hn h5) d3⟩
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    have h1' := hn.symm ▸ h1
    have hf : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
        fun hs => hin.2.2.2 (.appL h1' hs)⟩
    have ha : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
        fun hs => hin.2.2.2 (.appR h1' hs)⟩
    obtain ⟨cT, d1⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
    obtain ⟨cP, d2⟩ := ih2 hLoc cT
    obtain ⟨cD, d3⟩ := ih3 hLoc cP
    obtain ⟨cta, d4⟩ := ih4 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
    obtain ⟨cA, d7⟩ := ih7 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
    obtain ⟨cτ, d8⟩ := ih8 hLoc ⟨cP, cA⟩
    exact ⟨cτ, .appFullUses h1' d1 d2 (mask_isPi h4) d3 d4
      (fun hd => (ih5 hd hLoc ⟨cD, cta⟩).2) (fun hd => (ih6 hd hLoc ⟨cta, cD⟩).2) d7 d8⟩
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    have h1' := hn.symm ▸ h1
    have hf : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
        fun hs => hin.2.2.2 (.appL h1' hs)⟩
    have ha : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
        fun hs => hin.2.2.2 (.appR h1' hs)⟩
    obtain ⟨cT, d1⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
    obtain ⟨cP, d2⟩ := ih2 hLoc cT
    obtain ⟨cD, d3⟩ := ih3 hLoc cP
    obtain ⟨cta, d4⟩ := ih4 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
    obtain ⟨cτ, d7⟩ := ih7 hLoc ⟨cP, trivial⟩
    exact ⟨cτ, .appFullAvoids h1' d1 d2 (mask_isPi h4) d3 d4
      (fun hd => (ih5 hd hLoc ⟨cD, cta⟩).2) (fun hd => (ih6 hd hLoc ⟨cta, cD⟩).2)
      (piAvoids_mask_world_eq hn h9) d7⟩
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    have h1' := hn.symm ▸ h1
    have h2' := hn.symm ▸ h2
    have hdom : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appL h1' (.lamDom h2' hc)),
        fun i hi => hin.2.2.1 i (.appL h1' (.lamDom h2' hi)),
        fun hs => hin.2.2.2 (.appL h1' (.lamDom h2' hs))⟩
    have hbody : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appL h1' (.lamBody h2' hc)),
        fun i hi => hin.2.2.1 i (.appL h1' (.lamBody h2' hi)),
        fun hs => hin.2.2.2 (.appL h1' (.lamBody h2' hs))⟩
    have ha : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
        fun hs => hin.2.2.2 (.appR h1' hs)⟩
    have hσf := cleanEnvFor_appL h1' hin.1
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_lamDom h2' hσf, hdom⟩
    obtain ⟨_, d2⟩ := ih2 hLoc cdt
    obtain ⟨cd, d3⟩ := ih3 hLoc ⟨cleanEnvFor_lamDom h2' hσf, hdom⟩
    obtain ⟨cbt, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push (cleanEnvFor_lamBody h2' hσf) ⟨cd, trivial⟩, hbody⟩
    obtain ⟨cta, d5⟩ := ih5 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cd, trivial⟩] at d4
    exact ⟨cbt, .appFullLamClosed h1' h2' d1 d2 d3 (mask_below.2.2 h6) (mask_below.1 h7) d4 d5
      (fun hd => (ih6 hd hLoc ⟨cd, cta⟩).2) (fun hd => (ih7 hd hLoc ⟨cta, cd⟩).2) (mask_below.1 h12)⟩
  | inferAgree h1 h2 _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ⟨cleanEnvFor_agree hn h1 hin.1, hin.2⟩
    exact ⟨cτ, .inferAgree (maskEnv_agree hn h1) (maskEnv_restricts h2) d1⟩
  | lamIO h1 _ h3 h4 ih =>
    have h1' := hn.symm ▸ h1
    have hdom : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1 i (.lamDom h1' hi),
        fun hs => hin.2.2.2 (.lamDom h1' hs)⟩
    have hbody : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1 i (.lamBody h1' hi),
        fun hs => hin.2.2.2 (.lamBody h1' hs)⟩
    obtain ⟨cd, d1⟩ := ih hLoc ⟨cleanEnvFor_lamDom h1' hin.1, hdom⟩
    have hσ' := cleanEnvFor_agree_symm hn h3 hin.1
    exact ⟨⟨cd, hbody, cleanEnvFor_lamBody h1' hσ'⟩,
      .lamIO h1' d1 (maskEnv_agree hn h3) (maskEnv_restricts h4)⟩
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    have h1' := hn.symm ▸ h1
    have hdom : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1 i (.lamDom h1' hi),
        fun hs => hin.2.2.2 (.lamDom h1' hs)⟩
    have hbody : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1 i (.lamBody h1' hi),
        fun hs => hin.2.2.2 (.lamBody h1' hs)⟩
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, hdom⟩
    obtain ⟨_, d2⟩ := ih2 hLoc cdt
    obtain ⟨cd, d3⟩ := ih3 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, hdom⟩
    obtain ⟨_, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push (cleanEnvFor_lamBody h1' hin.1) ⟨cd, trivial⟩, hbody⟩
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cd, trivial⟩] at d4
    have hσ' := cleanEnvFor_agree_symm hn h8 hin.1
    exact ⟨⟨cd, hbody, cleanEnvFor_lamBody h1' hσ'⟩,
      .lamFull h1' d1 d2 d3 (mask_below.2.2 h5) (mask_below.1 h6) d4
        (maskEnv_agree hn h8) (maskEnv_restricts h9)⟩
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    have h1' := hn.symm ▸ h1
    have hdom : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.piDom h1' hc), fun i hi => hin.2.2.1 i (.piDom h1' hi),
        fun hs => hin.2.2.2 (.piDom h1' hs)⟩
    have hbody : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.piBody h1' hc), fun i hi => hin.2.2.1 i (.piBody h1' hi),
        fun hs => hin.2.2.2 (.piBody h1' hs)⟩
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_piDom h1' hin.1, hdom⟩
    obtain ⟨_, d2⟩ := ih2 hLoc cdt
    obtain ⟨cd, d3⟩ := ih3 hLoc ⟨cleanEnvFor_piDom h1' hin.1, hdom⟩
    obtain ⟨cbt, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push (cleanEnvFor_piBody h1' hin.1) ⟨cd, trivial⟩, hbody⟩
    obtain ⟨_, d5⟩ := ih5 hLoc cbt
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cd, trivial⟩] at d4
    exact ⟨trivial, .inferPi h1' d1 d2 d3 (mask_below.2.2 h5) (mask_below.1 h6) d4 d5⟩
  | letIO h1 _ _ ih1 ih2 =>
    have h1' := hn.symm ▸ h1
    have hv : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.letVal h1' hc), fun i hi => hin.2.2.1 i (.letVal h1' hi),
        fun hs => hin.2.2.2 (.letVal h1' hs)⟩
    have hb : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.letBody h1' hc), fun i hi => hin.2.2.1 i (.letBody h1' hi),
        fun hs => hin.2.2.2 (.letBody h1' hs)⟩
    obtain ⟨cx, d1⟩ := ih1 hLoc ⟨cleanEnvFor_letVal h1' hin.1, hv⟩
    obtain ⟨cτ, d2⟩ := ih2 hLoc ⟨cleanEnvFor_push (cleanEnvFor_letBody h1' hin.1) cx, hb⟩
    rw [maskForm, maskEnv_push_clean cx] at d2
    exact ⟨cτ, .letIO h1' d1 d2⟩
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    have h1' := hn.symm ▸ h1
    have ht : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.letTy h1' hc), fun i hi => hin.2.2.1 i (.letTy h1' hi),
        fun hs => hin.2.2.2 (.letTy h1' hs)⟩
    have hv : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.letVal h1' hc), fun i hi => hin.2.2.1 i (.letVal h1' hi),
        fun hs => hin.2.2.2 (.letVal h1' hs)⟩
    have hb : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.letBody h1' hc), fun i hi => hin.2.2.1 i (.letBody h1' hi),
        fun hs => hin.2.2.2 (.letBody h1' hs)⟩
    obtain ⟨ctt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_letTy h1' hin.1, ht⟩
    obtain ⟨_, d2⟩ := ih2 hLoc ctt
    obtain ⟨cvt, d3⟩ := ih3 hLoc ⟨cleanEnvFor_letVal h1' hin.1, hv⟩
    obtain ⟨ctv, d4⟩ := ih4 hLoc ⟨cleanEnvFor_letTy h1' hin.1, ht⟩
    obtain ⟨cx, d7⟩ := ih7 hLoc ⟨cleanEnvFor_letVal h1' hin.1, hv⟩
    obtain ⟨cτ, d8⟩ := ih8 hLoc ⟨cleanEnvFor_push (cleanEnvFor_letBody h1' hin.1) cx, hb⟩
    rw [maskForm, maskEnv_push_clean cx] at d8
    exact ⟨cτ, .letFull h1' d1 d2 d3 d4
      (fun hd => (ih5 hd hLoc ⟨ctv, cvt⟩).2) (fun hd => (ih6 hd hLoc ⟨cvt, ctv⟩).2) d7 d8⟩
  | inferProj h1 _ _ _ ih1 ih2 ih3 =>
    have h1' := hn.symm ▸ h1
    have hfn := hin.2.1 _ (.projOwner h1')
    have hs : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.1 c (.projRecv h1' hc), fun i hi => hin.2.2.1 i (.projRecv h1' hi),
        fun hst => hin.2.2.2 (.projRecv h1' hst)⟩
    obtain ⟨cst, d1⟩ := ih1 hLoc ⟨cleanEnvFor_projRecv h1' hin.1, hs⟩
    obtain ⟨csv, d2⟩ := ih2 hLoc ⟨cleanEnvFor_projRecv h1' hin.1, hs⟩
    obtain ⟨cτ, d3⟩ := ih3 hLoc ⟨csv, cst, hfn⟩
    exact ⟨cτ, .inferProj h1' d1 d2 d3⟩
  | ioOfFull _ ih =>
    obtain ⟨cτ, d1⟩ := ih (hLoc.rescope _ _ _ _) hin
    exact ⟨cτ, .ioOfFull d1⟩
  | vSortIO => exact ⟨trivial, .vSortIO⟩
  | vSortFull h1 => exact ⟨trivial, .vSortFull (by rw [Ctx.Allows, hLoc.params_eq]; exact h1)⟩
  | vNat h1 h2 =>
    have hfn := hKnown.1 _ (hk ▸ h1.1)
    obtain ⟨h2', cτ⟩ := hSub.named_of_clean (F_ok := F_ok) hfn h2
    exact ⟨cτ, .vNat (hSub.reservedSafe_of_clean hfn ⟨hk.symm ▸ h1.1, h1.2⟩) h2'⟩
  | vStr _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc hin
    exact ⟨cτ, .vStr d1⟩
  | vLamIO _ ih =>
    obtain ⟨cD, d1⟩ := ih hLoc hin
    exact ⟨⟨cD, hin.2.1, hin.2.2.2⟩, .vLamIO d1⟩
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨hin.2.2.1, hin.1⟩
    obtain ⟨_, d2⟩ := ih2 hLoc cdt
    obtain ⟨cD, d3⟩ := ih3 hLoc hin
    obtain ⟨_, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push hin.2.2.2 ⟨cD, trivial⟩, hin.2.1⟩
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cD, trivial⟩] at d4
    exact ⟨⟨cD, hin.2.1, hin.2.2.2⟩, .vLamFull d1 d2 d3 (mask_below.2.2 h4) (mask_below.1 h5) d4⟩
  | vPiIO h1 _ ih => exact ⟨trivial, .vPiIO (mask_isPi h1) (ih hLoc hin).2⟩
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨hin.2.2.1, hin.1⟩
    obtain ⟨_, d2⟩ := ih2 hLoc cdt
    obtain ⟨cD, d3⟩ := ih3 hLoc hin
    obtain ⟨cbt, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push hin.2.2.2 ⟨cD, trivial⟩, hin.2.1⟩
    obtain ⟨_, d5⟩ := ih5 hLoc cbt
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cD, trivial⟩] at d4
    exact ⟨trivial, .vPiFull d1 d2 d3 (mask_below.2.2 h4) (mask_below.1 h5) d4 d5⟩
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc hin.1
    obtain ⟨_, d2⟩ := ih2 hLoc cdt
    obtain ⟨cB, d3⟩ := ih3 hLoc ⟨hin, ⟨hin.1, trivial⟩⟩
    obtain ⟨cbt, d4⟩ := ih4 hLoc cB
    obtain ⟨_, d5⟩ := ih5 hLoc cbt
    exact ⟨trivial, .vLamTypeFull d1 d2 (mask_below.1 h3) (mask_below.2.2 h4) d3 d4 d5⟩
  | vNeutral _ _ ih1 ih2 =>
    obtain ⟨cT, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cτ, d2⟩ := ih2 hLoc ⟨⟨hin.1, trivial⟩, cT, hin.2⟩
    exact ⟨cτ, .vNeutral d1 d2⟩
  | vtypeVariant h1 _ ih =>
    obtain ⟨cc', h1'⟩ := hSub.tagRel_of_clean (F_ok := F_ok) h1 hin
    obtain ⟨cτ, d1⟩ := ih hLoc cc'
    exact ⟨cτ, .vtypeVariant h1' d1⟩
  | vtypeIOOfFull _ ih =>
    obtain ⟨cτ, d1⟩ := ih (hLoc.rescope _ _ _ _) hin
    exact ⟨cτ, .vtypeIOOfFull d1⟩
  | spineNil => exact ⟨hin.2.1, .spineNil⟩
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.1
    obtain ⟨cT', d2⟩ := ih2 hLoc ⟨cP, hin.2.2.1⟩
    obtain ⟨cτ, d3⟩ := ih3 hLoc ⟨cleanVal_snocApp hin.1 hin.2.2.1, cT', hin.2.2.2⟩
    rw [maskForm, maskVal_snocApp] at d3
    exact ⟨cτ, .spineAppIO d1 (mask_isPi h2) d2 d3⟩
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.1
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨cta, d3⟩ := ih3 hLoc hin.2.2.1
    obtain ⟨cT', d6⟩ := ih6 hLoc ⟨cP, hin.2.2.1⟩
    obtain ⟨cτ, d7⟩ := ih7 hLoc ⟨cleanVal_snocApp hin.1 hin.2.2.1, cT', hin.2.2.2⟩
    rw [maskForm, maskVal_snocApp] at d7
    exact ⟨cτ, .spineAppFull d1 (mask_isPi h2) d2 d3
      (fun hd => (ih4 hd hLoc ⟨cD, cta⟩).2) (fun hd => (ih5 hd hLoc ⟨cta, cD⟩).2) d6 d7⟩
  | instPi _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ⟨cleanEnvFor_push hin.1.2.2.2 hin.2, hin.1.2.1⟩
    rw [maskForm, maskEnv_push_clean hin.2] at d1
    exact ⟨cτ, .instPi d1⟩
  | instLamType _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ⟨cleanEnvFor_push hin.1.2.2 hin.2, hin.1.2.1⟩
    rw [maskForm, maskEnv_push_clean hin.2] at d1
    exact ⟨cτ, .instLamType d1⟩
  | levelSort _ ih => exact ⟨trivial, .levelSort (ih hLoc hin).2⟩
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨_, d3⟩ := ih3 hLoc cD
    obtain ⟨cB, d4⟩ := ih4 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .levelPi d1 (mask_isPi h2) d2 d3 (mask_below.1 h5) (mask_below.1 h6) d4 (ih5 hLoc cB).2⟩
  | levelNeutral _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cn, d1⟩ := ih1 hLoc hin
    obtain ⟨cS, d2⟩ := ih2 hLoc cn
    exact ⟨trivial, .levelNeutral d1 d2 (ih3 hLoc cS).2⟩
  | propSort _ ih => exact ⟨trivial, .propSort (ih hLoc hin).2⟩
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨cB, d3⟩ := ih3 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .propPi d1 (mask_isPi h2) d2 (mask_below.1 h4) (mask_below.1 h5) d3 (ih4 hLoc cB).2⟩
  | propYes _ _ _ h4 ih1 ih2 ih3 =>
    obtain ⟨cn, d1⟩ := ih1 hLoc hin
    obtain ⟨cS, d2⟩ := ih2 hLoc cn
    exact ⟨trivial, .propYes d1 d2 (ih3 hLoc cS).2 h4⟩
  | propNo _ _ _ h4 ih1 ih2 ih3 =>
    obtain ⟨cn, d1⟩ := ih1 hLoc hin
    obtain ⟨cS, d2⟩ := ih2 hLoc cn
    exact ⟨trivial, .propNo d1 d2 (ih3 hLoc cS).2 h4⟩
  | propGuardSkip => exact ⟨trivial, .propGuardSkip⟩
  | propGuardCheck _ ih => exact ⟨trivial, .propGuardCheck (ih hLoc hin).2⟩
  | projPropIO => exact ⟨trivial, .projPropIO⟩
  | projPropDeclared h1 =>
    have hfn : S_new _ = false := hin.1
    obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk_, hlv, hiff⟩ := h1
    exact ⟨trivial, .projPropDeclared ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u,
      (hSub.decl_clean _ hfn).trans hd, hk_, hl.symm ▸ hlv, hiff⟩⟩
  | projPropCheck h1 _ ih =>
    have hfn : S_new _ = false := hin.1
    obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk_, hlv, hiff⟩ := h1
    exact ⟨trivial, .projPropCheck ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u,
      (hSub.decl_clean _ hfn).trans hd, hk_, hl.symm ▸ hlv, hiff⟩ (ih hLoc hin).2⟩
  | projType _ h2 h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    have hfn : S_new _ = false := hin.2.2
    have hd0 := (hSub.decl_clean _ hfn).trans h2
    have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h3 (by rw [h4]; exact List.mem_cons_self ..))
    obtain ⟨cI, d1⟩ := ih1 hLoc hin.2.1
    obtain ⟨_, d2⟩ := ih2 hLoc cI
    obtain ⟨cT0, d3⟩ := ih3 hLoc hfc
    obtain ⟨cT1, d4⟩ := ih4 hLoc ⟨cT0, cleanSpine_take cI.2 _⟩
    obtain ⟨cT2, d5⟩ := ih5 hLoc ⟨hin.1, hfn, cT1⟩
    obtain ⟨cP, d6⟩ := ih6 hLoc cT2
    obtain ⟨cτ, d7⟩ := ih7 hLoc cP
    obtain ⟨_, d8⟩ := ih8 hLoc cτ
    rw [maskForm, maskSpine_take] at d4
    exact ⟨cτ, .projType d1 hd0 h3 h4 (by rw [maskSpine_length]; exact h5) d2 d3 d4 d5 d6 (mask_isPi h11) d7 d8⟩
  | projFieldsDone => exact ⟨hin.2.2, .projFieldsDone⟩
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.2
    obtain ⟨cfv, d4⟩ := ih4 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cT', d5⟩ := ih5 hLoc ⟨cP, cfv⟩
    obtain ⟨cR, d6⟩ := ih6 hLoc ⟨hin.1, hin.2.1, cT'⟩
    exact ⟨cR, .projFieldsUses h1 d1 (mask_isPi h3)
      (fun hp => (ih2 hp hLoc cP).2)
      (fun hp => (ih3 hp hLoc (ih2 hp hLoc cP).1).2)
      d4 d5 d6⟩
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.2
    obtain ⟨cT', d2⟩ := ih2 hLoc ⟨cP, trivial⟩
    obtain ⟨cR, d3⟩ := ih3 hLoc ⟨hin.1, hin.2.1, cT'⟩
    exact ⟨cR, .projFieldsAvoids h1 d1 (mask_isPi h3) (piAvoids_mask_world_eq hn h4) d2 d3⟩
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cvt, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.2.1⟩
    obtain ⟨ctv, d2⟩ := ih2 hLoc ⟨hin.2.1, hin.2.2.2⟩
    exact ⟨trivial, .checkValueBase d1 d2
      (fun hd => (ih3 hd hLoc ⟨cvt, ctv⟩).2) (fun hd => (ih4 hd hLoc ⟨ctv, cvt⟩).2)⟩
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    have h1' := hn.symm ▸ h1
    have h2' := hn.symm ▸ h2
    have ha : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.2.1.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1.2.1 i (.lamDom h1' hi),
        fun hs => hin.2.2.1.2.2 (.lamDom h1' hs)⟩
    have hbody : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.2.1.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1.2.1 i (.lamBody h1' hi),
        fun hs => hin.2.2.1.2.2 (.lamBody h1' hs)⟩
    have htb : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.2.2.1 c (.piBody h2' hc), fun i hi => hin.2.2.2.2.1 i (.piBody h2' hi),
        fun hs => hin.2.2.2.2.2 (.piBody h2' hs)⟩
    obtain ⟨cdv, d1⟩ := ih1 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, ha⟩
    have d2 := (ih2 hLoc ⟨cleanEnvFor_push (cleanEnvFor_lamBody h1' hin.1) ⟨cdv, trivial⟩,
      cleanEnvFor_push (cleanEnvFor_piBody h2' hin.2.1) ⟨cdv, trivial⟩, hbody, htb⟩).2
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cdv, trivial⟩] at d2
    exact ⟨trivial, .checkValueLamSame h1' h2' d1 (mask_below.2.2 h4) (mask_below.1 h5) d2⟩
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    have h1' := hn.symm ▸ h1
    have h2' := hn.symm ▸ h2
    have ha : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.2.1.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1.2.1 i (.lamDom h1' hi),
        fun hs => hin.2.2.1.2.2 (.lamDom h1' hs)⟩
    have hbody : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.2.1.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1.2.1 i (.lamBody h1' hi),
        fun hs => hin.2.2.1.2.2 (.lamBody h1' hs)⟩
    have hb : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.2.2.1 c (.piDom h2' hc), fun i hi => hin.2.2.2.2.1 i (.piDom h2' hi),
        fun hs => hin.2.2.2.2.2 (.piDom h2' hs)⟩
    have htb : CleanTerm W₀ S_new F_ok _ :=
      ⟨fun c hc => hin.2.2.2.1 c (.piBody h2' hc), fun i hi => hin.2.2.2.2.1 i (.piBody h2' hi),
        fun hs => hin.2.2.2.2.2 (.piBody h2' hs)⟩
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, ha⟩
    obtain ⟨_, d2⟩ := ih2 hLoc cdt
    obtain ⟨cdv, d3⟩ := ih3 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, ha⟩
    obtain ⟨cbv, d4⟩ := ih4 hLoc ⟨cleanEnvFor_piDom h2' hin.2.1, hb⟩
    have d7 := (ih7 hLoc ⟨cleanEnvFor_push (cleanEnvFor_lamBody h1' hin.1) ⟨cdv, trivial⟩,
      cleanEnvFor_push (cleanEnvFor_piBody h2' hin.2.1) ⟨cdv, trivial⟩, hbody, htb⟩).2
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cdv, trivial⟩] at d7
    exact ⟨trivial, .checkValueLamDiff h1' h2' h3 d1 d2 d3 d4
      (fun hd => (ih5 hd hLoc ⟨cdv, cbv⟩).2) (fun hd => (ih6 hd hLoc ⟨cbv, cdv⟩).2)
      (mask_below.2.2 h10) (mask_below.1 h11) d7⟩

/-! #### `Replays`, `ConvReplays`, and `WhnfCert` wrappers for B3-Opt1 -/

/-- Local-table sub-closure at context `c`: `T₀ c` retains all `F_ok`-indexed locals from `T c`
(with masked types) and guarantees clean types and clean optional values. -/
structure LocalTableSubClosed (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (c : Nat) (T₀ T : LocalTable) : Prop where
  index_closed : ∀ lid l, T c lid = some l → F_ok l.index →
    T₀ c lid = some (maskLocal W₀ S_new F_ok l)
  clean_ty : ∀ lid l, T c lid = some l → F_ok l.index → CleanVal W₀ S_new F_ok l.ty
  clean_val : ∀ lid l e, T c lid = some l → F_ok l.index → l.value = some e →
    CleanTerm W₀ S_new F_ok e

theorem replays_strengthen_stage1 {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new)
    {T₀ T : LocalTable} {Δ : Ctx}
    (hT : LocalTableSubClosed W₀ S_new F_ok Δ.context T₀ T)
    {f : Form} (h : Replays W T Δ f) (hin : CleanInputs W₀ S_new F_ok f) :
    CleanOutputs W₀ S_new F_ok f ∧ Replays W₀ T₀ Δ (maskForm W₀ S_new F_ok f) := by
  have hcur : LocalsSubClosed W₀ S_new F_ok { Δ with locals := T₀ Δ.context } { Δ with locals := T Δ.context } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hT.index_closed, hT.clean_ty, hT.clean_val⟩
  have hout := (derives_strengthen_stage1 hSub hKnown
    (h { Δ with locals := T Δ.context } ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩) hcur hin).1
  refine ⟨hout, fun Δ' hf => ?_⟩
  have hctx : Δ'.context = Δ.context := hf.2.2.2.2.2
  have hfT : OFrame T Δ (.dependent Δ.context) { Δ' with locals := T Δ'.context } :=
    ⟨fun _ => rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hctx⟩
  have hLoc : LocalsSubClosed W₀ S_new F_ok Δ' { Δ' with locals := T Δ'.context } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun lid l hl hfi => by rw [hf.1 lid, hctx]; exact hT.index_closed lid l (hctx ▸ hl) hfi,
      fun lid l hl hfi => hT.clean_ty lid l (hctx ▸ hl) hfi,
      fun lid l e hl hfi hv => hT.clean_val lid l e (hctx ▸ hl) hfi hv⟩
  exact (derives_strengthen_stage1 hSub hKnown (h _ hfT) hLoc hin).2

theorem convReplays_strengthen_stage1 {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new)
    {T₀ T : LocalTable} {Δ : Ctx}
    (hT : LocalTableSubClosed W₀ S_new F_ok Δ.context T₀ T)
    {a b : CVal} (h : ConvReplays W T Δ a b)
    (ha : CleanVal W₀ S_new F_ok a) (hb : CleanVal W₀ S_new F_ok b) :
    ConvReplays W₀ T₀ Δ (maskVal W₀ S_new F_ok a) (maskVal W₀ S_new F_ok b) := fun Δ' hf => by
  have hctx : Δ'.context = Δ.context := hf.2.2.2.2.2
  have hfT : OFrame T Δ (.dependent Δ.context) { Δ' with locals := T Δ'.context } :=
    ⟨fun _ => rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hctx⟩
  have hLoc : LocalsSubClosed W₀ S_new F_ok Δ' { Δ' with locals := T Δ'.context } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun lid l hl hfi => by rw [hf.1 lid, hctx]; exact hT.index_closed lid l (hctx ▸ hl) hfi,
      fun lid l hl hfi => hT.clean_ty lid l (hctx ▸ hl) hfi,
      fun lid l e hl hfi hv => hT.clean_val lid l e (hctx ▸ hl) hfi hv⟩
  rcases h _ hfT with hd | hd
  · exact .inl (derives_strengthen_stage1 hSub hKnown hd hLoc ⟨ha, hb⟩).2
  · exact .inr (derives_strengthen_stage1 hSub hKnown hd hLoc ⟨hb, ha⟩).2

theorem whnfCert_strengthen_stage1 {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new)
    {T₀ T : LocalTable} {Δ : Ctx}
    (hT : LocalTableSubClosed W₀ S_new F_ok Δ.context T₀ T)
    {e w : Std.U32} (h : WhnfCert W T Δ e w)
    (he : CleanTerm W₀ S_new F_ok e) (hw : CleanTerm W₀ S_new F_ok w) :
    WhnfCert W₀ T₀ Δ e w := by
  obtain ⟨τe, ue, τw, uw, a, b, hInfE, hWhE, hInfW, hWhW, hEvE, hEvW, hConv⟩ := h
  obtain ⟨cτe, hInfE'⟩ := replays_strengthen_stage1 hSub hKnown hT hInfE ⟨cleanEnvFor_empty _ _ _ _, he⟩
  obtain ⟨_, hWhE'⟩ := replays_strengthen_stage1 hSub hKnown hT hWhE cτe
  obtain ⟨cτw, hInfW'⟩ := replays_strengthen_stage1 hSub hKnown hT hInfW ⟨cleanEnvFor_empty _ _ _ _, hw⟩
  obtain ⟨_, hWhW'⟩ := replays_strengthen_stage1 hSub hKnown hT hWhW cτw
  obtain ⟨ca, hEvE'⟩ := replays_strengthen_stage1 hSub hKnown hT hEvE ⟨cleanEnvFor_empty _ _ _ _, he⟩
  obtain ⟨cb, hEvW'⟩ := replays_strengthen_stage1 hSub hKnown hT hEvW ⟨cleanEnvFor_empty _ _ _ _, hw⟩
  exact ⟨maskVal W₀ S_new F_ok τe, ue, maskVal W₀ S_new F_ok τw, uw,
    maskVal W₀ S_new F_ok a, maskVal W₀ S_new F_ok b,
    hInfE', hWhE', hInfW', hWhW', hEvE', hEvW',
    convReplays_strengthen_stage1 hSub hKnown hT hConv ca cb⟩

/-! ### 4. Sub-Derivation Extractors (`inferPi`, `appFull`, `letFull`) -/

/-- Inversion of `.infer .full σ e τ` on a `Pi` node (`W.node e = some (.Pi dom body)`),
handling arbitrary `inferAgree` wrappers. Used to pull `hrecTele` domain derivations from
`minor_premise`'s `ck.checked_local(it, None)`. -/
theorem derives_inferFull_pi_inv {W : World} {Δ : Ctx} {σ : CEnv} {e dom body : Std.U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Pi dom body)) :
    ∃ σ' dt u₁ d k bt u₂,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full σ' dom dt) ∧ Derives W Δ (.whnf dt (.sort u₁)) ∧
      Derives W Δ (.eval σ' dom d) ∧ σ'.Below k ∧ d.Below k ∧
      Derives W Δ (.infer .full (σ'.push (.rigidVar k d)) body bt) ∧
      Derives W Δ (.whnf bt (.sort u₂)) ∧ τ = .sort (u₁.imax u₂) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', dt, u₁, d, k, bt, u₂, ha', hr', h1, h2, h3, h4, h5, h6, h7, hτ⟩ := ih rfl
    refine ⟨σ', dt, u₁, d, k, bt, u₂,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7, hτ⟩
  | inferPi h1 h2 h3 h4 h5 h6 h7 h8 =>
    cases hf
    rw [hnd] at h1; cases h1
    exact ⟨_, _, _, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, h6, h7, h8, rfl⟩
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _
  | inferNat h1 _ _ | inferStr h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _
  | lamFull h1 _ _ _ _ _ _ _ _ | letFull h1 _ _ _ _ _ _ _ _ | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Inversion of `.infer .full σ e τ` on an `App` node (`W.node e = some (.App f a)`) whose
function head is not a raw `.Lam` (covering constructor/motive application spines in `check_ctor`
and `minor_premise` for `htgt` and `SetRegular` indices). -/
theorem derives_inferFull_app_inv {W : World} {Δ : Ctx} {σ : CEnv} {e f a : Std.U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.App f a))
    (hnoLam : ∀ d b, W.node f ≠ some (.Lam d b)) :
    ∃ σ' T P D ta,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full σ' f T) ∧ Derives W Δ (.whnf T P) ∧ IsPi P ∧
      Derives W Δ (.dom P D) ∧ Derives W Δ (.infer .full σ' a ta) ∧
      (Derives W Δ (.conv D ta) ∨ Derives W Δ (.conv ta D)) ∧
      ((∃ A, Derives W Δ (.eval σ' a A) ∧ Derives W Δ (.inst P A τ)) ∨
        (PiAvoids W P ∧ Derives W Δ (.inst P .unused τ))) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', T, P, D, ta, ha', hr', h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl
    exact ⟨σ', T, P, D, ta,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7⟩
  | @appFullUses _ _ _ _ _ _ _ _ _ dir _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases hf; rw [hnd] at h1; cases h1
    refine ⟨_, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, h6, ?_, .inl ⟨_, h9, h10⟩⟩
    cases dir
    · exact .inr (h8 rfl)
    · exact .inl (h7 rfl)
  | @appFullAvoids _ _ _ _ _ _ _ _ _ dir _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases hf; rw [hnd] at h1; cases h1
    refine ⟨_, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, h6, ?_, .inr ⟨h9, h10⟩⟩
    cases dir
    · exact .inr (h8 rfl)
    · exact .inl (h7 rfl)
  | appFullLamClosed h1 h2 _ _ _ _ _ _ _ _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
    exact (hnoLam _ _ h2).elim
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _
  | inferNat h1 _ _ | inferStr h1 _ | lamFull h1 _ _ _ _ _ _ _ _ | inferPi h1 _ _ _ _ _ _ _
  | letFull h1 _ _ _ _ _ _ _ _ | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Inversion of `.infer .full σ e τ` on a `Let` node (`W.node e = some (.Let t v b)`). -/
theorem derives_inferFull_let_inv {W : World} {Δ : Ctx} {σ : CEnv} {e t v b : Std.U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Let t v b)) :
    ∃ σ' tt u vt tv x,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full σ' t tt) ∧ Derives W Δ (.whnf tt (.sort u)) ∧
      Derives W Δ (.infer .full σ' v vt) ∧ Derives W Δ (.eval σ' t tv) ∧
      (Derives W Δ (.conv tv vt) ∨ Derives W Δ (.conv vt tv)) ∧
      Derives W Δ (.eval σ' v x) ∧ Derives W Δ (.infer .full (σ'.push x) b τ) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', tt, u, vt, tv, x, ha', hr', h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl
    exact ⟨σ', tt, u, vt, tv, x,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7⟩
  | @letFull _ _ _ _ _ _ _ _ _ _ dir _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    cases hf; rw [hnd] at h1; cases h1
    refine ⟨_, _, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, ?_, h8, h9⟩
    cases dir
    · exact .inr (h7 rfl)
    · exact .inl (h6 rfl)
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _
  | inferNat h1 _ _ | inferStr h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _
  | lamFull h1 _ _ _ _ _ _ _ _ | inferPi h1 _ _ _ _ _ _ _ | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Pushing an arbitrary (possibly dirty) value `x` at index `0` preserves `CleanEnvFor` on any
term `t` that avoids `0` (`Avoids W₀ t 0`) when the outer environment satisfies `CleanEnvForBody`. -/
theorem cleanEnvFor_push_avoid {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {t : Std.U32} {σ : CEnv} {x : CVal}
    (hσ : CleanEnvForBody W₀ S_new F_ok t σ) (hav0 : Avoids W₀ t 0) :
    CleanEnvFor W₀ S_new F_ok t (σ.push x) :=
  cleanEnvFor_iff.mpr fun i v hc hna => by
    cases i with
    | zero => exact (hna hav0).elim
    | succ i =>
      cases σ
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
      exact (cleanEnvForBody_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) hna

/-- `Restricts` preserves `CleanEnvFor` and `CleanEnvForBody`. -/
theorem cleanEnvFor_restricts {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {t : Std.U32} {σ' σ : CEnv} (hr : σ'.Restricts σ) (hσ : CleanEnvFor W₀ S_new F_ok t σ) :
    CleanEnvFor W₀ S_new F_ok t σ' :=
  cleanEnvFor_iff.mpr fun i v hc hna => (cleanEnvFor_iff.mp hσ) i v (hr.2 i v hc) hna

theorem cleanEnvForBody_restricts {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {t : Std.U32} {σ' σ : CEnv} (hr : σ'.Restricts σ) (hσ : CleanEnvForBody W₀ S_new F_ok t σ) :
    CleanEnvForBody W₀ S_new F_ok t σ' :=
  cleanEnvForBody_iff.mpr fun i v hc hna => (cleanEnvForBody_iff.mp hσ) i v (hr.2 i v hc) hna

/-- Inversion of `.constType n us T`: exposes the declaration `d` and root evaluation of `d.ty`. -/
theorem derives_constType_inv {W : World} {Δ : Ctx} {n : Std.U32} {us : List Lvl} {T : CVal}
    (h : Derives W Δ (.constType n us T)) :
    ∃ d σ₀, W.decl n = some d ∧ d.params.length = us.length ∧ σ₀.IsRoot d.params us ∧
      Derives W Δ (.eval σ₀ d.ty T) := by
  cases h with
  | constType h1 h2 h3 h4 => exact ⟨_, _, h1, h2, h3, h4⟩

/-- Inversion of `.infer .full σ e τ` on a `Const` node (`W.node e = some (.Const n us)`),
handling arbitrary `inferAgree` wrappers. Together with `derives_constType_inv`, this allows peeling
`I_s params tgt_0 ... tgt_{k-1}`'s head `I_s ∈ S_new` down to its Stage-0 `CleanTerm` type `d.ty`. -/
theorem derives_inferFull_const_inv {W : World} {Δ : Ctx} {σ : CEnv} {e n : Std.U32}
    {us : expr_ast.universe_args.UniverseArgs} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Const n us)) :
    ∃ σ' ls d,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      W.args us = some ls ∧ W.decl n = some d ∧ d.params.length = ls.length ∧
      (Δ.unsafe_ = false → d.Safe) ∧
      (∀ u ∈ ls.map (·.under σ'), Δ.Allows u) ∧
      (σ'.noSubst = true → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params) ∧
      Derives W Δ (.constType n (ls.map (·.under σ')) τ) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', ls, d, ha', hr', h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl
    exact ⟨σ', ls, d,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7⟩
  | inferConst h1 h2 h3 h4 h5 h6 =>
    cases hf; rw [hnd] at h1; cases h1
    exact ⟨_, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, (h5 rfl).1, (h5 rfl).2.1, (h5 rfl).2.2, h6⟩
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _
  | inferNat h1 _ _ | inferStr h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _
  | lamFull h1 _ _ _ _ _ _ _ _ | inferPi h1 _ _ _ _ _ _ _ | letFull h1 _ _ _ _ _ _ _ _
  | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Compile-checked regression guard for `B1` + `N1` (`Vec.cons`-shaped indexed recursive
constructor): peeling a dirty recursive-field binder `Π (v : domRec), App (App nI param) idx`
via `derives_inferFull_pi_inv`, then peeling the return spine via `derives_inferFull_app_inv`,
`derives_inferFull_const_inv`, and `derives_constType_inv` (where `nI ∈ S_new` has clean Stage-0
type `d_I.ty`, `param` and `idx` are `CleanTerm` and avoid the dirty cell `0`), strengthens BOTH
`idx`'s open-`σ` typing AND its conversion with `nI`'s expected index domain `D` into `(W₀, Δ₀)`. -/
theorem vec_cons_htgt_strengthen_smoke {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new)
    {Δ Δ₀ : Ctx} (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    {σ : CEnv} {e domRec body app1 head param idx nI : Std.U32}
    {us : expr_ast.universe_args.UniverseArgs} {τ : CVal}
    (hInf : Derives W Δ (.infer .full σ e τ))
    (he : W.node e = some (.Pi domRec body))
    (hbody : W.node body = some (.App app1 idx))
    (happ1 : W.node app1 = some (.App head param))
    (hhead : W.node head = some (.Const nI us))
    (hσIdx : CleanEnvForBody W₀ S_new F_ok idx σ)
    (hσParam : CleanEnvForBody W₀ S_new F_ok param σ)
    (hParamClean : CleanTerm W₀ S_new F_ok param)
    (hIdxClean : CleanTerm W₀ S_new F_ok idx)
    (hAvoidParam : Avoids W₀ param 0)
    (hAvoidIdx : Avoids W₀ idx 0)
    (hHeadTyClean : ∀ d, W.decl nI = some d → CleanTerm W₀ S_new (fun _ => False) d.ty) :
    ∃ σ_idx D ta,
      CleanVal W₀ S_new F_ok D ∧
      CleanVal W₀ S_new F_ok ta ∧
      Derives W₀ Δ₀ (.infer .full (maskEnv W₀ S_new F_ok σ_idx) idx (maskVal W₀ S_new F_ok ta)) ∧
      (Derives W₀ Δ₀ (.conv (maskVal W₀ S_new F_ok D) (maskVal W₀ S_new F_ok ta)) ∨
        Derives W₀ Δ₀ (.conv (maskVal W₀ S_new F_ok ta) (maskVal W₀ S_new F_ok D))) := by
  obtain ⟨σ₁, _, _, d, k, bt, _, _, hr1, _, _, _, _, _, hBodyInf, _, _⟩ :=
    derives_inferFull_pi_inv hInf he
  have hnoLamApp1 : ∀ x y, W.node app1 ≠ some (.Lam x y) := by rw [happ1]; intro _ _ h; cases h
  have hnoLamHead : ∀ x y, W.node head ≠ some (.Lam x y) := by rw [hhead]; intro _ _ h; cases h
  obtain ⟨σ₂, T₁, P₁, D, ta, _, hr2, hApp1Inf, hWh1, _, hDom1, hIdxInf, hConvIdx, _⟩ :=
    derives_inferFull_app_inv hBodyInf hbody hnoLamApp1
  obtain ⟨σ₃, T₀, P₀, _, _, _, hr3, hHeadInf, hWh0, _, _, _, _, hInst0⟩ :=
    derives_inferFull_app_inv hApp1Inf happ1 hnoLamHead
  obtain ⟨_, ls, dI, _, _, _, hdI, _, _, _, _, hConstTy⟩ :=
    derives_inferFull_const_inv hHeadInf hhead
  obtain ⟨dI', σ₀, hdI', _, hRoot, hEvalTy⟩ := derives_constType_inv hConstTy
  rw [hdI] at hdI'; cases hdI'
  have hdITyClean : CleanTerm W₀ S_new F_ok dI.ty :=
    (hHeadTyClean dI hdI).mono_free (fun _ h => False.elim h)
  obtain ⟨cT₀, _⟩ := derives_strengthen_stage1 hSub hKnown hEvalTy hLoc ⟨cleanEnvFor_of_isRoot hRoot, hdITyClean⟩
  obtain ⟨cP₀, _⟩ := derives_strengthen_stage1 hSub hKnown hWh0 hLoc cT₀
  have hσ₂Idx : CleanEnvFor W₀ S_new F_ok idx σ₂ :=
    cleanEnvFor_restricts hr2 (cleanEnvFor_push_avoid (cleanEnvForBody_restricts hr1 hσIdx) hAvoidIdx)
  have hσ₃Param : CleanEnvFor W₀ S_new F_ok param σ₃ :=
    cleanEnvFor_restricts (hr3.trans hr2)
      (cleanEnvFor_push_avoid (cleanEnvForBody_restricts hr1 hσParam) hAvoidParam)
  have cT₁ : CleanVal W₀ S_new F_ok T₁ := by
    rcases hInst0 with ⟨A, hEvA, hInst⟩ | ⟨_, hInst⟩
    · obtain ⟨cA, _⟩ := derives_strengthen_stage1 hSub hKnown hEvA hLoc ⟨hσ₃Param, hParamClean⟩
      exact (derives_strengthen_stage1 hSub hKnown hInst hLoc ⟨cP₀, cA⟩).1
    · exact (derives_strengthen_stage1 hSub hKnown hInst hLoc ⟨cP₀, trivial⟩).1
  obtain ⟨cP₁, _⟩ := derives_strengthen_stage1 hSub hKnown hWh1 hLoc cT₁
  obtain ⟨cD, _⟩ := derives_strengthen_stage1 hSub hKnown hDom1 hLoc cP₁
  obtain ⟨cta, dIdx⟩ := derives_strengthen_stage1 hSub hKnown hIdxInf hLoc ⟨hσ₂Idx, hIdxClean⟩
  refine ⟨σ₂, D, ta, cD, cta, dIdx, ?_⟩
  rcases hConvIdx with hDta | htaD
  · exact .inl (derives_strengthen_stage1 hSub hKnown hDta hLoc ⟨cD, cta⟩).2
  · exact .inr (derives_strengthen_stage1 hSub hKnown htaD hLoc ⟨cta, cD⟩).2

/-! ### 5. Direct `Nat` and `Bool` Self-Declaration Witnesses (`builtins::validate` Fast Path) -/

/-- Direct `InductiveBlockWF` witness for `Nat` self-declaration (discharged from `builtins::validate`
without invoking Stage-1 `derives_sound`, avoiding Stage-1 `WorldAgreesC.reservedBuiltins` circularity). -/
theorem nat_inductiveBlockWF {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    InductiveBlockWF E₀ (Metalean.Nat.block (ζ := ζ₀)) :=
  Metalean.Nat.wf E₀

/-- Direct `SetSmall` witness for `Nat` self-declaration. -/
theorem nat_setSmall {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    (Metalean.Nat.block (ζ := ζ₀)).SetSmall E₀ :=
  ⟨rfl,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Nat.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, f => exact Fin.elim0 f,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Nat.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, ⟨0, _⟩ => exact ⟨.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

/-- Direct `InductiveBlockWF` witness for `Bool` self-declaration (discharged from `builtins::validate`). -/
theorem bool_inductiveBlockWF {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    InductiveBlockWF E₀ (Metalean.Bool.block (ζ := ζ₀)) :=
  Metalean.Bool.wf E₀

/-- Direct `SetSmall` witness for `Bool` self-declaration. -/
theorem bool_setSmall {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    (Metalean.Bool.block (ζ := ζ₀)).SetSmall E₀ :=
  ⟨rfl,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Bool.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, f => exact Fin.elim0 f,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Bool.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, f => exact Fin.elim0 f⟩

#print axioms derives_rekind_stage1
#print axioms replays_infer_rekind_stage1
#print axioms whnfCert_rekind_stage1
#print axioms derives_strengthen_stage1
#print axioms replays_strengthen_stage1
#print axioms whnfCert_strengthen_stage1
#print axioms derives_inferFull_pi_inv
#print axioms derives_inferFull_app_inv
#print axioms derives_inferFull_let_inv
#print axioms derives_constType_inv
#print axioms derives_inferFull_const_inv
#print axioms vec_cons_htgt_strengthen_smoke
#print axioms nat_inductiveBlockWF
#print axioms nat_setSmall
#print axioms bool_inductiveBlockWF
#print axioms bool_setSmall

end Layered.Check
