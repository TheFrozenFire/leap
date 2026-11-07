import Proof.Nbe.LocalContext
import Proof.Nbe.SemanticReading

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

universe v

variable {V : Type v} [SetTheory V]

/-- Con-leche's well-denotedness of an expression: its subterms are
well-denoted and each application, binder and `let` meets the condition
`ConLeche.Semantics.WellDenoted` records for it. An application applies a
member of a function space to a member of its domain; a binder's domain is a
type and its body is well-denoted on the domain, a Π's body denoting a type
there and a λ's body bounded by a family of types. Leaves are well-denoted. -/
inductive ExprWD (R : Reading V) (φ : Assign) (loc : Nat → V) :
    (Nat → V) → ConLeche.Expr → Prop
  | bvar {ρ i} : ExprWD R φ loc ρ (.bvar i)
  | fvar {ρ j ty} : ExprWD R φ loc ρ (.fvar j ty)
  | sort {ρ u} : ExprWD R φ loc ρ (.sort u)
  | const {ρ n us} : ExprWD R φ loc ρ (.const n us)
  | lit {ρ l} : ExprWD R φ loc ρ (.lit l)
  | app {ρ f a F X} : ExprWD R φ loc ρ f → ExprWD R φ loc ρ a →
      OpenDenotes R.cval R.image φ loc ρ f F → OpenDenotes R.cval R.image φ loc ρ a X →
      (∃ (u : Nat) (A : V) (B : V → V), F ∈ˢ piR u A B ∧ X ∈ˢ A ∧
        (u = 0 → ∀ x, x ∈ˢ A → B x ∈ˢ (univZero : V)) ∧ (u ≠ 0 → IsTy A)) →
      ExprWD R φ loc ρ (.app f a)
  | lam {ρ t b A} : ExprWD R φ loc ρ t → OpenDenotes R.cval R.image φ loc ρ t A → IsTy A →
      (∀ x, x ∈ˢ A → ExprWD R φ loc (push x ρ) b) →
      (∃ B : V → V, (∀ x, x ∈ˢ A → ∀ y, OpenDenotes R.cval R.image φ loc (push x ρ) b y →
          y ∈ˢ B x) ∧ ∀ x, x ∈ˢ A → IsTy (B x)) →
      ExprWD R φ loc ρ (.lam t b)
  | pi {ρ t b A} : ExprWD R φ loc ρ t → OpenDenotes R.cval R.image φ loc ρ t A → IsTy A →
      (∀ x, x ∈ˢ A → ExprWD R φ loc (push x ρ) b) →
      (∀ x, x ∈ˢ A → ∀ y, OpenDenotes R.cval R.image φ loc (push x ρ) b y → IsTy y) →
      ExprWD R φ loc ρ (.forallE t b)
  | letE {ρ t v b Y} : ExprWD R φ loc ρ v → OpenDenotes R.cval R.image φ loc ρ v Y →
      ExprWD R φ loc (push Y ρ) b → ExprWD R φ loc ρ (.letE t v b)
  | proj {ρ s i e} : ExprWD R φ loc ρ e → ExprWD R φ loc ρ (.proj s i e)

/-- Well-denotedness of a stored term: of its expression reading. -/
def TermWD (R : Reading V) (φ : Assign) (loc ρ : Nat → V) (e : Std.U32) : Prop :=
  ∃ E, Spec.ExprReads R.t R.env R.locals e E ∧ ExprWD R φ loc ρ E

/-- A semantic valuation: universe parameters, rigid variables by depth and
type, and the store's locals. -/
structure Valuation (V : Type v) where
  φ : Assign
  rigid : Nat → CVal → V
  loc : Nat → V

open Classical in
/-- The valuation sending the rigid variable of depth `k` and type `d` to `x`. -/
noncomputable def Valuation.bind (θ : Valuation V) (k : Nat) (d : CVal) (x : V) : Valuation V :=
  { θ with rigid := fun k' d' => if k' = k ∧ d' = d then x else θ.rigid k' d' }

/-- The values of a frame's term-level locals. -/
noncomputable def Valuation.free (θ : Valuation V) (Δ : Ctx) (i : Nat) : V :=
  match Δ.locals i with
  | some l => θ.loc l.id
  | none => pt

/-- Semantic judgments: a value's denotation, a type's realization as a
representation-sensitive type view, and a value's structural grading. -/
inductive SForm (V : Type v) where
  | val (Δ : Ctx) (θ : Valuation V) (a : CVal) (x : V)
  | realizes (Δ : Ctx) (θ : Valuation V) (τ : CVal) (T : TypeShape CVal V)
  | graded (Δ : Ctx) (θ : Valuation V) (a : CVal)

/-- A closure of domain `d` and body `b` reads cell `i`: the domain mentions it,
or the body mentions it under the binder. -/
def ClosureMentions (W : World) (d b : Std.U32) (i : Nat) : Prop :=
  Mentions W d i ∨ Mentions W b (i + 1)

/-- A closure's captured cells denote the corresponding values of `ρ`. -/
def CellsDenote (P : CVal → V → Prop) (σ : CEnv) (ρ : Nat → V) : Prop :=
  ∀ i a, σ.cell i = some a → P a (ρ i)

/-- Denotation follows a value's structure, the captured cells its terms mention
and its body term's meaning; it never runs the evaluator. Realization is
constructor-directed: a Π evaluates its body under every rigid variable fresh
for the binder, a lambda's type infers its body there, each open code fixed
before the fresh variable's value varies, and the fibre views at every such
level agree structurally with the view's fibre family. Grading is con-leche's
well-denotedness read on codes: a neutral spine applies members of function
spaces to members of their domains, a closure's mentioned captures are graded and its
terms well-denoted on its domain, a lambda's type has a graded view; heads
and literals are graded. -/
inductive Sem (W : World) (R : Reading V) : SForm V → Prop
  | rigid {Δ θ k ty} : Sem W R (.val Δ θ (.neutral (.rigid k ty) []) (θ.rigid k ty))
  | loc {Δ θ id i ty val} : Sem W R (.val Δ θ (.neutral (.loc id i ty val) []) (θ.loc id))
  | const {Δ θ n us c X} : R.ConstDen n us θ.φ X → Sem W R (.val Δ θ (.neutral (.const n us c) []) X)
  | spineApp {Δ θ h es a F A} : Sem W R (.val Δ θ (.neutral h es) F) → Sem W R (.val Δ θ a A) →
      Sem W R (.val Δ θ (.neutral h (es ++ [.app a])) (app F A))
  | spineProj {Δ θ h es n i S} : Sem W R (.val Δ θ (.neutral h es) S) → R.ProjAt n i →
      Sem W R (.val Δ θ (.neutral h (es ++ [.proj n i])) (field (i + 1) S))
  | lam {Δ θ d σ b ρ D F} :
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → Sem W R (.val Δ θ a (ρ i))) →
      TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D →
      (∀ x, x ∈ˢ D → TermDen R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b (F x)) →
      Sem W R (.val Δ θ (.lam d σ b) (lamV D F))
  | pi {Δ θ d σ b ρ D B} :
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → Sem W R (.val Δ θ a (ρ i))) →
      TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D →
      (∀ x, x ∈ˢ D → TermDen R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b (B x)) →
      Sem W R (.val Δ θ (.pi d σ b) (piV D B))
  | lamType {Δ θ d σ b T} : Sem W R (.realizes Δ θ (.lamType d σ b) T) →
      Sem W R (.val Δ θ (.lamType d σ b) T.meaning)
  | sort {Δ θ u} : Sem W R (.val Δ θ (.sort u) (univ (u θ.φ)))
  | nat {Δ θ n X} : R.NatDen θ.φ n X → Sem W R (.val Δ θ (.nat n) X)
  | str {Δ θ e X} : TermDen R θ.φ (θ.free Δ) (fun _ => pt) e X → Sem W R (.val Δ θ (.str e) X)
  | rSort {Δ θ u} : Sem W R (.realizes Δ θ (.sort u) (.atom (univ (u θ.φ))))
  | rNeutral {Δ θ h es X} : Sem W R (.val Δ θ (.neutral h es) X) →
      Sem W R (.realizes Δ θ (.neutral h es) (.atom X))
  | rPi {Δ θ d σ b dc D} {β : Nat → CVal} {Bk : Nat → V → TypeShape CVal V} {B} : EvalD W Δ σ d dc → Sem W R (.realizes Δ θ dc D) →
      (∀ k, σ.Fresh k → dc.Fresh k → EvalD W Δ (σ.push (.rigidVar k dc)) b (β k)) →
      (∀ k, σ.Fresh k → dc.Fresh k → ∀ x, x ∈ˢ D.meaning →
        Sem W R (.realizes Δ (θ.bind k dc x) (β k) (Bk k x))) →
      (∀ k, σ.Fresh k → dc.Fresh k → ∀ x, x ∈ˢ D.meaning → (Bk k x).Equivalent (B x)) →
      Sem W R (.realizes Δ θ (.pi d σ b) (.pi (.pi d σ b) D.meaning B))
  | rLamType {Δ θ d σ b D} {β : Nat → CVal} {Bk : Nat → V → TypeShape CVal V} {B} : Sem W R (.realizes Δ θ d D) →
      (∀ k, d.Fresh k → σ.Fresh k → InferD W Δ .io (σ.push (.rigidVar k d)) b (β k)) →
      (∀ k, d.Fresh k → σ.Fresh k → ∀ x, x ∈ˢ D.meaning →
        Sem W R (.realizes Δ (θ.bind k d x) (β k) (Bk k x))) →
      (∀ k, d.Fresh k → σ.Fresh k → ∀ x, x ∈ˢ D.meaning → (Bk k x).Equivalent (B x)) →
      Sem W R (.realizes Δ θ (.lamType d σ b) (.pi (.lamType d σ b) D.meaning B))
  | gHead {Δ θ h} : Sem W R (.graded Δ θ (.neutral h []))
  | gApp {Δ θ h es a F X} : Sem W R (.graded Δ θ (.neutral h es)) → Sem W R (.graded Δ θ a) →
      Sem W R (.val Δ θ (.neutral h es) F) → Sem W R (.val Δ θ a X) →
      (∃ (u : Nat) (A : V) (B : V → V), F ∈ˢ piR u A B ∧ X ∈ˢ A ∧
        (u = 0 → ∀ x, x ∈ˢ A → B x ∈ˢ (univZero : V)) ∧ (u ≠ 0 → IsTy A)) →
      Sem W R (.graded Δ θ (.neutral h (es ++ [.app a])))
  | gProj {Δ θ h es n i} : Sem W R (.graded Δ θ (.neutral h es)) →
      Sem W R (.graded Δ θ (.neutral h (es ++ [.proj n i])))
  | gLam {Δ θ d σ b ρ} :
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → Sem W R (.graded Δ θ a)) →
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → Sem W R (.val Δ θ a (ρ i))) →
      TermWD R (σ.subst θ.φ) (θ.free Δ) ρ d →
      (∀ D, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D → IsTy D ∧
        (∀ x, x ∈ˢ D → TermWD R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b) ∧
        ∃ B : V → V, (∀ x, x ∈ˢ D → ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b y →
          y ∈ˢ B x) ∧ ∀ x, x ∈ˢ D → IsTy (B x)) →
      Sem W R (.graded Δ θ (.lam d σ b))
  | gPi {Δ θ d σ b ρ} :
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → Sem W R (.graded Δ θ a)) →
      (∀ i a, ClosureMentions W d b i → σ.cell i = some a → Sem W R (.val Δ θ a (ρ i))) →
      TermWD R (σ.subst θ.φ) (θ.free Δ) ρ d →
      (∀ D, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D → IsTy D ∧
        (∀ x, x ∈ˢ D → TermWD R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b) ∧
        ∀ x, x ∈ˢ D → ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b y → IsTy y) →
      Sem W R (.graded Δ θ (.pi d σ b))
  | gLamType {Δ θ d σ b T} : Sem W R (.realizes Δ θ (.lamType d σ b) T) → T.Graded →
      Sem W R (.graded Δ θ (.lamType d σ b))
  | gSort {Δ θ u} : Sem W R (.graded Δ θ (.sort u))
  | gNat {Δ θ n} : Sem W R (.graded Δ θ (.nat n))
  | gStr {Δ θ e} : Sem W R (.graded Δ θ (.str e))

/-- A view structurally agreeing with an atom is that atom. -/
theorem TypeShape.Equivalent.atom_left {X : V} {U : TypeShape CVal V}
    (h : (TypeShape.atom X : TypeShape CVal V).Equivalent U) : U = .atom X := by
  cases h; rfl

/-- Value `a` denotes `x`. -/
abbrev ValDenotes (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (a : CVal) (x : V) :
    Prop := Sem W R (.val Δ θ a x)

/-- Type code `τ` realizes the type view `T`. -/
abbrev TypeRealizes (W : World) (Δ : Ctx) (R : Reading V) (θ : Valuation V) (τ : CVal)
    (T : TypeShape CVal V) : Prop := Sem W R (.realizes Δ θ τ T)

/-- Value `a` is structurally graded. -/
abbrev ValGraded (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (a : CVal) : Prop :=
  Sem W R (.graded Δ θ a)

/-- The typing evidence of a captured value: its own derived type (not a
binder annotation, nor any type containing its denotation), that type's
realization, the value's denotation and grading, and the infer-only claim. -/
structure CaptureCert (W : World) (Δ : Ctx) (R : Reading V) (θ : Valuation V) (a : CVal) where
  type : CVal
  shape : TypeShape CVal V
  meaning : V
  typing : VTypeD W Δ .io a type
  realizes : TypeRealizes W Δ R θ type shape
  denotes : ValDenotes W R Δ θ a meaning
  graded : ValGraded W R Δ θ a
  claim : IORelN a.IsNeutral shape meaning

/-- The captured cells a computation demands carry typing evidence; a
full-grade capture is moreover a member of its type. Cells nothing demands,
such as `Unused`, need none. -/
def EnvSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (g : Grade) (σ : CEnv)
    (demand : Nat → Prop) : Prop :=
  ∀ i a, demand i → σ.cell i = some a →
    ∃ c : CaptureCert W Δ R θ a, g = .full → IOMem c.shape c.meaning

/-! ## Heads and leaf satisfaction -/

mutual

/-- Head `h` occurs in value `a` where a computation can reach it: as its
neutral head, inside a spine argument, a captured cell its closure's terms
mention, a lambda type's domain, or the type of a head. -/
inductive HeadIn (W : World) : CHead → CVal → Prop
  | head {h es} : HeadIn W h (.neutral h es)
  | headTy {h h' es} : HeadInHead W h h' → HeadIn W h (.neutral h' es)
  | arg {h h' es a} : CElim.app a ∈ es → HeadIn W h a → HeadIn W h (.neutral h' es)
  | lam {h d σ b i a} : ClosureMentions W d b i → σ.cell i = some a → HeadIn W h a →
      HeadIn W h (.lam d σ b)
  | pi {h d σ b i a} : ClosureMentions W d b i → σ.cell i = some a → HeadIn W h a →
      HeadIn W h (.pi d σ b)
  | lamTypeDom {h d σ b} : HeadIn W h d → HeadIn W h (.lamType d σ b)
  | lamTypeEnv {h d σ b i a} : Mentions W b (i + 1) → σ.cell i = some a → HeadIn W h a →
      HeadIn W h (.lamType d σ b)

/-- Head `h` occurs in the type of head `h'`. -/
inductive HeadInHead (W : World) : CHead → CHead → Prop
  | rigid {h k ty} : HeadIn W h ty → HeadInHead W h (.rigid k ty)
  | loc {h id i ty val} : HeadIn W h ty → HeadInHead W h (.loc id i ty val)

end

/-- A rigid or local head's value lies in the meaning of every type view its
type realizes, and a let-local's value is its defining term's denotation.
Grading of the views comes from the type's readiness, not from the leaf. -/
def HeadSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : CHead → Prop
  | .rigid k ty => ∀ T, TypeRealizes W Δ R θ ty T → θ.rigid k ty ∈ˢ T.meaning
  | .loc id _ ty val => (∀ T, TypeRealizes W Δ R θ ty T → θ.loc id ∈ˢ T.meaning) ∧
      ∀ t, val = some t → TermDen R θ.φ (θ.free Δ) (fun _ => pt) t (θ.loc id)
  | .const .. => True

/-- Every rigid and local head a computation can reach in value `a`, including
those in its mentioned captures, spine arguments and head types, is satisfied. -/
def LeafSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (a : CVal) : Prop :=
  ∀ h, HeadIn W h a → HeadSat W R Δ θ h

theorem LeafSat.head {W : World} {R : Reading V} {Δ θ h es} (hs : LeafSat W R Δ θ (.neutral h es)) :
    HeadSat W R Δ θ h := hs h .head

/-! ## Rescoping -/

/-- A semantic judgment in the frame with another checking scope. -/
def SForm.rescope (ps : List ConLeche.Name) (sc : Nat) : SForm V → SForm V
  | .val Δ θ a x => .val (Δ.rescope ps sc) θ a x
  | .realizes Δ θ τ T => .realizes (Δ.rescope ps sc) θ τ T
  | .graded Δ θ a => .graded (Δ.rescope ps sc) θ a

theorem Valuation.free_rescope (θ : Valuation V) (Δ : Ctx) (ps sc) :
    θ.free (Δ.rescope ps sc) = θ.free Δ := rfl

/-- **Semantic rescope invariance.** Denotation, realization and grading do not
depend on the checking scope or its universe parameters: the universe
assignment is the valuation's, and the evaluations a realization fixes are
unscoped judgments. -/
theorem Sem.rescope {W : World} {R : Reading V} {f : SForm V} (h : Sem W R f) (ps sc) :
    Sem W R (f.rescope ps sc) := by
  induction h with
  | rigid => exact .rigid
  | loc => exact .loc
  | const h => exact .const h
  | spineApp _ _ ih ih' => exact .spineApp ih ih'
  | spineProj _ hp ih => exact .spineProj ih hp
  | lam _ hd hb ih => exact .lam ih hd hb
  | pi _ hd hb ih => exact .pi ih hd hb
  | lamType _ ih => exact .lamType ih
  | sort => exact .sort
  | nat h => exact .nat h
  | str h => exact .str h
  | rSort => exact .rSort
  | rNeutral _ ih => exact .rNeutral ih
  | rPi hd _ hb _ he ihD ihB =>
    exact .rPi (hd.unscoped trivial fun _ _ h => h) ihD
      (fun k hσ hdc => (hb k hσ hdc).unscoped trivial fun _ _ h => h) ihB he
  | rLamType _ hb _ he ihD ihB =>
    exact .rLamType ihD (fun k hd hσ => (hb k hd hσ).unscoped rfl fun _ _ h => h) ihB he
  | gHead => exact .gHead
  | gApp _ _ _ _ hc ih1 ih2 ih3 ih4 => exact .gApp ih1 ih2 ih3 ih4 hc
  | gProj _ ih => exact .gProj ih
  | gLam _ _ hd hb ih ih' => exact .gLam ih ih' hd hb
  | gPi _ _ hd hb ih ih' => exact .gPi ih ih' hd hb
  | gLamType _ hg ih => exact .gLamType ih hg
  | gSort => exact .gSort
  | gNat => exact .gNat
  | gStr => exact .gStr

theorem TypeRealizes.rescope {W : World} {R : Reading V} {Δ θ τ T}
    (h : TypeRealizes W Δ R θ τ T) (ps sc) : TypeRealizes W (Δ.rescope ps sc) R θ τ T :=
  Sem.rescope h ps sc

theorem ValDenotes.rescope {W : World} {R : Reading V} {Δ θ a x}
    (h : ValDenotes W R Δ θ a x) (ps sc) : ValDenotes W R (Δ.rescope ps sc) θ a x :=
  Sem.rescope h ps sc

/-- Leaf satisfaction is rescope-invariant. -/
theorem LeafSat.rescope {W : World} {R : Reading V} {Δ θ a} (h : LeafSat W R Δ θ a) (ps sc) :
    LeafSat W R (Δ.rescope ps sc) θ a := by
  intro hd hin
  have := h hd hin
  have hback : ∀ τ T, TypeRealizes W (Δ.rescope ps sc) R θ τ T → TypeRealizes W Δ R θ τ T :=
    fun τ T hT => hT.rescope Δ.params Δ.scope
  cases hd with
  | rigid k ty => exact fun T hT => this T (hback _ _ hT)
  | loc id i ty val => exact ⟨fun T hT => this.1 T (hback _ _ hT), this.2⟩
  | const => trivial

end Kernel.Proof.Nbe
