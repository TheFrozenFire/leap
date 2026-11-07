import Proof.Nbe.LocalContext

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

universe v

/-- The meanings a semantic world assigns to what the syntax does not fix:
constants at universe values, structure projections and literals. Every other
term former is read by con-leche's fixed set operations (`TermDen`). -/
structure Model (V : Type v) where
  const : Std.U32 → List Nat → V
  proj : Std.U32 → Nat → V → V
  nat : Nat → V
  str : Std.U32 → V

variable {V : Type v} [SetTheory V]

/-- The denotation of a stored term under a universe assignment, bound values
and local values: con-leche's `Denotes`, one rule per syntax form, read on
the world's term storage. A binder's body is read on its domain only. -/
inductive TermDen (W : World) (M : Model V) (φ : Assign) (loc : Nat → V) :
    (Nat → V) → Std.U32 → V → Prop
  | bound {ρ e i} : W.node e = some (.Bound i) → TermDen W M φ loc ρ e (ρ i.val)
  | free {ρ e i} : W.node e = some (.Free i) → TermDen W M φ loc ρ e (loc i.val)
  | sort {ρ e j u} : W.node e = some (.Sort j) → W.level j = some u →
      TermDen W M φ loc ρ e (univ (u φ))
  | const {ρ e n us ls} : W.node e = some (.Const n us) → W.args us = some ls →
      TermDen W M φ loc ρ e (M.const n (ls.map (· φ)))
  | app {ρ e f a F X} : W.node e = some (.App f a) → TermDen W M φ loc ρ f F →
      TermDen W M φ loc ρ a X → TermDen W M φ loc ρ e (app F X)
  | lam {ρ e d b A F} : W.node e = some (.Lam d b) → TermDen W M φ loc ρ d A →
      (∀ x, x ∈ˢ A → TermDen W M φ loc (push x ρ) b (F x)) → TermDen W M φ loc ρ e (lamV A F)
  | pi {ρ e d b A B} : W.node e = some (.Pi d b) → TermDen W M φ loc ρ d A →
      (∀ x, x ∈ˢ A → TermDen W M φ loc (push x ρ) b (B x)) → TermDen W M φ loc ρ e (piV A B)
  | letE {ρ e t val b Y X} : W.node e = some (.Let t val b) → TermDen W M φ loc ρ val Y →
      TermDen W M φ loc (push Y ρ) b X → TermDen W M φ loc ρ e X
  | proj {ρ e n i s P} : W.node e = some (.Proj n i s) → TermDen W M φ loc ρ s P →
      TermDen W M φ loc ρ e (M.proj n i.val P)
  | nat {ρ e b k} : W.node e = some (.Nat b) → Spec.NatReads (alloc.sync.Arc.deref b) k →
      TermDen W M φ loc ρ e (M.nat k)
  | str {ρ e s} : W.node e = some (.Str s) → TermDen W M φ loc ρ e (M.str e)

/-- A term has at most one denotation. -/
theorem TermDen.functional {W : World} {M : Model V} {φ loc ρ e x y}
    (hx : TermDen W M φ loc ρ e x) (hy : TermDen W M φ loc ρ e y) : x = y := by
  induction hx generalizing y with
  | bound hn => cases hy <;> simp_all
  | free hn => cases hy <;> simp_all
  | sort hn hl =>
    cases hy <;> simp_all
  | const hn ha =>
    cases hy <;> simp_all
  | app hn _ _ ihf iha =>
    cases hy with
    | app hn' hf ha => rw [hn] at hn'; cases hn'; rw [ihf hf, iha ha]
    | _ => simp_all
  | lam hn _ _ ihA ihF =>
    cases hy with
    | lam hn' hA hF =>
      rw [hn] at hn'; cases hn'
      obtain rfl := ihA hA
      exact lamV_congr fun x hx => ihF x hx (hF x hx)
    | _ => simp_all
  | pi hn _ _ ihA ihB =>
    cases hy with
    | pi hn' hA hB =>
      rw [hn] at hn'; cases hn'
      obtain rfl := ihA hA
      exact piV_congr fun x hx => ihB x hx (hB x hx)
    | _ => simp_all
  | letE hn _ _ ihv ihb =>
    cases hy with
    | letE hn' hv hb => rw [hn] at hn'; cases hn'; obtain rfl := ihv hv; exact ihb hb
    | _ => simp_all
  | proj hn _ ih =>
    cases hy with
    | proj hn' hs => rw [hn] at hn'; cases hn'; rw [ih hs]
    | _ => simp_all
  | nat hn hk =>
    cases hy with
    | nat hn' hk' =>
      rw [hn] at hn'; cases hn'; rw [Spec.NatReads.functional hk hk']
    | _ => simp_all
  | str hn => cases hy <;> simp_all

/-- Con-leche's well-denotedness of a stored term: its subterms are
well-denoted and each application, binder and `let` meets the condition
`ConLeche.Semantics.WellDenoted` records for it. An application applies a
member of a function space to a member of its domain; a binder's domain is a
type and its body is well-denoted on the domain, a Π's body denoting a type
there and a λ's body bounded by a family of types. Leaves are well-denoted. -/
inductive TermWD (W : World) (M : Model V) (φ : Assign) (loc : Nat → V) :
    (Nat → V) → Std.U32 → Prop
  | leaf {ρ e n} : W.node e = some n → nodeChildren n = [] → TermWD W M φ loc ρ e
  | app {ρ e f a F X} : W.node e = some (.App f a) → TermWD W M φ loc ρ f →
      TermWD W M φ loc ρ a → TermDen W M φ loc ρ f F → TermDen W M φ loc ρ a X →
      (∃ (u : Nat) (A : V) (B : V → V), F ∈ˢ piR u A B ∧ X ∈ˢ A ∧
        (u = 0 → ∀ x, x ∈ˢ A → B x ∈ˢ (univZero : V)) ∧ (u ≠ 0 → IsTy A)) →
      TermWD W M φ loc ρ e
  | lam {ρ e d b A} : W.node e = some (.Lam d b) → TermWD W M φ loc ρ d →
      TermDen W M φ loc ρ d A → IsTy A → (∀ x, x ∈ˢ A → TermWD W M φ loc (push x ρ) b) →
      (∃ B : V → V, (∀ x, x ∈ˢ A → ∀ y, TermDen W M φ loc (push x ρ) b y → y ∈ˢ B x) ∧
        ∀ x, x ∈ˢ A → IsTy (B x)) →
      TermWD W M φ loc ρ e
  | pi {ρ e d b A} : W.node e = some (.Pi d b) → TermWD W M φ loc ρ d →
      TermDen W M φ loc ρ d A → IsTy A → (∀ x, x ∈ˢ A → TermWD W M φ loc (push x ρ) b) →
      (∀ x, x ∈ˢ A → ∀ y, TermDen W M φ loc (push x ρ) b y → IsTy y) →
      TermWD W M φ loc ρ e
  | letE {ρ e t val b Y} : W.node e = some (.Let t val b) → TermWD W M φ loc ρ val →
      TermDen W M φ loc ρ val Y → TermWD W M φ loc (push Y ρ) b → TermWD W M φ loc ρ e
  | proj {ρ e n i s} : W.node e = some (.Proj n i s) → TermWD W M φ loc ρ s →
      TermWD W M φ loc ρ e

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

/-- A closure's captured cells denote the corresponding values of `ρ`. -/
def CellsDenote (P : CVal → V → Prop) (σ : CEnv) (ρ : Nat → V) : Prop :=
  ∀ i a, σ.cell i = some a → P a (ρ i)

/-- Denotation follows a value's structure, its captured environment and its
body term's meaning; it never runs the evaluator. Realization is
constructor-directed: a Π evaluates its body under a rigid variable fresh for
the binder, a lambda's type infers its body there, and that open code is fixed
before the fresh variable's value varies. Grading is con-leche's
well-denotedness read on codes: a neutral spine applies members of function
spaces to members of their domains, a closure's captures are graded and its
terms well-denoted on its domain, a lambda's type has a graded view; heads
and literals are graded. -/
inductive Sem (W : World) (M : Model V) : SForm V → Prop
  | rigid {Δ θ k ty} : Sem W M (.val Δ θ (.neutral (.rigid k ty) []) (θ.rigid k ty))
  | loc {Δ θ id i ty val} : Sem W M (.val Δ θ (.neutral (.loc id i ty val) []) (θ.loc id))
  | const {Δ θ n us c} :
      Sem W M (.val Δ θ (.neutral (.const n us c) []) (M.const n (us.map (· θ.φ))))
  | spineApp {Δ θ h es a F A} : Sem W M (.val Δ θ (.neutral h es) F) → Sem W M (.val Δ θ a A) →
      Sem W M (.val Δ θ (.neutral h (es ++ [.app a])) (app F A))
  | spineProj {Δ θ h es n i S} : Sem W M (.val Δ θ (.neutral h es) S) →
      Sem W M (.val Δ θ (.neutral h (es ++ [.proj n i])) (M.proj n i S))
  | lam {Δ θ d σ b ρ D F} : (∀ i a, σ.cell i = some a → Sem W M (.val Δ θ a (ρ i))) →
      TermDen W M (σ.subst θ.φ) (θ.free Δ) ρ d D →
      (∀ x, x ∈ˢ D → TermDen W M (σ.subst θ.φ) (θ.free Δ) (push x ρ) b (F x)) →
      Sem W M (.val Δ θ (.lam d σ b) (lamV D F))
  | pi {Δ θ d σ b ρ D B} : (∀ i a, σ.cell i = some a → Sem W M (.val Δ θ a (ρ i))) →
      TermDen W M (σ.subst θ.φ) (θ.free Δ) ρ d D →
      (∀ x, x ∈ˢ D → TermDen W M (σ.subst θ.φ) (θ.free Δ) (push x ρ) b (B x)) →
      Sem W M (.val Δ θ (.pi d σ b) (piV D B))
  | lamType {Δ θ d σ b T} : Sem W M (.realizes Δ θ (.lamType d σ b) T) →
      Sem W M (.val Δ θ (.lamType d σ b) T.meaning)
  | sort {Δ θ u} : Sem W M (.val Δ θ (.sort u) (univ (u θ.φ)))
  | nat {Δ θ n} : Sem W M (.val Δ θ (.nat n) (M.nat n))
  | str {Δ θ e} : Sem W M (.val Δ θ (.str e) (M.str e))
  | rSort {Δ θ u} : Sem W M (.realizes Δ θ (.sort u) (.atom (univ (u θ.φ))))
  | rNeutral {Δ θ h es X} : Sem W M (.val Δ θ (.neutral h es) X) →
      Sem W M (.realizes Δ θ (.neutral h es) (.atom X))
  | rPi {Δ θ d σ b dc D k β B} : EvalD W Δ σ d dc → Sem W M (.realizes Δ θ dc D) →
      σ.Fresh k → dc.Fresh k → EvalD W Δ (σ.push (.rigidVar k dc)) b β →
      (∀ x, x ∈ˢ D.meaning → Sem W M (.realizes Δ (θ.bind k dc x) β (B x))) →
      Sem W M (.realizes Δ θ (.pi d σ b) (.pi (.pi d σ b) D.meaning B))
  | rLamType {Δ θ d σ b D k β B} : Sem W M (.realizes Δ θ d D) →
      d.Fresh k → σ.Fresh k → InferD W Δ .io (σ.push (.rigidVar k d)) b β →
      (∀ x, x ∈ˢ D.meaning → Sem W M (.realizes Δ (θ.bind k d x) β (B x))) →
      Sem W M (.realizes Δ θ (.lamType d σ b) (.pi (.lamType d σ b) D.meaning B))
  | gHead {Δ θ h} : Sem W M (.graded Δ θ (.neutral h []))
  | gApp {Δ θ h es a F X} : Sem W M (.graded Δ θ (.neutral h es)) → Sem W M (.graded Δ θ a) →
      Sem W M (.val Δ θ (.neutral h es) F) → Sem W M (.val Δ θ a X) →
      (∃ (u : Nat) (A : V) (B : V → V), F ∈ˢ piR u A B ∧ X ∈ˢ A ∧
        (u = 0 → ∀ x, x ∈ˢ A → B x ∈ˢ (univZero : V)) ∧ (u ≠ 0 → IsTy A)) →
      Sem W M (.graded Δ θ (.neutral h (es ++ [.app a])))
  | gProj {Δ θ h es n i} : Sem W M (.graded Δ θ (.neutral h es)) →
      Sem W M (.graded Δ θ (.neutral h (es ++ [.proj n i])))
  | gLam {Δ θ d σ b ρ} : (∀ i a, σ.cell i = some a → Sem W M (.graded Δ θ a)) →
      (∀ i a, σ.cell i = some a → Sem W M (.val Δ θ a (ρ i))) →
      TermWD W M (σ.subst θ.φ) (θ.free Δ) ρ d →
      (∀ D, TermDen W M (σ.subst θ.φ) (θ.free Δ) ρ d D → IsTy D ∧
        (∀ x, x ∈ˢ D → TermWD W M (σ.subst θ.φ) (θ.free Δ) (push x ρ) b) ∧
        ∃ B : V → V, (∀ x, x ∈ˢ D → ∀ y, TermDen W M (σ.subst θ.φ) (θ.free Δ) (push x ρ) b y →
          y ∈ˢ B x) ∧ ∀ x, x ∈ˢ D → IsTy (B x)) →
      Sem W M (.graded Δ θ (.lam d σ b))
  | gPi {Δ θ d σ b ρ} : (∀ i a, σ.cell i = some a → Sem W M (.graded Δ θ a)) →
      (∀ i a, σ.cell i = some a → Sem W M (.val Δ θ a (ρ i))) →
      TermWD W M (σ.subst θ.φ) (θ.free Δ) ρ d →
      (∀ D, TermDen W M (σ.subst θ.φ) (θ.free Δ) ρ d D → IsTy D ∧
        (∀ x, x ∈ˢ D → TermWD W M (σ.subst θ.φ) (θ.free Δ) (push x ρ) b) ∧
        ∀ x, x ∈ˢ D → ∀ y, TermDen W M (σ.subst θ.φ) (θ.free Δ) (push x ρ) b y → IsTy y) →
      Sem W M (.graded Δ θ (.pi d σ b))
  | gLamType {Δ θ d σ b T} : Sem W M (.realizes Δ θ (.lamType d σ b) T) → T.Graded →
      Sem W M (.graded Δ θ (.lamType d σ b))
  | gSort {Δ θ u} : Sem W M (.graded Δ θ (.sort u))
  | gNat {Δ θ n} : Sem W M (.graded Δ θ (.nat n))
  | gStr {Δ θ e} : Sem W M (.graded Δ θ (.str e))

/-- Value `a` denotes `x`. -/
abbrev ValDenotes (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) (a : CVal) (x : V) :
    Prop := Sem W M (.val Δ θ a x)

/-- Type code `τ` realizes the type view `T`. -/
abbrev TypeRealizes (W : World) (Δ : Ctx) (M : Model V) (θ : Valuation V) (τ : CVal)
    (T : TypeShape CVal V) : Prop := Sem W M (.realizes Δ θ τ T)

/-- Value `a` is structurally graded. -/
abbrev ValGraded (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) (a : CVal) : Prop :=
  Sem W M (.graded Δ θ a)

/-- The typing evidence of a captured value: its own derived type (not a
binder annotation, nor any type containing its denotation), that type's
realization, the value's denotation and grading, and the infer-only claim. -/
structure CaptureCert (W : World) (Δ : Ctx) (M : Model V) (θ : Valuation V) (a : CVal) where
  type : CVal
  shape : TypeShape CVal V
  meaning : V
  typing : VTypeD W Δ .io a type
  realizes : TypeRealizes W Δ M θ type shape
  denotes : ValDenotes W M Δ θ a meaning
  graded : ValGraded W M Δ θ a
  claim : IORelN a.IsNeutral shape meaning

/-- The captured cells a computation demands carry typing evidence; a
full-grade capture is moreover a member of its type. Cells nothing demands,
such as `Unused`, need none. -/
def EnvSat (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) (g : Grade) (σ : CEnv)
    (demand : Nat → Prop) : Prop :=
  ∀ i a, demand i → σ.cell i = some a →
    ∃ c : CaptureCert W Δ M θ a, g = .full → IOMem c.shape c.meaning

/-! ## Heads and leaf satisfaction -/

mutual

/-- Head `h` occurs in value `a`: as its neutral head, inside a spine
argument, a captured cell, a lambda type's domain, or the type of a head. -/
inductive HeadIn : CHead → CVal → Prop
  | head {h es} : HeadIn h (.neutral h es)
  | headTy {h h' es} : HeadInHead h h' → HeadIn h (.neutral h' es)
  | arg {h h' es a} : HeadIn h a → CElim.app a ∈ es → HeadIn h (.neutral h' es)
  | lam {h d σ b} : HeadInEnv h σ → HeadIn h (.lam d σ b)
  | pi {h d σ b} : HeadInEnv h σ → HeadIn h (.pi d σ b)
  | lamTypeDom {h d σ b} : HeadIn h d → HeadIn h (.lamType d σ b)
  | lamTypeEnv {h d σ b} : HeadInEnv h σ → HeadIn h (.lamType d σ b)

/-- Head `h` occurs in the type of head `h'`. -/
inductive HeadInHead : CHead → CHead → Prop
  | rigid {h k ty} : HeadIn h ty → HeadInHead h (.rigid k ty)
  | loc {h id i ty val} : HeadIn h ty → HeadInHead h (.loc id i ty val)

/-- Head `h` occurs in a captured cell of `σ`. -/
inductive HeadInEnv : CHead → CEnv → Prop
  | cell {h σ i a} : σ.cell i = some a → HeadIn h a → HeadInEnv h σ

end

/-- A rigid or local head's value lies in every type view its type realizes,
and a let-local's value is its defining term's denotation. -/
def HeadSat (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) : CHead → Prop
  | .rigid k ty => ∀ T, TypeRealizes W Δ M θ ty T → IOMem T (θ.rigid k ty)
  | .loc id _ ty val => (∀ T, TypeRealizes W Δ M θ ty T → IOMem T (θ.loc id)) ∧
      ∀ t, val = some t → TermDen W M θ.φ (θ.free Δ) (fun _ => pt) t (θ.loc id)
  | .const .. => True

/-- Every rigid and local head of value `a`, including those embedded in its
captures, spine arguments and head types, is satisfied. -/
def LeafSat (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) (a : CVal) : Prop :=
  ∀ h, HeadIn h a → HeadSat W M Δ θ h

theorem LeafSat.head {W : World} {M : Model V} {Δ θ h es} (hs : LeafSat W M Δ θ (.neutral h es)) :
    HeadSat W M Δ θ h := hs h .head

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
theorem Sem.rescope {W : World} {M : Model V} {f : SForm V} (h : Sem W M f) (ps sc) :
    Sem W M (f.rescope ps sc) := by
  induction h with
  | rigid => exact .rigid
  | loc => exact .loc
  | const => exact .const
  | spineApp _ _ ih ih' => exact .spineApp ih ih'
  | spineProj _ ih => exact .spineProj ih
  | lam _ hd hb ih => exact .lam ih hd hb
  | pi _ hd hb ih => exact .pi ih hd hb
  | lamType _ ih => exact .lamType ih
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | rSort => exact .rSort
  | rNeutral _ ih => exact .rNeutral ih
  | rPi hd _ hσ hdc hb _ ihD ihB =>
    exact .rPi (hd.unscoped trivial fun _ _ h => h) ihD hσ hdc
      (hb.unscoped trivial fun _ _ h => h) ihB
  | rLamType _ hd hσ hb _ ihD ihB =>
    exact .rLamType ihD hd hσ (hb.unscoped rfl fun _ _ h => h) ihB
  | gHead => exact .gHead
  | gApp _ _ _ _ hc ih1 ih2 ih3 ih4 => exact .gApp ih1 ih2 ih3 ih4 hc
  | gProj _ ih => exact .gProj ih
  | gLam _ _ hd hb ih ih' => exact .gLam ih ih' hd hb
  | gPi _ _ hd hb ih ih' => exact .gPi ih ih' hd hb
  | gLamType _ hg ih => exact .gLamType ih hg
  | gSort => exact .gSort
  | gNat => exact .gNat
  | gStr => exact .gStr

theorem TypeRealizes.rescope {W : World} {M : Model V} {Δ θ τ T}
    (h : TypeRealizes W Δ M θ τ T) (ps sc) : TypeRealizes W (Δ.rescope ps sc) M θ τ T :=
  Sem.rescope h ps sc

theorem ValDenotes.rescope {W : World} {M : Model V} {Δ θ a x}
    (h : ValDenotes W M Δ θ a x) (ps sc) : ValDenotes W M (Δ.rescope ps sc) θ a x :=
  Sem.rescope h ps sc

/-- Leaf satisfaction is rescope-invariant. -/
theorem LeafSat.rescope {W : World} {M : Model V} {Δ θ a} (h : LeafSat W M Δ θ a) (ps sc) :
    LeafSat W M (Δ.rescope ps sc) θ a := by
  intro hd hin
  have := h hd hin
  have hback : ∀ τ T, TypeRealizes W (Δ.rescope ps sc) M θ τ T → TypeRealizes W Δ M θ τ T :=
    fun τ T hT => hT.rescope Δ.params Δ.scope
  cases hd with
  | rigid k ty => exact fun T hT => this T (hback _ _ hT)
  | loc id i ty val => exact ⟨fun T hT => this.1 T (hback _ _ hT), this.2⟩
  | const => trivial

end Kernel.Proof.Nbe
