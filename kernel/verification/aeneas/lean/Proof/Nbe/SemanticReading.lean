import Proof.Nbe.Judgments
import ConLeche.Denotes

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The exact reading of stored terms

A stored term means what con-leche's `Denotes` assigns its `Spec.ExprReads`
image. `Denotes` has no rule for a free variable; an open term's free locals are
read by `OpenDenotes`, `Denotes` with one rule more, which is `Denotes` itself on
the term closed over its telescope (`openDenotes_iff_close`) and agrees with
`Denotes` on closed terms (`openDenotes_iff_denotes`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- What the semantic reading reads: the stored terms and environment of the
world, con-leche's image of the environment, the constants' meanings at every
universe assignment, and the types of the explicit locals. -/
structure Reading (V : Type v) where
  t : term.Terms
  env : env.Environment
  image : ConLeche.Env
  cval : ConLeche.Name → (ConLeche.Name → Nat) → V
  locals : Std.U32 → Option ConLeche.Expr

/-- `Denotes` extended by the free locals' values: a de Bruijn-level local
`fvar j` denotes `loc j`. -/
inductive OpenDenotes (cval : ConLeche.Name → (ConLeche.Name → Nat) → V) (env : ConLeche.Env)
    (φ : ConLeche.Name → Nat) (loc : Nat → V) : (Nat → V) → ConLeche.Expr → V → Prop
  | bvar {ρ i} : OpenDenotes cval env φ loc ρ (.bvar i) (ρ i)
  | fvar {ρ j ty} : OpenDenotes cval env φ loc ρ (.fvar j ty) (loc j)
  | sort {ρ u} : OpenDenotes cval env φ loc ρ (.sort u) (univ (Level.eval φ u))
  | const {ρ n us ci} (hf : env.find? n = some ci)
      (hlen : us.length = ci.toConstantVal.levelParams.length) :
      OpenDenotes cval env φ loc ρ (.const n us)
        (cval n (Level.substFn φ ci.toConstantVal.levelParams us))
  | app {ρ f a F X} (hf : OpenDenotes cval env φ loc ρ f F) (ha : OpenDenotes cval env φ loc ρ a X) :
      OpenDenotes cval env φ loc ρ (.app f a) (app F X)
  | lam {ρ ty body A F} (hA : OpenDenotes cval env φ loc ρ ty A)
      (hF : ∀ x, x ∈ˢ A → OpenDenotes cval env φ loc (push x ρ) body (F x)) :
      OpenDenotes cval env φ loc ρ (.lam ty body) (lamV A F)
  | pi {ρ ty body A B} (hA : OpenDenotes cval env φ loc ρ ty A)
      (hB : ∀ x, x ∈ˢ A → OpenDenotes cval env φ loc (push x ρ) body (B x)) :
      OpenDenotes cval env φ loc ρ (.forallE ty body) (piV A B)
  | letE {ρ ty val body Y X} (hv : OpenDenotes cval env φ loc ρ val Y)
      (hb : OpenDenotes cval env φ loc (push Y ρ) body X) :
      OpenDenotes cval env φ loc ρ (.letE ty val body) X
  | proj_table {ρ T i e entry P} (ht : env.findProj? T i = some entry)
      (he : OpenDenotes cval env φ loc ρ e P) :
      OpenDenotes cval env φ loc ρ (.proj T i e) (field (i + 1) P)
  | natLit {ρ n X} (h : OpenDenotes cval env φ loc ρ (natLitToConstructor n) X) :
      OpenDenotes cval env φ loc ρ (.lit (.natVal n)) X
  | strLit {ρ s X} (h : OpenDenotes cval env φ loc ρ (strLitToConstructor s) X) :
      OpenDenotes cval env φ loc ρ (.lit (.strVal s)) X

namespace OpenDenotes

variable {cval : ConLeche.Name → (ConLeche.Name → Nat) → V} {env : ConLeche.Env}
  {φ : ConLeche.Name → Nat} {loc : Nat → V}

/-- An open term has at most one denotation. -/
theorem functional {ρ e x y} (hx : OpenDenotes cval env φ loc ρ e x)
    (hy : OpenDenotes cval env φ loc ρ e y) : x = y := by
  induction hx generalizing y with
  | bvar => cases hy; rfl
  | fvar => cases hy; rfl
  | sort => cases hy; rfl
  | const hf _ => cases hy with | const hf' _ => rw [hf] at hf'; cases hf'; rfl
  | app _ _ ihf iha => cases hy with | app hf ha => rw [ihf hf, iha ha]
  | lam _ _ ihA ihF =>
    cases hy with
    | lam hA hF => obtain rfl := ihA hA; exact lamV_congr fun x hx => ihF x hx (hF x hx)
  | pi _ _ ihA ihB =>
    cases hy with
    | pi hA hB => obtain rfl := ihA hA; exact piV_congr fun x hx => ihB x hx (hB x hx)
  | letE _ _ ihv ihb => cases hy with | letE hv hb => obtain rfl := ihv hv; exact ihb hb
  | proj_table _ _ ih => cases hy with | proj_table _ he => rw [ih he]
  | natLit _ ih => cases hy with | natLit h => exact ih h
  | strLit _ ih => cases hy with | strLit h => exact ih h

/-- Every `Denotes` derivation is one of the extension. -/
theorem of_denotes {ρ e x} (h : Denotes cval env φ ρ e x) : OpenDenotes cval env φ loc ρ e x := by
  induction h with
  | bvar => exact .bvar
  | sort => exact .sort
  | const hf hlen => exact .const hf hlen
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihF => exact .lam ihA ihF
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | letE _ _ ihv ihb => exact .letE ihv ihb
  | proj_table ht _ ih => exact .proj_table ht ih
  | natLit _ ih => exact .natLit ih
  | strLit _ ih => exact .strLit ih

end OpenDenotes

/-! ## Ground terms -/

/-- A term without bound or free variables. -/
def Ground : ConLeche.Expr → Prop
  | .bvar _ | .fvar .. => False
  | .sort _ | .const .. | .lit _ => True
  | .app f a | .lam f a | .forallE f a => Ground f ∧ Ground a
  | .letE t v b => Ground t ∧ Ground v ∧ Ground b
  | .proj _ _ e => Ground e

theorem ground_natLitToConstructor (n : Nat) : Ground (natLitToConstructor n) := by
  cases n <;> simp [natLitToConstructor, Ground]

theorem ground_strLitToConstructor (s : String) : Ground (strLitToConstructor s) := by
  unfold strLitToConstructor
  refine ⟨trivial, ?_⟩
  induction s.toList with
  | nil => exact ⟨trivial, trivial⟩
  | cons c cs ih => exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, ih⟩

/-- A ground term denotes the same under every bound and local valuation, in
`Denotes` as in its extension. -/
theorem OpenDenotes.ground {cval : ConLeche.Name → (ConLeche.Name → Nat) → V} {env φ loc ρ e x}
    (h : OpenDenotes cval env φ loc ρ e x) (hg : Ground e) : ∀ ρ', Denotes cval env φ ρ' e x := by
  induction h with
  | bvar | fvar => exact hg.elim
  | sort => exact fun _ => .sort
  | const hf hlen => exact fun _ => .const hf hlen
  | app _ _ ihf iha => exact fun ρ' => .app (ihf hg.1 ρ') (iha hg.2 ρ')
  | lam _ _ ihA ihF => exact fun ρ' => .lam (ihA hg.1 ρ') fun x hx => ihF x hx hg.2 _
  | pi _ _ ihA ihB => exact fun ρ' => .pi (ihA hg.1 ρ') fun x hx => ihB x hx hg.2 _
  | letE _ _ ihv ihb => exact fun ρ' => .letE (ihv hg.2.1 ρ') (ihb hg.2.2 _)
  | proj_table ht _ ih => exact fun ρ' => .proj_table ht (ih hg ρ')
  | natLit _ ih => exact fun ρ' => .natLit (ih (ground_natLitToConstructor _) ρ')
  | strLit _ ih => exact fun ρ' => .strLit (ih (ground_strLitToConstructor _) ρ')

/-! ## Closing over the telescope -/

/-- The free locals below `n` as bound variables outside the `k` innermost
binders: `fvar j` is the binder at distance `n - 1 - j` beyond them, and the
term's own loose bound variables move past the `n` new binders. -/
def closeFree (n : Nat) : Nat → ConLeche.Expr → ConLeche.Expr
  | k, .bvar i => if i < k then .bvar i else .bvar (i + n)
  | k, .fvar j ty => if j < n then .bvar (k + (n - 1 - j)) else .fvar j ty
  | _, .sort u => .sort u
  | _, .const c us => .const c us
  | _, .lit l => .lit l
  | k, .app f a => .app (closeFree n k f) (closeFree n k a)
  | k, .lam t b => .lam (closeFree n k t) (closeFree n (k + 1) b)
  | k, .forallE t b => .forallE (closeFree n k t) (closeFree n (k + 1) b)
  | k, .letE t v b => .letE (closeFree n k t) (closeFree n k v) (closeFree n (k + 1) b)
  | k, .proj s i e => .proj s i (closeFree n k e)

/-- The bound valuation of a term closed over `n` locals: the locals, the last
innermost, then `ρ`. -/
def closeEnv (n : Nat) (loc ρ : Nat → V) : Nat → V :=
  fun i => if i < n then loc (n - 1 - i) else ρ (i - n)

/-- Values pushed innermost-first onto a valuation. -/
def pushAll : List V → (Nat → V) → Nat → V
  | [], ρ => ρ
  | x :: xs, ρ => push x (pushAll xs ρ)

theorem pushAll_lt (xs : List V) (ρ : Nat → V) {i : Nat} (h : i < xs.length) :
    pushAll xs ρ i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

theorem pushAll_ge (xs : List V) (ρ : Nat → V) {i : Nat} (h : xs.length ≤ i) :
    pushAll xs ρ i = ρ (i - xs.length) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => simp at h
    | succ i =>
      show pushAll xs ρ i = ρ (i + 1 - (xs.length + 1))
      rw [ih (by simp at h; omega)]
      congr 1; omega

section Close

variable {cval : ConLeche.Name → (ConLeche.Name → Nat) → V} {env : ConLeche.Env}
  {φ : ConLeche.Name → Nat}

theorem openDenotes_close {n loc ρ} :
    ∀ {xs : List V} {e x}, Spec.LocallyScoped n e →
      OpenDenotes cval env φ loc (pushAll xs ρ) e x →
      Denotes cval env φ (pushAll xs (closeEnv n loc ρ)) (closeFree n xs.length e) x := by
  intro xs e x hs h
  generalize hρ : pushAll xs ρ = ρ' at h
  induction h generalizing xs with
  | @bvar _ i =>
    subst hρ
    by_cases hi : i < xs.length
    · simp only [closeFree, hi, ↓reduceIte]
      rw [pushAll_lt xs ρ hi, ← pushAll_lt xs (closeEnv n loc ρ) hi]
      exact .bvar
    · simp only [closeFree, hi, ↓reduceIte]
      have hge : xs.length ≤ i := Nat.le_of_not_lt hi
      rw [pushAll_ge xs ρ hge]
      have hv : pushAll xs (closeEnv n loc ρ) (i + n) = ρ (i - xs.length) := by
        rw [pushAll_ge _ _ (by omega), closeEnv]
        simp only [show ¬ i + n - xs.length < n by omega, ↓reduceIte]
        congr 1; omega
      rw [← hv]
      exact .bvar
  | @fvar _ j ty =>
    subst hρ
    have hj : j < n := hs.1
    simp only [closeFree, hj, ↓reduceIte]
    have hv : pushAll xs (closeEnv n loc ρ) (xs.length + (n - 1 - j)) = loc j := by
      rw [pushAll_ge _ _ (by omega), closeEnv]
      simp only [show xs.length + (n - 1 - j) - xs.length < n by omega, ↓reduceIte]
      congr 1; omega
    rw [← hv]
    exact .bvar
  | sort => exact .sort
  | const hf hlen => exact .const hf hlen
  | app _ _ ihf iha => exact .app (ihf hs.1 hρ) (iha hs.2 hρ)
  | lam _ _ ihA ihF =>
    subst hρ
    exact .lam (ihA hs.1 rfl) fun x hx => ihF x hx hs.2 (xs := x :: xs) rfl
  | pi _ _ ihA ihB =>
    subst hρ
    exact .pi (ihA hs.1 rfl) fun x hx => ihB x hx hs.2 (xs := x :: xs) rfl
  | letE _ _ ihv ihb =>
    subst hρ
    exact .letE (ihv hs.2.1 rfl) (ihb hs.2.2 (xs := _ :: xs) rfl)
  | proj_table ht _ ih => exact .proj_table ht (ih hs hρ)
  | natLit h _ => exact .natLit (h.ground (ground_natLitToConstructor _) _)
  | strLit h _ => exact .strLit (h.ground (ground_strLitToConstructor _) _)

theorem denotes_close {n loc ρ} :
    ∀ {xs : List V} {e x}, Spec.LocallyScoped n e →
      Denotes cval env φ (pushAll xs (closeEnv n loc ρ)) (closeFree n xs.length e) x →
      OpenDenotes cval env φ loc (pushAll xs ρ) e x := by
  intro xs e x hs h
  induction e generalizing xs x with
  | bvar i =>
    by_cases hi : i < xs.length
    · simp only [closeFree, hi, ↓reduceIte] at h
      cases h
      rw [pushAll_lt _ _ hi, ← pushAll_lt xs ρ hi]
      exact .bvar
    · simp only [closeFree, hi, ↓reduceIte] at h
      cases h
      have hge : xs.length ≤ i := Nat.le_of_not_lt hi
      rw [pushAll_ge _ _ (by omega), closeEnv]
      simp only [show ¬ i + n - xs.length < n by omega, ↓reduceIte]
      rw [show i + n - xs.length - n = i - xs.length by omega, ← pushAll_ge xs ρ hge]
      exact .bvar
  | fvar j ty =>
    have hj : j < n := hs.1
    simp only [closeFree, hj, ↓reduceIte] at h
    cases h
    rw [pushAll_ge _ _ (by omega), closeEnv]
    simp only [show xs.length + (n - 1 - j) - xs.length < n by omega, ↓reduceIte]
    rw [show n - 1 - (xs.length + (n - 1 - j) - xs.length) = j by omega]
    exact .fvar
  | sort u => cases h; exact .sort
  | const c us => cases h with | const hf hlen => exact .const hf hlen
  | lit l =>
    cases h with
    | natLit h =>
      exact .natLit (.of_denotes ((OpenDenotes.of_denotes (loc := loc) h).ground
        (ground_natLitToConstructor _) _))
    | strLit h =>
      exact .strLit (.of_denotes ((OpenDenotes.of_denotes (loc := loc) h).ground
        (ground_strLitToConstructor _) _))
  | app f a ihf iha => cases h with | app hf ha => exact .app (ihf hs.1 hf) (iha hs.2 ha)
  | lam t b iht ihb =>
    cases h with
    | lam hA hF => exact .lam (iht hs.1 hA) fun x hx => ihb hs.2 (xs := x :: xs) (hF x hx)
  | forallE t b iht ihb =>
    cases h with
    | pi hA hB => exact .pi (iht hs.1 hA) fun x hx => ihb hs.2 (xs := x :: xs) (hB x hx)
  | letE t v b iht ihv ihb =>
    cases h with
    | letE hv hb => exact .letE (ihv hs.2.1 hv) (ihb hs.2.2 (xs := _ :: xs) hb)
  | proj s i e ih => cases h with | proj_table ht he => exact .proj_table ht (ih hs he)

/-- **An open term means `Denotes` of its closure.** A term whose free locals
lie below `n` denotes under the locals' values what its closure over those `n`
locals denotes with the locals outermost. -/
theorem openDenotes_iff_close {n loc ρ e x} (hs : Spec.LocallyScoped n e) :
    OpenDenotes cval env φ loc ρ e x ↔ Denotes cval env φ (closeEnv n loc ρ) (closeFree n 0 e) x :=
  ⟨fun h => openDenotes_close (xs := []) hs h, fun h => denotes_close (xs := []) hs h⟩

theorem closeFree_zero : ∀ (k : Nat) (e : ConLeche.Expr), closeFree 0 k e = e
  | k, .bvar i => by by_cases h : i < k <;> simp [closeFree, h]
  | _, .fvar j ty => by simp [closeFree]
  | _, .sort _ | _, .const .. | _, .lit _ => rfl
  | k, .app f a => by simp [closeFree, closeFree_zero k f, closeFree_zero k a]
  | k, .lam t b => by simp [closeFree, closeFree_zero k t, closeFree_zero (k + 1) b]
  | k, .forallE t b => by simp [closeFree, closeFree_zero k t, closeFree_zero (k + 1) b]
  | k, .letE t v b => by
    simp [closeFree, closeFree_zero k t, closeFree_zero k v, closeFree_zero (k + 1) b]
  | k, .proj s i e => by simp [closeFree, closeFree_zero k e]

/-- **The extension agrees with `Denotes` on closed terms.** -/
theorem openDenotes_iff_denotes {loc ρ e x} (hs : Spec.LocallyScoped 0 e) :
    OpenDenotes cval env φ loc ρ e x ↔ Denotes cval env φ ρ e x := by
  rw [openDenotes_iff_close hs, closeFree_zero]
  have : closeEnv 0 loc ρ = ρ := funext fun i => by simp [closeEnv]
  rw [this]

end Close

/-! ## The reading of stored terms -/

/-- The meaning of a constant at universe arguments: its name's `cval` at the
assignment its arguments induce on its parameters, for a constant of the image
used at as many arguments as it has parameters. -/
def Reading.ConstDen (R : Reading V) (n : Std.U32) (us : List Lvl) (φ : Assign) (x : V) : Prop :=
  ∃ nm ci, Spec.CNameReads R.env n nm ∧ R.image.find? nm = some ci ∧
    us.length = ci.toConstantVal.levelParams.length ∧
    x = R.cval nm (substOf ci.toConstantVal.levelParams us φ)

/-- Projection `i` of structure `n` has a stored table entry. -/
def Reading.ProjAt (R : Reading V) (n : Std.U32) (i : Nat) : Prop :=
  ∃ nm entry, Spec.CNameReads R.env n nm ∧ R.image.findProj? nm i = some entry

/-- A numeral's meaning: its constructor form's. -/
def Reading.NatDen (R : Reading V) (φ : Assign) (k : Nat) (x : V) : Prop :=
  Denotes R.cval R.image φ (fun _ => pt) (natLitToConstructor k) x

/-- The denotation of a stored term: con-leche's `Denotes`, extended by the
locals' values, of its expression reading. -/
def TermDen (R : Reading V) (φ : Assign) (loc ρ : Nat → V) (e : Std.U32) (x : V) : Prop :=
  ∃ E, Spec.ExprReads R.t R.env R.locals e E ∧ OpenDenotes R.cval R.image φ loc ρ E x

theorem TermDen.functional {R : Reading V} {φ loc ρ e x y} (hx : TermDen R φ loc ρ e x)
    (hy : TermDen R φ loc ρ e y) : x = y := by
  obtain ⟨E, hE, hx⟩ := hx
  obtain ⟨E', hE', hy⟩ := hy
  obtain rfl := hE.functional hE'
  exact hx.functional hy

/-- Readings without locals are readings under every local-type assignment. -/
theorem exprReads_of_noLocals {t e lt i E} (h : Spec.ExprReads t e Spec.noLocals i E) :
    Spec.ExprReads t e lt i E ∧ Spec.LocallyScoped 0 E := by
  induction h with
  | bound hi => exact ⟨.bound hi, trivial⟩
  | free _ hl => cases hl
  | sort hi hu => exact ⟨.sort hi hu, trivial⟩
  | const hi hn hu => exact ⟨.const hi hn hu, trivial⟩
  | app hi _ _ ih ih' => exact ⟨.app hi ih.1 ih'.1, ih.2, ih'.2⟩
  | lam hi _ _ ih ih' => exact ⟨.lam hi ih.1 ih'.1, ih.2, ih'.2⟩
  | pi hi _ _ ih ih' => exact ⟨.pi hi ih.1 ih'.1, ih.2, ih'.2⟩
  | letE hi _ _ _ ih ih' ih'' => exact ⟨.letE hi ih.1 ih'.1 ih''.1, ih.2, ih'.2, ih''.2⟩
  | proj hi hn _ ih => exact ⟨.proj hi hn ih.1, ih.2⟩
  | nat hi hn => exact ⟨.nat hi hn, trivial⟩
  | str hi => exact ⟨.str hi, trivial⟩

/-- **The reading of terms is con-leche's.** A stored term without locals
denotes under `TermDen` exactly what `Denotes` assigns its reading. -/
theorem readingAgrees {R : Reading V} {φ loc ρ e E x}
    (hE : Spec.ExprReads R.t R.env Spec.noLocals e E) :
    TermDen R φ loc ρ e x ↔ Denotes R.cval R.image φ ρ E x := by
  obtain ⟨hE', hs⟩ := exprReads_of_noLocals (lt := R.locals) hE
  constructor
  · rintro ⟨E', hr, hx⟩
    obtain rfl := hE'.functional hr
    exact (openDenotes_iff_denotes hs).mp hx
  · exact fun hx => ⟨E, hE', (openDenotes_iff_denotes hs).mpr hx⟩

/-- **An open stored term means `Denotes` of its closure** over the `n` locals
its reading may mention. -/
theorem termDen_iff_close {R : Reading V} {φ loc ρ e E x n}
    (hE : Spec.ExprReads R.t R.env R.locals e E) (hs : Spec.LocallyScoped n E) :
    TermDen R φ loc ρ e x ↔
      Denotes R.cval R.image φ (closeEnv n loc ρ) (closeFree n 0 E) x := by
  rw [← openDenotes_iff_close hs]
  exact ⟨fun ⟨E', hr, hx⟩ => hE.functional hr ▸ hx, fun hx => ⟨E, hE, hx⟩⟩

/-- A telescope of explicit locals is satisfied: each local lies in what its
type, closed over the locals before it, denotes, and a let-local is its value's
denotation. -/
def Reading.TeleSat (R : Reading V) (φ : Assign) (ctx : List Spec.LocalDecl) (loc : Nat → V) :
    Prop :=
  Spec.LocalContextSat
    (fun i E X => Denotes R.cval R.image φ (closeEnv i loc fun _ => pt) (closeFree i 0 E) X) ctx loc

/-! ## Agreement with the world -/

/-- The con-leche names of the engine's known constants. -/
def knownNames (k : nbe.Known) : List (Option Std.U32 × ConLeche.Name) :=
  [(k.nat, natName), (k.nat_zero, natZeroName), (k.nat_succ, natSuccName),
   (k.string, stringName), (k.string_of_list, stringOfListName), (k.char_, charName),
   (k.char_of_nat, charOfNatName), (k.list_nil, listNilName), (k.list_cons, listConsName),
   (k.bool_true, boolTrueName), (k.bool_false, boolFalseName), (k.eager_reduce, eagerReduceName)]

/-- The reading is the world's: the world's terms are the stored nodes, its
universe levels evaluate the stored levels, each declared constant is a
constant of the image with the declaration's universe parameters, and each
known constant has its pinned name. -/
structure ReadingMatches (W : World) (R : Reading V) : Prop where
  nodes : ∀ e, W.node e = (Spec.arenaData R.t.scope.nodes)[e.val]?
  levels : ∀ j u, W.level j = some u → ∃ u', Spec.LevelReads R.env.name_keys R.t.u.levels j u' ∧
    u = fun φ => Level.eval φ u'
  decls : ∀ n d, W.decl n = some d → ∃ nm ci, Spec.CNameReads R.env n nm ∧
    R.image.find? nm = some ci ∧ ci.toConstantVal.levelParams = d.params
  known : ∀ p ∈ knownNames W.known, ∀ n, p.1 = some n → Spec.CNameReads R.env n p.2

/-! ## Universe assignments -/

/-- The assignment universe arguments induce on a constant's parameters is
con-leche's `Level.substFn`. -/
theorem substOf_eval (ps : List ConLeche.Name) (ls : List ConLeche.Level) (φ : Assign) :
    substOf ps (ls.map fun l ψ => Level.eval ψ l) φ = Level.substFn φ ps ls := by
  funext p
  induction ps generalizing ls with
  | nil => simp [substOf, Level.substFn]
  | cons q ps ih =>
    cases ls with
    | nil => simp [substOf, Level.substFn]
    | cons l ls =>
      have := ih ls
      by_cases hq : q = p
      · subst hq; simp [substOf, Level.substFn]
      · simp only [substOf, List.map_cons, List.zip_cons_cons, List.find?_cons] at this ⊢
        have hb : (q == p) = false := beq_false_of_ne hq
        rw [hb]
        simpa [Level.substFn, hq] using this

/-! ## Inversions of the reading at the world's nodes -/

section Inversion

variable {W : World} {R : Reading V} {φ : Assign} {loc ρ : Nat → V} {e : Std.U32} {y : V}

theorem TermDen.bound_inv (hR : ReadingMatches W R) {i} (hn : W.node e = some (.Bound i))
    (h : TermDen R φ loc ρ e y) : y = ρ i.val := by
  obtain ⟨E, hE, hy⟩ := h
  rw [hR.nodes] at hn
  cases hE <;> simp_all <;> cases hy <;> rfl

theorem TermDen.free_inv (hR : ReadingMatches W R) {j} (hn : W.node e = some (.Free j))
    (h : TermDen R φ loc ρ e y) : y = loc j.val := by
  obtain ⟨E, hE, hy⟩ := h
  rw [hR.nodes] at hn
  cases hE <;> simp_all <;> cases hy <;> rfl

theorem TermDen.sort_inv (hR : ReadingMatches W R) {j u} (hn : W.node e = some (.Sort j))
    (hl : W.level j = some u) (h : TermDen R φ loc ρ e y) : y = univ (u φ) := by
  obtain ⟨E, hE, hy⟩ := h
  obtain ⟨u', hu', rfl⟩ := hR.levels j u hl
  rw [hR.nodes] at hn
  cases hE with
  | sort hi hr =>
    rw [hn] at hi; cases hi
    obtain rfl := hr.functional hu'
    cases hy; rfl
  | _ => simp_all

theorem TermDen.app_inv (hR : ReadingMatches W R) {f a} (hn : W.node e = some (.App f a))
    (h : TermDen R φ loc ρ e y) :
    ∃ F X, TermDen R φ loc ρ f F ∧ TermDen R φ loc ρ a X ∧ y = app F X := by
  obtain ⟨E, hE, hy⟩ := h
  rw [hR.nodes] at hn
  cases hE with
  | app hi hf ha =>
    rw [hn] at hi; cases hi
    cases hy with | app hF hX => exact ⟨_, _, ⟨_, hf, hF⟩, ⟨_, ha, hX⟩, rfl⟩
  | _ => simp_all

theorem TermDen.lam_inv (hR : ReadingMatches W R) {d b} (hn : W.node e = some (.Lam d b))
    (h : TermDen R φ loc ρ e y) :
    ∃ A F, TermDen R φ loc ρ d A ∧ (∀ x, x ∈ˢ A → TermDen R φ loc (push x ρ) b (F x)) ∧
      y = lamV A F := by
  obtain ⟨E, hE, hy⟩ := h
  rw [hR.nodes] at hn
  cases hE with
  | lam hi hd hb =>
    rw [hn] at hi; cases hi
    cases hy with
    | lam hA hF => exact ⟨_, _, ⟨_, hd, hA⟩, fun x hx => ⟨_, hb, hF x hx⟩, rfl⟩
  | _ => simp_all

theorem TermDen.pi_inv (hR : ReadingMatches W R) {d b} (hn : W.node e = some (.Pi d b))
    (h : TermDen R φ loc ρ e y) :
    ∃ A B, TermDen R φ loc ρ d A ∧ (∀ x, x ∈ˢ A → TermDen R φ loc (push x ρ) b (B x)) ∧
      y = piV A B := by
  obtain ⟨E, hE, hy⟩ := h
  rw [hR.nodes] at hn
  cases hE with
  | pi hi hd hb =>
    rw [hn] at hi; cases hi
    cases hy with
    | pi hA hB => exact ⟨_, _, ⟨_, hd, hA⟩, fun x hx => ⟨_, hb, hB x hx⟩, rfl⟩
  | _ => simp_all

end Inversion

end Kernel.Proof.Nbe
