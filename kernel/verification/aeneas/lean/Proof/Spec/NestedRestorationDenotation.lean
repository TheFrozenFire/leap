import Proof.Spec.NestedBlockStatements
import ConLeche.Verify.Denote.Inst

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify

universe v
variable {V : Type v} [SetTheory V]

/-- Stored-term restoration: head replacement, congruence, and the template's explicit β substitutions. -/
inductive RestorationTerm (heads : Term → Term → Prop) : Term → Term → Type
  | same (a) : RestorationTerm heads a a
  | head {a b} : heads a b → RestorationTerm heads a b
  | app {f g a b} : RestorationTerm heads f g → RestorationTerm heads a b →
      RestorationTerm heads (.app f a) (.app g b)
  | pi {A A' B B'} : RestorationTerm heads A A' → RestorationTerm heads B B' →
      RestorationTerm heads (.pi A B) (.pi A' B')
  | lam {A A' b b'} : RestorationTerm heads A A' → RestorationTerm heads b b' →
      RestorationTerm heads (.lam A b) (.lam A' b')
  | letE {a a' b b'} : RestorationTerm heads a a' → RestorationTerm heads b b' →
      RestorationTerm heads (.letE a b) (.letE a' b')
  | fst {a b} : RestorationTerm heads a b → RestorationTerm heads (.fst a) (.fst b)
  | snd {a b} : RestorationTerm heads a b → RestorationTerm heads (.snd a) (.snd b)
  | eqE {a a' b b'} : RestorationTerm heads a a' → RestorationTerm heads b b' →
      RestorationTerm heads (.eqE a b) (.eqE a' b')
  | beta (A b a) : RestorationTerm heads (.app (.lam A b) a) (b.inst a)
  | trans {a b c} : RestorationTerm heads a b → RestorationTerm heads b c →
      RestorationTerm heads a c

namespace RestorationTerm

variable {heads : Term → Term → Prop}

/-- SEM3's local typing obligations; template β steps require membership in the lambda's own domain, including Prop. -/
noncomputable def Graded : {a b : Term} → RestorationTerm heads a b → (Nat → V) → Prop
  | a, _, .same _, ρ => WellDenoted V ρ a
  | a, b, .head _, ρ => WellDenoted V ρ a ∧ WellDenoted V ρ b
  | .app f a, _, .app rf ra, ρ => Graded rf ρ ∧ Graded ra ρ ∧ WellDenoted V ρ (.app f a)
  | .pi A B, _, .pi rA rB, ρ => Graded rA ρ ∧ WellDenoted V ρ (.pi A B) ∧
      ∀ x, x ∈ˢ interp V ρ A → Graded rB (cons x ρ)
  | .lam A b, _, .lam rA rb, ρ => Graded rA ρ ∧ WellDenoted V ρ (.lam A b) ∧
      ∀ x, x ∈ˢ interp V ρ A → Graded rb (cons x ρ)
  | .letE a _, _, .letE ra rb, ρ => Graded ra ρ ∧ Graded rb (cons (interp V ρ a) ρ)
  | .fst a, _, .fst ra, ρ => Graded ra ρ ∧ WellDenoted V ρ (.fst a)
  | .snd a, _, .snd ra, ρ => Graded ra ρ ∧ WellDenoted V ρ (.snd a)
  | _, _, .eqE a b, ρ => Graded a ρ ∧ Graded b ρ
  | _, _, .beta A b a, ρ => WellDenoted V ρ (.app (.lam A b) a) ∧
      interp V ρ a ∈ˢ interp V ρ A
  | _, _, .trans first second, ρ => Graded first ρ ∧ Graded second ρ

/-- A checked stored-term restoration preserves interpretation and hereditary well-denotation. -/
theorem sound {a b : Term} (restoration : RestorationTerm heads a b)
    (headValues : ∀ a b, heads a b → ∀ ρ : Nat → V, interp V ρ a = interp V ρ b)
    (ρ : Nat → V) (graded : restoration.Graded (V := V) ρ) :
    WellDenoted V ρ a ∧ WellDenoted V ρ b ∧ interp V ρ a = interp V ρ b := by
  induction restoration generalizing ρ with
  | same a => exact ⟨graded, graded, rfl⟩
  | head h => exact ⟨graded.1, graded.2, headValues _ _ h ρ⟩
  | @app f g a b rf ra ihf iha =>
    obtain ⟨wf, wg, ef⟩ := ihf ρ graded.1
    obtain ⟨wa, wb, ea⟩ := iha ρ graded.2.1
    obtain ⟨_, _, slot⟩ := (WellDenoted_app V ρ f a).mp graded.2.2
    refine ⟨graded.2.2, (WellDenoted_app V ρ g b).mpr ⟨wg, wb, ?_⟩, ?_⟩
    · simpa only [← ef, ← ea] using slot
    · simp only [interp_app, ef, ea]
  | @pi A A' B B' rA rB ihA ihB =>
    obtain ⟨wA, wA', eA⟩ := ihA ρ graded.1
    obtain ⟨_, tyA, _, tyB⟩ := (WellDenoted_pi V ρ A B).mp graded.2.1
    have bodies := fun x hx => ihB (cons x ρ) (graded.2.2 x hx)
    refine ⟨graded.2.1, (WellDenoted_pi V ρ A' B').mpr ⟨wA', ?_, ?_, ?_⟩, ?_⟩
    · simpa only [← eA] using tyA
    · intro x hx; exact (bodies x (eA ▸ hx)).2.1
    · intro x hx
      have hx' : x ∈ˢ interp V ρ A := eA ▸ hx
      simpa only [← (bodies x hx').2.2] using tyB x hx'
    · simp only [interp_pi, ← eA]
      exact piV_congr fun x hx => (bodies x hx).2.2
  | @lam A A' b b' rA rb ihA ihb =>
    obtain ⟨wA, wA', eA⟩ := ihA ρ graded.1
    obtain ⟨_, tyA, _, B, bound, tyB⟩ := (WellDenoted_lam V ρ A b).mp graded.2.1
    have bodies := fun x hx => ihb (cons x ρ) (graded.2.2 x hx)
    refine ⟨graded.2.1, (WellDenoted_lam V ρ A' b').mpr ⟨wA', ?_, ?_, B, ?_, ?_⟩, ?_⟩
    · simpa only [← eA] using tyA
    · intro x hx; exact (bodies x (eA ▸ hx)).2.1
    · intro x hx
      have hx' : x ∈ˢ interp V ρ A := eA ▸ hx
      simpa only [← (bodies x hx').2.2] using bound x hx'
    · simpa only [← eA] using tyB
    · simp only [interp_lam, ← eA]
      exact lamV_congr fun x hx => (bodies x hx).2.2
  | @letE a a' b b' ra rb iha ihb =>
    obtain ⟨wa, wa', ea⟩ := iha ρ graded.1
    obtain ⟨wb, wb', eb⟩ := ihb (cons (interp V ρ a) ρ) graded.2
    refine ⟨⟨wa, wb⟩, ?_, ?_⟩
    · exact (WellDenoted_letE V ρ a' b').mpr ⟨wa', by simpa only [← ea] using wb'⟩
    · simpa only [interp_letE, ← ea] using eb
  | @fst a b r ih =>
    obtain ⟨wa, wb, e⟩ := ih ρ graded.1
    obtain ⟨_, slot⟩ := (WellDenoted_fst V ρ a).mp graded.2
    refine ⟨graded.2, (WellDenoted_fst V ρ b).mpr ⟨wb, ?_⟩, ?_⟩
    · simpa only [← e] using slot
    · simp only [interp_fst, e]
  | @snd a b r ih =>
    obtain ⟨wa, wb, e⟩ := ih ρ graded.1
    obtain ⟨_, slot⟩ := (WellDenoted_snd V ρ a).mp graded.2
    refine ⟨graded.2, (WellDenoted_snd V ρ b).mpr ⟨wb, ?_⟩, ?_⟩
    · simpa only [← e] using slot
    · simp only [interp_snd, e]
  | @eqE a a' b b' ra rb iha ihb =>
    obtain ⟨wa, wa', ea⟩ := iha ρ graded.1
    obtain ⟨wb, wb', eb⟩ := ihb ρ graded.2
    exact ⟨⟨wa, wb⟩, ⟨wa', wb'⟩, by simp only [interp_eqE, ea, eb]⟩
  | beta A b a =>
    obtain ⟨wl, wa, _⟩ := (WellDenoted_app V ρ (.lam A b) a).mp graded.1
    have wb := ((WellDenoted_lam V ρ A b).mp wl).2.2.1 _ graded.2
    refine ⟨graded.1, (WellDenoted_inst0 V wa).mpr wb, ?_⟩
    rw [interp_app, interp_lam, app_lamV graded.2, interp_inst0]
  | trans first second ihFirst ihSecond =>
    obtain ⟨wa, _, eab⟩ := ihFirst ρ graded.1
    obtain ⟨_, wc, ebc⟩ := ihSecond ρ graded.2
    exact ⟨wa, wc, eab.trans ebc⟩

/-- A common argument suffix preserves a stored-term restoration derivation. -/
def spine {a b : Term} (restoration : RestorationTerm heads a b) :
    (xs : List Term) → RestorationTerm heads (Term.mkAppN a xs) (Term.mkAppN b xs)
  | [] => restoration
  | x :: xs => (restoration.app (.same x)).spine xs

end RestorationTerm

/-- The installer's capture-avoiding template substitution reads as a sequence of explicit term β steps. -/
theorem instantiateLambda_reading {heads : Term → Term → Prop}
    {values : Name → (Name → Nat) → Term} {image : Env} {ψ : Name → Nat} {depth : Nat}
    (closed : ∀ n ψ, Term.bvarsBelow 0 (values n ψ))
    {template body : Expr} {xs : List Expr}
    (instantiation : Kernel.Proof.Inductive.InstantiateLambda template xs body)
    (scope : Expr.fvarsBelow depth template)
    (argumentScope : ∀ x ∈ xs, Expr.WScoped depth x ∧ x.looseBVarsBounded 0 = true)
    {source : Term} (templateRead : denote values image ψ depth template = some source)
    {actual : List Term} (argumentReads : DenoteSpine values image ψ depth xs actual) :
    ∃ target, denote values image ψ depth body = some target ∧
      Nonempty (RestorationTerm heads (Term.mkAppN source actual) target) := by
  induction instantiation generalizing source actual with
  | nil =>
    cases argumentReads
    exact ⟨source, templateRead, ⟨.same source⟩⟩
  | @cons A b x xs body rest ih =>
    cases argumentReads with
    | @cons _ ax _ actual xRead tailReads =>
      obtain ⟨domain, codomain, domainRead, bodyRead, rfl⟩ := denote_lam_inv templateRead
      have argumentScoped := argumentScope x (List.mem_cons_self ..)
      have betaRead := denote_beta (ty := A)
        (fun n ψ k => Term.liftN_eq_self ((closed n ψ).mono (Nat.zero_le k)) 1)
        (fun n ψ y k => Term.inst_eq_self ((closed n ψ).mono (Nat.zero_le k)) y)
        scope.2 argumentScoped.1 argumentScoped.2 xRead 0
      rw [bodyRead, Option.map_some] at betaRead
      have instantiateEq := Expr.instantiate1Lift_eq_instantiate1 argumentScoped.2 b 0
      obtain ⟨target, targetRead, ⟨rewrite⟩⟩ := ih
        (by rw [instantiateEq]; exact Expr.fvarsBelow_instantiate1_gen argumentScoped.1.fvarsBelow 0 scope.2)
        (fun y hy => argumentScope y (List.mem_cons_of_mem _ hy))
        (by rw [instantiateEq]; exact betaRead) tailReads
      exact ⟨target, targetRead, ⟨(RestorationTerm.beta (heads := heads) domain codomain ax).spine actual |>.trans rewrite⟩⟩

/-- A syntactic reading refinement of restoration, with no semantic equality in its fields. -/
structure RestorationReading (heads : Term → Term → Prop)
    (expanded restored : Name → (Name → Nat) → Term) (expandedEnv restoredEnv : Env)
    (pairs : List (Nat × Nat)) (depth : Nat) (ψ : Name → Nat) (source target : Expr) where
  sourceTerm : Term
  targetTerm : Term
  sourceRead : denote expanded expandedEnv ψ depth
    (Kernel.Proof.Inductive.renameLocals (levelOf pairs) source) = some sourceTerm
  targetRead : denote restored restoredEnv ψ depth
    (Kernel.Proof.Inductive.renameLocals (levelOf pairs) target) = some targetTerm
  /-- The read terms differ only by mapped heads, congruence and template β substitutions. -/
  rewrite : RestorationTerm heads sourceTerm targetTerm

/-- Restoration denotation from the actual two readings, local head equations and checked template arguments. -/
theorem RestorationReading.denotation {heads : Term → Term → Prop}
    {expanded restored : Name → (Name → Nat) → Term} {expandedEnv restoredEnv : Env}
    {pairs : List (Nat × Nat)} {depth : Nat} {ψ : Name → Nat} {source target : Expr}
    (reading : RestorationReading heads expanded restored expandedEnv restoredEnv pairs depth ψ source target)
    (headValues : ∀ a b, heads a b → ∀ ρ : Nat → V, interp V ρ a = interp V ρ b)
    (ρ : Nat → V) (graded : reading.rewrite.Graded (V := V) ρ) :
    RestorationDenotationAt (V := V) expanded restored expandedEnv restoredEnv pairs depth ψ ρ source target := by
  obtain ⟨sourceWD, targetWD, equality⟩ := reading.rewrite.sound headValues ρ graded
  exact ⟨reading.sourceTerm, reading.targetTerm, reading.sourceRead, reading.targetRead,
    sourceWD, targetWD, equality⟩

/-- The syntactic reading obligations for the installer’s finite restoration substitution. -/
structure RestorationReadingInputs (m : Kernel.Proof.Inductive.Restoration)
    (expanded restored : Name → (Name → Nat) → Term) (expandedEnv restoredEnv : Env)
    (contexts : List (Nat × Nat) → Nat → (Name → Nat) → (Nat → V) → Expr → Prop) where
  /-- The instantiated ordinary, renamed recursor and auxiliary-template head pairs. -/
  heads : (Name → Nat) → Term → Term → Prop
  /-- **(MCR reading refinement)** Opened expressions read as head replacements, congruences and template substitutions. -/
  expression : ∀ pairs depth ψ ρ source target, contexts pairs depth ψ ρ source →
    Kernel.Proof.Inductive.Restores m source target →
    RestorationReading (heads ψ) expanded restored expandedEnv restoredEnv pairs depth ψ source target
  /-- **(MCR reading refinement)** The actual opened and reclosed global prefixes read by the same term relation. -/
  binders : ∀ ψ ρ source target, contexts [] 0 ψ ρ source →
    Kernel.Proof.Inductive.RestoresBinders m source target →
    RestorationReading (heads ψ) expanded restored expandedEnv restoredEnv [] 0 ψ source target

/-- Local semantic head equations for a restoration reading, including the realized auxiliary carriers and constructor templates. -/
structure RestorationHeadEquations {m : Kernel.Proof.Inductive.Restoration}
    {expanded restored : Name → (Name → Nat) → Term} {expandedEnv restoredEnv : Env}
    {contexts : List (Nat × Nat) → Nat → (Name → Nat) → (Nat → V) → Expr → Prop}
    (reading : RestorationReadingInputs m expanded restored expandedEnv restoredEnv contexts) : Prop where
  /-- **(MCR)** Each recorded head pair has the same value at its recorded universe instance. -/
  value : ∀ ψ a b, reading.heads ψ a b → ∀ ρ : Nat → V, interp V ρ a = interp V ρ b

/-- The contextual typing required to interpret a syntactic restoration reading. -/
structure RestorationDenotationGrading {m : Kernel.Proof.Inductive.Restoration}
    {expanded restored : Name → (Name → Nat) → Term} {expandedEnv restoredEnv : Env}
    {contexts : List (Nat × Nat) → Nat → (Name → Nat) → (Nat → V) → Expr → Prop}
    (reading : RestorationReadingInputs m expanded restored expandedEnv restoredEnv contexts) : Prop where
  /-- **(SEM3)** Expression readings are hereditarily typed and every template argument fits its own domain. -/
  expression : ∀ pairs depth ψ ρ source target (checked : contexts pairs depth ψ ρ source)
    (restoration : Kernel.Proof.Inductive.Restores m source target),
    (reading.expression pairs depth ψ ρ source target checked restoration).rewrite.Graded (V := V) ρ
  /-- **(SEM3)** Opened and reclosed prefix readings satisfy the same hereditary typing and argument conditions. -/
  binders : ∀ ψ ρ source target (checked : contexts [] 0 ψ ρ source)
    (restoration : Kernel.Proof.Inductive.RestoresBinders m source target),
    (reading.binders ψ ρ source target checked restoration).rewrite.Graded (V := V) ρ

/-- Local head equations and contextual typing transport the installer's expression and binder restorations. -/
theorem RestorationReadingInputs.denotationStatement {m : Kernel.Proof.Inductive.Restoration}
    {expanded restored : Name → (Name → Nat) → Term} {expandedEnv restoredEnv : Env}
    {contexts : List (Nat × Nat) → Nat → (Name → Nat) → (Nat → V) → Expr → Prop}
    (reading : RestorationReadingInputs m expanded restored expandedEnv restoredEnv contexts)
    (heads : RestorationHeadEquations reading) (grading : RestorationDenotationGrading reading) :
    RestorationDenotationStatement m expanded restored expandedEnv restoredEnv contexts where
  expression pairs depth ψ ρ source target checked restoration :=
    (reading.expression pairs depth ψ ρ source target checked restoration).denotation
      (heads.value ψ) ρ (grading.expression pairs depth ψ ρ source target checked restoration)
  binders ψ ρ source target checked restoration :=
    (reading.binders ψ ρ source target checked restoration).denotation
      (heads.value ψ) ρ (grading.binders ψ ρ source target checked restoration)

end Kernel.Proof.ModelConstruction
