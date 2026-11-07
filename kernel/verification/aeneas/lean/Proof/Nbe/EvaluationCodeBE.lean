import Proof.Nbe.TermScope

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Consecutive lambda bodies consume the application arguments from right to left. -/
inductive LamArgsD (W : World) (Δ : Ctx) (σ : CEnv) (args : List U32) :
    CEnv → U32 → Nat → CEnv → U32 → Nat → Prop where
  | done {τ body i} : LamArgsD W Δ σ args τ body i τ body i
  | next {τ body i d b term a τ' body' next} :
      W.node body = some (.Lam d b) → args[i]? = some term → EvalD W Δ σ term a →
      LamArgsD W Δ σ args (τ.push a) b i τ' body' next →
      LamArgsD W Δ σ args τ body (i + 1) τ' body' next

/-- Lambda-argument paths persist as a frame's local declarations grow. -/
theorem LamArgsD.locals_mono {W Δ σ args τ body i τ' body' next}
    (h : LamArgsD W Δ σ args τ body i τ' body' next) {Δ'} (hx : FrameExtends Δ Δ') :
    LamArgsD W Δ' σ args τ body i τ' body' next := by
  induction h with
  | done => exact .done
  | next hn hi he _ ih => exact .next hn hi (he.locals_mono hx) ih

/-- A returned body is a lambda descendant of the original body. -/
theorem LamArgsD.free_body {W Δ σ args τ body i τ' body' next}
    (h : LamArgsD W Δ σ args τ body i τ' body' next) :
    HasFree W body' → HasFree W body := by
  induction h with
  | done => exact id
  | next hn _ _ _ ih => exact fun hf => .sub hn (by simp [nodeChildren]) (ih hf)

/-- A lambda-argument path consumes a prefix of the remaining arguments. -/
theorem LamArgsD.remaining_le {W Δ σ args τ body i τ' body' next}
    (h : LamArgsD W Δ σ args τ body i τ' body' next) : next ≤ i := by
  induction h with
  | done => exact Nat.le_refl _
  | next _ _ _ _ ih => omega

open Classical in
/-- The context dependency of a collection of terms. -/
noncomputable def termsOrigin (W : World) (Δ : Ctx) (terms : List U32) : LocalOrigin :=
  if ∃ e ∈ terms, HasFree W e then .dependent Δ.context else .independent

/-- A collection of terms is usable in the frame supplying its locals. -/
theorem termsOrigin_allows (W : World) (Δ : Ctx) (terms : List U32) :
    (termsOrigin W Δ terms).Allows Δ := by
  unfold termsOrigin
  split <;> trivial

/-- A collection's dependency refines any usable origin covering each local it mentions. -/
theorem termsOrigin_refines {W Δ terms} {o : LocalOrigin} (hu : o.Allows Δ)
    (hf : ∀ e ∈ terms, HasFree W e → o ≠ .independent) :
    (termsOrigin W Δ terms).Refines o := by
  unfold termsOrigin
  split
  · rename_i hex
    obtain ⟨e, he, hfree⟩ := hex
    cases o with
    | independent => exact (hf e he hfree rfl).elim
    | dependent c =>
      intro Δ' hΔ'
      exact hΔ'.trans hu.symm
  · exact LocalOrigin.Refines.independent _

/-- The dependency of lambda argument evaluation: both environments and every term inspected. -/
noncomputable def lamArgsOrigin (G : Ghost) (W : World) (Δ : Ctx)
    (env lenv : nbe.EnvId) (args : List U32) (body : U32) : LocalOrigin :=
  (G.handles.env env).join ((G.handles.env lenv).join (termsOrigin W Δ (body :: args)))

/-- Lambda argument evaluation starts in a frame that permits its dependency. -/
theorem lamArgsOrigin_allows {G : Ghost} {W : World} {Δ : Ctx} {env lenv args body}
    (he : G.UsableEnv Δ env) (hl : G.UsableEnv Δ lenv) :
    (lamArgsOrigin G W Δ env lenv args body).Allows Δ :=
  LocalOrigin.join_allows he (LocalOrigin.join_allows hl (termsOrigin_allows _ _ _))

/-- A local in the inspected terms makes the lambda-argument dependency contextual. -/
theorem lamArgsOrigin_ne_independent {G : Ghost} {W : World} {Δ : Ctx} {env lenv args body}
    (hf : ∃ e ∈ body :: args, HasFree W e) :
    lamArgsOrigin G W Δ env lenv args body ≠ .independent := by
  simp only [lamArgsOrigin, termsOrigin, hf, ite_true]
  cases G.handles.env env <;> cases G.handles.env lenv <;> simp [LocalOrigin.join]

/-- Lambda consumption preserves the local declaration bound of its original body. -/
theorem LamArgsD.scoped {W Δ σ args τ body i τ' body' next count}
    (h : LamArgsD W Δ σ args τ body i τ' body' next) (hs : TermScoped W count body) :
    TermScoped W count body' := by
  induction h with
  | done => exact hs
  | next hn _ _ _ ih => exact ih (hs.sub hn (by simp [nodeChildren]))

/-- A returned lambda-argument environment has a scoped reading and usable
origin, and its body and remaining index have a cache-free consumption path. -/
def LamArgsOut (W : World) (σ τ : CEnv) (o : LocalOrigin) (args : List U32)
    (body : U32) (i : Nat) (Δ' : Ctx) (G' : Ghost) (R : Rd)
    (r : nbe.EnvId × U32 × Usize) : Prop :=
  ∃ τ', EnvRep R r.1 τ' ∧ (∀ k, σ.Below k → τ.Below k → τ'.Below k) ∧
    UsableBy o (G'.handles.env r.1) ∧
    AtOrigin G' o Δ' (fun Δ'' => LamArgsD W Δ'' σ args τ body i τ' r.2.1 r.2.2.val)

/-- Consumption evidence replays in current frames after local-table growth. -/
theorem LamArgsD.atOrigin_grow {W} {G G' : Ghost} {o Δ σ args τ body i τ' body' next}
    (hT : LocalTable.Grows G.locals G'.locals)
    (h : AtOrigin G o Δ fun Δ'' => LamArgsD W Δ'' σ args τ body i τ' body' next) :
    AtOrigin G' o Δ fun Δ'' => LamArgsD W Δ'' σ args τ body i τ' body' next := by
  intro Δ'' hc ho hp hs
  have hd := h (Δ''.restrictTo G.locals) rfl (by cases o <;> exact ho) hp hs
  refine hd.locals_mono ⟨rfl, fun j l hl => ?_⟩
  rw [hc]
  exact hT _ _ _ hl

/-- Applying the remaining expression arguments from right to left. -/
inductive AppTermsD (W : World) (Δ : Ctx) (σ : CEnv) (args : List U32) :
    Nat → CVal → CVal → Prop where
  | done {f} : AppTermsD W Δ σ args 0 f f
  | next {i term a f f' r} : args[i]? = some term → EvalD W Δ σ term a →
      Derives W Δ (.apply f a f') → AppTermsD W Δ σ args i f' r →
      AppTermsD W Δ σ args (i + 1) f r

/-- Argument application evidence persists as local declarations grow. -/
theorem AppTermsD.locals_mono {W Δ σ args i f r}
    (h : AppTermsD W Δ σ args i f r) {Δ'} (hx : FrameExtends Δ Δ') :
    AppTermsD W Δ' σ args i f r := by
  induction h with
  | done => exact .done
  | next hi he ha _ ih => exact .next hi (he.locals_mono hx) (ha.locals_mono hx) ih

/-- Application evidence replays after local-table growth. -/
theorem AppTermsD.atOrigin_grow {W} {G G' : Ghost} {o Δ σ args i f r}
    (hT : LocalTable.Grows G.locals G'.locals)
    (h : AtOrigin G o Δ fun Δ'' => AppTermsD W Δ'' σ args i f r) :
    AtOrigin G' o Δ fun Δ'' => AppTermsD W Δ'' σ args i f r := by
  intro Δ'' hc ho hp hs
  have hd := h (Δ''.restrictTo G.locals) rfl (by cases o <;> exact ho) hp hs
  refine hd.locals_mono ⟨rfl, fun j l hl => ?_⟩
  rw [hc]
  exact hT _ _ _ hl

/-- A finite prefix of ordinary applications, stopping at a remaining argument index. -/
inductive AppPrefixD (W : World) (Δ : Ctx) (σ : CEnv) (args : List U32) :
    Nat → CVal → Nat → CVal → Prop where
  | done {i f} : AppPrefixD W Δ σ args i f i f
  | next {i term a f f' j r} : args[i]? = some term → EvalD W Δ σ term a →
      Derives W Δ (.apply f a f') → AppPrefixD W Δ σ args i f' j r →
      AppPrefixD W Δ σ args (i + 1) f j r

/-- A prefix composes with the remaining argument applications. -/
theorem AppPrefixD.finish {W Δ σ args i f j g r}
    (h : AppPrefixD W Δ σ args i f j g) (hr : AppTermsD W Δ σ args j g r) :
    AppTermsD W Δ σ args i f r := by
  induction h with
  | done => exact hr
  | next hi he ha _ ih => exact .next hi he ha (ih hr)

/-- Application prefixes persist as local declarations grow. -/
theorem AppPrefixD.locals_mono {W Δ σ args i f j g}
    (h : AppPrefixD W Δ σ args i f j g) {Δ'} (hx : FrameExtends Δ Δ') :
    AppPrefixD W Δ' σ args i f j g := by
  induction h with
  | done => exact .done
  | next hi he ha _ ih => exact .next hi (he.locals_mono hx) (ha.locals_mono hx) ih

/-- Application prefixes replay after local-table growth. -/
theorem AppPrefixD.atOrigin_grow {W} {G G' : Ghost} {o Δ σ args i f j g}
    (hT : LocalTable.Grows G.locals G'.locals)
    (h : AtOrigin G o Δ fun Δ'' => AppPrefixD W Δ'' σ args i f j g) :
    AtOrigin G' o Δ fun Δ'' => AppPrefixD W Δ'' σ args i f j g := by
  intro Δ'' hc ho hp hs
  have hd := h (Δ''.restrictTo G.locals) rfl (by cases o <;> exact ho) hp hs
  refine hd.locals_mono ⟨rfl, fun k l hl => ?_⟩
  rw [hc]
  exact hT _ _ _ hl

/-- The dependency of an application loop's environments, function and arguments. -/
noncomputable def appOrigin (G : Ghost) (W : World) (Δ : Ctx)
    (env : nbe.EnvId) (f : nbe.V) (args : List U32) : LocalOrigin :=
  (G.handles.env env).join ((G.handles.val f).join (termsOrigin W Δ args))

/-- The application dependency is usable in the input frame. -/
theorem appOrigin_allows {G W Δ env f args}
    (he : G.UsableEnv Δ env) (hf : G.UsableVal Δ f) :
    (appOrigin G W Δ env f args).Allows Δ :=
  LocalOrigin.join_allows he (LocalOrigin.join_allows hf (termsOrigin_allows _ _ _))

/-- An argument with locals makes the application dependency contextual. -/
theorem appOrigin_ne_independent {G W Δ env f args}
    (hf : ∃ e ∈ args, HasFree W e) : appOrigin G W Δ env f args ≠ .independent := by
  simp only [appOrigin, termsOrigin, hf, ite_true]
  cases G.handles.env env <;> cases G.handles.val f <;> simp [LocalOrigin.join]

/-- Both exit forms of the application loop as an engine result. -/
def appLoopResult : Sum (core.result.Result nbe.V error_ast.Error × nbe.Engine)
    (nbe.V × nbe.Engine) → core.result.Result nbe.V error_ast.Error × nbe.Engine
  | .inl out => out
  | .inr (v, en) => (.Ok v, en)

end Kernel.Proof.Nbe
