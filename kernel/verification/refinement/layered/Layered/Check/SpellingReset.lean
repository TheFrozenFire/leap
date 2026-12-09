import Layered.Check.GenerateInnerOk

/-!
# A block that declares a spelling starts its second stage afresh

A capture from a clean cache whose spelling of some text differs from the cached context's resolution returns a context of a newer generation (`capture_newer_of_spelling`). A block whose first declared row is the row a kernel spelling names (`Nat`, say) changes that spelling between the first and the second capture of `generate_inner`: before the formers are declared the spelling is empty, after it names the former. So the second stage's context is of a newer generation than the first's, and the second stage's store starts afresh in its own world (the reset branch of `generate_inner_ok`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A capture from a clean cache, at an input whose spelling of a text is not what the cached context
resolves the text to, returns a context of a newer generation. -/
theorem capture_newer_of_spelling {E out : parse.Input} {ctx : synthetic.Context} (cache : CachedContextOK E)
    (h : parse.views.Input.context E = Result.ok (ctx, out)) {text : Str} (hst : SpellingText text) {o : Option U32}
    (hsp : parse.views.Input.spelling E text = Result.ok o)
    (hold : synthetic.resolve E.env E.context text ≠ Result.ok o) : E.context.generation.val < ctx.generation.val := by
  obtain ⟨hreset', hsrc', cache'⟩ := input_context_cached cache h
  obtain ⟨shape, hctx, -, -, prog⟩ := input_context_fields cache.1 h
  have hspo : parse.views.Input.spelling out text = Result.ok o := by rw [shape]; exact hsp
  have hout := cache'.2.2.2 hreset' hsrc' text hst o hspo
  rw [← hctx, show out.env = E.env by rw [shape], resolve_nonlive_env (ev := E.env) (by
    have := cache'.2.1; rw [← hctx] at this; exact this)] at hout
  rcases prog with heq | hlt
  · rw [heq] at hout; exact absurd hout hold
  · exact Nat.lt_of_le_of_lt cache.2.2.1 hlt

/-- In `generate_inner` (`inductive.rs:991-1085`) on an input whose cached context was captured fresh, the
second stage's context is of a newer generation than the first's when the formers declare the row a kernel
spelling names and the input has no such row: the first capture returns the cached context, whose spelling
is empty, and the second sees the declared row. So the second stage's store starts afresh in its own world. -/
theorem generate_inner_spelling_stage_newer {rows : U32 → Option env.Decl} {inp : parse.Input} {t : term.Terms}
    (T : CacheTrack inp inp) (hEI : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (p1 : PackageCapture { inp with t }) {ck1 : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool} {res : U32} {ils : Slice U32}
    {before2 : parse.Input}
    (hdci : inductive.declare_checked_inductives { p1.taken with t := ck1.en.t, checks := ck1.en.s } inds ctors names
      recursive res ils = Result.ok (.Ok (), before2))
    (p2 : PackageCapture before2) {text : Str} (hst : SpellingText text) {n : U32}
    (hname : nameGet inp.env text = Result.ok (some n)) (hfresh : rows n = none)
    (routed : parse.views.Input.visible_constant inp n = Result.ok n)
    (visible : parse.views.ModuleViews.visible inp.views n = Result.ok true)
    (hdecl : ∃ d, lookupDeclInMap before2.env.decls n = Result.ok (some d)) :
    p1.ctx.generation.val < p2.ctx.generation.val := by
  obtain ⟨hctx1e, -⟩ := input_context_reuse (inp := { inp with t }) T.reset T.source p1.capture
  have Tc : CacheTrack p1.captured p1.captured :=
    (T.congr (inp' := { inp with t }) rfl rfl rfl rfl rfl rfl).capture p1.capture
  obtain ⟨_, _, _, htk, _⟩ := package_store_fields p1.selectStore
  have T2 : CacheTrack p1.captured before2 := by
    refine declare_checked_inductives_trackAt hdci (Tc.congr ?_ ?_ ?_ ?_ ?_ ?_) <;> simp only [htk]
  obtain ⟨-, hctxc, -⟩ := input_context_progress p1.capture
  have hctx2 : before2.context = inp.context := by rw [T2.context, ← hctxc, hctx1e]
  -- the first capture's spelling of the text is empty
  have hsp1 : parse.views.Input.spelling inp text = Result.ok none := by
    rw [spelling_rows hEI.table hname]
    simp [spellingWithRows, routed, hfresh, bind_ok]
  have hres1 := T.cache.2.2.2 T.reset T.source text hst none hsp1
  -- the second sees the declared row
  obtain ⟨rows0, rows2, N, -, hr2, S⟩ := T2.track
  have hname2 : nameGet before2.env text = Result.ok (some n) := by
    rw [S.names text hst]
    have : p1.captured.env = inp.env := by obtain ⟨sh, -⟩ := input_context_progress p1.capture; rw [sh]
    rw [this]; exact hname
  have hsp2 : parse.views.Input.spelling before2 text = Result.ok (some n) := by
    have viewAt : before2.views = inp.views := by
      obtain ⟨shape, _⟩ := input_context_progress p1.capture
      rw [T2.views, shape]
    have routeAt : parse.views.Input.visible_constant before2 n = Result.ok n := by
      unfold parse.views.Input.visible_constant at routed ⊢
      rwa [viewAt]
    obtain ⟨d, hd⟩ := hdecl
    have present : rows2 n = some d := Result.ok_injective ((hr2.map n).symm.trans hd)
    rw [spelling_rows hr2 hname2]
    simp [spellingWithRows, routeAt, present, viewAt, visible, bind_ok, core.bool.Bool.then_some]
  have hold : synthetic.resolve before2.env before2.context text ≠ Result.ok (some n) := by
    rw [hctx2, resolve_nonlive_env (ev := inp.env) T.cache.2.1, hres1]
    intro h; cases Result.ok_injective h
  have := capture_newer_of_spelling T2.cached p2.capture hst hsp2 hold
  rw [hctx2, ← hctx1e] at this
  exact this

end Layered.Check
