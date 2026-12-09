import Layered.Session.DeclsCut
import Layered.Session.Transactions
import Layered.Check.HolderTransport
import Layered.Check.NestedRestore

/-!
# Rows of a ready input across the steps of a session

The base verdicts' holder moves along a step that keeps the base verdicts and grows the terms and the environment,
and across a step that keeps the cells and agrees on the environment: a checkpoint, and an owned rollback back to the
input its checkpoint returned. A job an install queues has its type and submitted value closed in the terms, and
stays so while the terms grow.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Terms

namespace Layered.Session

/-! ### Cells and environments that agree -/

theorem rowsKept_of_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) : RowsKept ev ev' :=
  fun m d hd => ⟨d, by rw [lookupDeclInMap_agree hE]; exact hd, RowKept.refl d⟩

theorem arenaExtends_of_vals {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (wa : InMemoryArenaWF a)
    (wb : InMemoryArenaWF b) (h : arenaVals a = arenaVals b) : ArenaExtends a b := fun i x hx => by
  rw [arenaCell_eq_vals wb, ← h, ← arenaCell_eq_vals wa]
  exact hx

/-- A holder at terms whose cells another's extend and at an environment another agrees with is a holder there. -/
theorem HolderOK.agree {t t' : term.Terms} {ev ev' : env.Environment} {key : nbe.Known} {vs : NativeVerdicts}
    (h : HolderOK t ev key vs) (hN : TermArenasExtend t.scope t'.scope)
    (hL : ArenaExtends t.u.levels t'.u.levels) (hE : EnvAgrees ev' ev) (wNm : InMemoryArenaWF ev.names)
    (wNm' : InMemoryArenaWF ev'.names) (wK : InMemoryArenaWF ev.name_keys) (wK' : InMemoryArenaWF ev'.name_keys) :
    HolderOK t' ev' key vs :=
  HolderOK.grow h hN hL (IndexExtends.of_extends (arenaExtends_of_vals wK wK' hE.2.2.2.2.2.2.2.symm))
    (IndexExtends.of_extends (arenaExtends_of_vals wNm wNm' hE.2.2.2.2.2.2.1.symm)) (rowsKept_of_agree hE)

/-! ### The base verdicts' holder -/

/-- The base verdicts' holder along a step that keeps the base verdicts and grows the terms and the environment. -/
theorem baseHolder_grow {inp inp' : parse.Input}
    (h : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hb : inp'.base_verdicts = inp.base_verdicts)
    (hxN : TermArenasExtend inp.t.scope inp'.t.scope) (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxK : IndexExtends inp.env.name_keys inp'.env.name_keys) (hxNm : IndexExtends inp.env.names inp'.env.names)
    (hRows : RowsKept inp.env inp'.env) : HolderOK inp'.t inp'.env inp'.base_verdicts.1 inp'.base_verdicts.2 := by
  rw [hb]
  exact HolderOK.grow h hxN hxL hxK hxNm hRows

/-- A checkpoint keeps the base verdicts' holder: it refreezes the terms with their cells and opens a transaction on an
environment that agrees with the one it was given. The frame it opens records this holder. -/
theorem baseHolder_checkpoint (hArc : ArcGetMutLaw) {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {k : Nat} {snaps : List env.Environment} {owner : Option U64}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hc : InputCore inp rows k) (hj : EnvJournaled inp.env snaps)
    (hb : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : parse.transaction.Input.checkpoint_after_flush inp owner = Result.ok (r, inp')) :
    HolderOK inp'.t inp'.env inp'.base_verdicts.1 inp'.base_verdicts.2 := by
  unfold parse.transaction.Input.checkpoint_after_flush at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | Err e =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hb
  | Ok val =>
    obtain ⟨t', ht, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, e⟩, hbg, h⟩ := bind_eq_ok h
    obtain ⟨-, -, -, hcN, -, hcL, -⟩ := terms_freeze_ok hc.store hc.levels hc.inst (fun x o back hx => hArc x o back hx) ht
    have hxN : TermArenasExtend inp.t.scope t'.scope := fun i x hx => by rw [hcN]; exact hx
    have hxL : ArenaExtends inp.t.u.levels t'.u.levels := fun i x hx => by rw [hcL]; exact hx
    cases r1 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have he := begin_transaction_err hbg
      subst he
      exact HolderOK.agree hb hxN hxL (envAgrees_cache _) hc.keys.tables.1 hc.keys.tables.1 hc.keys.tables.2.1
        hc.keys.tables.2.1
    | Ok val1 =>
      obtain ⟨-, hag, -, hwN, hwK, -⟩ := env_begin_journaled hArc hj hc.keys.tables.1 hc.keys.tables.2.1 hbg
      iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact HolderOK.agree hb hxN hxL hag hc.keys.tables.1 hwN hc.keys.tables.2.1 hwK

/-! ### Closed jobs -/

/-- The job an install queues, with the installed row's type and the submitted value, is closed in the terms the
install read. -/
theorem jobClosed_of_install {t : term.Terms} {d d1 : env.Decl} {value : Option U32} {job : parse.Job}
    (hty : TermClosed t d.ty) (hval : ∀ v, value = some v → TermClosed t v) (hd1 : d1.ty = d.ty)
    (hdecl : job.decl = d1) (hvalue : job.value = value) :
    TermClosed t job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed t e := by
  subst hdecl hvalue
  refine ⟨hd1 ▸ hty, fun e he => hval e ?_⟩
  simpa using he

/-- A closed job stays closed while the node arena grows. -/
theorem jobClosed_grow {t t' : term.Terms} {job : parse.Job}
    (h : TermClosed t job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed t e)
    (hx : TermArenasExtend t.scope t'.scope) :
    TermClosed t' job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed t' e :=
  ⟨termClosed_mono h.1 hx, fun e he => termClosed_mono (h.2 e he) hx⟩

end Layered.Session
