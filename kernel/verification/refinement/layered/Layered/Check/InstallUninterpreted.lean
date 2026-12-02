import Layered.Check.InstallFrame
import Layered.Check.EnvOKSteps
import Layered.Check.QuotientDeclare
import Layered.Builtins.Validate

/-!
# Installing an Unsafe or Partial Declaration (`parse.rs:1187-1280`)

`install` checks an unsafe or partial declaration structurally and installs it uninterpreted, without a
typing job: the closedness and uninterpreted-expression checks keep the input's core fields,
`builtins::validate` accepts the row, and `Environment::insert` writes it. The row it writes is
admissible for the environment invariant: `validate` rejects reserved names for unsafe and partial rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms Layered.Builtins

namespace Layered.Check

private theorem err_ne_ok {α β : Type} {e : β} {x : α} : (core.result.Result.Err e : core.result.Result α β) ≠ .Ok x :=
  fun h => by cases h

private theorem install_unsafe_eq {inp inp' : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} (hU : d.unsafe_ = true)
    (h : parse.Input.install inp d value thm fp = ok (.Ok (), inp')) :
    ∃ (self2 : parse.Input) (d' : env.Decl) (t1 : term.Terms) (e : env.Environment) (c : Usize),
      inp' = { self2 with t := t1, env := e, count := c } ∧ InputInstallCoreEq self2 inp ∧
      parse.Input.check_closed inp d.name d.ty = ok (.Ok ()) ∧
      (∀ v, value = some v → parse.Input.check_closed inp d.name v = ok (.Ok ())) ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      builtins.validate self2.t self2.env synthetic.Context.LIVE d' = ok (.Ok (), t1) ∧
      env.Environment.insert self2.env d' = ok (.Ok (), e) := by
  unfold parse.Input.install at h
  simp only [hU, bind_ok, ↓reduceIte] at h
  unwind h using [check_uninterpreted_expr_install_core, fingerprint_of_install_core]
  all_goals first
    | contradiction
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       refine ⟨_, _, _, _, _, rfl, ?_, (by assumption), ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by assumption),
         (by assumption)⟩
       · first
           | assumption
           | exact InputInstallCoreEq.trans (by assumption) (by assumption)
           | exact InputInstallCoreEq.trans (by assumption) (InputInstallCoreEq.trans (by assumption) (by assumption))
       · intro v hv
         first
           | (cases hv; assumption)
           | cases hv
       · rfl
       · rfl
       · rfl
       · first
           | rfl
           | exact (by assumption : d.kind = _).symm
       · exact hU.symm
       · rfl)

private theorem install_partial_eq {inp inp' : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} (hU : d.unsafe_ = false) (hP : d.«partial» = true)
    (h : parse.Input.install inp d value thm fp = ok (.Ok (), inp')) :
    ∃ (self2 : parse.Input) (d' : env.Decl) (t1 : term.Terms) (e : env.Environment) (c : Usize),
      inp' = { self2 with t := t1, env := e, count := c } ∧ InputInstallCoreEq self2 inp ∧
      parse.Input.check_closed inp d.name d.ty = ok (.Ok ()) ∧
      (∀ v, value = some v → parse.Input.check_closed inp d.name v = ok (.Ok ())) ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      builtins.validate self2.t self2.env synthetic.Context.LIVE d' = ok (.Ok (), t1) ∧
      env.Environment.insert self2.env d' = ok (.Ok (), e) := by
  unfold parse.Input.install at h
  simp only [hU, hP, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  unwind h using [check_uninterpreted_expr_install_core, fingerprint_of_install_core]
  all_goals first
    | contradiction
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       refine ⟨_, _, _, _, _, rfl, ?_, (by assumption), ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by assumption),
         (by assumption)⟩
       · first
           | assumption
           | exact InputInstallCoreEq.trans (by assumption) (by assumption)
           | exact InputInstallCoreEq.trans (by assumption) (InputInstallCoreEq.trans (by assumption) (by assumption))
       · intro v hv
         first
           | (cases hv; assumption)
           | cases hv
       · rfl
       · rfl
       · rfl
       · first
           | rfl
           | exact (by assumption : d.kind = _).symm
       · exact hU.symm
       · exact hP.symm)

/-- `install` on an unsafe or partial declaration (`parse.rs:1187-1250`): the type and value are closed
in the input's store, the row is the declaration with its kind and an identity, validated and inserted
into the input's environment after passes that keep the input's core fields. -/
theorem install_uninterpreted_eq {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hu : d.unsafe_ = true ∨ d.«partial» = true)
    (h : parse.Input.install inp d value thm fp = ok (.Ok (), inp')) :
    ∃ (self2 : parse.Input) (d' : env.Decl) (t1 : term.Terms) (e : env.Environment) (c : Usize),
      inp' = { self2 with t := t1, env := e, count := c } ∧ InputInstallCoreEq self2 inp ∧
      parse.Input.check_closed inp d.name d.ty = ok (.Ok ()) ∧
      (∀ v, value = some v → parse.Input.check_closed inp d.name v = ok (.Ok ())) ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      builtins.validate self2.t self2.env synthetic.Context.LIVE d' = ok (.Ok (), t1) ∧
      env.Environment.insert self2.env d' = ok (.Ok (), e) := by
  by_cases hU : d.unsafe_ = true
  · exact install_unsafe_eq hU h
  · exact install_partial_eq (by simpa using hU) (by simpa [hU] using hu) h

/-- `validate` accepts a row with a reserved name only when it is safe. -/
theorem validate_reserved_row {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    (hw : InMemoryArenaWF ev.names) (hv : builtins.validate t ev ctx d = ok (.Ok (), t')) :
    ∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false := by
  intro text hc ht
  refine validate_reserved_safe hv (nm := text) ?_ (.inl ?_)
  · unfold declName
    simp only [env.Environment.impl.names, lift, bind_ok,
      arena_index_of_cell hw (by rw [cast_usize_val]; exact hc), alloc.sync.Arc.as_ref]
  · simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [reservedNames]

/-- `install` on an unsafe or partial constant (`parse.rs:1187-1250`) writes an admissible row: the
declaration with its kind, closed type and value, validated, in the input's term store; the name tables
and every other core field of the input stay. -/
theorem install_uninterpreted_ok {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (hu : d.unsafe_ = true ∨ d.«partial» = true) (hnamed : d.name.val < arenaLen inp.env.names)
    (hk : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (h : parse.Input.install inp d value thm fp = ok (.Ok (), inp')) :
    ∃ (inp1 : parse.Input) (d' : env.Decl), InputInstallCoreEq inp1 inp ∧
      inp' = { inp1 with t := inp'.t, env := inp'.env, count := inp'.count } ∧
      d'.name = d.name ∧ d'.params = d.params ∧ d'.ty = d.ty ∧ d'.kind = d.kind ∧ d'.unsafe_ = d.unsafe_ ∧
      d'.«partial» = d.«partial» ∧
      builtins.validate inp.t inp.env synthetic.Context.LIVE d' = ok (.Ok (), inp'.t) ∧
      EnvOK inp.t inp'.env ctx (Function.update rows d.name (some d')) ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern := by
  obtain ⟨self2, d', t1, e, c, rfl, hcore, hcl, hval, hn, hp, hty, hkd, hus, hpa, hv, hins⟩ :=
    install_uninterpreted_eq hu h
  have henv : self2.env = inp.env := hcore.2.1
  have ht : self2.t = inp.t := hcore.1
  rw [henv, ht] at hv
  rw [henv] at hins
  obtain ⟨-, -, hnm, hmap, hkeys, hint⟩ := env_insert_rows hE.table hins
  have hrow : RowOK inp.t inp.env d' := by
    refine ⟨by rw [hty]; exact check_closed_ok hok hcl, fun v0 hints0 hd => ?_,
      fun _ _ _ _ _ _ _ _ hd => ?_, fun _ _ _ _ _ _ _ _ _ hd => ?_, fun _ _ _ hd => ?_,
      validate_reserved_row hE.namesWF hv, by rw [hn]; exact hnamed, fun _ hd => ?_⟩
    all_goals rw [hkd] at hd
    all_goals rcases hk with hk | ⟨v, hints, hk, hvs⟩ | hk <;> rw [hk] at hd <;> cases hd
    exact check_closed_ok hok (hval _ hvs)
  have hE' := hE.insert hins hrow
  rw [hn] at hE'
  exact ⟨self2, d', hcore, rfl, hn, hp, hty, hkd, hus, hpa, hv, hE', hnm, hmap, hkeys, hint⟩

#print axioms install_uninterpreted_ok

end Layered.Check
