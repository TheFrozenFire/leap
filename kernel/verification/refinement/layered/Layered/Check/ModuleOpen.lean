import Kernel.Funs
import LeapRefinement.Models.Host

/-! # Module opening at the two actual checkpoint binds -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

structure OpenPreflight (inp : parse.Input) (arg : parse.artifact.Module) : Prop where
  ready : parse.transaction.Input.transaction_ready inp = ok (.Ok ())
  inactive : parse.views.Input.in_module inp = ok false
  registered : parse.views.Input.native_module_name inp arg.index = ok (some arg.name)
  owned : parse.views.Input.has_unowned_declarations inp = ok false

structure OpenBinds (before after : parse.Input) (arg : parse.artifact.Module)
    (imports : parse.artifact.ResolvedImports) (pair : parse.artifact.ModuleCheckpoint) where
  preflight : OpenPreflight before arg
  promoted : parse.Input
  marked : parse.Input
  publication : parse.transaction.Input.checkpoint before = ok (.Ok pair.publication, promoted)
  moduleMark : parse.transaction.Input.checkpoint promoted = ok (.Ok pair.module, marked)
  enter : parse.views.Input.enter_module_view marked arg.index arg.name imports.direct.deref
    arg.partial_axioms = ok (.Ok (), after)
  toolchain : pair.toolchain = arg.toolchain

private theorem registered_name {arg : parse.artifact.Module} {found : Option Str}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) found (some arg.name) = ok false) :
    found = some arg.name := by
  cases found with
  | none =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
  | some text =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqShared.eq,
      Str.Insts.CoreCmpPartialEqStr.eq] at h
    exact congrArg some h

theorem open_module_binds {before after : parse.Input} {arg : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports} {pair : parse.artifact.ModuleCheckpoint}
    (h : parse.artifact.Input.open_module_artifact before arg imports = ok (.Ok pair, after)) :
    Nonempty (OpenBinds before after arg imports pair) := by
  unfold parse.artifact.Input.open_module_artifact at h
  obtain ⟨ready, hReady, h⟩ := bind_eq_ok h
  cases ready with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    obtain ⟨active, hActive, h⟩ := bind_eq_ok h
    cases active with
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | false =>
      obtain ⟨found, hFound, h⟩ := bind_eq_ok h
      obtain ⟨differs, hDiffers, h⟩ := bind_eq_ok h
      cases differs with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
      | false =>
        have hRegistered := hFound.trans (congrArg ok (registered_name hDiffers))
        obtain ⟨unowned, hUnowned, h⟩ := bind_eq_ok h
        cases unowned with
        | true =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
        | false =>
          obtain ⟨⟨published, promoted⟩, hPublished, h⟩ := bind_eq_ok h
          cases published with
          | Err _ => cases Result.ok_injective h
          | Ok publication =>
            obtain ⟨⟨moduleResult, marked⟩, hMarked, h⟩ := bind_eq_ok h
            cases moduleResult with
            | Err _ =>
              obtain ⟨⟨rollback, _⟩, _, h⟩ := bind_eq_ok h
              cases rollback <;> cases Result.ok_injective h
            | Ok moduleMark =>
              obtain ⟨⟨enterResult, entered⟩, hEnter, h⟩ := bind_eq_ok h
              cases enterResult with
              | Err _ =>
                obtain ⟨⟨rollback, _⟩, _, h⟩ := bind_eq_ok h
                cases rollback <;> cases Result.ok_injective h
              | Ok _ =>
                obtain ⟨hPair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                cases core.result.Result.Ok.inj hPair
                exact ⟨⟨⟨hReady, hActive, hRegistered, hUnowned⟩, promoted, marked,
                  hPublished, hMarked, hEnter, rfl⟩⟩

theorem begin_module_binds {before after : parse.Input} {arg : parse.artifact.Module}
    {pair : parse.artifact.ModuleCheckpoint}
    (h : parse.artifact.Input.begin_module_artifact before arg = ok (.Ok pair, after)) :
    parse.Input.ensure_publishes before = ok (.Ok ()) ∧
    ∃ imports, parse.artifact.Module.resolve_imports arg before = ok (.Ok imports) ∧
      Nonempty (OpenBinds before after arg imports pair) := by
  unfold parse.artifact.Input.begin_module_artifact at h
  obtain ⟨canPublish, hPublish, h⟩ := bind_eq_ok h
  cases canPublish with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    obtain ⟨resolved, hResolve, h⟩ := bind_eq_ok h
    cases resolved with
    | Err _ => cases Result.ok_injective h
    | Ok imports => exact ⟨hPublish, imports, hResolve, open_module_binds h⟩

end Layered.Check
