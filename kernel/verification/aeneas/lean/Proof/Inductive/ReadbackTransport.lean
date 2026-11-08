import Proof.Inductive.WorldClosure

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

private theorem under_frame {Δ Δ' : Ctx} (frame : FrameGrows Δ Δ') :
    FrameGrows {Δ with depth := Δ.depth + 1} {Δ' with depth := Δ'.depth + 1} :=
  ⟨by simp only [frame.depth], frame.scope, frame.context, ⟨frame.extends_.params, frame.extends_.locals⟩,
    frame.termLocals⟩

/-- Mathematical read-back persists when terms and the world extend and the checking frame gains locals at the same depth. Its expression retains its exact syntax. -/
theorem _root_.Kernel.Proof.Nbe.CodeReadback.transport {W t environment locals Δ code expr}
    (read : CodeReadback W t environment locals Δ code expr)
    {W' t' environment' Δ'}
    (world : WorldExtends W W') (closed : W.Closed)
    (growth : ReadingExtends t t' environment environment') (frame : FrameGrows Δ Δ') :
    CodeReadback W' t' environment' locals Δ' code expr := by
  induction read using CodeReadback.rec
      (motive_2 := fun d head expr _ => ∀ d', FrameGrows d d' → HeadReadback W' t' environment' locals d' head expr)
      (motive_3 := fun d head spine expr _ => ∀ d', FrameGrows d d' → SpineReadback W' t' environment' locals d' head spine expr)
      generalizing Δ' with
  | neutral head spine ihh ihs => exact .neutral (ihh _ frame) (ihs _ frame)
  | sort level => exact .sort level
  | nat => exact .nat
  | str reading => exact .str (reading.mono growth)
  | lam domain domainRead application bodyRead ihd ihb =>
    exact .lam (world.derives closed (domain.locals_mono frame.extends_)) (ihd frame)
      (by simpa only [frame.depth] using
        world.derives closed (application.locals_mono (under_frame frame).extends_))
      (ihb (under_frame frame))
  | pi domain domainRead instantiation bodyRead ihd ihb =>
    exact .pi (world.derives closed (domain.locals_mono frame.extends_)) (ihd frame)
      (by simpa only [frame.depth] using
        world.derives closed (instantiation.locals_mono (under_frame frame).extends_))
      (ihb (under_frame frame))
  | lamType domain domainRead instantiation bodyRead ihd ihb =>
    exact .lamType (world.derives closed (domain.locals_mono frame.extends_)) (ihd frame)
      (by simpa only [frame.depth] using
        world.derives closed (instantiation.locals_mono (under_frame frame).extends_))
      (ihb (under_frame frame))
  | rigid bound =>
    rename_i target frame
    rw [← frame.depth] at bound ⊢
    exact .rigid bound
  | «local» index type => rename_i target frame; exact .local index type
  | constant cname levels => rename_i target frame; exact .constant (cname.mono growth) levels
  | nil => rename_i target frame; exact .nil
  | app arg rest iha ihr => rename_i target frame; exact .app (iha frame) (ihr _ frame)
  | proj cname rest ih => rename_i target frame; exact .proj (cname.mono growth) (ih _ frame)

/-- A read-back spine retains its expression when syntax, the declaration world and the frame grow. -/
theorem _root_.Kernel.Proof.Nbe.SpineReadback.transport {W t environment locals Δ head spine expr}
    (read : SpineReadback W t environment locals Δ head spine expr)
    {W' t' environment' Δ'}
    (world : WorldExtends W W') (closed : W.Closed)
    (growth : ReadingExtends t t' environment environment') (frame : FrameGrows Δ Δ') :
    SpineReadback W' t' environment' locals Δ' head spine expr := by
  induction spine generalizing head expr with
  | nil => cases read; exact .nil
  | cons elim spine ih =>
    cases read with
    | app arg rest => exact .app (arg.transport world closed growth frame) (ih rest)
    | proj cname rest => exact .proj (cname.mono growth) (ih rest)

end Kernel.Proof.Inductive
