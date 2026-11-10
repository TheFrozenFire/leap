import Proof.Nbe.TypingStateBT
import Proof.Nbe.UnderFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A suspended type retains its source prefix; a materialized type retains its value prefix. -/
def TyPrefixBT (W : World) (n : Nat) (R : Rd) : nbe.Ty → Prop
  | .Value v => PrefixValReads W n R v
  | .Term env e => PrefixEnvReads W n R env ∧ TermScoped W n e

/-- A runtime Π view reads a code within the indicated source prefix. -/
def PiPrefixBT (W : World) (n : Nat) (R : Rd) (p : nbe.Pi) : Prop :=
  ∃ P, PiReadsBT R p P ∧ P.LocalPrefix W n

/-- Prefix certificates for lazy types survive immutable store growth. -/
theorem TyPrefixBT.mono {W n R R' ty} (h : TyPrefixBT W n R ty)
    (growth : StoreExtends R R') : TyPrefixBT W n R' ty := by
  cases ty with
  | Value v => exact PrefixValReads.mono h growth
  | Term env e => exact ⟨PrefixEnvReads.mono h.1 growth, h.2⟩

/-- Π viewing preserves the prefix of its materialized or suspended source. -/
def TyPiFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.Ty → Result (core.result.Result nbe.Pi nbe.Failure × nbe.Engine)) : Prop :=
  (∀ self v out, f self (.Value v) = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
    a.Below Δ.depth → G.UsableVal Δ v → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
    ReadFootprintPost W names n self out (PiPrefixBT W n)) ∧
  (∀ self env e out, f self (.Term env e) = ok out → ∀ G Δ σ,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
    ReadFootprintPost W names n self out (PiPrefixBT W n))

/-- Weak-head Π viewing returns the same prefix-bounded code as its reduction. -/
theorem tyPiWhnf_footprint {W names fs}
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    {self v out G Δ a n} (call : tyPiWhnfBT fs self v = ok out)
    (inv : Inv W G Δ names self) (read : ReadsVal (Rd.ofEngine names self) v a)
    (below : a.Below Δ.depth) (usable : G.UsableVal Δ v)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : a.LocalPrefix W n) :
    ReadFootprintPost W names n self out (PiPrefixBT W n) := by
  unfold tyPiWhnfBT at call
  obtain ⟨⟨r, en⟩, reduced, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, result⟩ := whnf self v _ reduced G Δ a inv read below usable n prefixes within
  cases r with
  | Err err => cases Result.ok_injective call; exact ⟨foot, prefixes1, fun _ he => by cases he⟩
  | Ok p =>
    obtain ⟨P, hp, withinP⟩ := result p rfl
    obtain ⟨view0, viewed, call⟩ := bind_eq_ok call
    obtain ⟨slot, slotted, call⟩ := bind_eq_ok call
    have hp0 := hp
    cases hp with
    | pi hv henv | lamType hv hd henv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have eq := Result.ok_injective (viewed.symm.trans hv1)
      subst view0
      have eq := Result.ok_injective (slotted.symm.trans hv2)
      subst slot
      cases Result.ok_injective call
      first
      | exact ⟨foot, prefixes1, fun _ he => by cases he; exact ⟨_, .closure hv henv, withinP⟩⟩
      | exact ⟨foot, prefixes1, fun _ he => by cases he; exact ⟨_, .value hp0 trivial, withinP⟩⟩
    | neutral hv | lam hv | sort hv | nat hv | str hv | unused hv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have eq := Result.ok_injective (viewed.symm.trans hv1)
      subst view0
      have eq := Result.ok_injective (slotted.symm.trans hv2)
      subst slot
      obtain ⟨err, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, fun _ he => by cases he⟩

/-- Lazy Π viewing preserves both suspended syntax and evaluated-result prefixes. -/
theorem ty_pi_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs)) :
    TyPiFootprintContract W names (Proof.Core.ty_pi (Proof.Core.body fs)) := by
  constructor
  · intro self v out call G Δ a inv read below usable n prefixes within
    dsimp only [Proof.Core.ty_pi, Proof.Core.body] at call
    obtain ⟨phase, selected, call⟩ := bind_eq_ok call
    cases Result.ok_injective selected
    obtain ⟨⟨r, en⟩, materialized, call⟩ := bind_eq_ok call
    obtain ⟨foot, prefixes1, result⟩ := ih.ty_value_footprint.1 self v _ materialized G Δ a
      inv read below usable n prefixes within
    cases r with
    | Err err => cases Result.ok_injective call; exact ⟨foot, prefixes1, fun _ he => by cases he⟩
    | Ok v1 =>
      obtain ⟨G1, Δ1, _, frame1, inv1, _, typed⟩ := ih.ty_value.1 self v _ materialized G Δ a inv read below usable
      obtain ⟨A, hA, scopeA, useA, _⟩ := typed v1 rfl
      obtain ⟨A', hA', withinA⟩ := result v1 rfl
      cases Reads.functional hA' hA
      obtain ⟨foot2, prefixes2, result2⟩ := tyPiWhnf_footprint whnf
        (show tyPiWhnfBT fs en v1 = ok out from by
          unfold tyPiWhnfBT Proof.Core.whnf
          convert call using 1
          apply congrArg (fun k => Proof.Core.whnf fs en v1 >>= k)
          funext z
          rcases z with ⟨r, en2⟩
          cases r <;> rfl)
        inv1 hA (scopeA _ (frame1.depth ▸ below)) (useA _ (frame1.usable usable)) prefixes1 withinA
      exact ⟨foot.trans foot2, prefixes2, result2⟩
  · intro self env e out call G Δ σ inv read below usable terms n prefixes term within
    dsimp only [Proof.Core.ty_pi, Proof.Core.body] at call
    obtain ⟨phase, selected, call⟩ := bind_eq_ok call
    obtain ⟨view, viewed, selected⟩ := bind_eq_ok selected
    obtain ⟨node, found, selected⟩ := bind_eq_ok selected
    have nodeRead := inv.world.terms view e node viewed found
    have fallback (call : tyPiTermBT fs self env e = ok out) :
        ReadFootprintPost W names n self out (PiPrefixBT W n) := by
      unfold tyPiTermBT at call
      obtain ⟨⟨r, en⟩, materialized, call⟩ := bind_eq_ok call
      obtain ⟨foot, prefixes1, result⟩ := ih.ty_value_footprint.2 self env e _ materialized G Δ σ
        inv read below usable terms n prefixes term within
      cases r with
      | Err err => cases Result.ok_injective call; exact ⟨foot, prefixes1, fun _ he => by cases he⟩
      | Ok v =>
        obtain ⟨G1, Δ1, _, frame1, inv1, _, typed⟩ := ih.ty_value.2.1 self env e _ materialized G Δ σ
          inv read below usable terms
        obtain ⟨A, hA, scopeA, useA, _⟩ := typed v rfl
        obtain ⟨A', hA', withinA⟩ := result v rfl
        cases Reads.functional hA' hA
        obtain ⟨foot2, prefixes2, result2⟩ := tyPiWhnf_footprint whnf call inv1 hA
          (scopeA _ (frame1.depth ▸ below))
          (useA _ (frame1.usable (LocalOrigin.join_allows usable (termOrigin_allows W Δ e)))) prefixes1 withinA
        exact ⟨foot.trans foot2, prefixes2, result2⟩
    cases node with
    | Pi d b =>
      obtain ⟨_, assigned, selected⟩ := bind_eq_ok selected
      cases Result.ok_injective assigned
      cases Result.ok_injective selected
      cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes, fun _ he => by
        cases he
        exact ⟨_, .term read, term.sub nodeRead (by simp [nodeChildren]), within,
          term.sub nodeRead (by simp [nodeChildren])⟩⟩
    | Bound _ | Free _ | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Let _ _ _ | Proj _ _ _ | Nat _ | Str _ =>
      obtain ⟨_, assigned, selected⟩ := bind_eq_ok selected
      cases Result.ok_injective assigned
      cases Result.ok_injective selected
      apply fallback
      unfold tyPiTermBT tyPiWhnfBT
      convert call using 1

/-- Applying a suspended binder preserves the prefix of its captures, body and argument. -/
def ApplyTermFootprintContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → U32 → nbe.V →
      Result (core.result.Result nbe.Ty nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env body a out, f self env body a = ok out → ∀ G Δ σ A,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    ReadsVal (Rd.ofEngine names self) a A → σ.Below Δ.depth → A.Below Δ.depth →
    G.UsableEnv Δ env → G.UsableVal Δ a → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n body →
    σ.LocalPrefix W n → A.LocalPrefix W n →
    ReadFootprintPost W names n self out (TyPrefixBT W n)

/-- Applying a runtime Π preserves the common prefix in its lazy or materialized result. -/
def PiApplyFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.Pi → nbe.V →
      Result (core.result.Result nbe.Ty nbe.Failure × nbe.Engine)) : Prop :=
  (∀ d, ApplyTermFootprintContractBT W names (fun self env b a => f self (.Term env d b) a)) ∧
  (∀ p, ApplyTermFootprintContractBT W names (fun self env b a => f self (.Closure p env b) a)) ∧
  (∀ self p a out, f self (.Value p) a = ok out → ∀ G Δ P A,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
    ReadsVal (Rd.ofEngine names self) a A → P.Below Δ.depth → A.Below Δ.depth →
    G.UsableVal Δ p → G.UsableVal Δ a → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → P.LocalPrefix W n → A.LocalPrefix W n →
    ReadFootprintPost W names n self out (TyPrefixBT W n))

/-- Π application extends captured environments or instantiates a materialized binder in its source prefix. -/
theorem pi_apply_footprint_body {W names fs}
    (instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs)) :
    PiApplyFootprintContract W names (Proof.Core.pi_apply (Proof.Core.body fs)) := by
  have suspended : ∀ d, ApplyTermFootprintContractBT W names
      (fun self env b a => Proof.Core.pi_apply (Proof.Core.body fs) self (.Term env d b) a) := by
    intro d self env body a out call G Δ σ A inv read ha below ba usable ua n prefixes term within argWithin
    dsimp only [Proof.Core.pi_apply, Proof.Core.body] at call
    obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨growth, _, reads, _, _, _, _, rfl, _⟩ :=
      extend_spec names self env a inner en σ A inv.store.extended extended read ha
    exact ⟨.of_eq rfl, prefixes.transfer growth rfl rfl, fun _ he => by
      cases he
      exact ⟨⟨σ.push A, reads, within.push argWithin⟩, term⟩⟩
  refine ⟨suspended, ?_, ?_⟩
  · intro p
    exact suspended 0#u32
  · intro self p a out call G Δ P A inv hp ha bp ba up ua n prefixes within argWithin
    dsimp only [Proof.Core.pi_apply, Proof.Core.body] at call
    obtain ⟨⟨r, en⟩, instantiated, call⟩ := bind_eq_ok call
    obtain ⟨foot, prefixes1, result⟩ := instantiate self p a _ instantiated G Δ P A inv hp ha bp ba up ua
      n prefixes within argWithin
    obtain ⟨mapped, mappedEq, call⟩ := bind_eq_ok call
    cases r with
    | Err err =>
      change ok (core.result.Result.Err err) = ok mapped at mappedEq
      cases Result.ok_injective mappedEq
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, fun _ he => by cases he⟩
    | Ok v =>
      simp only [core.result.Result.map, nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy,
        nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy.call_once, nbe.Ty.Value.constructor, bind_ok] at mappedEq
      cases Result.ok_injective mappedEq
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, fun _ he => by cases he; exact result v rfl⟩

/-- Materialization transports a lazy type's prefix certificate into its value result. -/
theorem ty_value_state_footprint {W names fs} (ih : CoreSpec W names fs)
    {self ty out G Δ tc key o n} (call : Proof.Core.ty_value fs self ty = ok out)
    (inv : Inv W G Δ names self) (read : TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc)
    (depth : key Δ.depth) (usable : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : TyPrefixBT W n (Rd.ofEngine names self) ty) :
    PrefixPost W names n self out := by
  cases read with
  | value hv scope origin =>
    obtain ⟨A, hA, bound⟩ := within
    cases Reads.functional hv hA
    exact ih.ty_value_footprint.1 self _ out call G Δ _ inv hv (scope _ depth) (origin _ usable) n prefixes bound
  | term he scope origin terms =>
    obtain ⟨⟨σ, hσ, bound⟩, term⟩ := within
    cases Reads.functional he hσ
    exact ih.ty_value_footprint.2 self _ _ out call G Δ _ inv he (scope _ depth)
      ((LocalOrigin.Refines.join_left _ _).trans origin _ usable) terms n prefixes term bound

/-- Viewing a represented lazy type as a Π preserves its shared prefix. -/
theorem ty_pi_state_footprint {W names fs}
    (safe : TyPiFootprintContract W names (Proof.Core.ty_pi fs))
    {self ty out G Δ tc key o n} (call : Proof.Core.ty_pi fs self ty = ok out)
    (inv : Inv W G Δ names self) (read : TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc)
    (depth : key Δ.depth) (usable : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : TyPrefixBT W n (Rd.ofEngine names self) ty) :
    ReadFootprintPost W names n self out (PiPrefixBT W n) := by
  cases read with
  | value hv scope origin =>
    obtain ⟨A, hA, bound⟩ := within
    cases Reads.functional hv hA
    exact safe.1 self _ out call G Δ _ inv hv (scope _ depth) (origin _ usable) n prefixes bound
  | term he scope origin terms =>
    obtain ⟨⟨σ, hσ, bound⟩, term⟩ := within
    cases Reads.functional he hσ
    exact safe.2 self _ _ out call G Δ _ inv he (scope _ depth)
      ((LocalOrigin.Refines.join_left _ _).trans origin _ usable) terms n prefixes term bound

/-- A Π domain inherits the prefix of either its captured syntax or its materialized code. -/
theorem pi_domain_state_footprint {W names fs} (ih : CoreSpec W names fs)
    {self p out G Δ P key o n} (call : Proof.Core.pi_domain fs self p = ok out)
    (inv : Inv W G Δ names self) (read : PiReadsBT (Rd.ofEngine names self) p P)
    (scope : ScopedBy key P) (origin : (piOriginBT G p).Refines o)
    (captures : PiCapturesBT W o P) (terms : PiTermScopedBT W Δ p)
    (depth : key Δ.depth) (usable : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : P.LocalPrefix W n) :
    PrefixPost W names n self out := by
  cases read with
  | term he =>
    exact ih.pi_domain_footprint.1 _ self _ _ out call G Δ _ inv he (scope _ depth)
      (origin _ usable) terms.1 n prefixes within.1 within.2.1
  | closure stored he =>
    have hp : ReadsVal (Rd.ofEngine names self) _ _ := .pi stored he
    exact ih.pi_domain_footprint.2.1 _ _ self _ out call G Δ _ inv hp (scope _ depth)
      (origin _ usable) n prefixes within
  | value hv isPi =>
    exact ih.pi_domain_footprint.2.2 self _ out call G Δ _ inv hv (scope _ depth)
      (origin _ usable) n prefixes within

/-- Applying a represented Π transports its prefix into the exact lazy result. -/
theorem pi_apply_state_footprint {W names fs}
    (safe : PiApplyFootprintContract W names (Proof.Core.pi_apply fs))
    {self p a out G Δ P A key o n} (call : Proof.Core.pi_apply fs self p a = ok out)
    (inv : Inv W G Δ names self) (read : PiReadsBT (Rd.ofEngine names self) p P)
    (scope : ScopedBy key P) (origin : (piOriginBT G p).Refines o)
    (ha : ReadsVal (Rd.ofEngine names self) a A) (scopeA : ScopedBy key A)
    (originA : (G.handles.val a).Refines o) (depth : key Δ.depth) (usable : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (within : P.LocalPrefix W n) (argWithin : A.LocalPrefix W n) :
    ReadFootprintPost W names n self out (TyPrefixBT W n) := by
  cases read with
  | term he =>
    exact safe.1 _ self _ _ a out call G Δ _ A inv he ha (scope _ depth) (scopeA _ depth)
      (origin _ usable) (originA _ usable) n prefixes within.2.2 within.2.1 argWithin
  | @closure v env d b σ stored he =>
    have envUse : G.UsableEnv Δ env := by
      have parts := inv.slotOriginsBT stored
      exact parts.2.1 _ (origin _ usable)
    exact safe.2.1 _ self _ _ a out call G Δ _ A inv he ha (scope _ depth) (scopeA _ depth)
      envUse (originA _ usable) n prefixes within.2.2 within.2.1 argWithin
  | value hv isPi =>
    exact safe.2.2 self _ a out call G Δ _ A inv hv ha (scope _ depth) (scopeA _ depth)
      (origin _ usable) (originA _ usable) n prefixes within argWithin

/-- A runtime Π descriptor has a unique code reading. -/
theorem PiReadsBT.functional {R p P Q} (h : PiReadsBT R p P) (h' : PiReadsBT R p Q) : P = Q := by
  cases h with
  | term env =>
    cases h' with
    | term env' => cases Reads.functional env env'; rfl
  | closure stored env =>
    cases h' with
    | closure stored' env' =>
      cases Option.some.inj (stored.symm.trans stored')
      cases Reads.functional env env'
      rfl
  | value read isPi =>
    cases h' with
    | value read' _ => exact Reads.functional read read'

end Kernel.Proof.Nbe
