module

public import LeapRefinement.Host.Generated

/-!
# Proof-device `Arc.get_mut` and `expect`-guarded `.exclusive` transfers (`host-interface.md:211-215, 223`)

Defines:
1. The proof-device `arcGetMutModel` (for `generated/Kernel/FunsExternal.lean:357`), its
   `ArcReplyOK` theorem, and cursor reply contracts (`CursorContractsOK`).
2. `HasTransfer` (body → `Kernel.Funs` transfer under `CursorContractsOK`, without `Matches` or
   `Factors.recover`), the base transfer for `verified_exclusive.arc_exclusive_mut`, the
   `lift` / `bind` / `iterate` combinators, and transfers for the pure `.exclusive`-only callers
   already wired in `Host/Generated.lean`.
-/

@[expose] public section
noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.Generated
  Leap.Refinement.Fixpoint

namespace Leap.Host.Transfer

/-- Proof-device definition of `alloc.sync.Arc.get_mut` to replace `axiom alloc.sync.Arc.get_mut`
in `generated/Kernel/FunsExternal.lean:357`. Always returns `some a` with the `Option.getD`
identity write-back.

Generator guard (`kernel/verification/aeneas/gen-host-graph.py`): no trusted object depends on
this definition because the generator refuses any generated `Core` or arm equation
(`Host/Generated.lean`, `Host/Boundary.lean`) whose term still references `alloc.sync.Arc.get_mut`,
forcing every runtime reach of `Arc::get_mut` through a wired `.exclusive` site. -/
def arcGetMutModel {T : Type _} (_A : Type _) (a : alloc.sync.Arc T) :
    Result ((Option T) × (Option T → alloc.sync.Arc T)) :=
  ok (some a, fun o => o.getD a)

/-- Per-site reply contract for `.exclusive k` (`host-interface.md:211`):
`o = some x → x = a ∧ ∀ y, back (some y) = y`, and `o = none → back none = a`. -/
def ArcReplyOK {T : Type _} (a : alloc.sync.Arc T)
    (reply : (Option T) × (Option T → alloc.sync.Arc T)) : Prop :=
  (∀ x, reply.1 = some x → x = a ∧ ∀ y, reply.2 (some y) = y) ∧
  (reply.1 = none → reply.2 none = a)

/-- `ArcReplyOK` is a theorem about the proof-device definition (not a field of
`ExtractionAndHostPremises`). -/
theorem arcGetMutModel_replyOK {T : Type _} (A : Type _) (a : alloc.sync.Arc T) :
    ∃ r, arcGetMutModel A a = ok r ∧ ArcReplyOK a r := by
  refine ⟨(some a, fun o => o.getD a), rfl, ?_, ?_⟩
  · intro x hx
    cases hx
    exact ⟨rfl, fun _ => rfl⟩
  · intro h
    cases h

/-- Bridge hypothesis while `generated/Kernel/FunsExternal.lean:357` keeps
`alloc.sync.Arc.get_mut` as an `axiom` on `model-wave2`. Becomes `fun _ _ => rfl` once
`FunsExternal.lean` installs `arcGetMutModel`. -/
def ArcGetMutIsModel : Prop :=
  ∀ {T : Type} (A : Type) (a : alloc.sync.Arc T),
    alloc.sync.Arc.get_mut A a = arcGetMutModel A a

/-- Per-site reply contract for one cursor entry (`host-interface.md:211`): `.exclusive` entries
obey `ArcReplyOK`; `.tailCapacity` and `.baseCapacity` entries are unconstrained. Once W3
regenerates `Host/Generated.lean` with the full 2b-8 site list and wildcard-free
`ResourceReplay.heapEffect`, the remaining site constructors carry their `Replays` contracts. -/
def ReplyContractOK (r : ReplyAt signature) : Prop :=
  match r with
  | ⟨.exclusive _, arg, val, _⟩ => ArcReplyOK arg val
  | _ => True

/-- Every reply in cursor `q` obeys its site contract (`host-interface.md:211`). -/
def CursorContractsOK (q : Cursor signature) : Prop :=
  ∀ r ∈ q, ReplyContractOK r

theorem CursorContractsOK.of_suffix {q₁ q₂ : Cursor signature}
    (h : CursorContractsOK (q₁ ++ q₂)) : CursorContractsOK q₂ := by
  intro r hr
  exact h r (List.mem_append_right q₁ hr)

/-- A generated body core transfers to its extracted `Kernel.Funs` source when every returning
execution under a contract-obeying cursor yields the exact `Kernel.Funs` return value (without
`Matches sourceCall` or `Factors.recover`). -/
def HasTransfer {α : Type} (core : Core signature α) (source : Result α) : Prop :=
  ∀ q out rest, core q = ok (out, rest) → CursorContractsOK q → source = ok out

/-- Prefix-consuming contract recovery for `verified_exclusive.arc_exclusive_mut`
(`verified_exclusive.rs:4-6`, `Arc::get_mut` followed by `expect`): a `none` reply fails at
`expect`, and a `some` reply obeys `ArcReplyOK`, matching `arcGetMutModel`. Composes directly
with `MBodyRecovers.ofBody` and `Body.mutual_recovers`. -/
theorem exclusiveBody_recoversOn (harc : ArcGetMutIsModel) (k : OpeningArc)
    (arc : alloc.sync.Arc k.Value) :
    RecoversOn ReplyContractOK (verified_exclusive.arc_exclusive_mut arc)
      (exclusiveBody k arc).implementation.core := by
  intro q out rest h
  obtain ⟨⟨r, mid⟩, h1, h2⟩ := bind_eq_ok h
  obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 h1
  obtain ⟨v, hv, heq⟩ := bind_eq_ok h2
  cases Result.ok_injective heq
  refine ⟨[⟨.exclusive k, arc, r, t⟩], rfl, fun hused => ?_⟩
  have hc : ArcReplyOK arc r := hused _ (List.mem_singleton_self _)
  obtain ⟨o, back⟩ := r
  unfold verified_exclusive.arc_exclusive_mut
  rw [harc]
  cases o with
  | none => simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv
  | some x =>
    obtain ⟨rfl, hback⟩ := hc.1 x rfl
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv
    simp [arcGetMutModel, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0]
    rw [← hv]
    congr 1
    funext y
    exact (hback y).symm

/-- Base transfer for `verified_exclusive.arc_exclusive_mut` under `CursorContractsOK`. -/
theorem exclusiveBody_transfer (harc : ArcGetMutIsModel) (k : OpeningArc)
    (arc : alloc.sync.Arc k.Value) :
    HasTransfer (exclusiveBody k arc).implementation.core
      (verified_exclusive.arc_exclusive_mut arc) := by
  intro q out rest h hq
  obtain ⟨used, rfl, hrec⟩ := exclusiveBody_recoversOn harc k arc q out rest h
  exact hrec (fun r hr => hq r (List.mem_append_left rest hr))

/-- Pure lifts transfer immediately. -/
theorem hasTransfer_lift {α : Type} (source : Result α) :
    HasTransfer (BodyImplementation.lift source).implementation.core source := by
  intro q out rest h _
  replace h := (Body.MatchesCore.lift source q out rest).1 h
  obtain ⟨v, hv, heq⟩ := bind_eq_ok h
  cases Result.ok_injective heq
  exact hv

/-- Sequential composition of transfers (backs the generator's bind induction). -/
theorem hasTransfer_bind {α β : Type} {first : Result α} {next : α → Result β}
    (f : BodyImplementation first) (g : ∀ a, BodyImplementation (next a))
    (hf : HasTransfer f.implementation.core first)
    (hg : ∀ a, HasTransfer (g a).implementation.core (next a)) :
    HasTransfer (f.bind g).implementation.core (first >>= next) := by
  intro q out rest h hq
  replace h := ((f.agrees.bind fun a => (g a).agrees) q out rest).1 h
  obtain ⟨⟨a, mid⟩, h1, h2⟩ := bind_eq_ok h
  obtain ⟨used, rfl, -⟩ := f.implementation.recovers _ a mid h1
  rw [hf _ a mid h1 hq, bind_tc_ok]
  exact hg a mid out rest h2 hq.of_suffix

/-- Loop induction for transfers (`BodyImplementation.iterate`). -/
theorem hasTransfer_iterate {S R : Type} {step : S → Result (Sum R S)}
    (round : ∀ s, BodyImplementation (step s)) (start : S) {original : Result R}
    (returns : ∀ out, original = ok out ↔ repeatSource step start = ok out)
    (hround : ∀ s, HasTransfer (round s).implementation.core (step s)) :
    HasTransfer (BodyImplementation.iterate round start returns).implementation.core original := by
  have key : ∀ s q out rest,
      repeatCore (fun s => (round s).implementation.core) s q = ok (out, rest) →
      CursorContractsOK q → repeatSource step s = ok out := by
    partial_induct repeatCore
    intro loop ih s q out rest h hq
    obtain ⟨⟨action, mid⟩, taken, h⟩ := bind_eq_ok h
    obtain ⟨used, rfl, -⟩ := (round s).implementation.recovers _ action mid taken
    have hs := hround s _ action mid taken hq
    cases action with
    | inl v =>
      cases Result.ok_injective h
      rw [repeatSource, hs, bind_ok]
    | inr next =>
      rw [repeatSource, hs, bind_ok]
      exact ih next mid out rest h hq.of_suffix
  intro q out rest h hq
  replace h := (Body.MatchesCore.iterate (fun s => (round s).agrees) start q out rest).1 h
  exact (returns out).2 (key start q out rest h hq)

/-- Prefix-consuming contract recovery (`RecoversOn ReplyContractOK`) implies `HasTransfer`. -/
theorem hasTransfer_of_recoversOn {α : Type} {core : Core signature α} {source : Result α}
    (h : RecoversOn ReplyContractOK source core) : HasTransfer core source := by
  intro q out rest hrun hq
  obtain ⟨used, rfl, hrec⟩ := h q out rest hrun
  exact hrec (fun r hr => hq r (List.mem_append_left rest hr))

/-- Mutual/general recursion transfer: if every member's local `MBody` recovers `target i x`
under `ReplyContractOK`, then `BodyImplementation.mutual members i₀ x₀` transfers to `target i₀ x₀`. -/
theorem hasTransfer_mutual {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)}
    (members : ∀ i (x : In i), MBodyImpl target (target i x))
    (hrec : ∀ i x, MBodyRecovers ReplyContractOK target (target i x) (members i x).body)
    (i₀ : I) (x₀ : In i₀) :
    HasTransfer (BodyImplementation.mutual members i₀ x₀).implementation.core (target i₀ x₀) :=
  hasTransfer_of_recoversOn (Body.mutual_recovers (fun i x => (members i x).body) hrec i₀ x₀)

/-- A body implementation transfers to the source it implements. -/
def Transfers {α : Type} {original : Result α} (b : BodyImplementation original) : Prop :=
  HasTransfer b.implementation.core original

/-- The casts `derive_host_body` inserts at a split keep a transfer once the two sources agree. -/
theorem Transfers.mpr {α : Type} {o o' : Result α} (e : o = o')
    (H : BodyImplementation o = BodyImplementation o') {b : BodyImplementation o'}
    (hb : Transfers b) : Transfers (H.mpr b) := by
  subst e
  exact hb

theorem Transfers.lift {α : Type} (source : Result α) :
    Transfers (BodyImplementation.lift source) :=
  hasTransfer_lift source

theorem Transfers.bind {α β : Type} {first : Result α} {next : α → Result β}
    {f : BodyImplementation first} {g : ∀ a, BodyImplementation (next a)}
    (hf : Transfers f) (hg : ∀ a, Transfers (g a)) : Transfers (f.bind g) :=
  hasTransfer_bind f g hf hg

theorem Transfers.exclusive (harc : ArcGetMutIsModel) (k : OpeningArc)
    (arc : alloc.sync.Arc k.Value) : Transfers (exclusiveBody k arc) :=
  exclusiveBody_transfer harc k arc

/-- A `match` on a sum, as `derive_host_body` compiles it, transfers when each case does. -/
theorem Transfers.sum_cases {A B α : Type} {o : Result α} (x : A ⊕ B)
    (l : ∀ val, x = .inl val → BodyImplementation o) (r : ∀ val, x = .inr val → BodyImplementation o)
    (hl : ∀ val h, Transfers (l val h)) (hr : ∀ val h, Transfers (r val h)) :
    Transfers (Sum.casesOn (motive := fun t => x = t → BodyImplementation o) x l r rfl) := by
  cases x with
  | inl val => exact hl val rfl
  | inr val => exact hr val rfl

/-- One step of a transfer proof over a derived body: a lift, an `.exclusive` site, a known callee
(`closing`), a bind, a split's cast (whose source equation `using` proves), a sum match, or a split. -/
syntax "transfer_step " term (" using " tacticSeq)? (" closing " tacticSeq)? : tactic

macro_rules
  | `(tactic| transfer_step $harc $[using $t]? $[closing $c]?) => do
    let mut alts : Array (Lean.TSyntax `tactic) := #[]
    alts := alts.push (← `(tactic| exact Transfers.lift _))
    alts := alts.push (← `(tactic| exact Transfers.exclusive $harc _ _))
    if let some c := c then alts := alts.push (← `(tactic| ($c)))
    alts := alts.push (← `(tactic| refine Transfers.bind ?_ (fun _ => ?_)))
    if let some t := t then alts := alts.push (← `(tactic| refine Transfers.mpr (by $t) _ ?_))
    alts := alts.push (← `(tactic|
      (refine Transfers.sum_cases _ _ _ (fun _ h => ?_) (fun _ h => ?_) <;> subst h <;> dsimp only)))
    alts := alts.push (← `(tactic| split))
    `(tactic| first $[| $alts:tactic]*)

/-- Pure `.exclusive`-only callers already wired in `Host/Generated.lean`
(`verified_exclusive.arc_exclusive_mut` via `exclusiveBody .levelInterner`). -/
theorem levelInsertBody_transfer (harc : ArcGetMutIsModel)
    (self : verified_interner.Interner level_ast.Univ Std.U32) (key : level_ast.Univ)
    (val : Std.U32) :
    HasTransfer (levelInsertBody self key val).implementation.core
      (verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash
        level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
        level_ast.Univ.Insts.CoreCloneClone self key val) := by
  change Transfers (levelInsertBody self key val)
  unfold levelInsertBody
  simp only [id]
  repeat transfer_step harc using simp_all [verified_interner.Interner.insert]

theorem levelInternBody_transfer (harc : ArcGetMutIsModel)
    (levels : verified_arena.Arena level_ast.Univ)
    (map : verified_interner.Interner level_ast.Univ Std.U32)
    (u : level_ast.Univ) :
    HasTransfer (levelInternBody levels map u).implementation.core
      (verified_level_store.intern levels map u) := by
  change Transfers (levelInternBody levels map u)
  unfold levelInternBody
  simp only [id]
  repeat transfer_step harc using simp_all closing exact levelInsertBody_transfer harc _ _ _

theorem universeLevelBody_transfer (harc : ArcGetMutIsModel)
    (self : term.Universes) (u : level_ast.Univ) :
    HasTransfer (universeLevelBody self u).implementation.core
      (term.Universes.level self u) := by
  change Transfers (universeLevelBody self u)
  unfold universeLevelBody
  simp only [id]
  repeat transfer_step harc closing exact levelInternBody_transfer harc _ _ _

theorem universeDefaultBody_transfer (harc : ArcGetMutIsModel) :
    HasTransfer universeDefaultBody.implementation.core
      term.Universes.Insts.CoreDefaultDefault.default := by
  change Transfers (universeDefaultBody)
  unfold universeDefaultBody
  simp only [id]
  repeat transfer_step harc closing exact universeLevelBody_transfer harc _ _

theorem termsDefaultBody_transfer (harc : ArcGetMutIsModel) :
    HasTransfer termsDefaultBody.implementation.core
      term.Terms.Insts.CoreDefaultDefault.default := by
  change Transfers (termsDefaultBody)
  unfold termsDefaultBody
  simp only [id]
  repeat transfer_step harc closing exact universeDefaultBody_transfer harc

theorem termsNewBody_transfer (harc : ArcGetMutIsModel) :
    HasTransfer termsNewBody.implementation.core term.Terms.new := by
  change Transfers (termsNewBody)
  unfold termsNewBody
  simp only [id]
  repeat transfer_step harc closing exact termsDefaultBody_transfer harc

theorem storeDefaultBody_transfer (harc : ArcGetMutIsModel) :
    HasTransfer storeDefaultBody.implementation.core
      nbe.Store.Insts.CoreDefaultDefault.default := by
  change Transfers (storeDefaultBody)
  unfold storeDefaultBody
  simp only [id]
  repeat transfer_step harc closing exact universeDefaultBody_transfer harc

theorem inputNewBody_transfer (harc : ArcGetMutIsModel)
    (threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner) :
    HasTransfer (inputNewBody threads).implementation.core
      (parse.Input.new threads) := by
  change Transfers (inputNewBody threads)
  unfold inputNewBody
  simp only [id]
  repeat transfer_step harc closing first | exact termsNewBody_transfer harc | exact storeDefaultBody_transfer harc

end Leap.Host.Transfer
