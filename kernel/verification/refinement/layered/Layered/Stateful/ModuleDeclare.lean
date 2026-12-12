import Layered.Stateful.ModuleImport

/-! # Declaration simulation for inputs with module views -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Sim Layered.Session Layered.Check Layered.Terms
open Leap.Host.Transfer (ArcReplyOK)

namespace Layered.Stateful

private theorem lowered_mutual_members {s : parse.Input}
    {defs : List declaration.MutualDefinition} {built : List (env.Decl × U32)}
    {values : List Model.MutualDef} {u p : Bool}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (len : built.length = values.length)
    (lowered : List.Forall₂ (fun d q => MutualRow s u p d q.1 q.2) defs (built.zip values)) :
    ∀ q ∈ built, PackedDeclOK s q.1 ∧ ∃ hints, q.1.kind = .Definition q.2 hints := by
  have nameBound {key nm} (denoted : DenotesName s key nm) : key.val < arenaLen s.env.names := by
    rw [keys.tables.2.2.1]
    cases denoted <;> exact keys.tables.2.1.some_lt ‹_›
  have termBound {key tm} (denoted : DenotesTerm s key tm) : key.val < termLen s.t.scope := by
    cases denoted <;> exact termCell_some_lt terms.store.terms.store.packed ‹_›
  intro q present
  obtain ⟨i, bounded, atQ⟩ := List.mem_iff_getElem.mp present
  have valueBound : i < values.length := len ▸ bounded
  let value := values[i]'valueBound
  have member : (q, value) ∈ built.zip values := by
    refine List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip, lt_min_iff]; exact ⟨bounded, valueBound⟩, ?_⟩
    rw [List.getElem_zip, atQ]
  obtain ⟨raw, _, _, denoted, kind, _, _, _, _⟩ := Model.forall₂_mem_right lowered member
  have valueDenoted : DenotesTerm s q.2 value.value := by
    have denKind := denoted.kind
    rw [kind] at denKind
    exact denKind.1
  refine ⟨⟨⟨nameBound denoted.name, ?_, by rw [kind]; trivial⟩,
    ⟨termBound denoted.type, by rw [kind]; exact termBound valueDenoted⟩,
    fun _ eq => by rw [kind] at eq; cases eq⟩, raw.hints, kind⟩
  intro key found
  obtain ⟨_, _, denoted⟩ := Model.forall₂_mem_left denoted.params found
  exact nameBound denoted

private theorem mutual_declaration_reply_refusal {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {safety : declaration.Safety}
    {err : error_ast.Error error.Diagnostic}
    (rep : RepM s k g ctr)
    (fresh : declaration.identical.Input.identical_redeclaration s (.MutualDefinitions defs safety) =
      .ok (.Ok false))
    (call : declareReply reply s (.MutualDefinitions defs safety) = .ok (.Err err, out)) :
    ∃ k' g', ArenasExtend s out ∧
      (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
      (k'.failed = false → k' = k ∧ RepM out k' g' ctr) ∧
      (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed out k' g' ctr) := by
  rcases declareReplyStages call with ⟨_, _, rfl⟩ | ⟨_, _, _, _, verdict, body,
    published, _, _, _, _, dispatched, registered, finish⟩
  · exact unchangedDeclareRefusal rep (.inl rfl)
  obtain ⟨verdictEq, returned⟩ := transaction_result_eq finish
  rw [← verdictEq] at dispatched registered returned
  have publishEq : published = body.2.2.1 := by
    simpa only [declareSucceeded, Bool.false_eq_true, false_and, ↓reduceIte] using registered
  rw [publishEq] at returned
  rcases declare_and_then_reply_cases dispatched with ⟨_, _, kept⟩ | inner
  · exact unchangedDeclareRefusal rep (.inr (by rw [returned, kept]; rfl))
  simp only [declareInnerReply, fresh, bind_ok, Bool.false_eq_true, ↓reduceIte] at inner
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases mutual_build_decls arenas inner with ⟨kept, _⟩ | ⟨built, values, u, p, _, _, _, _, len, lowered, install⟩
  · exact unchangedDeclareRefusal rep (.inr (by rw [returned, kept]; rfl))
  have members := lowered_mutual_members arenas.keys arenas.terms len lowered
  obtain ⟨g', grows, failed⟩ := mutual_definitions_refused_repM rep
    (fun p mem => (members p mem).1) (fun p mem => (members p mem).2) install
  rw [returned]
  exact ⟨{ k with failed := true }, g', grows,
    ⟨.mutualDefs [] (safetyOfRaw safety), .declareRefused⟩,
    fun impossible => Bool.noConfusion impossible, fun _ => ⟨rfl, failed⟩⟩

/-- Lifted body-level `declareReply` simulation under `RepM`:
- on `.Ok ()`, steps `KM.Step.declareIdentical`, `declareNow`, or `declareDeferred` (establishing
  `Model.DeclareViewOK` against `k.view` and recording `owner := k.view.map (·.module)` in
  `views.owners` and `views.installed_blocks`), preserving `RepM` and `QuotEqNameM6` (which allows
  copy-named quotients and `IsEqName` equality resolution on an import root, while keeping exact
  `` `Eq `` on non-root inputs);
- on `.Err _`, handles both normal `transaction_result` refusal (`KM.Step.declareRefused` →
  `RepMFailed`) and import-root `root_declaration` early refusal (`KM.Step.sessionRefusedBefore`
  leaving `s'` unpoisoned and `RepM s' k g ctr` intact). -/
theorem declare_repM_body_sim {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hquot : QuotEqNameM6 k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧
          EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) := by
  rcases declareReplyDispatch hcall with ⟨_, rfl, refused⟩ | ⟨rfl, identical⟩ | fresh
  · obtain ⟨k', g', growth, stepped, live, failed⟩ := unchangedDeclareRefusal (blake3 := blake3) hrep refused
    exact ⟨k', g', growth, (fun impossible => by cases impossible), fun _ _ => ⟨stepped, live, failed⟩⟩
  · obtain ⟨d, decoded, stepped, growth, route, post⟩ := declare_identical_repM_sim hrep hcall identical
    exact ⟨k, g, growth, fun _ => ⟨d, decoded, hquot, route, stepped, post⟩, fun _ impossible => by cases impossible⟩
  · by_cases flagged : FlaggedSingle raw
    · cases r with
      | Err err =>
        obtain ⟨k', g', growth, stepped, live, failed⟩ :=
          declare_reply_refusal_of_spOnly (blake3 := blake3) hrep
            (fun _ => flagged_declaration_inner_refusal
              ⟨hrep.packed.keys.keys, hrep.packed.terms.phys, hrep.packed.termNames⟩ flagged fresh) hcall
        exact ⟨k', g', growth, (fun impossible => by cases impossible), fun _ _ => ⟨stepped, live, failed⟩⟩
      | Ok answer =>
        cases answer
        obtain ⟨k', g', d, denotes, stepped, growth, quot, routes, post⟩ :=
          flagged_declaration_reply_success hrep hinv hquot flagged fresh hcall
        exact ⟨k', g', growth, fun _ => ⟨d, denotes, quot, routes, stepped, post⟩,
          fun _ impossible => by cases impossible⟩
    · by_cases mutualDecl : ∃ defs safety, raw = .MutualDefinitions defs safety
      · obtain ⟨defs, safety, rfl⟩ := mutualDecl
        cases r with
        | Err err =>
          obtain ⟨k', g', growth, stepped, live, failed⟩ :=
            mutual_declaration_reply_refusal (blake3 := blake3) hrep fresh hcall
          exact ⟨k', g', growth, (fun impossible => by cases impossible), fun _ _ => ⟨stepped, live, failed⟩⟩
        | Ok u =>
          cases u
          cases safety with
          | Safe =>
            obtain ⟨_, impossible, _⟩ := safe_mutual_declaration_reply_refusal fresh hcall
            cases impossible
          | Unsafe | Partial => sorry
      · sorry


/-- Source-level corollary of `declare_repM_body_sim` at `deviceReply`. -/
theorem declare_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hquot : QuotEqNameM6 k)
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧
          EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) :=
  declare_repM_body_sim hrep hinv hquot deviceReply_arcReplyOK
    (by rw [declare_eq_deviceReply]; exact hcall)

end Layered.Stateful
