import Layered.Stateful.ModuleImport
import Layered.Check.QuotientIndFamily
import Layered.Stateful.BlockFootprint
import Layered.Stateful.CheckedBlock

/-! # Declaration simulation for inputs with module views -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Sim Layered.Session Layered.Check Layered.Check.ModuleCodec Layered.Terms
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

private theorem packed_quotient_row {s : parse.Input} {d : env.Decl} {sig : Model.Signature}
    {tag : String} (arenas : DenotationArenasOK s) (denoted : DenotesSig s d sig)
    (kind : d.kind = .Quot tag)
    (validTag : (quotKindOfStr? tag).isSome) :
    PackedDeclOK s d := by
  have nameBound {key nm} (denoted : DenotesName s key nm) : key.val < arenaLen s.env.names := by
    rw [arenas.keys.tables.2.2.1]
    cases denoted <;> exact arenas.keys.tables.2.1.some_lt ‹_›
  have termBound {key tm} (read : DenotesTerm s key tm) : key.val < termLen s.t.scope := by
    cases read <;> exact termCell_some_lt arenas.terms.store.terms.store.packed ‹_›
  refine ⟨⟨nameBound denoted.1, ?_, by rw [kind]; trivial⟩, ⟨termBound denoted.2.2, by rw [kind]; trivial⟩, ?_⟩
  · intro key found
    obtain ⟨_, _, decoded⟩ := Model.forall₂_mem_left denoted.2.1 found
    exact nameBound decoded
  · intro text eq
    rw [kind] at eq
    cases eq
    exact validTag

private theorem quotient_declaration_inner_stages
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {raw : declaration.Signature} {qk : declaration.QuotientKind} {r : DeclareVerdict}
    (arenas : DenotationArenasOK s)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (call : declareInnerReply reply s (.Quotient raw qk) = .ok (r, out)) :
    (∃ err, r = .Err err ∧ out = s) ∨
    ∃ (d : env.Decl) (sig : Model.Signature) (spelling : Str) (tag : String) (checked : parse.Input),
      DenotesDeclSig s raw sig ∧ DenotesSig s d sig ∧ d.params.val.Nodup ∧
      d.name = raw.name ∧ d.kind = .Quot tag ∧ d.unsafe_ = false ∧ d.«partial» = false ∧ d.identity = none ∧
      declaration.QuotientKind.as_str qk = .ok spelling ∧
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str spelling = .ok tag ∧
      quotient.declare s d spelling = .ok (r, checked) ∧
      (out = match r with | .Ok _ => { checked with count := out.count } | .Err _ => checked) := by
  simp only [declareInnerReply, fresh, bind_ok, Bool.false_eq_true, ↓reduceIte] at call
  obtain ⟨spelling, spelled, call⟩ := bind_eq_ok call
  obtain ⟨tag, tagCall, call⟩ := bind_eq_ok call
  obtain ⟨lowered, loweredCall, call⟩ := bind_eq_ok call
  cases lowered with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inl ⟨err, rfl, rfl⟩
  | Ok d =>
    obtain ⟨⟨result, checked⟩, ran, call⟩ := bind_eq_ok call
    obtain ⟨sig, rawDenoted, denoted, nd, kind, u, p, id⟩ := into_decl_denotes_of_arenas arenas loweredCall
    have same := DenotesName.inj arenas.keys denoted.1 rawDenoted.1
    unfold parse.Input.finish_package at call
    cases result with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact .inr ⟨d, sig, spelling, tag, checked, rawDenoted, denoted, nd, same,
        kind, u, p, id, spelled, tagCall, ran, by simp⟩
    | Ok done =>
      cases done
      simp only [lift, bind_ok] at call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact .inr ⟨d, sig, spelling, tag, checked, rawDenoted, denoted, nd, same,
        kind, u, p, id, spelled, tagCall, ran, by simp⟩

private theorem packed_quotient_name_hit {s : parse.Input} {text : String} {nm : Model.Name} {key : U32}
    (keys : NameKeysOK s.env)
    (plain : plainNameB nm = true)
    (short : text.length ≤ 1000)
    (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
    (chars : text.toList.map Char.toNat = joinBytes nm)
    (hit : nameGet s.env (toStr text) = .ok (some key)) : DenotesName s key nm := by
  obtain ⟨plain, nonempty⟩ := plainName_of plain
  have display := keys.tables.2.2.2.2.2.1 _ _ hit
  have each : ∀ c ∈ text.toList, c.toNat < 128 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  exact display_denotes keys.tables plain nonempty display ((toStr_ascii (lit_fits _ short) each).trans chars)

private theorem packed_str_name_rep {s : parse.Input} {env' : env.Environment}
    {rows : U32 → Option env.Decl} {pre key : U32} {nm : Model.Name} {text : Str} {part : String}
    (packed : RepPacked s rows) (parent : DenotesName s pre nm) (utf : strToUTF8? text = some part)
    (call : s.env.str_name pre text = .ok (key, env')) :
    ArenasExtend s { s with env := env' } ∧ RepPacked { s with env := env' } rows ∧
      DenotesName { s with env := env' } key (.str nm part) := by
  obtain ⟨grows, new⟩ := RegisterInstalledProof.str_name_packed packed ⟨part, utf⟩ call
  have preIn : pre.val < arenaLen s.env.names := by
    rw [packed.keys.keys.tables.2.2.1]
    cases parent <;> exact packed.keys.keys.tables.2.1.some_lt ‹_›
  obtain ⟨_, _, _, atKey, _, _⟩ := str_name_keys packed.keys.keys packed.compactNone preIn ⟨part, utf⟩ call
  exact ⟨grows, new, .str atKey utf (parent.mono grows)⟩

private theorem quotient_builtin_name {s : parse.Input} {env' : env.Environment} {key : U32}
    {rows : U32 → Option env.Decl} {text : String} {nm : Model.Name}
    (packed : RepPacked s rows)
    (literal : (text = "Eq" ∧ nm = `Eq) ∨ (text = "Quot" ∧ nm = `Quot) ∨
      (text = "Quot.mk" ∧ nm = `Quot.mk))
    (call : s.env.name (toStr text) = .ok (key, env')) :
    DecoderNameSteps s.env env' ∧ DenotesName { s with env := env' } key nm := by
  unfold env.Environment.name at call
  simp only [lift, bind_ok] at call
  change (do
    let answer ← nameGet s.env (toStr text)
    match answer with
    | none => do
      let bytes ← core.str.Str.as_bytes (toStr text)
      env.Environment.name_loop (toStr text) s.env bytes 0#u32 0#usize 0#usize
    | some key => Result.ok (key, s.env)) = _ at call
  obtain ⟨hit, lookup, call⟩ := bind_eq_ok call
  cases hit with
  | some present =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    refine ⟨.refl _, ?_⟩
    rcases literal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact packed_quotient_name_hit packed.keys.keys (by decide) (by decide) (by decide) rfl lookup
  | none =>
    obtain ⟨bytes, asBytes, call⟩ := bind_eq_ok call
    simp only [core.str.Str.as_bytes] at asBytes
    cases Result.ok_injective asBytes
    have root : DenotesName s 0#u32 .anonymous := .root packed.keys.keys.tables.2.2.2.1
    have plain (short : text.length ≤ 1000) (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
        (noDots : (text.toList.map Char.toNat).all (fun n => decide (n ≠ 46)) = true)
        (nonempty : text.length > 0) (named : nm = .str .anonymous text) :
        DecoderNameSteps s.env env' ∧ DenotesName { s with env := env' } key nm := by
      have interned := quotient_plain_name_loop short ascii noDots nonempty call
      have utf := quotient_ascii_decode short ascii
      exact ⟨.str (.refl _) (.decoded utf) interned, named.symm ▸ (packed_str_name_rep packed root utf interned).2.2⟩
    rcases literal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact plain (by decide) (by decide) (by decide) (by decide) rfl
    · exact plain (by decide) (by decide) (by decide) (by decide) rfl
    · obtain ⟨parent, middle, quot, mk⟩ := quotient_mk_name_loop call
      have uq := quotient_ascii_decode (s := "Quot") (by decide) (by decide)
      have um := quotient_ascii_decode (s := "mk") (by decide) (by decide)
      obtain ⟨_, prepared, denoted⟩ := packed_str_name_rep packed root uq quot
      exact ⟨.str (.str (.refl _) (.decoded uq) quot) (.decoded um) mk,
        (packed_str_name_rep prepared denoted um mk).2.2⟩

set_option maxHeartbeats 2500000 in
-- Unfolding validation reduces the generated dispatch over all builtin names.
private theorem builtins_validate_quotient_terms {t out : term.Terms}
    {ev : env.Environment} {d : env.Decl} {kind : String} {res : DeclareVerdict}
    (kindEq : d.kind = .Quot kind)
    (call : builtins.validate t ev synthetic.Context.LIVE d = .ok (res, out)) : out = t := by
  unfold builtins.validate at call
  simp only [kindEq] at call
  unwind call
  all_goals cases Result.ok_injective call; rfl

private inductive QuotientNameTrace (s : parse.Input) (key0 : U32) : parse.Input → List U32 → Prop
  | start : QuotientNameTrace s key0 s (List.singleton key0)
  | display {before after : parse.Input} {keys : List U32} {display : U32} :
      QuotientNameTrace s key0 before keys →
      parse.views.Input.display_name before key0 = .ok (display, after) →
      QuotientNameTrace s key0 after keys
  | prerequisite {before after : parse.Input} {keys : List U32} {text : Str} {key : U32} :
      QuotientNameTrace s key0 before keys →
      (text = toStr "Quot" ∨ text = toStr "Quot.mk" ∨ text = toStr "Eq") →
      quotient.prerequisite before text = .ok (key, after) →
      QuotientNameTrace s key0 after (key :: keys)

private inductive QuotientRefusalTrace (s : parse.Input) (d : env.Decl) (tag : Str) :
    parse.Input → Prop
  | names {out : parse.Input} {keys : List U32} :
      QuotientNameTrace s d.name out keys → QuotientRefusalTrace s d tag out
  | checked {atNames out : parse.Input} {keys : List U32} {q mk eq : U32} {res : DeclareVerdict} :
      QuotientNameTrace s d.name atNames keys →
      q ∈ keys → mk ∈ keys → eq ∈ keys →
      quotient.check_primitive atNames d tag q mk (.some eq) = .ok (res, out) →
      QuotientRefusalTrace s d tag out

set_option maxHeartbeats 1500000 in
-- Normalize the generated quotient branches through the insertion call.
private theorem quotient_declare_refusal_trace {s out : parse.Input}
    {d : env.Decl} {tag : Str} {kind : String} {err : error_ast.Error error.Diagnostic}
    (kindEq : d.kind = .Quot kind)
    (call : quotient.declare s d tag = .ok (.Err err, out)) :
    QuotientRefusalTrace s d tag out := by
  unfold quotient.declare at call
  obtain ⟨closed, _, call⟩ := bind_eq_ok call
  cases closed with
  | Err _ =>
    cases Result.ok_injective call
    exact .names .start
  | Ok _ =>
  obtain ⟨primitive, _, call⟩ := bind_eq_ok call
  cases primitive with
  | Err _ =>
    cases Result.ok_injective call
    exact .names .start
  | Ok spelling =>
  simp only [parse.Input.is_root, bind_ok] at call
  obtain ⟨⟨first, display⟩, shown, call⟩ := bind_eq_ok call
  have displayTrace : QuotientNameTrace s d.name first (List.singleton d.name) := by
    unwind shown
    · cases Result.ok_injective shown
      exact .display .start (by assumption)
    · cases Result.ok_injective shown
      exact .start
  simp only [env.Environment.impl.names, bind_ok, lift, alloc.sync.Arc.as_ref] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok, bind_ok] at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact .names displayTrace
  · obtain ⟨⟨selected, quot⟩, choose, call⟩ := bind_eq_ok call
    have chosen : ∃ keys, QuotientNameTrace s d.name selected keys ∧ quot ∈ keys := by
      by_cases ty : tag = toStr "type"
      · simp [ty] at choose
        obtain ⟨rfl, rfl⟩ := choose
        exact ⟨_, displayTrace, List.mem_singleton_self _⟩
      · simp [ty] at choose
        obtain ⟨⟨_, _⟩, take, choose⟩ := bind_eq_ok choose
        cases Result.ok_injective choose
        exact ⟨_, .prerequisite displayTrace (.inl rfl) take, List.mem_cons_self⟩
    obtain ⟨keys, namesTrace, family⟩ := chosen
    obtain ⟨⟨mk, atMk⟩, nameMk, call⟩ := bind_eq_ok call
    have mkTrace := namesTrace.prerequisite (.inr (.inl rfl)) nameMk
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    cases stage with
    | inr rejected =>
      cases Result.ok_injective call
      unwind gate
      all_goals cases Result.ok_injective gate <;> exact .names mkTrace
    | inl proceed =>
    have same : proceed = atMk := by
      unwind gate
      all_goals cases Result.ok_injective gate <;> rfl
    subst proceed
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    cases stage with
    | inr rejected =>
      cases Result.ok_injective call
      unwind gate
      all_goals cases Result.ok_injective gate <;> exact .names mkTrace
    | inl _ =>
    obtain ⟨⟨eq, atEq⟩, nameEq, call⟩ := bind_eq_ok call
    have named := mkTrace.prerequisite (.inr (.inr rfl)) nameEq
    obtain ⟨eqVisible, _, call⟩ := bind_eq_ok call
    cases eqVisible with
    | Err _ =>
      cases Result.ok_injective call
      exact .names named
    | Ok _ =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    cases stage with
    | inr rejected =>
      cases Result.ok_injective call
      unwind gate
      all_goals cases Result.ok_injective gate <;> exact .names named
    | inl _ =>
    obtain ⟨⟨result, checked⟩, primitiveCheck, call⟩ := bind_eq_ok call
    have checkedTrace : QuotientRefusalTrace s d tag checked :=
      .checked named (.tail _ (.tail _ family)) (.tail _ List.mem_cons_self) List.mem_cons_self primitiveCheck
    cases result with
    | Err _ =>
      cases Result.ok_injective call
      exact checkedTrace
    | Ok _ =>
    simp only [quotient.member_rule, bind_ok, ↓reduceIte] at call
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    cases stage with
    | inr rejected =>
      cases Result.ok_injective call
      unwind gate
      all_goals cases Result.ok_injective gate <;> exact checkedTrace
    | inl ready =>
    have same : ready = checked := by
      unwind gate
      all_goals cases Result.ok_injective gate <;> rfl
    subst ready
    obtain ⟨⟨valid, terms⟩, validate, call⟩ := bind_eq_ok call
    rw [builtins_validate_quotient_terms kindEq validate] at call
    cases valid with
    | Err _ =>
      cases Result.ok_injective call
      exact checkedTrace
    | Ok _ =>
      change checked.insert_decl d = .ok (.Err err, out) at call
      exact (insert_decl_refused call) ▸ checkedTrace

private theorem quotient_prerequisite_repM {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {text : Str} {key : U32}
    (rep : RepM s k g ctr)
    (literal : text = toStr "Quot" ∨ text = toStr "Quot.mk" ∨ text = toStr "Eq")
    (call : quotient.prerequisite s text = .ok (key, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ key.val < arenaLen s'.env.names := by
  unfold quotient.prerequisite at call
  obtain ⟨⟨display, e⟩, interned, call⟩ := bind_eq_ok call
  let next : parse.Input := { s with env := e }
  have decoded : ∃ nm, DecoderNameSteps s.env e ∧ DenotesName next display nm := by
    rcases literal with rfl | rfl | rfl
    · exact ⟨`Quot, quotient_builtin_name rep.packed (.inr (.inl ⟨rfl, rfl⟩)) interned⟩
    · exact ⟨`Quot.mk, quotient_builtin_name rep.packed (.inr (.inr ⟨rfl, rfl⟩)) interned⟩
    · exact ⟨`Eq, quotient_builtin_name rep.packed (.inl ⟨rfl, rfl⟩) interned⟩
  obtain ⟨_, steps, denoted⟩ := decoded
  have ⟨nextRep, growth⟩ :=
    DisplayNameProof.repM_decoder_names_step (s' := next) (k := k) (g := g) (ctr := ctr)
      (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep)
      rfl steps (name_kept interned)
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at nextRep
  have denotedBound : display.val < arenaLen next.env.names := by
    rw [nextRep.packed.keys.keys.tables.2.2.1]
    cases denoted <;> exact nextRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  simp only [parse.Input.is_root, bind_ok] at call
  split at call
  · obtain ⟨_, routed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have mode : if k.failed then RepMFailed next k g ctr else RepM next k g ctr := by
      simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using nextRep
    exact ⟨nextRep, growth, (view_queries_repM_sim mode).1 _ _ routed denotedBound⟩
  · cases Result.ok_injective call
    exact ⟨nextRep, growth, denotedBound⟩

private theorem quotient_name_trace_repM {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {key : U32} {keys : List U32}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (bounded : key.val < arenaLen s.env.names)
    (trace : QuotientNameTrace s key s' keys) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ ∀ h ∈ keys, h.val < arenaLen s'.env.names := by
  have namesGrow {a b : parse.Input} (ra : RepPacked a g.rows) (rb : RepPacked b g.rows)
      (grow : ArenasExtend a b) : arenaLen a.env.names ≤ arenaLen b.env.names := by
    have le := grow.2.1.1.length_le
    rwa [arenaVals_length ra.keys.keys.tables.1, arenaVals_length rb.keys.keys.tables.1] at le
  induction trace with
  | start =>
    exact ⟨rep, .refl _, fun h mem => by simpa only [List.mem_singleton.mp mem] using bounded⟩
  | display _ call ih =>
    obtain ⟨before, prior, bounds⟩ := ih
    obtain ⟨after, grow⟩ := display_name_repM_sim
      (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using before) inv call
    simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at after
    exact ⟨after, prior.trans grow, fun h mem => (bounds h mem).trans_le (namesGrow before.packed after.packed grow)⟩
  | prerequisite _ literal call ih =>
    obtain ⟨before, prior, bounds⟩ := ih
    obtain ⟨after, grow, newBound⟩ := quotient_prerequisite_repM before literal call
    refine ⟨after, prior.trans grow, fun h mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact newBound
    · exact (bounds h mem).trans_le (namesGrow before.packed after.packed grow)

private theorem lowered_quotient_tag {qk : declaration.QuotientKind} {spelling : Str} {tag : String}
    (spelled : declaration.QuotientKind.as_str qk = .ok spelling)
    (converted : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str spelling = .ok tag) :
    quotKindOfStr? tag = some (quotKindOfRaw qk) := by
  cases qk <;> cases Result.ok_injective spelled
  all_goals
    change StdModel.stringOfStr (toStr _) = .ok tag at converted
    rw [stringOfStr_toStr (lit_fits _ (by decide)) converted]
    rfl


private theorem quotient_declaration_reply_refusal {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Signature} {qk : declaration.QuotientKind} {err : error_ast.Error error.Diagnostic}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (call : declareReply reply s (.Quotient raw qk) = .ok (.Err err, out)) :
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
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases quotient_declaration_inner_stages arenas fresh inner with ⟨_, _, kept⟩ |
    ⟨row, sig, spelling, tag, checked, _, denoted, _, _, kind, _, _, _, spelled, converted, run, shape⟩
  · exact unchangedDeclareRefusal rep (.inr (by rw [returned, kept]; rfl))
  have valid : (quotKindOfStr? tag).isSome := by rw [lowered_quotient_tag spelled converted]; rfl
  have startBound := (packed_quotient_row arenas denoted kind valid).names.1
  change body.2.2.1 = checked at shape
  rw [returned, shape]
  cases quotient_declare_refusal_trace kind run with
  | names trace =>
    obtain ⟨after, grow, _⟩ := quotient_name_trace_repM rep inv startBound trace
    obtain ⟨k', g', finalGrow, step, live, failed⟩ :=
      unchangedDeclareRefusal (blake3 := blake3) after (.inr rfl)
    exact ⟨k', g', grow.trans finalGrow, step, live, failed⟩
  | checked trace qMem mkMem eqMem primitive =>
    obtain ⟨before, grow, bounds⟩ := quotient_name_trace_repM rep inv startBound trace
    have rowOK := packed_quotient_row
      ⟨before.packed.keys.keys, before.packed.terms.phys, before.packed.termNames⟩
      (denoted.mono grow) kind valid
    obtain ⟨checkGrow, failed⟩ := quotient_primitive_poisoned_repM before rowOK
      (bounds _ qMem) (bounds _ mkMem) (bounds _ eqMem) primitive
    exact ⟨{ k with failed := true }, g, grow.trans checkGrow,
      ⟨.quotient sig (quotKindOfRaw qk), .declareRefused⟩,
      fun impossible => Bool.noConfusion impossible, fun _ => ⟨rfl, failed⟩⟩

private theorem quotient_prerequisite_exact {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {text : String} {nm : Model.Name} {key : U32}
    (rep : RepM s k g ctr) (root : s.root = false)
    (literal : (text = "Eq" ∧ nm = `Eq) ∨ (text = "Quot" ∧ nm = `Quot) ∨
      (text = "Quot.mk" ∧ nm = `Quot.mk))
    (call : quotient.prerequisite s (toStr text) = .ok (key, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ DenotesName s' key nm ∧
      s' = { s with env := s'.env } ∧ DeclsKept s.env s'.env := by
  obtain ⟨env', named, rfl⟩ := quotient_prerequisite_nonroot root call
  obtain ⟨steps, meaning⟩ := quotient_builtin_name rep.packed literal named
  have mode : if k.failed then RepMFailed s k g ctr else RepM s k g ctr := by
    simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep
  obtain ⟨next, grow⟩ :=
    DisplayNameProof.repM_decoder_names_step (s' := { s with env := env' }) mode rfl steps (name_kept named)
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at next
  exact ⟨next, grow, meaning, rfl, name_kept named⟩

private theorem type_name_from_display {s : parse.Input} {d : env.Decl} {sig : Model.Signature}
    {spelling : Str}
    (keys : NameKeysOK s.env) (denoted : DenotesSig s d sig)
    (prim : quotient.primitive_name (toStr "type") = .ok (.Ok spelling))
    (read : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names (UScalar.cast .Usize d.name) = .ok spelling) :
    sig.name = `Quot := by
  have text : spelling = toStr "Quot" := by
    unfold quotient.primitive_name at prim
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, decide_true, ↓reduceIte] at prim
    exact (core.result.Result.Ok.inj (Result.ok_injective prim)).symm
  have atCell := arenaCell_of_index read
  rw [cast_usize_val, text] at atCell
  have spelled : DenotesName s d.name `Quot :=
    quotient_display_denotes keys.tables .type atCell
  exact denoted.1.functional spelled

/-- A non-root quotient type uses the exact builtin names. The primitive check establishes its schema
and adds only term cells before the final declaration-table insertion. -/
private theorem quotient_type_checked_nonroot {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d : env.Decl} {sig : Model.Signature}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (root : s.root = false)
    (denoted : DenotesSig s d sig) (kind : d.kind = .Quot "type")
    (call : quotient.declare s d (toStr "type") = .ok (.Ok (), out)) :
    ∃ checked, RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesSig checked d sig ∧ sig.name = `Quot ∧
      TermClosed checked.t d.ty ∧ sig.params.length = 1 ∧
      Model.HasCanonicalEqAt `Eq (Model.logical k.toK.entries) ∧ Model.Visible k `Eq ∧
      sig.type = Model.canonicalQuotTypeAt .type `Quot `Quot.mk `Eq sig.params ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨spelling, shown, first, quot, selected, mk, atMk, eq, atEq, ctor, checked, t,
    closed, primName, displayed, text, family, nameMk, _, _, nameEq, visibleEq, _, _, primitive,
    _, validate, insert⟩ := quotient_declare_calls call
  obtain ⟨firstEq, shownEq⟩ : first = s ∧ shown = d.name := by
    rcases displayed with ⟨_, same, named⟩ | ⟨isRoot, _⟩
    · exact ⟨same, named⟩
    · rw [root] at isRoot
      cases isRoot
  subst first
  subst shown
  obtain ⟨quotEq, selectedEq⟩ : quot = d.name ∧ selected = s := by
    rcases family with ⟨_, q, sel⟩ | ⟨contradiction, _⟩
    · exact ⟨q, sel⟩
    · exact (contradiction rfl).elim
  subst quot
  subst selected
  have canonicalName := type_name_from_display rep.packed.keys.keys denoted primName text
  obtain ⟨mkRep, mkGrow, mkDen, mkShape, keptMk⟩ := quotient_prerequisite_exact rep root
    (nm := `Quot.mk) (.inr (.inr ⟨rfl, rfl⟩)) nameMk
  obtain ⟨eqRep, eqGrow, eqDen, eqShape, keptEq⟩ := quotient_prerequisite_exact mkRep
    (by rw [mkShape]; exact root) (nm := `Eq) (.inl ⟨rfl, rfl⟩) nameEq
  have namesGrow := mkGrow.trans eqGrow
  have sigAt := denoted.mono namesGrow
  have quotDen : DenotesName atEq d.name `Quot := canonicalName ▸ sigAt.1
  have mkDen' := mkDen.mono eqGrow
  have wellFormed := packed_quotient_row
    ⟨eqRep.packed.keys.keys, eqRep.packed.terms.phys, eqRep.packed.termNames⟩ sigAt kind (by decide)
  have bound {key nm} (den : DenotesName atEq key nm) : key.val < arenaLen atEq.env.names := by
    rw [eqRep.packed.keys.keys.tables.2.2.1]
    cases den <;> exact eqRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  have sound : ∀ key row, g.rows key = some row → row.unsafe_ = false →
      ∃ r ∈ Model.allRows k.toK.entries, DenotesRow atEq row r := by
    intro key row found safe
    obtain ⟨r, mem, den⟩ := eqRep.views.effectiveBackward key row found
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    unfold Model.maskRow at den
    split at den
    · have impossible := den.unsafeEq
      simp [safe] at impossible
    · exact ⟨old, oldMem, den⟩
  have facts := quotient_check_primitive_facts (qk := .type) eqRep.packed.terms.phys eqRep.packed.termNames
    eqRep.packed.keys.keys eqRep.packed.envRows eqRep.packed.envNames eqRep.packed.envHandles
    sound inv.base sigAt ⟨wellFormed.handles, wellFormed.names⟩ quotDen mkDen'
    (by rintro _ ⟨⟩; exact bound eqDen) (by exact quotient_ascii_decode (by decide) (by decide)) primitive
  obtain ⟨arity, all⟩ := facts.2.2 rfl
  obtain ⟨canonicalEq, schema⟩ := all eq `Eq rfl eqDen
  obtain ⟨checkGrow, checkedRep⟩ := quotient_primitive_live_repM eqRep wellFormed
    (bound quotDen) (bound mkDen') (bound eqDen) primitive
  have eqInstalled : (g.rows eq).isSome := by
    obtain ⟨rEq, _, mem, _, same, _⟩ := canonicalEq
    have effective : Model.maskRow k.masked rEq ∈ k.effectiveRows :=
      List.mem_map_of_mem (List.mem_filter.mp mem).1
    obtain ⟨key, raw, found, den⟩ := eqRep.views.effectiveForward _ effective
    have namePreserved : (Model.maskRow k.masked rEq).name = rEq.name := by
      unfold Model.maskRow
      split <;> rfl
    have id := DenotesName.inj eqRep.packed.keys.keys eqDen
      ((namePreserved.trans same) ▸ (eqRep.packed.envRows.names key raw found ▸ den.name))
    rw [id, found]
    rfl
  have visible : parse.views.ModuleViews.visible atEq.views eq = .ok true := by
    unfold parse.views.Input.check_dependency_visibility at visibleEq
    obtain ⟨b, seen, outcome⟩ := bind_eq_ok visibleEq
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at outcome
      obtain ⟨_, _, outcome⟩ := bind_eq_ok outcome
      cases Result.ok_injective outcome
    · exact seen
  have modelVisibility := (eqRep.views.viewMatch.2.2.2 _ _ eqInstalled eqDen).mp visible
  have grown := namesGrow.trans checkGrow
  have same := quotient_primitive_frame primitive
  have viewEq : checked.views = s.views := by rw [same, eqShape, mkShape]
  have declsEq : checked.env.decls = s.env.decls := (congrArg (·.env.decls) same).trans (keptEq.1.trans keptMk.1)
  have validation := builtins_validate_quotient_terms kind validate
  have final : checked.insert_decl d = .ok (.Ok (), out) := by
    rw [validation] at insert
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok, alloc.sync.Arc.new] using insert
  have tyClosed := check_closed_ok rep.packed.terms.phys.store closed
  exact ⟨checked, checkedRep, grown, viewEq, declsEq, denoted.mono grown, canonicalName,
    termClosed_mono tyClosed grown.2.2.1, arity, canonicalEq, modelVisibility, schema, final⟩

private theorem quotient_mentions
    (q : Model.QuotKind) (fam mk eq : Model.Name) (ps : List Model.Name) :
    ∀ n ∈ (Model.canonicalQuotTypeAt q fam mk eq ps).mentions,
      (q ≠ .type ∧ n = fam) ∨ (q = .ind ∧ n = mk) ∨ (q = .lift ∧ n = eq) := by
  cases ps with
  | nil => cases q <;> simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
  | cons u ps =>
    cases ps with
    | nil =>
      cases q <;> simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
    | cons v ps =>
      cases ps with
      | nil =>
        cases q <;> simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
      | cons w ps => cases q <;> simp [Model.canonicalQuotTypeAt, Model.Term.mentions]

private theorem canonical_quotient_no_literals
    (q : Model.QuotKind) (fam mk eq : Model.Name) (ps : List Model.Name) :
    ¬ Model.TermHasNatTree (Model.canonicalQuotTypeAt q fam mk eq ps) ∧
    ¬ Model.TermHasStrTree (Model.canonicalQuotTypeAt q fam mk eq ps) := by
  cases ps with
  | nil => cases q <;> simp [Model.canonicalQuotTypeAt, Model.TermHasNatTree, Model.TermHasStrTree]
  | cons u ps =>
    cases ps with
    | nil => cases q <;> simp [Model.canonicalQuotTypeAt, Model.TermHasNatTree, Model.TermHasStrTree]
    | cons v ps =>
      cases ps with
      | nil => cases q <;> simp [Model.canonicalQuotTypeAt, Model.TermHasNatTree, Model.TermHasStrTree]
      | cons w ps => cases q <;> simp [Model.canonicalQuotTypeAt, Model.TermHasNatTree, Model.TermHasStrTree]

private theorem quotient_declare_view {k : Model.KM} {sig : Model.Signature}
    {q : Model.QuotKind} {fam mk eq : Model.Name}
    (rootView : k.isRoot = true → k.view.isSome)
    (schema : sig.type = Model.canonicalQuotTypeAt q fam mk eq sig.params)
    (familyName : q = .type → fam = sig.name)
    (familyOwner : q ≠ .type → k.ownerOf fam = k.view.map (·.module))
    (family : q ≠ .type → fam ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k fam)
    (ctor : q = .ind → mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k mk)
    (equality : eq ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k eq) :
    Model.DeclareViewOK k (.quotient sig q) (List.nil : List Model.Name)
      (List.singleton ⟨sig.name, sig.params, sig.type, .quotient q fam eq, false, false⟩) := by
  refine ⟨rootView, by simp, ?_, ?_, ?_, ?_⟩
  · intro n read
    change n ∈ sig.type.mentions ++ ((sig.type.mentions ++ fam :: eq :: List.nil) ++ List.nil) at read
    have familyRef : (fam ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k fam) ∨
        fam ∈ List.singleton sig.name := by
      by_cases qType : q = .type
      · exact .inr (List.mem_singleton.mpr (familyName qType))
      · exact .inl (family qType)
    simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at read
    change (n ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k n) ∨
        n ∈ List.singleton sig.name
    rcases read with mentions | mentions | rfl | rfl
    · rw [schema] at mentions
      rcases quotient_mentions q fam mk eq sig.params n mentions with ⟨member, rfl⟩ | ⟨ind, rfl⟩ | ⟨lift, rfl⟩
      · exact .inl (family member)
      · exact .inl (ctor ind)
      · exact .inl equality
    · rw [schema] at mentions
      rcases quotient_mentions q fam mk eq sig.params n mentions with ⟨member, rfl⟩ | ⟨ind, rfl⟩ | ⟨lift, rfl⟩
      · exact .inl (family member)
      · exact .inl (ctor ind)
      · exact .inl equality
    · exact familyRef
    · exact .inl equality
  · intro r hr other family equality rel neq
    cases List.mem_singleton.mp hr
    obtain ⟨rfl, rfl, _⟩ := Model.Kind.quotient.inj rel
    exact familyOwner neq
  · rintro ⟨r, mem, _, literal⟩
    cases List.mem_singleton.mp mem
    exact ((canonical_quotient_no_literals q fam mk eq sig.params).1 (by
      simpa only [Model.RowHasNatTree, schema, or_false] using literal)).elim
  · rintro ⟨r, mem, _, literal⟩
    cases List.mem_singleton.mp mem
    exact ((canonical_quotient_no_literals q fam mk eq sig.params).2 (by
      simpa only [Model.RowHasStrTree, schema, or_false] using literal)).elim

private theorem quotient_type_model_step {blake3 : List UInt8 → Model.Digest}
    {k : Model.KM} {sig : Model.Signature} {eq : Model.Name}
    (healthy : k.failed = false) (rootView : k.isRoot = true → k.view.isSome)
    (arity : sig.params.length = 1) (distinct : sig.params.Nodup)
    (fresh : Model.FreshName k.toK.entries sig.name)
    (canonicalEq : Model.HasCanonicalEqAt eq (Model.logical k.toK.entries))
    (eqVisible : Model.Visible k eq)
    (reserved : Model.ReservedOK (Model.allRows k.toK.entries)
      ⟨sig.name, sig.params, sig.type, .quotient .type sig.name eq, false, false⟩)
    (exactName : (sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) →
      sig.name = `Quot ∧ eq = `Eq)
    (schema : sig.type = Model.canonicalQuotTypeAt .type sig.name `Quot.mk eq sig.params) :
    let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient .type sig.name eq, false, false⟩
    let entry : Model.MEntry := ⟨⟨.quotient sig .type, [row], true, []⟩, k.view.map (·.module), false⟩
    Model.KM.Step blake3 k (.session (.declare (.quotient sig .type))) .ok
      { k with entries := k.entries ++ [entry] } := by
  intro row entry
  have standard : (sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) →
      sig.name = Model.quotName .type ∧ sig.name = `Quot ∧ eq = `Eq := by
    intro fixed
    obtain ⟨named, eqName⟩ := exactName fixed
    exact ⟨named, named, eqName⟩
  have layout : Model.RowsOf k.toK.entries (.quotient sig .type) (List.singleton row) := by
    change Model.RowsOfQuot k.toK.entries sig .type (List.singleton row)
    refine ⟨sig.name, `Quot.mk, eq, arity, distinct, fresh, reserved, canonicalEq, standard,
      fun _ => rfl, fun no => (no rfl).elim, ?_, schema, rfl⟩
    intro no
    cases no
  obtain ⟨eqRow, _, member, _, named, _⟩ := canonicalEq
  have eqInstalled : eq ∈ (Model.allRows k.toK.entries).map Model.Row.name :=
    List.mem_map.mpr ⟨eqRow, (List.mem_filter.mp member).1, named⟩
  have checks := quotient_rows_checks (sp := []) (show Model.RowsOfQuot k.toK.entries sig .type (List.singleton row) from layout)
  apply Model.KM.Step.declareNow healthy (by trivial) layout checks
  · intro _ _ impossible
    cases impossible
  · exact quotient_declare_view rootView schema (fun _ => rfl)
      (fun impossible => (impossible rfl).elim) (fun impossible => (impossible rfl).elim)
      (fun impossible => by cases impossible) ⟨eqInstalled, eqVisible⟩

private def QuotientSignature : Model.Term → Prop
  | .bound _ | .sort _ | .const _ _ => True
  | .pi a b | .app a b => QuotientSignature a ∧ QuotientSignature b
  | _ => False

private theorem quotient_signature_child {s : parse.Input} {root child : U32}
    {tm : Model.Term} {node : expr_ast.Node}
    (denotes : DenotesTerm s root tm) (fragment : QuotientSignature tm)
    (read : termCell s.t.scope root.val = some node) (inside : child ∈ nodeChildren node) :
    ∃ sub, DenotesTerm s child sub ∧ QuotientSignature sub := by
  cases denotes <;> simp only [QuotientSignature] at fragment
  case bound found | const _ _ found | sort _ found =>
    rw [read] at found
    cases found
    simp [nodeChildren] at inside
  case pi left right found | app left right found =>
    rw [read] at found
    cases found
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact ⟨_, left, fragment.1⟩
    · exact ⟨_, right, fragment.2⟩

private theorem quotient_signature_fragment (q : Model.QuotKind) (fam mk eq : Model.Name)
    (ps : List Model.Name) : QuotientSignature (Model.canonicalQuotTypeAt q fam mk eq ps) := by
  cases ps with
  | nil => cases q <;> trivial
  | cons u rest =>
    cases rest with
    | nil => cases q <;> simp [QuotientSignature, Model.canonicalQuotTypeAt]
    | cons v rest =>
      cases rest with
      | nil => cases q <;> simp [QuotientSignature, Model.canonicalQuotTypeAt]
      | cons w rest => cases q <;> trivial

private theorem reach_denotes_mention {s : parse.Input} {root : U32} {tm : Model.Term}
    (denotes : DenotesTerm s root tm) {n : U32}
    (reach : ConstReach (termCell s.t.scope) root n) :
    ∃ nm, DenotesName s n nm ∧ nm ∈ tm.mentions := by
  induction denotes with
  | @const e k us nm ls cell named levels =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeConsts, List.mem_singleton] at mem
      exact ⟨nm, mem.symm ▸ named, by simp [Model.Term.mentions]⟩
    | child found mem _ =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeChildren] at mem
  | @proj e k i a nm ta cell named sub ih =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeConsts, List.mem_singleton] at mem
      exact ⟨nm, mem.symm ▸ named, by simp [Model.Term.mentions]⟩
    | child found mem reach =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeChildren, List.mem_singleton] at mem
      subst mem
      obtain ⟨n, den, member⟩ := ih reach
      exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
  | app cell _ _ ihL ihR | pi cell _ _ ihL ihR | lam cell _ _ ihL ihR =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeConsts] at mem
    | child found mem reach =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · obtain ⟨n, den, member⟩ := ihL reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
      · obtain ⟨n, den, member⟩ := ihR reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
  | letE cell _ _ _ ihTy ihVal ihBody =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeConsts] at mem
    | child found mem reach =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · obtain ⟨n, den, member⟩ := ihTy reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
      · obtain ⟨n, den, member⟩ := ihVal reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
      · obtain ⟨n, den, member⟩ := ihBody reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
  | bound cell | free cell | sort cell _ | natLit cell | strLit cell =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeConsts] at mem
    | child found mem _ =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeChildren] at mem

private theorem quotient_signature_no_literal {s : parse.Input} {root : U32} {tm : Model.Term}
    (denotes : DenotesTerm s root tm) (fragment : QuotientSignature tm)
    {nm : Model.Name} (occurred : LiteralAt (termCell s.t.scope) root nm) : False := by
  have subterm {key} (below : NodeBelow (termCell s.t.scope) root key) :
      ∃ sub, DenotesTerm s key sub ∧ QuotientSignature sub := by
    induction below with
    | root => exact ⟨_, denotes, fragment⟩
    | child _ cell mem ih =>
      obtain ⟨_, den, part⟩ := ih
      exact quotient_signature_child den part cell mem
  rcases occurred with ⟨key, below, ⟨⟨n, cell⟩, _⟩ | ⟨⟨str, cell⟩, _⟩⟩
  all_goals
    obtain ⟨tm, den, good⟩ := subterm below
    cases den <;> simp only [QuotientSignature] at good
    all_goals
      rename_i found
      rw [cell] at found
      cases found

private theorem quotient_type_root_ok {s : parse.Input} {root self : U32}
    {sig : Model.Signature}
    (denotes : DenotesTerm s root sig.type)
    (schema : sig.type = Model.canonicalQuotTypeAt .type `Quot `Quot.mk `Eq sig.params) :
    RootOK s self root := by
  refine ⟨?_, ?_⟩
  · intro _ reaches
    obtain ⟨_, _, mention⟩ := reach_denotes_mention denotes reaches
    rw [schema] at mention
    have empty : (Model.canonicalQuotTypeAt .type `Quot `Quot.mk `Eq sig.params).mentions = [] := by
      cases sig.params with
      | nil => rfl
      | cons u tail => cases tail <;> rfl
    rw [empty] at mention
    cases mention
  · intro _ literal
    have fragment : QuotientSignature sig.type :=
      schema.symm ▸ quotient_signature_fragment .type `Quot `Quot.mk `Eq sig.params
    exact (quotient_signature_no_literal denotes fragment literal).elim

private theorem maskRow_of_fresh_name {k : Model.KM} {v : Model.View} {model : Model.Row}
    (inv : Model.KM.Inv k) (view : k.view = some v)
    (fresh : model.name ∉ (Model.allRows k.toK.entries).map Model.Row.name) :
    Model.maskRow k.masked model = model := by
  unfold Model.maskRow
  split
  · rename_i someMask
    obtain ⟨mask, member, same⟩ := List.any_eq_true.mp someMask
    have viewOK := inv.viewOK
    rw [Model.ViewOK.eq_def, view] at viewOK
    obtain ⟨former, found, _, _, _⟩ := viewOK.2.2.2.2 mask member
    rw [List.take_length] at found
    change Model.findRow k.toK.entries mask.actualName = some former at found
    unfold Model.findRow at found
    have formerMem := List.mem_of_find?_eq_some found
    have formerName := beq_iff_eq.mp (List.find?_some (p := fun r : Model.Row => r.name == mask.actualName) found)
    exact (fresh (List.mem_map.mpr ⟨former, formerMem, formerName.trans (beq_iff_eq.mp same)⟩)).elim
  · rfl

private theorem protected_name_grown {s out : parse.Input} {key : U32} {nm : Model.Name}
    (namesOK : NameTablesOK s.env) (denoted : DenotesName s key nm)
    (growth : ArenasExtend s out) :
    synthetic.is_protected out.env key = synthetic.is_protected s.env key := by
  have lt : key.val < arenaLen s.env.names := by
    rw [namesOK.2.2.1]
    cases denoted <;> exact namesOK.2.1.some_lt ‹_›
  obtain ⟨text, atName⟩ := namesOK.1.cells _ lt
  have indexed {inp : parse.Input} (cell : arenaCell inp.env.names key.val = some text) :
      verified_arena.Arena.try_get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        inp.env.names (UScalar.cast .Usize key) = .ok (some text) :=
    (arena_cell_try_get (i := UScalar.cast .Usize key)).mp (by rwa [cast_usize_val])
  unfold synthetic.is_protected env.Environment.impl.names
  simp only [lift, bind_ok, indexed atName, indexed (growth.2.2.2.2.1 _ _ atName)]

private theorem quotient_type_nonroot_reply_success {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : declaration.Signature}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (nonRoot : s.root = false)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw .«Type») = .ok (.Ok false))
    (call : declareReply reply s (.Quotient raw .«Type») = .ok (.Ok (), out)) :
    ∃ k' g' d, DenotesDeclaration s (.Quotient raw .«Type») d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  rcases declareReplyStages call with ⟨_, impossible, _⟩ | ⟨names, types, flag, screen, verdict, body,
    published, named, vacancy, rootActive, screened, dispatched, registered, finish⟩
  · cases impossible
  obtain ⟨verdictEq, returned⟩ := transaction_result_eq finish
  subst verdict
  rcases declare_and_then_reply_cases dispatched with ⟨_, impossible, _⟩ | inner
  · cases impossible
  let before := body.2.2.1
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases quotient_declaration_inner_stages arenas fresh inner with ⟨_, impossible, _⟩ |
    ⟨row, sig, spelling, tag, inserted, rawSig, sigAt, nodup, rawName, rawKind, safe, total, noId, spelled,
      converted, ran, counted⟩
  · cases impossible
  change before = { inserted with count := before.count } at counted
  have spellingEq : toStr "type" = spelling := Result.ok_injective spelled
  subst spelling
  have tagEq := lowered_quotient_tag spelled converted
  have tagIsType : tag = "type" := stringOfStr_toStr (lit_fits _ (by decide)) converted
  subst tag
  obtain ⟨checked, checkedRep, grows, viewsEq, declsEq, checkedSig, canonicalName,
    closed, arity, eq, eqVisible, schema, installed⟩ :=
    quotient_type_checked_nonroot rep inv nonRoot sigAt rawKind ran
  have envCall := insert_decl_env installed
  obtain ⟨vacant, table, namesKept, _, keysKept, _⟩ := env_insert_rows checkedRep.packed.envRows envCall
  have actualFresh := install_fresh_name_repM checkedRep.views checkedRep.packed.keys.keys
    checkedRep.packed.envRows inv checkedSig.1 envCall
  let model : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient .type sig.name `Eq, false, false⟩
  let d : Model.Decl := .quotient sig .type
  let entry : Model.MEntry := ⟨⟨d, [model], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := Function.update g.rows row.name (some row) }
  have modelRow : DenotesRow checked row model := by
    refine ⟨checkedSig.1, checkedSig.2.1, checkedSig.2.2, ?_, safe, total⟩
    rw [rawKind]
    rfl
  have paramsDistinct : sig.params.Nodup := by
    have bi : Relator.BiUnique (DenotesName checked) :=
      ⟨fun _ _ _ a b => DenotesName.inj checkedRep.packed.keys.keys a b,
        fun _ _ _ a b => DenotesName.functional a b⟩
    exact (List.rel_nodup bi checkedSig.2.1).mp nodup
  have reserved : Model.ReservedOK (Model.allRows k.toK.entries) model := by
    simp [model, canonicalName, Model.ReservedOK]
  have step : Model.KM.Step blake3 k (.session (.declare d)) .ok k' :=
    quotient_type_model_step rep.notFailed.2 (fun r => by rw [← rep.views.rootEq, nonRoot] at r; cases r)
      arity paramsDistinct actualFresh eq eqVisible reserved (fun _ => ⟨canonicalName, rfl⟩)
      (by simpa only [canonicalName] using schema)
  have noMember : ∀ (input : parse.Input) q fam eq', DenotesKind input row.kind (.quotient q fam eq') → q = .type := by
    intro input q fam eq' den
    rw [rawKind] at den
    cases Option.some.inj den
    rfl
  have packedRow := packed_quotient_row
    ⟨checkedRep.packed.keys.keys, checkedRep.packed.terms.phys, checkedRep.packed.termNames⟩ checkedSig rawKind (by decide)
  have canEncode : StdModel.strOfString "type" = .ok (toStr "type") := strOfString_toStr (lit_fits _ (by decide))
  have accepted : RowOK checked.t checked.env row := by
    refine ⟨closed, ?_, ?_, ?_, ?_, (fun _ _ _ => ⟨safe, total⟩), packedRow.names.1, ?_⟩
    · simp [rawKind]
    · simp [rawKind]
    · simp [rawKind]
    · simp [rawKind]
    · intro q hq
      rw [rawKind] at hq
      cases hq
      exact ⟨toStr "type", canEncode⟩
  have identity : DeclIdentityOK checked (k.toK.entries ++ [entry.toEntry])
      (Function.update (fun _ => none) row.name (some row)) := by
    intro h d hd
    by_cases same : h = row.name
    · subst h
      rw [Function.update_self] at hd
      cases Option.some.inj hd
      simp [noId]
    · rw [Function.update_of_ne same] at hd
      cases hd
  have typeRoot := quotient_type_root_ok (self := row.name) checkedSig.2.2 schema
  have rootOK : ∀ e ∈ declRoots row, RootOK checked row.name e := by
    intro e mem
    have same : e = row.ty := by simpa [declRoots, rawKind] using mem
    subst e
    exact typeRoot
  have installFacts := checked_single_install_frame entry checkedRep
    (repM_active_route_total checkedRep inv) packedRow accepted
    (by intro impossible; rw [total] at impossible; cases impossible)
    (by simp [declMeta, rawKind]) rootOK rfl identity
    (SPOnly.refl checked) (RepStep.refl checked) installed counted
  have installFactsFull := installFacts
  obtain ⟨nextGrow, healthy, packed, partialShape, live, marks, caches, jobs, identityPost⟩ := installFacts
  have viewBefore : before.views = checked.views := by
    rw [counted, (insert_decl_frame installed).1]
  have postQuot : QuotEqNameM6 k' := by
    intro e mem r atRow q fam equality kind
    rcases List.mem_append.mp mem with prior | this
    · exact quot e prior r atRow q fam equality kind
    · cases List.mem_singleton.mp this
      cases List.mem_singleton.mp atRow
      obtain ⟨rfl, rfl, rfl⟩ := Model.Kind.quotient.inj kind
      have modelNonRoot : k.isRoot = false := rep.views.rootEq.symm.trans nonRoot
      simp only [k', modelNonRoot, Bool.false_eq_true, ↓reduceIte, canonicalName, and_self]
  change out = published at returned
  cases view : k.view with
  | none =>
    have inactive : k.view = none := view
    have idle := rep.views.viewMatch.1.mpr inactive
    have inactiveHere : before.views.current = none := by rw [viewBefore, viewsEq]; exact idle
    have final : out = before := by
      change body.2.2.1.views.current = none at inactiveHere
      simpa [declareSucceeded, inactiveHere, ← returned] using registered
    have views : RepViews before k' g'.rows := by
      apply append_inactive_views checkedRep.views checkedRep.packed.envRows checkedRep.packed.keys.keys inv inactive
        viewBefore (by rw [counted, (insert_decl_frame installed).1])
        (by rw [counted, (insert_decl_frame installed).1])
        (by rw [counted]; exact namesKept) (by rw [counted]; exact keysKept) vacant
        (modelRow.mono nextGrow) (fun _ _ _ kind other => (other (noMember before _ _ _ kind)).elim)
        (entry := entry) rfl (by simp [entry, inactive])
        (checkedRep.views.rootEq.trans (rep.views.rootEq.symm.trans nonRoot))
      obtain ⟨nd, no, rd, ro, count, bound⟩ := checkedRep.views.declarationCounts
      have lookupVacant : lookupDeclInMap checked.env.decls row.name = .ok none := by
        rw [checkedRep.packed.envRows.map, vacant]
      obtain ⟨next, nextRead, nextCount⟩ := env_insert_count rd lookupVacant
        (count.symm ▸ effectiveRows_room_at_fresh_key checkedRep inv vacant packedRow.names.1) envCall
      exact ⟨next, no, by rwa [counted], viewBefore.symm ▸ ro,
        nextCount.trans (congrArg (· + 1) count), by omega⟩
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    rw [final]
    exact ⟨k', g', d, ⟨rawSig, rfl⟩, step, grows.trans nextGrow, postQuot,
      (fun active => by simp [idle] at active),
      ⟨⟨healthy, rep.notFailed.2⟩, packed, partialShape, live, views, marks, caches, jobs, identityPost,
        by simpa [k', Model.KM.toK] using hprefixSafe⟩⟩
  | some v =>
    obtain ⟨ord, _, active, _⟩ := checkedRep.views.viewMatch.2.2.1 v view
    have current : body.2.2.1.views.current = some ord := viewBefore.symm ▸ active
    have listNames : names.val = List.singleton row.name ∧ types.val = [] := by
      unfold declaration.Declaration.names at named
      obtain ⟨ns, pushed, result⟩ := bind_eq_ok named
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact ⟨by rw [Layered.Check.vec_push_val pushed, rawName]; rfl, rfl⟩
    have flagTrue : flag = true := vacancy.mpr (by
      intro key member
      have same : key = row.name := by
        change key ∈ names.val at member
        rw [listNames.1] at member
        exact List.mem_singleton.mp member
      subst key
      rw [← declsEq, checkedRep.packed.envRows.map, vacant])
    have register : parse.views.Input.register_installed before names.deref types.deref = .ok out := by
      simpa only [declareSucceeded, flagTrue, Bool.true_eq, true_and, current, Option.isSome_some,
        ↓reduceIte, ← returned] using registered
    have namesEq : names.deref.val = [row.name] := by
      rw [Layered.Check.vec_deref_val]
      exact listNames.1
    have typesEq : types.deref.val = [] := by
      simpa only [Layered.Check.vec_deref_val] using listNames.2
    have screenAt : parse.views.Input.screen_copy_name checked row.name = .ok (.Ok ()) := by
      have named : DenotesName checked row.name `Quot := canonicalName ▸ checkedSig.1
      have unmarked := has_copy_component_of_denotes named
      change parse.views.has_copy_component checked.env row.name = .ok false at unmarked
      obtain ⟨node, atNode⟩ : ∃ node, arenaCell checked.env.name_keys row.name.val = some node := by
        cases named <;> exact ⟨_, ‹_›⟩
      have indexed : checked.env.name_key row.name = .ok node := name_key_of_cell atNode
      unfold env.Environment.name_key verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        verified_arena.Arena.get at indexed
      simp only [lift, bind_ok] at indexed
      obtain ⟨result, read, indexed⟩ := bind_eq_ok indexed
      cases result with
      | none => exact (vis_not_ok indexed).elim
      | some found =>
        have get : verified_arena.Arena.try_get env.NameKey.Insts.Leap_kernelStoragePageRecord
            checked.env.name_keys (UScalar.cast .Usize row.name) = .ok (some found) := by
          simpa only [verified_arena.Arena.try_get, lift, bind_ok] using read
        simp only [parse.views.Input.screen_copy_name, env.Environment.impl.name_keys, lift, bind_ok,
          get, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, unmarked]
    have noRec : ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      intro _ _ _ _ _ _ _ shape
      rw [rawKind] at shape
      cases shape
    have noMask : Model.maskRow k.masked model = model := maskRow_of_fresh_name inv view actualFresh.2.1
    have owned : entry.owner = some v.module := by simp [entry, view]
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    obtain ⟨afterGrow, route, post⟩ := register_checked_single entry checkedRep inv view modelRow
      (fun _ _ _ _ _ kind other => (other (noMember out _ _ _ kind)).elim) noRec noMask
      rfl rfl owned (SPOnly.refl checked) installed counted screenAt
      (fun hr => by rw [checkedRep.views.rootEq, ← rep.views.rootEq, nonRoot] at hr; cases hr)
      (fun _ _ _ hr => by rw [checkedRep.views.rootEq, ← rep.views.rootEq, nonRoot] at hr; cases hr)
      namesEq typesEq register hprefixSafe installFactsFull
    refine ⟨k', g', d, ⟨rawSig, rfl⟩, step, grows.trans afterGrow, postQuot, ?_, post⟩
    intro activeView kept display dest namedEq resolved present visible
    have viewsKeep : out.views.current = checked.views.current := by rw [viewsEq]; exact kept
    have beforeRoute : parse.views.Input.visible_constant checked display = .ok dest := by
      simpa only [parse.views.Input.visible_constant, viewsEq] using resolved
    exact route (viewsEq.symm ▸ activeView) viewsKeep display dest (namedEq.mono grows) beforeRoute present
      (viewsEq.symm ▸ visible)

private theorem mutual_insert_members_vacant {names : alloc.vec.Vec U32}
    {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ iter input result (rows : U32 → Option env.Decl),
      EnvRows input.env rows →
      parse.Input.mutual_definitions_loop0_loop0 iter input names scope = .ok result →
      match result with
      | .inl _ => ∀ pair ∈ iter.val, rows pair.1.name = none ∧ pair.1.name ≠ 0#u32
      | .inr _ => True := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter input result rows table call
  obtain ⟨⟨item, rest⟩, nextAt, call⟩ := bind_eq_ok call
  rcases intoIter_next nextAt with ⟨rfl, empty⟩ | ⟨⟨row, value⟩, rfl, order⟩
  · cases Result.ok_injective call
    simp [empty]
  · obtain ⟨⟨status, next⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      trivial
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      have envCall := insert_decl_env inserted
      obtain ⟨vacant, table', _⟩ := env_insert_rows table envCall
      have named : row.name ≠ 0#u32 := by
        intro anon
        unfold env.Environment.insert env.Environment.insert_arc at envCall
        simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok, anon, ↓reduceIte] at envCall
        obtain ⟨_, _, envCall⟩ := bind_eq_ok envCall
        cases (Prod.mk.inj (Result.ok_injective envCall)).1
      have newer := ih rest { next with count := next.count.wrapping_add 1#usize } result _ table' call
      cases result with
      | inr _ => trivial
      | inl _ =>
        intro pair mem
        rw [order] at mem
        rcases List.mem_cons.mp mem with rfl | inRest
        · exact ⟨vacant, named⟩
        obtain ⟨empty, named⟩ := newer pair inRest
        refine ⟨?_, named⟩
        by_cases hit : pair.1.name = row.name
        · rw [hit, Function.update_self] at empty
          cases empty
        · rwa [Function.update_of_ne hit] at empty

private theorem mutual_definitions_validation {base out : parse.Input} {rs : alloc.vec.Vec (env.Decl × U32)}
    {rows : U32 → Option env.Decl} (table : EnvRows base.env rows)
    (terms : TermsPhysOK base.t) (keys : NameTablesOK base.env)
    (flaggedRows : ∀ q ∈ rs.val, q.1.unsafe_ = true ∨ q.1.«partial» = true)
    (call : parse.Input.mutual_definitions base rs = .ok (.Ok (), out)) :
    (rs.val.map fun q => q.1.name).Nodup ∧
    ∀ q ∈ rs.val, rows q.1.name = none ∧ q.1.name ≠ 0#u32 ∧ MutualMemberChecked base q := by
  rcases mutual_scan_start terms keys flaggedRows call with ⟨_, impossible, _⟩ |
    ⟨_, _, mid, iter, outcome, unique, checked, frame, members, insert, final⟩
  · cases impossible
  · rcases outcome with ⟨ready⟩ | ⟨⟨res, refused⟩⟩
    · have vacant := mutual_insert_members_vacant _ _ _ rows (frame.fields.env.symm ▸ table) insert
      exact ⟨unique, fun q mem => ⟨(vacant q (members.symm ▸ mem)).1, (vacant q (members.symm ▸ mem)).2, checked q mem⟩⟩
    · have status := congrArg Prod.fst final
      change .Ok () = res at status
      subst res
      exact (mutual_insert_loop_err _ _ _ _ _ insert _ rfl).elim

private theorem fresh_name_from_vacant {s : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} {key : U32} {n : Model.Name}
    (views : RepViews s k rows) (keys : NameKeysOK s.env) (table : EnvRows s.env rows)
    (inv : Model.KM.Inv k) (den : DenotesName s key n) (named : key ≠ 0#u32) (fresh : rows key = none) :
    Model.FreshName k.toK.entries n := by
  have missing : n ∉ (Model.allRows k.toK.entries).map (·.name) := by
    intro present
    obtain ⟨row, member, nameEq⟩ := List.mem_map.mp present
    have effective : Model.maskRow k.masked row ∈ k.effectiveRows :=
      List.mem_map_of_mem member
    have oldName : (Model.maskRow k.masked row).name = row.name := by
      unfold Model.maskRow
      split <;> rfl
    obtain ⟨key, raw, found, read⟩ := views.effectiveForward _ effective
    have rowKey := table.names key raw found
    have same := DenotesName.inj keys den ((oldName.trans nameEq) ▸ (rowKey ▸ read.name))
    rw [← same, fresh] at found
    cases found
  refine ⟨?_, missing, ?_⟩
  · intro anon
    have root : DenotesName s 0#u32 .anonymous := .root keys.tables.2.2.2.1
    exact named (DenotesName.inj keys (anon ▸ den) root)
  · rintro ⟨former, member, np, ni, ctor, rec, refl, nst, all, res, idx, kind, generated⟩
    obtain ⟨e, inEntries, row⟩ := List.mem_flatMap.mp member
    obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp inEntries
    obtain ⟨recRow, recMem, recName⟩ := Model.rowsOf_former_recRows (inv.base.rows i e index) row kind generated
    exact missing (List.mem_map.mpr ⟨recRow, List.mem_flatMap.mpr ⟨e, inEntries, recMem⟩, recName⟩)

private theorem mutual_definitions_model_rows {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {defs : List declaration.MutualDefinition} {built : alloc.vec.Vec (env.Decl × U32)}
    {values : List Model.MutualDef} {u p : Bool} {sf : Model.Safety}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (flags : u = true ∨ p = true)
    (uf : u = (sf == .unsafe)) (pf : p = (sf == .partial))
    (nonempty : defs ≠ [])
    (len : built.val.length = values.length)
    (lowered : List.Forall₂ (fun d q => MutualRow s u p d q.1 q.2) defs (built.val.zip values))
    (installed : s.mutual_definitions built = .ok (.Ok (), out)) :
    ∃ model : List Model.Row, List.Forall₂ (DenotesMutualDef s) defs values ∧
      List.Forall₂ (fun q r => DenotesRow s q.1 r) built.val model ∧
      Model.RowsOf k.toK.entries (.mutualDefs values sf) model := by
  have flagged (q) (mem : q ∈ built.val) : q.1.unsafe_ = true ∨ q.1.«partial» = true :=
    mutual_aligned_flags flags len lowered q mem
  obtain ⟨unique, valid⟩ := mutual_definitions_validation rep.packed.envRows rep.packed.terms.phys
    rep.packed.keys.keys.tables flagged installed
  obtain ⟨denoted, ready, names⟩ := mutual_alignment len lowered (fun q mem => (valid q mem).2.2)
  have bi : Relator.BiUnique (DenotesName s) :=
    ⟨fun _ _ _ a b => DenotesName.inj rep.packed.keys.keys a b, fun _ _ _ a b => DenotesName.functional a b⟩
  have uniqueNames := (List.rel_nodup bi names).mp unique
  have modelNonempty : values ≠ [] := by
    intro empty
    have eq := denoted.length_eq
    rw [empty, List.length_nil] at eq
    exact nonempty (List.length_eq_zero_iff.mp eq)
  have sfOk : sf = .unsafe ∨ sf = .partial := by
    cases sf with
    | safe => rw [uf, pf] at flags; cases flags <;> contradiction
    | «unsafe» => exact .inl rfl
    | «partial» => exact .inr rfl
  let row (v : Model.MutualDef) : Model.Row :=
    ⟨v.sig.name, v.sig.params, v.sig.type, .definition v.value v.hints, u, p⟩
  have relation : List.Forall₂ (fun q r => DenotesRow s q.1 r) built.val (values.map row) := by
    rw [List.forall₂_map_right_iff]
    exact ready.imp fun _ _ h => by
      obtain ⟨⟨_, _, den, _, _, _, _, _⟩, _⟩ := h
      exact den
  refine ⟨values.map row, denoted, relation, modelNonempty, sfOk, uniqueNames, ?_, ?_⟩
  · intro v mem
    obtain ⟨q, inBuilt, paired⟩ := Model.forall₂_mem_right ready mem
    obtain ⟨⟨_, _, den, _, _, _, _, nodup⟩, checked⟩ := paired
    obtain ⟨vacant, named, _⟩ := valid q inBuilt
    have fresh := fresh_name_from_vacant rep.views rep.packed.keys.keys rep.packed.envRows inv den.name named vacant
    obtain ⟨ctx, checkedBuiltin⟩ := checked.2.2
    have reserved := flagged_model_reserved (before := Model.allRows k.toK.entries)
      rep.packed.keys.keys.tables den.name (flagged q inBuilt) checkedBuiltin
    have params := (List.rel_nodup bi den.params).mp nodup
    simpa only [row, ← uf, ← pf] using And.intro params (And.intro fresh reserved)
  · simp only [row, uf, pf]

private theorem mutual_member_model_refs {s : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {raw : List (env.Decl × U32)} {values : List Model.MutualDef}
    (rep : RepM s k g ctr)
    (aligned : List.Forall₂ (fun q v => DenotesSig s q.1 v.sig ∧ DenotesTerm s q.2 v.value) raw values)
    (roots : ∀ q ∈ raw, MemberRoots s (raw.map fun q => (q.1.name, alloc.vec.Vec.len q.1.params)) q) :
    ∀ v ∈ values, ∀ n ∈ v.sig.type.mentions ++ v.value.mentions,
      (n ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k n) ∨
      n ∈ values.map (·.sig.name) := by
  intro v mem n mentions
  obtain ⟨q, rawMem, den, val⟩ := Model.forall₂_mem_right aligned mem
  obtain ⟨tyRoots, valRoots, _, _⟩ := roots q rawMem
  rcases List.mem_append.mp mentions with ty | value
  · obtain ⟨key, named, read⟩ := denotes_mentions_reach den.2.2 ty
    exact .inl (RepViews.visibleModelRow rep.views rep.packed.envRows named (tyRoots key read))
  · obtain ⟨key, named, read⟩ := denotes_mentions_reach val value
    rcases valRoots key read with declared | ⟨pair, inScope, keyEq⟩
    · exact .inl (RepViews.visibleModelRow rep.views rep.packed.envRows named declared)
    · obtain ⟨other, inRaw, pairEq⟩ := List.mem_map.mp inScope
      have actual : other.1.name = key := (congrArg Prod.fst pairEq).trans keyEq
      obtain ⟨peer, inValues, peerDen, _⟩ := Model.forall₂_mem_left aligned inRaw
      have same := (actual ▸ peerDen.1 : DenotesName s key peer.sig.name).functional named
      exact .inr (List.mem_map.mpr ⟨peer, inValues, same⟩)

private theorem mutual_declare_view_ok {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : List (env.Decl × U32)} {values : List Model.MutualDef} {safety : Model.Safety}
    {rs : List Model.Row}
    (rep : RepM s k g ctr) (rootView : k.isRoot = true → k.view.isSome)
    (layout : Model.RowsOf k.toK.entries (.mutualDefs values safety) rs)
    (aligned : List.Forall₂ (fun q v => DenotesSig s q.1 v.sig ∧ DenotesTerm s q.2 v.value) raw values)
    (roots : ∀ q ∈ raw, MemberRoots s (raw.map fun q => (q.1.name, alloc.vec.Vec.len q.1.params)) q) :
    Model.DeclareViewOK k (.mutualDefs values safety) (List.nil : List Model.Name) rs := by
  change Model.RowsOfMutualFlagged k.toK.entries values safety rs at layout
  obtain ⟨_, flagged, _, _, shape⟩ := layout
  subst rs
  have noSafe {r : Model.Row} (mem : r ∈ values.map fun m =>
      ⟨m.sig.name, m.sig.params, m.sig.type, .definition m.value m.hints,
        safety == .«unsafe», safety == .«partial»⟩) : r.safe = false := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rcases flagged with rfl | rfl <;> rfl
  refine ⟨rootView, by simp, ?_, ?_, ?_, ?_⟩
  · intro n refs
    simp only [Model.Decl.mentions, List.flatMap_map, Function.comp_def, Model.Row.refs, Model.Kind.refs,
      List.mem_append, or_self, List.mem_flatMap, List.map_map] at refs ⊢
    obtain ⟨v, atValue, referred⟩ := refs
    exact mutual_member_model_refs rep aligned roots v atValue n (List.mem_append.mpr referred)
  · intro r found _ _ _ kind _
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
    cases kind
  · rintro ⟨r, mem, safe, _⟩
    rw [noSafe mem] at safe
    cases safe
  · rintro ⟨r, mem, safe, _⟩
    rw [noSafe mem] at safe
    cases safe

private theorem mutual_insert_decl_count {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ iter inp answer,
      parse.Input.mutual_definitions_loop0_loop0 iter inp names scope = .ok answer →
      ∀ rows, EnvRows inp.env rows →
      ∀ size, mapLen inp.env.decls = .ok size →
      size.val + iter.val.length ≤ Usize.max →
      ∀ out, answer = .inl out →
        ∃ sz, mapLen out.env.decls = .ok sz ∧ sz.val = size.val + iter.val.length := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter inp answer call rows tables size counted room out done
  obtain ⟨⟨item, rest⟩, nextAt, call⟩ := bind_eq_ok call
  rcases intoIter_next nextAt with ⟨rfl, empty⟩ | ⟨⟨row, value⟩, rfl, order⟩
  · cases Result.ok_injective call
    cases done
    exact ⟨size, counted, by simp [empty]⟩
  · obtain ⟨⟨status, next⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      cases done
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      have envCall := insert_decl_env inserted
      obtain ⟨absent, table, _⟩ := env_insert_rows tables envCall
      have fresh : lookupDeclInMap inp.env.decls row.name = .ok none := by rw [tables.map, absent]
      have less : size.val < Usize.max := by rw [order, List.length_cons] at room; omega
      obtain ⟨middle, nextCount, one⟩ := env_insert_count counted fresh less envCall
      obtain ⟨final, finalCount, count⟩ := ih rest _ answer call _ table middle nextCount
        (by rw [one]; rw [order, List.length_cons] at room; omega) out done
      exact ⟨final, finalCount, by rw [count, one, order, List.length_cons]; omega⟩

private theorem mutual_declaration_names {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} {names types : alloc.vec.Vec U32}
    (call : declaration.Declaration.names (.MutualDefinitions defs sf) = .ok (names, types)) :
    names.val = defs.val.map (·.signature.name) ∧ types.val = [] := by
  unfold declaration.Declaration.names at call
  dsimp only at call
  obtain ⟨it, start, call⟩ := bind_eq_ok call
  obtain ⟨ns, listed, finish⟩ := bind_eq_ok call
  have keys := mutual_names_list it _ ns listed
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
    core.slice.Slice.iter at start
  cases Result.ok_injective start
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  exact ⟨by simpa only [sliceRest, List.drop_zero, show (alloc.vec.Vec.new U32).slice.val = [] from rfl,
    List.nil_append, alloc.vec.Vec.val] using keys, rfl⟩

private theorem mutual_lowered_names {s : parse.Input} {u p : Bool}
    (keys : NameKeysOK s.env) {defs : List declaration.MutualDefinition}
    {built : List (env.Decl × U32)} {values : List Model.MutualDef}
    (len : built.length = values.length)
    (lowered : List.Forall₂ (fun d q => MutualRow s u p d q.1 q.2) defs (built.zip values)) :
    defs.map (·.signature.name) = built.map (·.1.name) := by
  induction defs generalizing built values with
  | nil =>
    cases built with
    | nil => rfl
    | cons h t =>
      cases values with
      | nil => simp at len
      | cons h t => cases lowered
  | cons d defs ih =>
    cases built with
    | nil => cases lowered
    | cons row built =>
      cases values with
      | nil => cases lowered
      | cons value values =>
        cases lowered with
        | cons here rest =>
          exact congrArg₂ List.cons (DenotesName.inj keys here.1.1.1 here.2.1.name)
            (ih (by simpa using len) rest)

private theorem screen_copy_members {s : parse.Input} {names : Slice U32}
    (call : parse.views.Input.screen_copy_names s names = .ok (.Ok ())) :
    ∀ h ∈ names.val, parse.views.Input.screen_copy_name s h = .ok (.Ok ()) := by
  have loop : ∀ i, parse.views.Input.screen_copy_names_loop names s i = .ok (.Ok ()) →
      ∀ h ∈ names.val.drop i.val, parse.views.Input.screen_copy_name s h = .ok (.Ok ()) := by
    partial_induct parse.views.Input.screen_copy_names_loop
    intro loop ih i call
    dsimp only at call
    by_cases more : i < Slice.len names
    · simp only [more, ↓reduceIte] at call
      obtain ⟨key, index, call⟩ := bind_eq_ok call
      obtain ⟨within, lookup⟩ := Leap.Refinement.Models.slice_index_val index
      obtain ⟨status, checked, call⟩ := bind_eq_ok call
      cases status with
      | Err => cases Result.ok_injective call
      | Ok u =>
        cases u
        simp only [lift, bind_ok] at call
        have advance := Leap.Refinement.Models.usize_wrapping_succ_val i within (Slice.length_ineq names)
        rw [List.drop_eq_getElem_cons within, ← lookup, ← advance]
        intro h mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact checked
        · exact ih _ call h tail
    · have stopped : names.val.length ≤ i.val := by
        have tested : ¬ i.val < (Slice.len names).val := more
        simpa only [Slice.len_val, Nat.not_lt] using tested
      rw [List.drop_eq_nil_of_le stopped]
      intro h mem
      cases mem
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero] using loop _ call

private theorem mutual_declaration_success {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : alloc.vec.Vec declaration.MutualDefinition} {safety : declaration.Safety}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (fresh : declaration.identical.Input.identical_redeclaration s (.MutualDefinitions raw safety) = .ok (.Ok false))
    (call : declareReply reply s (.MutualDefinitions raw safety) = .ok (.Ok (), out)) :
    ∃ k' g' d, DenotesDeclaration s (.MutualDefinitions raw safety) d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  rcases declareReplyStages call with ⟨_, impossible, _⟩ | ⟨names, types, flag, screen, verdict, body,
    published, named, vacancy, rootActive, screened, dispatched, registered, finish⟩
  · cases impossible
  obtain ⟨verdictEq, returned⟩ := transaction_result_eq finish
  subst verdict
  rcases declare_and_then_reply_cases dispatched with ⟨_, impossible, _⟩ | inner
  · cases impossible
  simp only [declareInnerReply, fresh, bind_ok, Bool.false_eq_true, ↓reduceIte] at inner
  let before := body.2.2.1
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases mutual_build_decls arenas inner with ⟨_, impossible⟩ |
    ⟨built, values, u, p, flags, uf, pf, nonempty, lengths, lowered, inserted⟩
  · exact (impossible rfl).elim
  have flagged (q) (mem : q ∈ built.val) : q.1.unsafe_ = true ∨ q.1.«partial» = true :=
    mutual_aligned_flags flags lengths lowered q mem
  obtain ⟨unique, valid⟩ := mutual_definitions_validation rep.packed.envRows arenas.terms arenas.keys.tables flagged inserted
  obtain ⟨decoded, ready, keyNames⟩ := mutual_alignment lengths lowered
    (fun q mem => (valid q mem).2.2)
  obtain ⟨modelRows, _, denotedRows, layout⟩ := mutual_definitions_model_rows rep inv flags uf pf nonempty lengths lowered inserted
  let d : Model.Decl := .mutualDefs values (safetyOfRaw safety)
  let entry : Model.MEntry := ⟨⟨d, modelRows, true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let rows := built.val.foldl (fun (rows : U32 → Option env.Decl) q => Function.update rows q.1.name (some q.1)) g.rows
  let g' : RepGhost := { g with rows }
  have aligned : List.Forall₂ (fun q v => DenotesSig s q.1 v.sig ∧ DenotesTerm s q.2 v.value) built.val values := by
    apply ready.imp
    intro q v h
    obtain ⟨⟨_, _, den, kind, _, _, _, _⟩, _⟩ := h
    refine ⟨⟨den.name, den.params, den.type⟩, ?_⟩
    have rhs := den.kind
    rw [kind] at rhs
    exact rhs.1
  have roots := (mutual_definitions_roots arenas.keys.tables arenas.terms.store.terms.store
    rep.caches.literals.cached flagged inserted).1
  have rootView : k.isRoot = true → k.view.isSome := by
    intro root
    have active := (rootActive (rep.views.rootEq.trans root)).1
    cases view : k.view with
    | none => rw [rep.views.viewMatch.1.mpr view] at active; cases active
    | some => rfl
  have viewOK := mutual_declare_view_ok rep rootView layout aligned roots
  have checks : Model.Checks (List.nil : List Model.Name) k.toK.entries d modelRows :=
    fun _ _ _ _ _ => ⟨⟨⟩⟩
  have step : Model.KM.Step blake3 k (.session (.declare d)) .ok k' := by
    apply Model.KM.Step.declareNow rep.notFailed.2 (by trivial) layout checks
    · intro _ _ impossible
      cases impossible
    · exact viewOK
  have members := lowered_mutual_members arenas.keys arenas.terms lengths lowered
  have identity (q) (mem : q ∈ built.val) : q.1.identity = none := by
    obtain ⟨_, _, rel⟩ := Model.forall₂_mem_left ready mem
    obtain ⟨⟨_, _, _, _, _, _, none, _⟩, _⟩ := rel
    exact none
  obtain ⟨growth, healthy, viewsEq, rootEq, termEq, namesEq, keysEq, packed, live, marks, identities, lookups⟩ :=
    mutual_definitions_packed_frame entry rep (fun q mem => (members q mem).1) (fun q mem => (members q mem).2)
      identity inserted
  have closed := (mutual_definition_block_facts arenas.keys.tables arenas.terms.store rep.live
    rep.caches.declsClosed rep.caches.literals inner).1
  let extra := values.map (fun v => mutualSingleton (safetyOfRaw safety) u p v)
  have extras : List.Forall₂ (fun q e => RowOK s.t s.env q.1 ∧ e.checked = true) built.val extra := by
    change List.Forall₂ _ _ (values.map _)
    rw [List.forall₂_map_right_iff]
    apply ready.imp
    intro q v related
    obtain ⟨⟨_, _, den, kind, unsafeEq, partialEq, _, _⟩, ty, value, ctx, validated⟩ := related
    have ordinary : plainKind q.1.kind := by rw [kind]; trivial
    have valueClosed (val : U32) (hints : env.Hints) (eq : q.1.kind = .Definition val hints) : TermClosed s.t val := by
      rw [kind] at eq
      cases eq
      exact value
    have safe (text : Str) (named : arenaCell s.env.names q.1.name.val = some text) (mem : text ∈ reservedTexts) :
        q.1.unsafe_ = false ∧ q.1.«partial» = false := by
      have rowFlag : q.1.unsafe_ = true ∨ q.1.«partial» = true := by rw [unsafeEq, partialEq]; exact flags
      obtain ⟨spelling, shown, _, ordinaryShape⟩ := flagged_validation_name rowFlag validated
      cases Option.some.inj (named.symm.trans shown)
      obtain ⟨_, reservedShape⟩ := reserved_shape_reserved mem
      cases Result.ok_injective (ordinaryShape.symm.trans reservedShape)
    exact ⟨(plain_row_admissible_of_arenas arenas.keys arenas.terms den ordinary ty valueClosed safe).2.2, rfl⟩
  have totals : NameMapTotal s.env := fun text => rep.packed.nameMapFlat.total text trivial
  obtain ⟨caches, jobs⟩ := mutual_definitions_caches_jobs rep.live arenas.terms arenas.keys.tables
    (repM_active_route_total rep inv) totals rep.caches rep.jobs flagged extras inserted closed
  have allChecked : SingletonDefs extra := by
    intro e mem
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, _, _, _, rfl, rfl⟩
  have jobs' : RepJobs before k'.toK g' := by
    have shape : k'.toK = { k.toK with entries := k.toK.entries ++ [entry.toEntry] } := by simp [k', Model.KM.toK]
    rw [shape]
    exact regroup_jobs allChecked rfl jobs
  have modelLayout : Model.RowsOfMutualFlagged k.toK.entries values (safetyOfRaw safety) modelRows := layout
  have postQuot : QuotEqNameM6 k' := by
    intro e mem r atRow q fam equality kind
    rcases List.mem_append.mp mem with old | new
    · exact quot e old r atRow q fam equality kind
    · cases List.mem_singleton.mp new
      change r ∈ modelRows at atRow
      rw [modelLayout.2.2.2.2] at atRow
      obtain ⟨value, atValue, rfl⟩ := List.mem_map.mp atRow
      cases kind
  let raws := built.val.map Prod.fst
  have rowOrder : List.Forall₂ (DenotesRow s) raws entry.rows := by
    rw [List.forall₂_map_left_iff]
    exact denotedRows
  have rowFresh (d : env.Decl) (mem : d ∈ raws) : g.rows d.name = none := by
    obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem
    exact (valid q found).1
  have definitions (d : env.Decl) (mem : d ∈ raws) : ∃ v hints, d.kind = .Definition v hints := by
    obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem
    obtain ⟨hint, kind⟩ := (members q found).2
    exact ⟨q.2, hint, kind⟩
  have noQuotient (d : env.Decl) (mem : d ∈ raws) (input : parse.Input) (q : Model.QuotKind) (fam eq : Model.Name)
      (den : DenotesKind input d.kind (.quotient q fam eq)) : False := by
    obtain ⟨_, _, kind⟩ := definitions d mem
    rw [kind] at den
    exact den
  have rowLookup (key : U32) (row : env.Decl) :
      rows key = some row ↔ g.rows key = some row ∨ (row ∈ raws ∧ row.name = key) := by
    rw [lookups key row]
    constructor
    · rintro (old | ⟨q, mem, named, keyEq⟩)
      · exact .inl old
      · exact .inr ⟨List.mem_map.mpr ⟨q, mem, named⟩, keyEq⟩
    · rintro (old | ⟨member, keyEq⟩)
      · exact .inl old
      · obtain ⟨q, mem, named⟩ := List.mem_map.mp member
        exact .inr ⟨q, mem, named, keyEq⟩
  obtain ⟨nd, no, rd, ro, count, bound⟩ := rep.views.declarationCounts
  obtain ⟨next, nextCount, length⟩ : ∃ next, mapLen before.env.decls = .ok next ∧
        next.val = k.effectiveRows.length + modelRows.length := by
    have fits := effectiveRows_room_at_fresh_keys rep (Model.KM.allRows_names_nodup inv) unique
      (fun key mem => by obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem; exact (valid q found).1)
      le_rfl rep.packed.bounded.names
      (fun key mem => by obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem; exact (members q found).1.names.1)
    rcases mutual_scan_start arenas.terms arenas.keys.tables flagged inserted with ⟨_, impossible, _⟩ |
      ⟨names, scope, mid, iter, outcome, _, _, frame, atMembers, insertion, returned⟩
    · cases impossible
    · rcases outcome with ⟨ready⟩ | ⟨⟨res, refused⟩⟩
      · have same := congrArg Prod.snd returned
        change before = ready at same
        subst ready
        obtain ⟨next, nextCount, length⟩ := mutual_insert_decl_count iter mid _ insertion _
          (frame.fields.env.symm ▸ rep.packed.envRows) nd (frame.fields.env.symm ▸ rd)
          (by rwa [count, atMembers, ← List.length_map (f := fun q : env.Decl × U32 => q.1.name)]) before rfl
        have rowLength := denotedRows.length_eq
        rw [atMembers, rowLength] at length
        exact ⟨next, nextCount, by rw [length, count]⟩
      · have impossible := congrArg Prod.fst returned
        change .Ok () = res at impossible
        subst res
        exact (mutual_insert_loop_err _ _ _ _ _ insertion _ rfl).elim

  change out = published at returned
  cases view : k.view with
  | none =>
    have idle := rep.views.viewMatch.1.mpr view
    have noCurrent : body.2.2.1.views.current = none := by
      change before.views.current = none
      rwa [viewsEq]
    have final : out = before := by
      simpa [declareSucceeded, noCurrent, ← returned] using registered
    have positive : 0 < modelRows.length := by
      have len := decoded.length_eq
      have fromValues := keyNames.length_eq
      simp only [List.length_map] at fromValues
      have n : 0 < raw.val.length := List.length_pos_iff.mpr nonempty
      have builtLength := denotedRows.length_eq
      omega
    have views : RepViews before k' rows :=
      append_inactive_block_views rep.views rep.packed.envRows arenas.keys inv view
        viewsEq rootEq termEq namesEq keysEq rowFresh
        (rowOrder.imp (fun _ _ den => den.mono growth))
        (fun d mem _ _ _ kind _ => (noQuotient d mem before _ _ _ kind).elim)
        rowLookup (by simp [entry, view]) (by
          cases hr : s.root
          · rfl
          · have active := (rootActive hr).1
            rw [idle] at active
            cases active)
        ⟨next, no, nextCount, viewsEq.symm ▸ ro, length, by omega⟩
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      rep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        obtain ⟨rawRow, rawMem, den⟩ := Model.forall₂_mem_right rowOrder hr
        obtain ⟨_, _, hk⟩ := definitions rawRow rawMem
        have hdk := den.kind; rw [hk] at hdk
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · cases rk : r.kind <;> rw [rk] at hdk hf <;> simp [DenotesKind, Model.Kind.isFormer] at hdk hf
        · rw [hc] at hdk; cases hdk
    rw [final]
    exact ⟨k', g', d, ⟨decoded, rfl⟩, step, growth, postQuot, (fun active => by simp [idle] at active),
      ⟨⟨healthy, rep.notFailed.2⟩, packed, closed.partialShape, live, views, marks, caches, jobs', identities,
        by simpa [k', Model.KM.toK] using hprefixSafe⟩⟩
  | some v =>
    obtain ⟨ordinal, _, active, _⟩ := rep.views.viewMatch.2.2.1 v view
    obtain ⟨declNames, noTypes⟩ := mutual_declaration_names named
    have registeredNames : (alloc.vec.Vec.deref names).val = raws.map env.Decl.name := by
      rw [vec_deref_val, declNames, mutual_lowered_names arenas.keys lengths lowered, List.map_map]
      rfl
    have freshFlag : flag = true := vacancy.mpr (fun key mem => by
      have hit : key ∈ raws.map env.Decl.name := registeredNames ▸ (vec_deref_val names).symm ▸ mem
      obtain ⟨rawRow, found, rfl⟩ := List.mem_map.mp hit
      rw [rep.packed.envRows.map, rowFresh rawRow found])
    have register : parse.views.Input.register_installed before (alloc.vec.Vec.deref names)
        (alloc.vec.Vec.deref types) = .ok out := by
      have beforeActive : body.2.2.1.views.current = some ordinal := viewsEq.symm ▸ active
      simpa only [declareSucceeded, freshFlag, beforeActive, Option.isSome_some, Bool.true_eq,
        true_and, ↓reduceIte, ← returned] using registered
    have screenedOK : screen = .Ok () := by
      cases screen with
      | Ok u => cases u; rfl
      | Err e =>
        simp [declareAndThenReply] at dispatched
        cases dispatched
    have modelFresh (r : Model.Row) (mem : r ∈ entry.rows) : Model.FreshName k.toK.entries r.name := by
      change r ∈ modelRows at mem
      rw [modelLayout.2.2.2.2] at mem
      obtain ⟨value, atValue, rfl⟩ := List.mem_map.mp mem
      exact (modelLayout.2.2.2.1 value atValue).2.1
    have noRecursor (row : env.Decl) (mem : row ∈ raws) :
        ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      obtain ⟨value, hint, kind⟩ := definitions row mem
      intro _ _ _ _ _ _ _ impossible
      rw [kind] at impossible
      cases impossible
    obtain ⟨middle, capture, beforeShape, _, _, _, nameMap, _, _, _⟩ := mutual_definitions_ok
      arenas.terms.store rep.live (fun q mem => ⟨(members q mem).2, (members q mem).1.names.1⟩) inserted
    obtain ⟨sp, cx, gen, captured⟩ := capture
    have rootViewEq : before.root_view = s.root_view := by
      change body.2.2.1.root_view = s.root_view
      rw [beforeShape, captured]
    have fpEq : before.fingerprints = s.fingerprints := by
      change body.2.2.1.fingerprints = s.fingerprints
      rw [beforeShape, captured]
    have distinct : (alloc.vec.Vec.deref names).val.Nodup := by
      rw [registeredNames]
      simpa only [raws, List.map_map, Function.comp_def] using unique
    have typesEq : (alloc.vec.Vec.deref types).val = [] := (vec_deref_val types).trans noTypes
    have owned : entry.owner = some v.module := by simp [entry, view]
    have screenFact := screen_copy_members (screenedOK ▸ screened)
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      rep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        obtain ⟨rawRow, rawMem, den⟩ := Model.forall₂_mem_right rowOrder hr
        obtain ⟨_, _, hk⟩ := definitions rawRow rawMem
        have hdk := den.kind; rw [hk] at hdk
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · cases rk : r.kind <;> rw [rk] at hdk hf <;> simp [DenotesKind, Model.Kind.isFormer] at hdk hf
        · rw [hc] at hdk; cases hdk
    obtain ⟨growth, eqRoute, post⟩ :=
      register_checked_block entry rep inv view viewsEq rootEq rootViewEq termEq namesEq keysEq nameMap fpEq
        rowFresh rowOrder rowLookup noQuotient noRecursor
        (fun r mem => maskRow_of_fresh_name inv view (modelFresh r mem).2.1)
        modelFresh rfl owned registeredNames typesEq distinct screenFact
        (fun hr => freshFlag ▸ (rootActive hr).2) nextCount length register hprefixSafe
        ⟨healthy, packed, closed.partialShape, live, marks, caches, jobs', identities⟩
    exact ⟨k', g', d, ⟨decoded, rfl⟩, step, growth, postQuot, eqRoute, post⟩


/-! ## Quotient checker readback

The checker finds a family by traversing the declaration's type and testing the installed
constants it encounters. Relate the first successful test to the family in the model signature.
-/

private abbrev FamilyPredicate :=
  quotient.family.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool

private abbrev FamilySeen :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private def nodeFamily (node : expr_ast.Node) (key : U32) : Prop :=
  ∃ ls, node = .Const key ls

private theorem quotient_family_test {s : parse.Input} {rows : U32 → Option env.Decl} {key : U32}
    {candidate : Option (alloc.sync.Arc env.Decl)} {flag : Bool}
    (table : EnvRows s.env rows)
    (read : memberRow s key = .ok candidate)
    (test : core.option.Option.is_some_and
      (quotient.single_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcDeclBool FamilyPredicate)
      candidate () = .ok flag) :
    flag = true ↔ ∃ d, rows key = some d ∧ d.kind = .Quot "type" := by
  have candidateEq : rows key = candidate := Result.ok_injective ((table.map key).symm.trans read)
  rw [candidateEq]
  cases candidate with
  | none =>
    simp [core.option.Option.is_some_and] at test
    simp [← test]
  | some d =>
    change (quotient.single_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcDeclBool.call_once
      FamilyPredicate () d) = .ok flag at test
    unfold quotient.single_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcDeclBool.call_once at test
    simp only [lift, bind_ok] at test
    change quotient.family.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool.call () d.kind = .ok flag at test
    unfold quotient.family.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool.call at test
    cases kind : d.kind <;> simp only [kind] at test ⊢
    all_goals try (cases Result.ok_injective test; simp [kind])
    rename_i tag
    obtain ⟨b, compared, finished⟩ := bind_eq_ok test
    unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq at compared
    obtain ⟨encoded, codec, compared⟩ := bind_eq_ok compared
    have readback : tag = "type" ↔ encoded = toStr "type" :=
      (strOfString_eq_toStr codec (lit_fits "type" (by decide))).symm
    by_cases same : encoded = toStr "type"
    · simp [same] at compared
      subst b
      simp only [↓reduceIte] at finished
      cases Result.ok_injective finished
      simp [kind, readback.mpr same]
    · simp [same] at compared
      subst b
      simp only [Bool.false_eq_true, ↓reduceIte] at finished
      cases Result.ok_injective finished
      have neq : tag ≠ "type" := fun h => same (readback.mp h)
      simp [kind, neq]

private def FamilyWalkOK (s : parse.Input) (family : U32) (found : Option U32)
    (seen : FamilySeen) (todo : List U32) : Prop :=
  ∀ e, SetMem seen e →
    ∃ node, termCell s.t.scope e.val = some node ∧
      (nodeFamily node family → found = some family) ∧
      ∀ c ∈ nodeChildren node, SetMem seen c ∨ c ∈ todo

private theorem quotient_family_walk {s : parse.Input} {rows : U32 → Option env.Decl} {family : U32}
    (packed : RepPacked s rows)
    (within : U32 → Prop)
    (closed : ∀ e node, within e → termCell s.t.scope e.val = some node → ∀ c ∈ nodeChildren node, within c)
    (unique : ∀ e n ls, within e → termCell s.t.scope e.val = some (.Const n ls) →
      ((∃ d, rows n = some d ∧ d.kind = .Quot "type") ↔ n = family)) :
    ∀ todo found seen out,
      quotient.single_constant_loop FamilyPredicate todo s () found seen = .ok out →
      (found = none ∨ found = some family) →
      FamilyWalkOK s family found seen todo.val →
      (∀ e ∈ todo.val, within e) →
      out = some family ∨ (found = none ∧
        ∃ done : U32 → Prop,
          (∀ e, SetMem seen e → done e) ∧ (∀ e ∈ todo.val, done e) ∧
          ∀ e, done e → ∃ node, termCell s.t.scope e.val = some node ∧
            ¬ nodeFamily node family ∧ ∀ c ∈ nodeChildren node, done c) := by
  partial_induct quotient.single_constant_loop
  intro loop ih todo found seen out call tracked walk bounded
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  rcases vec_pop_spec popped with ⟨rfl, empty⟩ | ⟨e, rfl, contents⟩
  · have output := Result.ok_injective call
    rcases tracked with none | detected
    · refine .inr ⟨none, SetMem seen, fun _ mem => mem, by simp [empty], ?_⟩
      intro e visited
      obtain ⟨node, read, hits, after⟩ := walk e visited
      refine ⟨node, read, ?_, ?_⟩
      · intro hit
        rw [none] at hits
        cases hits hit
      · intro c mem
        exact (after c mem).resolve_right (by simp [empty])
    · exact .inl (output.symm.trans detected)
  · have withinHead : within e := bounded _ (contents.symm ▸ List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨⟨fresh, seen'⟩, inserted, call⟩ := bind_eq_ok call
    obtain ⟨_, already, relation⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 inserted
    have poppedSeen := (relation e).mpr (.inl rfl)
    have retained (h : U32) (mem : SetMem seen h) : SetMem seen' h := (relation h).mpr (.inr mem)
    have finish (extra : List U32) (next : alloc.vec.Vec U32) (updated : Option U32)
        (nextEq : next.val = rest.val ++ extra)
        (tracked' : updated = none ∨ updated = some family)
        (sameFound : found = some family → updated = some family)
        (atNew : ∃ node, termCell s.t.scope e.val = some node ∧
          (nodeFamily node family → updated = some family) ∧
          (∀ c ∈ extra, c ∈ nodeChildren node) ∧
          ∀ c ∈ nodeChildren node, SetMem seen' c ∨ c ∈ next.val)
        (recur : loop next updated seen' = .ok out) :
        out = some family ∨ (found = none ∧
          ∃ done : U32 → Prop,
            (∀ h, SetMem seen h → done h) ∧ (∀ h ∈ todo.val, done h) ∧
            ∀ h, done h → ∃ node, termCell s.t.scope h.val = some node ∧
              ¬ nodeFamily node family ∧ ∀ c ∈ nodeChildren node, done c) := by
      have prior : FamilyWalkOK s family updated seen' next.val := by
        intro h visited
        rcases (relation h).mp visited with rfl | earlier
        · obtain ⟨node, read, hit, _, children⟩ := atNew
          exact ⟨node, read, hit, children⟩
        · obtain ⟨node, read, hit, children⟩ := walk h earlier
          refine ⟨node, read, fun atFamily => sameFound (hit atFamily), ?_⟩
          intro c child
          rcases children c child with visited | pending
          · exact .inl (retained c visited)
          · rw [contents] at pending
            rcases List.mem_append.mp pending with prior | justPopped
            · exact .inr (nextEq.symm ▸ List.mem_append_left _ prior)
            · exact .inl (List.mem_singleton.mp justPopped ▸ poppedSeen)
      have withinNext : ∀ c ∈ next.val, within c := by
        intro c mem
        rw [nextEq] at mem
        rcases List.mem_append.mp mem with pending | pushed
        · exact bounded _ (contents.symm ▸ List.mem_append_left _ pending)
        · obtain ⟨node, read, _, children, _⟩ := atNew
          exact closed _ node withinHead read c (children c pushed)
      rcases ih next updated seen' out recur tracked' prior withinNext with done | ⟨miss, closure, seenAll, nextAll, closed⟩
      · exact .inl done
      · have old : found = none := by
          refine tracked.resolve_right ?_
          intro was
          rw [sameFound was] at miss
          cases miss
        refine .inr ⟨old, closure, fun h mem => seenAll h (retained h mem), ?_, closed⟩
        intro h mem
        rw [contents] at mem
        rcases List.mem_append.mp mem with pending | wasPopped
        · exact nextAll h (nextEq.symm ▸ List.mem_append_left _ pending)
        · exact seenAll h (List.mem_singleton.mp wasPopped ▸ poppedSeen)
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    cases decision : fresh
    · simp only [decision, Bool.false_eq_true, ↓reduceIte] at call
      apply finish (List.nil : List U32) rest found (by simp) tracked id ?_ call
      obtain ⟨node, read, hit, children⟩ := walk e (already decision)
      refine ⟨node, read, hit, by simp, ?_⟩
      intro c child
      rcases children c child with visited | pending
      · exact .inl (retained c visited)
      · rw [contents] at pending
        rcases List.mem_append.mp pending with prior | justPopped
        · exact .inr prior
        · have eq : c = e := List.mem_singleton.mp justPopped
          exact .inl (eq.symm ▸ poppedSeen)
    · simp only [decision, ↓reduceIte] at call
      obtain ⟨store, deref, call⟩ := bind_eq_ok call
      have actualStore : store = s.t.scope := (Result.ok_injective deref).symm
      subst store
      obtain ⟨view, atView, call⟩ := bind_eq_ok call
      have stored : e.val < termLen s.t.scope := by
        have run := atView
        unfold scope_backend.Storage.view_node at run
        simp only [lift, bind_ok] at run
        obtain ⟨p, read, _⟩ := bind_eq_ok run
        have hc := arenaCell_of_index (α := scope_backend.PackedNode) read
        rw [cast_usize_val] at hc
        exact packed.terms.phys.store.terms.store.packed.some_lt hc
      obtain ⟨raw, decoded⟩ := packed.terms.phys.store.terms.decodes e stored
      obtain ⟨node, cell⟩ : ∃ node, termCell s.t.scope e.val = some node := by
        cases decoded <;> exact ⟨_, ‹_›⟩
      have decoded := view_node_cell atView cell
      cases view
      case Const n ls =>
        obtain ⟨_, _, us, _, _, _, rfl, _⟩ := decoded
        obtain ⟨selection, selected, call⟩ := bind_eq_ok call
        obtain ⟨map, mapAt, selected⟩ := bind_eq_ok selected
        unfold env.Environment.impl.decls at mapAt
        cases Result.ok_injective mapAt
        obtain ⟨candidate, lookedUp, selected⟩ := bind_eq_ok selected
        obtain ⟨accepted, test, selected⟩ := bind_eq_ok selected
        have hit := (quotient_family_test packed.envRows lookedUp test).trans (unique e n us withinHead cell)
        cases accepted with
        | false =>
          have different : n ≠ family := fun same => Bool.noConfusion (hit.mpr same)
          simp only [Bool.false_eq_true, ↓reduceIte] at selected
          cases Result.ok_injective selected
          simp only [bind_ok] at call
          apply finish (List.nil : List U32) rest found (by simp) tracked id ?_ call
          refine ⟨.Const n us, cell, ?_, by simp, by simp [nodeChildren]⟩
          rintro ⟨_, eq⟩
          exact (different (expr_ast.Node.Const.inj eq).1).elim
        | true =>
          have same := hit.mp rfl
          subst n
          simp only [↓reduceIte] at selected
          obtain ⟨conflict, conflictAt, selected⟩ := bind_eq_ok selected
          have noConflict : conflict = false := by
            rcases tracked with rfl | rfl
            · exact (Result.ok_injective conflictAt).symm
            · change Result.ok (family != family) = .ok conflict at conflictAt
              simpa using (Result.ok_injective conflictAt).symm
          rw [noConflict] at selected
          simp only [Bool.false_eq_true, ↓reduceIte] at selected
          cases Result.ok_injective selected
          simp only [bind_ok] at call
          exact finish (List.nil : List U32) rest (some family) (by simp) (.inr rfl) (fun _ => rfl)
            ⟨.Const family us, cell, fun _ => rfl, by simp, by simp [nodeChildren]⟩ call
      case App a b | Lam a b | Pi a b =>
        subst node
        obtain ⟨shape, tagged, call⟩ := bind_eq_ok call
        cases Result.ok_injective tagged
        obtain ⟨returned, pushed, call⟩ := bind_eq_ok call
        obtain ⟨todoA, pushA, pushed⟩ := bind_eq_ok pushed
        obtain ⟨todoB, pushB, pushed⟩ := bind_eq_ok pushed
        cases Result.ok_injective pushed
        simp only at call
        have order : todoB.val = rest.val ++ [a, b] := by
          rw [Layered.Check.vec_push_val pushB, Layered.Check.vec_push_val pushA, List.append_assoc]
          rfl
        apply finish [a, b] todoB found order tracked id ?_ call
        refine ⟨_, cell, by simp [nodeFamily], (fun _ mem => mem), ?_⟩
        intro c mem
        exact .inr (order.symm ▸ List.mem_append_right _ mem)
      case Let a b c =>
        subst node
        obtain ⟨returned, moved, call⟩ := bind_eq_ok call
        obtain ⟨todoA, pushA, moved⟩ := bind_eq_ok moved
        obtain ⟨todoB, pushB, moved⟩ := bind_eq_ok moved
        obtain ⟨todoC, pushC, moved⟩ := bind_eq_ok moved
        cases Result.ok_injective moved
        simp only [bind_ok] at call
        have order : todoC.val = rest.val ++ [a, b, c] := by
          rw [Layered.Check.vec_push_val pushC, Layered.Check.vec_push_val pushB, Layered.Check.vec_push_val pushA]
          simp [List.append_assoc]
        apply finish [a, b, c] todoC found order tracked id ?_ call
        refine ⟨_, cell, by simp [nodeFamily], (fun _ mem => mem), ?_⟩
        intro h mem
        exact .inr (order.symm ▸ List.mem_append_right _ mem)
      case Proj n i a =>
        subst node
        obtain ⟨returned, moved, call⟩ := bind_eq_ok call
        obtain ⟨todoA, pushA, moved⟩ := bind_eq_ok moved
        cases Result.ok_injective moved
        simp only [bind_ok] at call
        have order := Layered.Check.vec_push_val pushA
        apply finish (List.singleton a) todoA found order tracked id ?_ call
        refine ⟨_, cell, by simp [nodeFamily], (fun _ mem => mem), ?_⟩
        intro h mem
        exact .inr (order.symm ▸ List.mem_append_right _ mem)
      case Nat | Str =>
        obtain ⟨_, rfl⟩ := decoded
        simp only [bind_ok] at call
        exact finish (List.nil : List U32) rest found (by simp) tracked id
          ⟨_, cell, by simp [nodeFamily], by simp, by simp [nodeChildren]⟩ call
      all_goals
        subst node
        simp only [bind_ok] at call
        exact finish (List.nil : List U32) rest found (by simp) tracked id
          ⟨_, cell, by simp [nodeFamily], by simp, by simp [nodeChildren]⟩ call

private theorem quotient_family_readback {s : parse.Input} {rows : U32 → Option env.Decl}
    {d : env.Decl} {family : U32} {out : Option U32} {tm : Model.Term} {tag : String}
    (packed : RepPacked s rows)
    (unique : ∀ n, ConstReach (termCell s.t.scope) d.ty n →
      ((∃ d, rows n = some d ∧ d.kind = .Quot "type") ↔ n = family))
    (rawKind : d.kind = .Quot tag) (member : tag ≠ "type")
    (denoted : DenotesTerm s d.ty tm) (fragment : QuotientSignature tm)
    (inType : ConstReach (termCell s.t.scope) d.ty family)
    (call : quotient.family s d = .ok out) :
    out = some family := by
  unfold quotient.family at call
  simp only [rawKind] at call
  obtain ⟨isType, checked, call⟩ := bind_eq_ok call
  have asMember : isType = false := by
    unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq at checked
    obtain ⟨encoded, codec, checked⟩ := bind_eq_ok checked
    have ne : encoded ≠ toStr "type" := fun h =>
      member ((strOfString_eq_toStr codec (lit_fits "type" (by decide))).mp h)
    simpa [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, ne] using (Result.ok_injective checked).symm
  rw [asMember] at call
  simp only [Bool.false_eq_true, ↓reduceIte] at call
  unfold quotient.single_constant at call
  simp only [lift, bind_ok] at call
  obtain ⟨seen, initialized, call⟩ := bind_eq_ok call
  have empty : ∀ h, ¬ SetMem seen h := by
    obtain ⟨set, created, empty⟩ := Leap.Refinement.Models.hashSet_default_spec
      (T := U32) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault (by rfl)
    cases Result.ok_injective (initialized.symm.trans created)
    intro h mem
    apply empty h
    simpa [SetMem, Leap.Refinement.Models.hashSetMem, KernelModel.FiniteMap.lookup, List.find?_isSome] using mem
  let within := fun e => ∀ n, ConstReach (termCell s.t.scope) e n →
    ConstReach (termCell s.t.scope) d.ty n
  have closedWithin : ∀ e node, within e → termCell s.t.scope e.val = some node →
      ∀ c ∈ nodeChildren node, within c := by
    intro e node allowed cell c child n hit
    exact allowed n (.child cell child hit)
  have uniqueWithin : ∀ e n ls, within e → termCell s.t.scope e.val = some (.Const n ls) →
      ((∃ d, rows n = some d ∧ d.kind = .Quot "type") ↔ n = family) := by
    intro e n ls allowed cell
    exact unique n (allowed n (.here cell (by simp [nodeConsts])))
  rcases quotient_family_walk packed within closedWithin uniqueWithin _ none seen out call (.inl rfl)
      (fun h seen => (empty h seen).elim) (by intro e mem; rw [List.mem_singleton.mp mem]; exact fun _ h => h)
    with yes | ⟨_, closed, _, start, step⟩
  · exact yes
  have root : closed d.ty := start _ (List.mem_singleton_self _)
  have impossible {e} (reaches : ConstReach (termCell s.t.scope) e family) :
      ∀ sub, DenotesTerm s e sub → QuotientSignature sub → closed e → False := by
    clear uniqueWithin unique inType
    induction reaches with
    | here cell mem =>
      intro eTm den good visited
      obtain ⟨node, read, notHit, _⟩ := step _ visited
      rw [cell] at read
      cases Option.some.inj read
      cases den <;> simp only [QuotientSignature] at good
      all_goals
        rename_i found
        rw [cell] at found
        cases Option.some.inj found
        simp [nodeConsts] at mem
      all_goals exact notHit ⟨_, by rw [mem]⟩
    | child cell member below ih =>
      intro eTm den good visited
      obtain ⟨node, read, _, children⟩ := step _ visited
      rw [cell] at read
      cases Option.some.inj read
      obtain ⟨sub, subDen, subGood⟩ := quotient_signature_child den good cell member
      exact ih step sub subDen subGood (children _ member)
  exact (impossible inType tm denoted fragment root).elim

private def quotientTag : Model.QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

private theorem quotient_wire_tag (q : Model.QuotKind) :
    strToUTF8? (toStr (quotientTag q)) = some (quotientTag q) := by
  cases q <;> exact quotient_ascii_decode (by decide) (by decide)

private theorem quotient_kind_readback {tag : String} {q : Model.QuotKind}
    (read : quotKindOfStr? tag = some q) : tag = quotientTag q := by
  by_cases ty : tag = "type"
  · subst tag
    cases Option.some.inj read
    rfl
  by_cases ct : tag = "ctor"
  · subst tag
    cases Option.some.inj read
    rfl
  by_cases lf : tag = "lift"
  · subst tag
    cases Option.some.inj read
    rfl
  by_cases ind : tag = "ind"
  · subst tag
    cases Option.some.inj read
    rfl
  simp [quotKindOfStr?] at read

private theorem quotient_row_schema {before : List Model.Entry} {d : Model.Decl} {rs : List Model.Row} (h : Model.RowsOf before d rs)
    {r : Model.Row} {qk : Model.QuotKind} {fam eqName : Model.Name} (hr : r ∈ rs)
    (hk : r.kind = .quotient qk fam eqName) :
    (qk = .type → fam = r.name) ∧
    ∃ mk, r.params.length = Model.quotArity qk ∧
      r.type = Model.canonicalQuotTypeAt qk fam mk eqName r.params ∧
      Model.HasCanonicalEqAt eqName (Model.logical before) ∧
      (qk = .ind → ∃ ctor ∈ Model.logical before,
        ctor.name = mk ∧ ctor.kind = .quotient .ctor fam eqName) ∧
      (qk ≠ .type → ∃ family ∈ Model.logical before,
        family.name = fam ∧ family.kind = .quotient .type fam eqName) := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
  | quotient sig qk' =>
    obtain ⟨fam', mk', eq', arity, _, _, _, canonicalEq, _, self, family, ctor, schema, rfl⟩ := h
    simp only [List.mem_singleton] at hr
    subst hr
    simp only [Model.Kind.quotient.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    exact ⟨self, mk', arity, schema, canonicalEq, ctor, fun member => (family member).1⟩
  | «inductive» np types => exact absurd hk (Model.BlockRows.not_quotient h r hr qk fam eqName)
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
    cases hk

private theorem quotient_type_mentions_family {q : Model.QuotKind} {fam mk eq : Model.Name}
    {params : List Model.Name} (member : q ≠ .type) (arity : params.length = Model.quotArity q) :
    fam ∈ (Model.canonicalQuotTypeAt q fam mk eq params).mentions := by
  cases params with
  | nil => cases q <;> simp [Model.quotArity] at arity
  | cons u tail =>
    cases tail with
    | nil =>
      cases q <;> simp_all [Model.quotArity, Model.canonicalQuotTypeAt, Model.Term.mentions]
    | cons v tail =>
      cases tail with
      | nil =>
        cases q <;> simp_all [Model.quotArity, Model.canonicalQuotTypeAt, Model.Term.mentions]
      | cons w tail =>
        cases q <;> simp [Model.quotArity] at arity

private def exportedQuotientKind : Model.QuotKind → Metalean.Export.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

private theorem quotient_name_from_primitive {s : parse.Input} {key : U32}
    {q : Model.QuotKind} {spelling : Str}
    (keys : NameKeysOK s.env)
    (prim : quotient.primitive_name (toStr (quotientTag q)) = .ok (.Ok spelling))
    (read : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names (UScalar.cast .Usize key) = .ok spelling) :
    DenotesName s key (Model.quotName q) := by
  have tagInj : ∀ {a b : Model.QuotKind}, toStr (quotientTag a) = toStr (quotientTag b) → a = b := by
    intro a b same
    have contents := Option.some.inj ((quotient_wire_tag a).symm.trans
      ((congrArg strToUTF8? same).trans (quotient_wire_tag b)))
    cases a <;> cases b <;> simp [quotientTag] at contents ⊢
  have ct : toStr "ctor" ≠ toStr "type" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .ctor) (b := .type) h)
  have lt : toStr "lift" ≠ toStr "type" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .lift) (b := .type) h)
  have it : toStr "ind" ≠ toStr "type" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .ind) (b := .type) h)
  have lc : toStr "lift" ≠ toStr "ctor" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .lift) (b := .ctor) h)
  have ic : toStr "ind" ≠ toStr "ctor" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .ind) (b := .ctor) h)
  have il : toStr "ind" ≠ toStr "lift" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .ind) (b := .lift) h)
  have actual : quotient.primitive_name (toStr (quotientTag q)) =
      .ok (.Ok (toStr (quotientDisplayText (exportedQuotientKind q)))) := by
    cases q <;> simp only [quotientTag, exportedQuotientKind, quotient.primitive_name, quotientDisplayText,
      Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, ct, lt, it, lc, ic, il]
  have text := core.result.Result.Ok.inj (Result.ok_injective (prim.symm.trans actual))
  have atCell := arenaCell_of_index read
  rw [cast_usize_val, text] at atCell
  cases q <;> exact quotient_display_denotes keys.tables _ atCell

private theorem quotient_prerequisites_nonroot_member {s beforeFamily afterFamily afterCtor afterEq : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {q : Model.QuotKind}
    {raw : env.Decl} {family ctor eq : U32}
    (rep : RepM s k g ctr) (nonRoot : s.root = false) (member : q ≠ .type)
    (first : beforeFamily = s)
    (familyStage : ((toStr (quotientTag q) = toStr "type" ∧ family = raw.name ∧ afterFamily = beforeFamily) ∨
      (toStr (quotientTag q) ≠ toStr "type" ∧ quotient.prerequisite beforeFamily (toStr "Quot") = .ok (family, afterFamily))))
    (ctorStage : quotient.prerequisite afterFamily (toStr "Quot.mk") = .ok (ctor, afterCtor))
    (eqStage : quotient.prerequisite afterCtor (toStr "Eq") = .ok (eq, afterEq)) :
    RepM afterEq k g ctr ∧ ArenasExtend s afterEq ∧
    DenotesName afterEq family `Quot ∧ DenotesName afterEq ctor `Quot.mk ∧ DenotesName afterEq eq `Eq ∧
    afterEq = { s with env := afterEq.env } ∧ DeclsKept s.env afterEq.env := by
  subst beforeFamily
  have notType : toStr (quotientTag q) ≠ toStr "type" := by
    intro same
    have contents := (quotient_wire_tag q).symm.trans
      ((congrArg strToUTF8? same).trans (quotient_wire_tag .type))
    cases q <;> simp [quotientTag] at contents member ⊢
  obtain ⟨_, familyStage⟩ := familyStage.resolve_left (fun h => notType h.1)
  obtain ⟨familyRep, familyGrow, familyDen, familyShape, familyKept⟩ :=
    quotient_prerequisite_exact rep nonRoot (.inr (.inl ⟨rfl, show `Quot = `Quot from rfl⟩)) familyStage
  obtain ⟨ctorRep, ctorGrow, ctorDen, ctorShape, ctorKept⟩ :=
    quotient_prerequisite_exact familyRep (by rw [familyShape]; exact nonRoot)
      (.inr (.inr ⟨rfl, show `Quot.mk = `Quot.mk from rfl⟩)) ctorStage
  obtain ⟨eqRep, eqGrow, eqDen, eqShape, eqKept⟩ :=
    quotient_prerequisite_exact ctorRep (by rw [ctorShape, familyShape]; exact nonRoot)
      (.inl ⟨rfl, show `Eq = `Eq from rfl⟩) eqStage
  exact ⟨eqRep, familyGrow.trans (ctorGrow.trans eqGrow), familyDen.mono (ctorGrow.trans eqGrow),
    ctorDen.mono eqGrow, eqDen, by rw [eqShape, ctorShape, familyShape],
    (familyKept.trans ctorKept).trans eqKept⟩

private theorem nonroot_installed_quotient {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : env.Decl} {key : U32}
    {q : Model.QuotKind} {nm : Model.Name}
    (rep : RepM s k g ctr) (quot : QuotEqNameM6 k) (nonRoot : k.isRoot = false)
    (read : g.rows key = some raw) (named : DenotesName s key nm)
    (tag : raw.kind = .Quot (quotientTag q))
    (safe : raw.unsafe_ = false) (total : raw.«partial» = false) :
    ∃ r ∈ Model.logical k.toK.entries, r.name = nm ∧ r.kind = .quotient q `Quot `Eq ∧
      DenotesRow s raw r := by
  obtain ⟨_, member, denoted⟩ := rep.views.effectiveBackward key raw read
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  unfold Model.maskRow at denoted
  split at denoted
  · have impossible := denoted.unsafeEq
    simp [safe] at impossible
  · have names := (rep.packed.envRows.names key raw read ▸ denoted.name).functional named
    have form : ∃ fam eq, old.kind = .quotient q fam eq := by
      have meaning := denoted.kind
      rw [tag] at meaning
      cases kind : old.kind <;> rw [kind] at meaning <;> try exact meaning.elim
      rename_i actual fam eq
      have same : q = actual := by
        have rel : quotKindOfStr? (quotientTag q) = some actual := meaning
        have tagged : quotKindOfStr? (quotientTag q) = some q := by cases q <;> rfl
        exact Option.some.inj (tagged.symm.trans rel)
      exact ⟨fam, eq, by rw [same]⟩
    obtain ⟨fam, eq, kind⟩ := form
    have inM := oldMember
    rw [Model.allRows_toK] at inM
    obtain ⟨e, inModel, inRow⟩ := List.mem_flatMap.mp inM
    obtain ⟨rfl, rfl⟩ : fam = `Quot ∧ eq = `Eq := by
      simpa only [nonRoot, Bool.false_eq_true, ↓reduceIte] using quot e inModel old inRow q fam eq kind
    exact ⟨old, List.mem_filter.mpr ⟨oldMember, by simp [← denoted.unsafeEq, ← denoted.partialEq, safe, total]⟩,
      names, kind, denoted⟩

private theorem visible_of_dependency_check {s : parse.Input} {h : U32}
    (call : parse.views.Input.check_dependency_visibility s h = .ok (.Ok ())) :
    s.views.visible h = .ok true := by
  unfold parse.views.Input.check_dependency_visibility at call
  obtain ⟨b, seen, outcome⟩ := bind_eq_ok call
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at outcome
    obtain ⟨_, _, outcome⟩ := bind_eq_ok outcome
    cases Result.ok_injective outcome
  · exact seen

private theorem model_quotient_dependency {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {key : U32} {nm : Model.Name}
    (rep : RepM s k g ctr) (named : DenotesName s key nm)
    (existsRow : nm ∈ (Model.allRows k.toK.entries).map Model.Row.name)
    (visible : s.views.visible key = .ok true) :
    nm ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k nm := by
  obtain ⟨r, mem, isName⟩ := List.mem_map.mp existsRow
  have effective : Model.maskRow k.masked r ∈ k.effectiveRows := List.mem_map_of_mem mem
  obtain ⟨h, raw, found, den⟩ := rep.views.effectiveForward _ effective
  have namePreserved : (Model.maskRow k.masked r).name = r.name := by
    unfold Model.maskRow
    split <;> rfl
  have same := DenotesName.inj rep.packed.keys.keys named
    ((namePreserved.trans isName) ▸ (rep.packed.envRows.names h raw found ▸ den.name))
  have installed : (g.rows key).isSome := Option.isSome_iff_exists.mpr ⟨raw, same.symm ▸ found⟩
  exact ⟨existsRow, (rep.views.viewMatch.2.2.2 _ _ installed named).mp visible⟩

private theorem nonroot_quotient_family_owner {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {key : U32} {raw : env.Decl} {r : Model.Row}
    (rep : RepM s k g ctr) (read : g.rows key = some raw) (denoted : DenotesRow s raw r)
    (owner : s.views.owners.owner key = .ok s.views.current) :
    k.ownerOf r.name = k.view.map (·.module) := by
  obtain ⟨o, oAt, missing, source⟩ := rep.views.ownersMatch.2 key raw r read denoted
  have same : o = s.views.current := Result.ok_injective (oAt.symm.trans owner)
  cases view : k.view with
  | none =>
    have current := rep.views.viewMatch.1.mpr view
    exact missing.mp (same.trans current)
  | some v =>
    obtain ⟨ord, idx, current, moduleAt, mapped, incl, _⟩ := rep.views.viewMatch.2.2.1 v view
    obtain ⟨otherIdx, otherMap, otherModule⟩ := source _ (same.trans current)
    have exactIndex : otherIdx = idx :=
      ((rep.views.registryMatch.2.2.2.2.2.2.1 otherIdx idx ord ord otherMap mapped).1).mp rfl
    subst otherIdx
    exact otherModule.trans (congrArg some moduleAt)

private theorem quotient_member_checked_nonroot {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d : env.Decl} {sig : Model.Signature}
    {q : Model.QuotKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = false) (isMember : q ≠ .type)
    (denoted : DenotesSig s d sig) (kind : d.kind = .Quot (quotientTag q))
    (call : quotient.declare s d (toStr (quotientTag q)) = .ok (.Ok (), out)) :
    ∃ checked, RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesSig checked d sig ∧ sig.name = Model.quotName q ∧
      TermClosed checked.t d.ty ∧ sig.params.length = Model.quotArity q ∧
      Model.HasCanonicalEqAt `Eq (Model.logical k.toK.entries) ∧ Model.Visible k `Eq ∧
      sig.type = Model.canonicalQuotTypeAt q `Quot `Quot.mk `Eq sig.params ∧
      (∃ r ∈ Model.logical k.toK.entries, r.name = `Quot ∧ r.kind = .quotient .type `Quot `Eq) ∧
      Model.Visible k `Quot ∧ k.ownerOf `Quot = k.view.map (·.module) ∧
      (q = .ind → (∃ r ∈ Model.logical k.toK.entries, r.name = `Quot.mk ∧ r.kind = .quotient .ctor `Quot `Eq)
        ∧ Model.Visible k `Quot.mk) ∧
      (∃ family familyRaw, DenotesName checked family `Quot ∧ g.rows family = some familyRaw ∧
        familyRaw.kind = .Quot "type" ∧
        parse.views.Input.check_quotient_member checked family (toStr (quotientTag q)) d.name = .ok (.Ok ())) ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨spelling, shown, first, family, selected, mk, atMk, eq, atEq, ctor, checked, t,
    closed, primName, displayed, text, familyStage, nameMk, visibleFamily, visibleMk, nameEq,
    visibleEq, _, _, primitive, memberCheck, validate, insert⟩ := quotient_declare_calls call
  obtain ⟨firstEq, shownEq⟩ : first = s ∧ shown = d.name := by
    rcases displayed with ⟨_, same, named⟩ | ⟨isRoot, _⟩
    · exact ⟨same, named⟩
    · rw [root] at isRoot
      cases isRoot
  subst first
  subst shown
  have canonicalName := denoted.1.functional (quotient_name_from_primitive rep.packed.keys.keys primName text)
  have notType : toStr (quotientTag q) ≠ toStr "type" := by
    intro same
    have contents := (quotient_wire_tag q).symm.trans
      ((congrArg strToUTF8? same).trans (quotient_wire_tag .type))
    cases q <;> simp [quotientTag] at contents isMember ⊢
  obtain ⟨_, nameFamily⟩ := familyStage.resolve_left (fun h => notType h.1)
  have memberAt := memberCheck notType
  obtain ⟨eqRep, namesGrow, familyDen, mkDen, eqDen, eqShape, kept⟩ :=
    quotient_prerequisites_nonroot_member rep root isMember rfl familyStage nameMk nameEq
  obtain ⟨familyEnv, _, selectedShape⟩ := quotient_prerequisite_nonroot root nameFamily
  obtain ⟨ctorEnv, _, ctorShape⟩ := quotient_prerequisite_nonroot
    (inp := selected) (by rw [selectedShape]; exact root) nameMk
  have ctorNonroot : atMk.root = false := by rw [ctorShape, selectedShape]; exact root
  have sigAt := denoted.mono namesGrow
  have wellFormed := packed_quotient_row
    ⟨eqRep.packed.keys.keys, eqRep.packed.terms.phys, eqRep.packed.termNames⟩ sigAt kind
    (by cases q <;> decide)
  have bound {key nm} (den : DenotesName atEq key nm) : key.val < arenaLen atEq.env.names := by
    rw [eqRep.packed.keys.keys.tables.2.2.1]
    cases den <;> exact eqRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  have sound : ∀ key row, g.rows key = some row → row.unsafe_ = false →
      ∃ r ∈ Model.allRows k.toK.entries, DenotesRow atEq row r := by
    intro key row found safe
    obtain ⟨r, mem, den⟩ := eqRep.views.effectiveBackward key row found
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    unfold Model.maskRow at den
    split at den
    · have impossible := den.unsafeEq
      simp [safe] at impossible
    · exact ⟨old, oldMem, den⟩
  have tagEq := quotient_wire_tag q
  have facts := quotient_check_primitive_facts (qk := q) eqRep.packed.terms.phys eqRep.packed.termNames
    eqRep.packed.keys.keys eqRep.packed.envRows eqRep.packed.envNames eqRep.packed.envHandles
    sound inv.base sigAt ⟨wellFormed.handles, wellFormed.names⟩ familyDen mkDen
    (by rintro _ ⟨⟩; exact bound eqDen) tagEq primitive
  obtain ⟨arity, all⟩ := facts.2.2 rfl
  obtain ⟨canonicalEq, schema⟩ := all eq `Eq rfl eqDen
  obtain ⟨checkGrow, checkedRep⟩ := quotient_primitive_live_repM eqRep wellFormed
    (bound familyDen) (bound mkDen) (bound eqDen) primitive
  have eqInstalled : `Eq ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, _, mem, _, same, _⟩ := canonicalEq
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, same⟩
  have eqVis : Model.Visible k `Eq :=
    (model_quotient_dependency eqRep eqDen eqInstalled (visible_of_dependency_check visibleEq)).2
  obtain ⟨requiredFamily, requiredMk⟩ := quotient_primitive_prerequisites eqRep.packed.envRows primitive
  obtain ⟨rawFamily, familyAt, rawFamilyKind, familySafe, familyTotal⟩ := requiredFamily notType
  have nonRoot : k.isRoot = false := eqRep.views.rootEq ▸ (by rw [eqShape]; exact root)
  obtain ⟨modelFamily, inFamily, familyName, familyKind, familyRow⟩ :=
    nonroot_installed_quotient (q := .type) eqRep quot nonRoot familyAt familyDen rawFamilyKind familySafe familyTotal
  have shape := quotient_primitive_frame primitive
  have viewEq : checked.views = s.views := by rw [shape, eqShape]
  have atMkEq : atEq.views = atMk.views := by
    obtain ⟨_, _, atEqShape⟩ := quotient_prerequisite_nonroot (inp := atMk)
      ctorNonroot nameEq
    rw [atEqShape]
  have familyVisible := visible_of_dependency_check (visibleFamily notType)
  rw [← atMkEq] at familyVisible
  have familyVis : Model.Visible k `Quot :=
    (eqRep.views.viewMatch.2.2.2 family `Quot (Option.isSome_iff_exists.mpr ⟨_, familyAt⟩) familyDen).mp familyVisible
  have familyOwner : k.ownerOf `Quot = k.view.map (·.module) := by
    rw [← familyName]
    have owner := (check_quotient_member_ok memberAt).1
    rw [shape] at owner
    exact nonroot_quotient_family_owner eqRep familyAt familyRow owner
  have mkFacts (ind : q = .ind) :
      (∃ r ∈ Model.logical k.toK.entries, r.name = `Quot.mk ∧
        r.kind = .quotient .ctor `Quot `Eq) ∧ Model.Visible k `Quot.mk := by
    have tag : toStr (quotientTag q) = toStr "lift" ∨ toStr (quotientTag q) = toStr "ind" :=
      .inr (by rw [ind]; rfl)
    obtain ⟨raw, atRow, isCtor, safe, total⟩ := requiredMk tag
    obtain ⟨r, mem, ctorName, ctorKind, _⟩ := nonroot_installed_quotient (q := .ctor) eqRep quot nonRoot atRow mkDen isCtor safe total
    have visible := visible_of_dependency_check (visibleMk tag)
    rw [← atMkEq] at visible
    exact ⟨⟨r, mem, ctorName, ctorKind⟩, (eqRep.views.viewMatch.2.2.2 mk `Quot.mk
      (Option.isSome_iff_exists.mpr ⟨raw, atRow⟩) mkDen).mp visible⟩
  have grown := namesGrow.trans checkGrow
  have declsEq : checked.env.decls = s.env.decls := (congrArg (·.env.decls) shape).trans kept.1
  have validation := builtins_validate_quotient_terms kind validate
  have final : checked.insert_decl d = .ok (.Ok (), out) := by
    rw [validation] at insert
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok, alloc.sync.Arc.new] using insert
  have tyClosed := check_closed_ok rep.packed.terms.phys.store closed
  exact ⟨checked, checkedRep, grown, viewEq, declsEq, denoted.mono grown, canonicalName,
    termClosed_mono tyClosed grown.2.2.1, arity, canonicalEq, eqVis, schema,
    ⟨modelFamily, inFamily, familyName, familyKind⟩, familyVis, familyOwner, mkFacts,
    ⟨family, rawFamily, familyDen.mono checkGrow, familyAt, rawFamilyKind, memberAt⟩, final⟩

private theorem quotient_member_model_step {blake3 : List UInt8 → Model.Digest}
    {k : Model.KM} {sig : Model.Signature} {q : Model.QuotKind}
    (member : q ≠ .type)
    (healthy : k.failed = false)
    (rootView : k.isRoot = true → k.view.isSome)
    (named : sig.name = Model.quotName q)
    (arity : sig.params.length = Model.quotArity q) (distinct : sig.params.Nodup)
    (fresh : Model.FreshName k.toK.entries sig.name)
    (canonicalEq : Model.HasCanonicalEqAt `Eq (Model.logical k.toK.entries))
    (eqVisible : Model.Visible k `Eq)
    (schema : sig.type = Model.canonicalQuotTypeAt q `Quot `Quot.mk `Eq sig.params)
    (family : ∃ r ∈ Model.logical k.toK.entries, r.name = `Quot ∧ r.kind = .quotient .type `Quot `Eq)
    (familyVisible : Model.Visible k `Quot)
    (familyOwner : k.ownerOf `Quot = k.view.map (·.module))
    (ctor : q = .ind → (∃ r ∈ Model.logical k.toK.entries,
      r.name = `Quot.mk ∧ r.kind = .quotient .ctor `Quot `Eq) ∧ Model.Visible k `Quot.mk)
    (excluded : ¬ ∃ old ∈ Model.logical k.toK.entries, ∃ eq, old.kind = .quotient q `Quot eq) :
    let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q `Quot `Eq, false, false⟩
    let entry : Model.MEntry := ⟨⟨.quotient sig q, [row], true, []⟩, k.view.map (·.module), false⟩
    Model.KM.Step blake3 k (.session (.declare (.quotient sig q))) .ok
      { k with entries := k.entries ++ [entry] } := by
  intro row entry
  have reserved : Model.ReservedOK (Model.allRows k.toK.entries) row := by
    cases q <;> simp [row, named, Model.quotName, Model.ReservedOK] at member ⊢
  have layout : Model.RowsOfQuot k.toK.entries sig q (List.singleton row) :=
    ⟨`Quot, `Quot.mk, `Eq, arity, distinct, fresh, reserved, canonicalEq, fun _ => ⟨named, rfl, rfl⟩,
      (fun impossible => (member impossible).elim), (fun _ => ⟨family, excluded⟩),
      (fun ind => (ctor ind).1), schema, rfl⟩
  have eqInstalled : `Eq ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨eqRow, _, mem, _, same, _⟩ := canonicalEq
    exact List.mem_map.mpr ⟨eqRow, (List.mem_filter.mp mem).1, same⟩
  have familyInstalled : `Quot ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named, _⟩ := family
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, named⟩
  have ctorInstalled (ind : q = .ind) : `Quot.mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧
      Model.Visible k `Quot.mk := by
    obtain ⟨⟨r, mem, named, _⟩, seen⟩ := ctor ind
    exact ⟨List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, named⟩, seen⟩
  have checks := quotient_rows_checks (sp := []) layout
  apply Model.KM.Step.declareNow healthy (by trivial)
    (show Model.RowsOf k.toK.entries (.quotient sig q) (List.singleton row) from layout) checks
  · intro _ _ impossible
    cases impossible
  · exact quotient_declare_view rootView schema (fun impossible => (member impossible).elim)
      (fun _ => familyOwner) (fun _ => ⟨familyInstalled, familyVisible⟩) ctorInstalled ⟨eqInstalled, eqVisible⟩

private theorem quotient_family_row_matches {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : env.Decl} {key : U32}
    {old : Model.Row}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (logical : old ∈ Model.logical k.toK.entries) (named : DenotesName s key old.name)
    (hit : g.rows key = some raw) : DenotesRow s raw old := by
  have effective := logical
  rw [← Model.KM.inv_effectiveRows_safe_eq inv] at effective
  obtain ⟨h, r, found, related⟩ := rep.views.effectiveForward old (List.mem_filter.mp effective).1
  have same := DenotesName.inj rep.packed.keys.keys named (rep.packed.envRows.names h r found ▸ related.name)
  subst h
  cases Option.some.inj (hit.symm.trans found)
  exact related

private theorem quotient_member_family_readback {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw familyRaw : env.Decl} {family : U32}
    {r : Model.Row} {q : Model.QuotKind} {fam eq : Model.Name} {out : Option U32}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (familyName : DenotesName s family fam)
    (familyRead : g.rows family = some familyRaw) (familyTag : familyRaw.kind = .Quot "type")
    (logical : r ∈ Model.logical k.toK.entries)
    (denotes : DenotesRow s raw r) (kind : r.kind = .quotient q fam eq)
    (member : q ≠ .type)
    (read : quotient.family s raw = .ok out) :
    out = some family := by
  obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK logical
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp present
  have layout := inv.base.rows i _ (Model.KM.toK_getElem? atEntry)
  obtain ⟨mk, arity, schema, canonicalEq, constructor, _⟩ := (quotient_row_schema layout inEntry kind).2
  have rawKind : raw.kind = .Quot (quotientTag q) := by
    have read := denotes.kind
    rw [kind] at read
    cases t : raw.kind <;> rw [t] at read <;> try exact read.elim
    exact congrArg env.Kind.Quot (quotient_kind_readback read)
  have notType : quotientTag q ≠ "type" := by cases q <;> simp_all [quotientTag]
  have fragment : QuotientSignature r.type :=
    schema.symm ▸ quotient_signature_fragment q fam mk eq r.params
  have mentions : fam ∈ r.type.mentions := schema.symm ▸ quotient_type_mentions_family member arity
  obtain ⟨h, nameAt, hit⟩ := denotes_mentions_reach denotes.type mentions
  have same := DenotesName.inj rep.packed.keys.keys nameAt familyName
  apply quotient_family_readback rep.packed ?_ rawKind notType denotes.type fragment (same ▸ hit) read
  intro n reach
  refine ⟨?_, fun equal => equal.symm ▸ ⟨familyRaw, familyRead, familyTag⟩⟩
  rintro ⟨candidate, atKey, tagged⟩
  obtain ⟨nm, named, inType⟩ := reach_denotes_mention denotes.type reach
  rw [schema] at inType
  have liftLogical {r₀ : Model.Row} (prior : r₀ ∈ Model.logical (k.toK.entries.take i)) :
      r₀ ∈ Model.logical k.toK.entries := by
    obtain ⟨all, safe⟩ := List.mem_filter.mp prior
    obtain ⟨e, inPrefix, hasRow⟩ := List.mem_flatMap.mp all
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, (List.take_sublist _ _).subset inPrefix, hasRow⟩, safe⟩
  rcases quotient_mentions q fam mk eq r.params nm inType with ⟨_, rfl⟩ | ⟨ind, rfl⟩ | ⟨_, rfl⟩
  · exact DenotesName.inj rep.packed.keys.keys named familyName
  · obtain ⟨ctor, earlier, isName, isCtor⟩ := constructor ind
    have den := (quotient_family_row_matches rep inv (liftLogical earlier) (isName.symm ▸ named) atKey).kind
    rw [tagged, isCtor] at den
    cases den
  · obtain ⟨eqRow, _, earlier, _, isName, _, ⟨_, _, _, _, isFormer⟩, _⟩ := canonicalEq
    have den := (quotient_family_row_matches rep inv (liftLogical earlier) (isName.symm ▸ named) atKey).kind
    rw [tagged, isFormer] at den
    exact den.elim

private theorem declared_of_model_visible {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n : U32} {nm : Model.Name}
    (rep : RepM s k g ctr) (named : DenotesName s n nm)
    (declared : nm ∈ (Model.allRows k.toK.entries).map Model.Row.name)
    (visible : Model.Visible k nm) : Declared s n := by
  obtain ⟨r, mem, isName⟩ := List.mem_map.mp declared
  have effective : Model.maskRow k.masked r ∈ k.effectiveRows := List.mem_map_of_mem mem
  obtain ⟨h, raw, found, den⟩ := rep.views.effectiveForward _ effective
  have namePreserved : (Model.maskRow k.masked r).name = r.name := by
    unfold Model.maskRow
    split <;> rfl
  have same := DenotesName.inj rep.packed.keys.keys named
    ((namePreserved.trans isName) ▸ (rep.packed.envRows.names h raw found ▸ den.name))
  subst h
  have visible := (rep.views.viewMatch.2.2.2 _ _ (Option.isSome_iff_exists.mpr ⟨raw, found⟩) named).mpr visible
  refine ⟨raw, ?_⟩
  unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
  rw [visible]
  simpa only [bind_ok, ↓reduceIte] using (env_get_rows rep.packed.envRows _ _).mpr found

private theorem quotient_root_ok {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {root self : U32} {sig : Model.Signature} {q : Model.QuotKind} {fam mk eq : Model.Name}
    (rep : RepM s k g ctr) (denotes : DenotesTerm s root sig.type)
    (schema : sig.type = Model.canonicalQuotTypeAt q fam mk eq sig.params)
    (family : q ≠ .type → fam ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k fam)
    (ctor : q = .ind → mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k mk)
    (equality : eq ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k eq) :
    RootOK s self root := by
  refine ⟨?_, fun _ literal => ?_⟩
  · intro n read
    obtain ⟨nm, named, mentions⟩ := reach_denotes_mention denotes read
    rw [schema] at mentions
    rcases quotient_mentions q fam mk eq sig.params nm mentions with ⟨member, rfl⟩ | ⟨ind, rfl⟩ | ⟨lift, rfl⟩
    · exact .inl (declared_of_model_visible rep named (family member).1 (family member).2)
    · exact .inl (declared_of_model_visible rep named (ctor ind).1 (ctor ind).2)
    · exact .inl (declared_of_model_visible rep named equality.1 equality.2)
  · have fragment : QuotientSignature sig.type := schema.symm ▸ quotient_signature_fragment q fam mk eq sig.params
    exact (quotient_signature_no_literal denotes fragment literal).elim

private theorem quotient_bucket_scan_reads_families
    (inp : parse.Input) (quot : U32) (kind : Str) (xs : Slice U32) :
    ∀ i out,
      parse.views.Input.quotient_member_among_loop xs kind inp quot i = .ok out →
      out = none →
      ∀ n ∈ xs.val.drop i.val, ∀ d text,
        memberRow inp n = .ok (some d) →
        d.kind = .Quot text →
        alloc.string.String.Insts.CoreCmpPartialEqStr.eq text kind = .ok true →
        ∃ family, quotient.family inp d = .ok family ∧ family ≠ some quot := by
  partial_induct parse.views.Input.quotient_member_among_loop
  intro loop ih i out call noMatch
  subst out
  dsimp only at call
  split at call
  · next bound =>
    simp only [env.Environment.impl.decls, bind_ok] at call
    obtain ⟨cand, indexed, call⟩ := bind_eq_ok call
    simp only [indexed, bind_ok] at call
    obtain ⟨row, found, call⟩ := bind_eq_ok call
    change memberRow inp cand = .ok row at found
    obtain ⟨choice, selected, call⟩ := bind_eq_ok call
    have result :
        choice = .inl () ∧
        ∀ d text, memberRow inp cand = .ok (some d) → d.kind = .Quot text →
          alloc.string.String.Insts.CoreCmpPartialEqStr.eq text kind = .ok true →
          ∃ family, quotient.family inp d = .ok family ∧ family ≠ some quot := by
      cases row with
      | none =>
        refine ⟨(Result.ok_injective selected).symm, ?_⟩
        intro d text occupied
        rw [found] at occupied
        cases Result.ok_injective occupied
      | some d =>
        simp only [alloc.sync.Arc.deref, lift, bind_ok] at selected
        obtain ⟨isKind, checked, selected⟩ := bind_eq_ok selected
        cases hk : d.kind with
        | Quot tag =>
          simp only [hk] at checked
          obtain ⟨same, hs, checked⟩ := bind_eq_ok checked
          cases same <;> cases Result.ok_injective checked
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at selected
            refine ⟨(Result.ok_injective selected).symm, ?_⟩
            intro dd text read kindEq comparison
            rw [found] at read
            cases Option.some.inj (Result.ok_injective read)
            cases env.Kind.Quot.inj (hk.symm.trans kindEq)
            rw [hs] at comparison
            cases Result.ok_injective comparison
          · simp only [↓reduceIte] at selected
            obtain ⟨branch, hb, selected⟩ := bind_eq_ok selected
            obtain ⟨family, familyRead, hb⟩ := bind_eq_ok hb
            simp only [Leap.Refinement.Models.option_eq_u32_spec, bind_ok] at hb
            by_cases yes : family = some quot
            · subst family
              simp only [decide_true, ↓reduceIte, Result.ok.injEq] at hb
              subst branch
              cases Result.ok_injective selected
              cases Result.ok_injective call
            · simp only [decide_eq_false yes, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hb
              subst branch
              refine ⟨(Result.ok_injective selected).symm, ?_⟩
              intro dd text read _ _
              rw [found] at read
              cases Option.some.inj (Result.ok_injective read)
              exact ⟨family, familyRead, yes⟩
        | _ =>
          all_goals
            simp only [hk] at checked
            cases Result.ok_injective checked
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at selected
            refine ⟨(Result.ok_injective selected).symm, ?_⟩
            intro dd text read kindEq comparison
            rw [found] at read
            cases Option.some.inj (Result.ok_injective read)
            rw [hk] at kindEq
            cases kindEq
    rw [result.1] at call
    simp only [lift, bind_ok] at call
    obtain ⟨lt, eq⟩ := Leap.Refinement.Models.slice_index_val indexed
    rw [List.drop_eq_getElem_cons lt, ← eq]
    intro n mem d text occupied isQuot comparison
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact result.2 d text occupied isQuot comparison
    · have step := Leap.Refinement.Models.usize_wrapping_succ_val i lt xs.property
      rw [← step] at earlier
      exact ih _ _ call rfl n earlier d text occupied isQuot comparison
  · next done =>
    have bound : xs.val.length ≤ i.val := Nat.le_of_not_gt done
    rw [List.drop_eq_nil_of_le bound]
    intro n mem
    cases mem

private theorem quotient_member_model_excluded_of_readback {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {family display : U32}
    {q : Model.QuotKind} {fam : Model.Name}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (member : q ≠ .type)
    (guarded : parse.views.Input.check_quotient_member s family (toStr (quotientTag q)) display = .ok (.Ok ()))
    (displayName : DenotesName s display (Model.quotName q))
    (exactBucket : ∀ h raw r eq, g.rows h = some raw → DenotesRow s raw r →
      r.kind = .quotient q fam eq →
      (DenotesName s h (Model.quotName q) ∧ ∀ cs, lookupCopiesMap s.views.copies h ≠ .ok (some cs)) ∨
      ∃ disp cs, DenotesName s disp (Model.quotName q) ∧
        lookupCopiesMap s.views.copies disp = .ok (some cs) ∧ h ∈ cs.val)
    (familyRead : ∀ h raw r eq result, r ∈ Model.logical k.toK.entries → g.rows h = some raw → DenotesRow s raw r →
      r.kind = .quotient q fam eq → quotient.family s raw = .ok result → result = some family) :
    ¬ ∃ old ∈ Model.logical k.toK.entries, ∃ eq, old.kind = .quotient q fam eq := by
  rintro ⟨old, logical, eq, oldKind⟩
  have effective := logical
  rw [← Model.KM.inv_effectiveRows_safe_eq inv] at effective
  obtain ⟨h, raw, found, related⟩ := rep.views.effectiveForward old (List.mem_filter.mp effective).1
  have rawKind : raw.kind = .Quot (quotientTag q) := by
    have proof := related.kind
    rw [oldKind] at proof
    cases kind : raw.kind <;> rw [kind] at proof <;> try exact proof.elim
    exact congrArg env.Kind.Quot (quotient_kind_readback proof)
  have occupied : memberRow s h = .ok (some raw) := by
    change lookupDeclInMap s.env.decls h = .ok (some raw)
    rw [rep.packed.envRows.map, found]
  have tested : alloc.string.String.Insts.CoreCmpPartialEqStr.eq (quotientTag q) (toStr (quotientTag q)) = .ok true := by
    unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq
    rw [strOfString_toStr (lit_fits _ (by cases q <;> decide)), bind_ok]
    simp only [decide_true]
  have candidates :
      (∀ cs, copyBucket s display ≠ .ok (some cs)) ∧ h = display ∨
        ∃ copies, copyBucket s display = .ok (some copies) ∧ h ∈ copies.val := by
    rcases exactBucket h raw old eq found related oldKind with ⟨named, none⟩ | ⟨disp, cs, named, read, mem⟩
    · have hEq := DenotesName.inj rep.packed.keys.keys named displayName
      exact .inl ⟨hEq ▸ none, hEq⟩
    · have dispEq := DenotesName.inj rep.packed.keys.keys named displayName
      exact .inr ⟨cs, dispEq ▸ read, mem⟩
  obtain ⟨selected, shape, scan⟩ := quotient_member_slice (check_quotient_member_ok guarded).2
  have candidate : h ∈ selected.val := by
    rcases shape with ⟨empty, keys⟩ | ⟨cs, filled, keys⟩
    · rcases candidates with ⟨_, rfl⟩ | ⟨_, old, _⟩
      · simp [keys]
      · rw [empty] at old
        cases Result.ok_injective old
    · rcases candidates with ⟨empty, _⟩ | ⟨other, old, mem⟩
      · exact (empty cs filled).elim
      · rw [filled] at old
        cases Option.some.inj (Result.ok_injective old)
        rwa [keys]
  have atZero : h ∈ selected.val.drop (0#usize).val := by simpa using candidate
  obtain ⟨result, readback, different⟩ := quotient_bucket_scan_reads_families
    s family (toStr (quotientTag q)) selected _ _ scan rfl h atZero raw _ occupied rawKind tested
  exact different (familyRead h raw old eq result logical found related oldKind readback)

private theorem quotient_nonroot_member_prepared {blake3 : List UInt8 → Model.Digest}
    {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {sig : Model.Signature} {q : Model.QuotKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = false) (isMember : q ≠ .type)
    (denoted : DenotesSig s d sig) (distinct : d.params.val.Nodup)
    (kind : d.kind = .Quot (quotientTag q)) (safe : d.unsafe_ = false) (total : d.«partial» = false)
    (buckets : ∀ checked, RepM checked k g ctr →
      ∀ h raw r eq, g.rows h = some raw → DenotesRow checked raw r →
      r.kind = .quotient q `Quot eq →
      (DenotesName checked h (Model.quotName q) ∧ ∀ cs, lookupCopiesMap checked.views.copies h ≠ .ok (some cs)) ∨
      ∃ disp cs, DenotesName checked disp (Model.quotName q) ∧
        lookupCopiesMap checked.views.copies disp = .ok (some cs) ∧ h ∈ cs.val)
    (call : quotient.declare s d (toStr (quotientTag q)) = .ok (.Ok (), out)) :
    let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q `Quot `Eq, false, false⟩
    let decl : Model.Decl := .quotient sig q
    let entry : Model.MEntry := ⟨⟨decl, [row], true, []⟩, k.view.map (·.module), false⟩
    let k' : Model.KM := { k with entries := k.entries ++ [entry] }
    ∃ checked, RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesRow checked d row ∧ sig.name = Model.quotName q ∧
      RowOK checked.t checked.env d ∧ RootOK checked d.name d.ty ∧ k.ownerOf `Quot = k.view.map (·.module) ∧
      Model.KM.Step blake3 k (.session (.declare decl)) .ok k' ∧ QuotEqNameM6 k' ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  intro row decl entry k'
  obtain ⟨checked, ready, grown, viewsEq, declsEq, sigAt, named, closed, arity, canonicalEq, eqVisible,
    schema, family, familyVisible, owner, ctor, ⟨key, familyRaw, familyName, familyAt, familyTag, guarded⟩, installed⟩ :=
    quotient_member_checked_nonroot rep inv quot root isMember denoted kind call
  have bi : Relator.BiUnique (DenotesName checked) :=
    ⟨fun _ _ _ a b => DenotesName.inj ready.packed.keys.keys a b, fun _ _ _ a b => a.functional b⟩
  have params : sig.params.Nodup := (List.rel_nodup bi sigAt.2.1).mp distinct
  have envCall := insert_decl_env installed
  have fresh := install_fresh_name_repM ready.views ready.packed.keys.keys ready.packed.envRows inv sigAt.1 envCall
  have modelRoot : k.isRoot = false := rep.views.rootEq.symm.trans root
  have guard : ¬ ∃ old ∈ Model.logical k.toK.entries, ∃ eq, old.kind = .quotient q `Quot eq := by
    refine quotient_member_model_excluded_of_readback ready inv isMember guarded
      (named ▸ sigAt.1) (buckets checked ready) ?_
    intro h raw model eq result logical hit denoted tagged found
    exact quotient_member_family_readback ready inv familyName familyAt familyTag
      logical denoted tagged isMember found
  have step : Model.KM.Step blake3 k (.session (.declare decl)) .ok k' :=
    quotient_member_model_step isMember rep.notFailed.2 (fun r => by rw [modelRoot] at r; cases r)
      named arity params fresh canonicalEq eqVisible schema family familyVisible owner ctor guard
  have rowDen : DenotesRow checked d row := by
    refine ⟨sigAt.1, sigAt.2.1, sigAt.2.2, ?_, safe, total⟩
    rw [kind]
    cases q <;> rfl
  have nameOK := packed_quotient_row
    ⟨ready.packed.keys.keys, ready.packed.terms.phys, ready.packed.termNames⟩ sigAt kind (by cases q <;> decide)
  have rowOK : RowOK checked.t checked.env d := by
    refine ⟨closed, ?_, ?_, ?_, ?_, (fun _ _ _ => ⟨safe, total⟩), nameOK.names.1, ?_⟩
    · simp [kind]
    · simp [kind]
    · simp [kind]
    · simp [kind]
    · intro text hq
      rw [kind] at hq
      cases hq
      exact ⟨toStr (quotientTag q), strOfString_toStr (lit_fits _ (by cases q <;> decide))⟩
  have logicalName {nm : Model.Name} (atRow : ∃ r ∈ Model.logical k.toK.entries, r.name = nm) :
      nm ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named⟩ := atRow
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, named⟩
  have familyInstalled : `Quot ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named, _⟩ := family
    exact logicalName ⟨r, mem, named⟩
  have ctorInstalled (ind : q = .ind) :
      `Quot.mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k `Quot.mk := by
    obtain ⟨⟨r, mem, named, _⟩, visible⟩ := ctor ind
    exact ⟨logicalName ⟨r, mem, named⟩, visible⟩
  have eqInstalled : `Eq ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, _, mem, _, named, _⟩ := canonicalEq
    exact logicalName ⟨r, mem, named⟩
  have rootOK : RootOK checked d.name d.ty :=
    quotient_root_ok ready sigAt.2.2 schema (fun _ => ⟨familyInstalled, familyVisible⟩) ctorInstalled ⟨eqInstalled, eqVisible⟩
  have postQuot : QuotEqNameM6 k' := by
    intro e mem row atRow q fam equality kind
    rcases List.mem_append.mp mem with prior | this
    · exact quot e prior row atRow q fam equality kind
    · cases List.mem_singleton.mp this
      cases List.mem_singleton.mp atRow
      obtain ⟨rfl, rfl, rfl⟩ := Model.Kind.quotient.inj kind
      simp only [k', modelRoot, Bool.false_eq_true, ↓reduceIte, and_self]
  exact ⟨checked, ready, grown, viewsEq, declsEq, rowDen, named, rowOK, rootOK, owner, step, postQuot, installed⟩

private theorem quotient_member_nonroot_reply_success {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : declaration.Signature} {qk : declaration.QuotientKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (nonRoot : s.root = false) (isMember : quotKindOfRaw qk ≠ .type)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (call : declareReply reply s (.Quotient raw qk) = .ok (.Ok (), out)) :
    ∃ k' g' d, DenotesDeclaration s (.Quotient raw qk) d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  rcases declareReplyStages call with ⟨_, impossible, _⟩ | ⟨names, types, flag, screen, verdict, body,
    published, named, vacancy, rootActive, screened, dispatched, registered, finish⟩
  · cases impossible
  obtain ⟨verdictEq, returned⟩ := transaction_result_eq finish
  subst verdict
  rcases declare_and_then_reply_cases dispatched with ⟨_, impossible, _⟩ | inner
  · cases impossible
  let before := body.2.2.1
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases quotient_declaration_inner_stages arenas fresh inner with ⟨_, impossible, _⟩ |
    ⟨row, sig, spelling, tag, inserted, rawSig, sigAt, nodup, rawName, rawKind, safe, total, noId, spelled,
      converted, ran, counted⟩
  · cases impossible
  change before = { inserted with count := before.count } at counted
  let q := quotKindOfRaw qk
  have asStr : declaration.QuotientKind.as_str qk = .ok (toStr (quotientTag q)) := by
    cases qk <;> rfl
  have spellingEq := Result.ok_injective (asStr.symm.trans spelled)
  subst spelling
  have tagEq : tag = quotientTag q :=
    stringOfStr_toStr (lit_fits _ (by cases qk <;> decide)) converted
  subst tag
  have buckets (checked : parse.Input) (ready : RepM checked k g ctr) h raw r eq
      (atRow : g.rows h = some raw) (denoted : DenotesRow checked raw r)
      (kind : r.kind = .quotient (quotKindOfRaw qk) `Quot eq) :=
    ready.views.quotientDisplay h raw r (quotKindOfRaw qk) `Quot eq atRow denoted kind isMember
  obtain ⟨checked, checkedRep, grows, viewsEq, declsEq, modelRow, canonicalName,
    accepted, typeRoot, familyOwner, step, postQuot, installed⟩ :=
    quotient_nonroot_member_prepared (blake3 := blake3) rep inv quot nonRoot isMember sigAt nodup rawKind safe total buckets ran
  have envCall := insert_decl_env installed
  obtain ⟨vacant, table, namesKept, _, keysKept, _⟩ := env_insert_rows checkedRep.packed.envRows envCall
  have actualFresh := install_fresh_name_repM checkedRep.views checkedRep.packed.keys.keys
    checkedRep.packed.envRows inv modelRow.name envCall
  let model : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q `Quot `Eq, false, false⟩
  let d : Model.Decl := .quotient sig q
  let entry : Model.MEntry := ⟨⟨d, [model], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := Function.update g.rows row.name (some row) }
  have checkedSig : DenotesSig checked row sig := sigAt.mono grows
  have kind_unique {inp : parse.Input} {q' : Model.QuotKind} {fam eq : Model.Name}
      (read : DenotesKind inp row.kind (.quotient q' fam eq)) : q' = q := by
    rw [rawKind] at read
    have parsed : quotKindOfStr? (quotientTag q) = some q := by cases qk <;> rfl
    exact Option.some.inj (read.symm.trans parsed)
  have packedRow := packed_quotient_row
    ⟨checkedRep.packed.keys.keys, checkedRep.packed.terms.phys, checkedRep.packed.termNames⟩ checkedSig rawKind
    (by cases qk <;> decide)
  have identity : DeclIdentityOK checked (k.toK.entries ++ [entry.toEntry])
      (Function.update (fun _ => none) row.name (some row)) := by
    intro h d hd
    by_cases same : h = row.name
    · subst h
      rw [Function.update_self] at hd
      cases Option.some.inj hd
      simp [noId]
    · rw [Function.update_of_ne same] at hd
      cases hd
  have rootOK : ∀ e ∈ declRoots row, RootOK checked row.name e := by
    intro e mem
    have same : e = row.ty := by simpa [declRoots, rawKind] using mem
    subst e
    exact typeRoot
  have installFacts := checked_single_install_frame entry checkedRep
    (repM_active_route_total checkedRep inv) packedRow accepted
    (by intro impossible; rw [total] at impossible; cases impossible)
    (by simp [declMeta, rawKind]) rootOK rfl identity
    (SPOnly.refl checked) (RepStep.refl checked) installed counted
  have installFactsFull := installFacts
  obtain ⟨nextGrow, healthy, packed, partialShape, live, marks, caches, jobs, identityPost⟩ := installFacts
  have viewBefore : before.views = checked.views := by
    rw [counted, (insert_decl_frame installed).1]
  change out = published at returned
  cases view : k.view with
  | none =>
    have inactive : k.view = none := view
    have idle := rep.views.viewMatch.1.mpr inactive
    have inactiveHere : before.views.current = none := by rw [viewBefore, viewsEq]; exact idle
    have final : out = before := by
      change body.2.2.1.views.current = none at inactiveHere
      simpa [declareSucceeded, inactiveHere, ← returned] using registered
    have views : RepViews before k' g'.rows := by
      apply append_inactive_views checkedRep.views checkedRep.packed.envRows checkedRep.packed.keys.keys inv inactive
        viewBefore (by rw [counted, (insert_decl_frame installed).1])
        (by rw [counted, (insert_decl_frame installed).1])
        (by rw [counted]; exact namesKept) (by rw [counted]; exact keysKept) vacant
        (modelRow.mono nextGrow) ?_ (entry := entry) rfl (by simp [entry, inactive])
        (checkedRep.views.rootEq.trans (rep.views.rootEq.symm.trans nonRoot)) ?_
      · intro q' fam eq tagged _
        rw [kind_unique tagged]
        have shown : DenotesName checked row.name (Model.quotName q) := canonicalName ▸ checkedSig.1
        exact ⟨shown.mono nextGrow, .inl ⟨rfl,
          by
            rw [viewBefore]
            intro cs found
            obtain ⟨_, dn, nameAt, needed⟩ := checkedRep.views.quotientCopyOwners.1 row.name cs found
            have checkedNonRoot := checkedRep.views.rootEq.trans (rep.views.rootEq.symm.trans nonRoot)
            have ownerNone : k.ownerOf `Quot = none := by simpa only [inactive, Option.map_none] using familyOwner
            rcases needed checkedNonRoot q isMember (nameAt.functional shown) with present | owned
            · simp [vacant] at present
            · exact owned ownerNone⟩⟩
      · obtain ⟨nd, no, rd, ro, count, bound⟩ := checkedRep.views.declarationCounts
        have lookupVacant : lookupDeclInMap checked.env.decls row.name = .ok none := by
          rw [checkedRep.packed.envRows.map, vacant]
        obtain ⟨next, nextRead, nextCount⟩ := env_insert_count rd lookupVacant
          (count.symm ▸ effectiveRows_room_at_fresh_key checkedRep inv vacant packedRow.names.1) envCall
        exact ⟨next, no, by rwa [counted], viewBefore.symm ▸ ro,
          nextCount.trans (congrArg (· + 1) count), by omega⟩
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    rw [final]
    exact ⟨k', g', d, ⟨rawSig, rfl⟩, step, grows.trans nextGrow, postQuot,
      (fun active => by simp [idle] at active),
      ⟨⟨healthy, rep.notFailed.2⟩, packed, partialShape, live, views, marks, caches, jobs, identityPost,
        by simpa [k', Model.KM.toK] using hprefixSafe⟩⟩
  | some v =>
    obtain ⟨ord, _, active, _⟩ := checkedRep.views.viewMatch.2.2.1 v view
    have current : body.2.2.1.views.current = some ord := viewBefore.symm ▸ active
    have listNames : names.val = List.singleton row.name ∧ types.val = [] := by
      unfold declaration.Declaration.names at named
      obtain ⟨ns, pushed, result⟩ := bind_eq_ok named
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact ⟨by rw [Layered.Check.vec_push_val pushed, rawName]; rfl, rfl⟩
    have flagTrue : flag = true := vacancy.mpr (by
      intro key member
      have same : key = row.name := by
        change key ∈ names.val at member
        rw [listNames.1] at member
        exact List.mem_singleton.mp member
      subst key
      rw [← declsEq, checkedRep.packed.envRows.map, vacant])
    have register : parse.views.Input.register_installed before names.deref types.deref = .ok out := by
      simpa only [declareSucceeded, flagTrue, Bool.true_eq, true_and, current, Option.isSome_some,
        ↓reduceIte, ← returned] using registered
    have namesEq : names.deref.val = [row.name] := by
      rw [Layered.Check.vec_deref_val]
      exact listNames.1
    have typesEq : types.deref.val = [] := by
      simpa only [Layered.Check.vec_deref_val] using listNames.2
    have screenAt : parse.views.Input.screen_copy_name checked row.name = .ok (.Ok ()) := by
      have shown : DenotesName checked row.name (Model.quotName q) := canonicalName ▸ checkedSig.1
      have unmarked : parse.views.has_copy_component checked.env row.name = .ok false := by
        cases qk <;> exact has_copy_component_of_denotes shown
      obtain ⟨node, atNode⟩ : ∃ node, arenaCell checked.env.name_keys row.name.val = some node := by
        cases qk <;> cases shown <;> exact ⟨_, ‹_›⟩
      have indexed : checked.env.name_key row.name = .ok node := name_key_of_cell atNode
      unfold env.Environment.name_key verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        verified_arena.Arena.get at indexed
      simp only [lift, bind_ok] at indexed
      obtain ⟨result, read, indexed⟩ := bind_eq_ok indexed
      cases result with
      | none => exact (vis_not_ok indexed).elim
      | some found =>
        have get : verified_arena.Arena.try_get env.NameKey.Insts.Leap_kernelStoragePageRecord
            checked.env.name_keys (UScalar.cast .Usize row.name) = .ok (some found) := by
          simpa only [verified_arena.Arena.try_get, lift, bind_ok] using read
        simp only [parse.views.Input.screen_copy_name, env.Environment.impl.name_keys, lift, bind_ok,
          get, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, unmarked]
    have noRec : ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      intro _ _ _ _ _ _ _ shape
      rw [rawKind] at shape
      cases shape
    have noMask : Model.maskRow k.masked model = model := maskRow_of_fresh_name inv view actualFresh.2.1
    have owned : entry.owner = some v.module := by simp [entry, view]
    have memberDisplay : ∀ display,
        parse.views.Input.display_name before row.name = .ok (display, before) →
        ∀ q' fam eq, DenotesKind out row.kind (.quotient q' fam eq) → q' ≠ .type →
          DenotesName out display (Model.quotName q') := by
      intro display selected q' fam eq tagged _
      rw [kind_unique tagged]
      have shown : DenotesName checked row.name (Model.quotName q) := canonicalName ▸ checkedSig.1
      have beforeKeys : before.env.name_keys = checked.env.name_keys := by rw [counted]; exact keysKept
      have unchanged := display_name_plain_same checkedRep.packed checkedRep.views viewBefore beforeKeys
        (shown.mono nextGrow) (by cases qk <;> rfl) selected
      rw [unchanged.1]
      exact shown.mono (nextGrow.trans (register_installed_sim packed register).1)
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    obtain ⟨afterGrow, route, post⟩ := register_checked_single entry checkedRep inv view modelRow memberDisplay
      noRec noMask rfl rfl owned (SPOnly.refl checked) installed counted screenAt
      (fun hr => by rw [checkedRep.views.rootEq, ← rep.views.rootEq, nonRoot] at hr; cases hr)
      (fun _ _ kind _ => (isMember (Model.Kind.quotient.inj kind).1).elim)
      namesEq typesEq register hprefixSafe installFactsFull
    refine ⟨k', g', d, ⟨rawSig, rfl⟩, step, grows.trans afterGrow, postQuot, ?_, post⟩
    intro activeView kept display dest namedEq resolved present visible
    have viewsKeep : out.views.current = checked.views.current := by rw [viewsEq]; exact kept
    have beforeRoute : parse.views.Input.visible_constant checked display = .ok dest := by
      simpa only [parse.views.Input.visible_constant, viewsEq] using resolved
    exact route (viewsEq.symm ▸ activeView) viewsKeep display dest (namedEq.mono grows) beforeRoute present
      (viewsEq.symm ▸ visible)

private theorem quotient_prerequisite_root_route {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {text : String} {displayName : Model.Name} {key : U32}
    (rep : RepM s k g ctr) (root : s.root = true)
    (literal : (text = "Eq" ∧ displayName = `Eq) ∨ (text = "Quot" ∧ displayName = `Quot) ∨
      (text = "Quot.mk" ∧ displayName = `Quot.mk))
    (call : quotient.prerequisite s (toStr text) = .ok (key, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ s' = { s with env := s'.env } ∧
    DeclsKept s.env s'.env ∧
    ∃ disp, DenotesName s' disp displayName ∧
      parse.views.Input.visible_constant s' disp = .ok key ∧
      ∃ actualName, DenotesName s' key actualName ∧ ViewNamePlacement displayName actualName := by
  unfold quotient.prerequisite at call
  obtain ⟨⟨display, e⟩, interned, call⟩ := bind_eq_ok call
  have ⟨steps, denotes⟩ := quotient_builtin_name rep.packed literal interned
  let next : parse.Input := { s with env := e }
  obtain ⟨nextRep, growth⟩ := DisplayNameProof.repM_decoder_names_step (s' := next) (k := k) (g := g)
    (ctr := ctr) (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep)
    rfl steps (name_kept interned)
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at nextRep
  change (do
    let isRoot ← next.is_root
    if isRoot then do
      let routed ← parse.views.Input.visible_constant next display
      Result.ok (routed, next)
    else Result.ok (display, next)) = .ok (key, s') at call
  have isRoot : next.is_root = .ok true := congrArg Result.ok root
  rw [isRoot] at call
  obtain ⟨b, test, call⟩ := bind_eq_ok call
  have asRoot := (Result.ok_injective test).symm
  subst b
  simp only [↓reduceIte] at call
  obtain ⟨actual, routed, call⟩ := bind_eq_ok call
  obtain ⟨keyEq, outputEq⟩ := Prod.mk.inj (Result.ok_injective call)
  subst key
  subst s'
  refine ⟨nextRep, growth, rfl, name_kept interned, display, denotes, routed, ?_⟩
  rcases visible_constant_val routed with exact | ⟨h, read, same⟩
  · exact ⟨displayName, exact.symm ▸ denotes, .same _⟩
  · subst actual
    have path := (nextRep.views.displayRouting.2.1 display h read).2.1
    rcases path with same | proper | minted
    · exact ⟨displayName, same.symm ▸ denotes, .same _⟩
    · obtain ⟨_, _, cn, dn, denC, denD, place⟩ := nextRep.views.displayRouting.1 h display proper
      exact ⟨cn, denC, denD.functional denotes ▸ place⟩
    · obtain ⟨_, _, cn, dn, denC, denD, place⟩ := nextRep.views.displayRouting.2.2.1 h display minted
      exact ⟨cn, denC, denD.functional denotes ▸ place⟩

private theorem installed_quotient_row {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : env.Decl} {key : U32}
    {q : Model.QuotKind} {nm : Model.Name}
    (rep : RepM s k g ctr) (read : g.rows key = some raw) (named : DenotesName s key nm)
    (tag : raw.kind = .Quot (quotientTag q)) (safe : raw.unsafe_ = false) (total : raw.«partial» = false) :
    ∃ r ∈ Model.logical k.toK.entries, ∃ fam eq,
      r.name = nm ∧ r.kind = .quotient q fam eq ∧ DenotesRow s raw r := by
  obtain ⟨_, member, denoted⟩ := rep.views.effectiveBackward key raw read
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  unfold Model.maskRow at denoted
  split at denoted
  · have impossible := denoted.unsafeEq
    simp [safe] at impossible
  · have names := (rep.packed.envRows.names key raw read ▸ denoted.name).functional named
    have form : ∃ fam eq, old.kind = .quotient q fam eq := by
      have meaning := denoted.kind
      rw [tag] at meaning
      cases kind : old.kind <;> rw [kind] at meaning <;> try exact meaning.elim
      rename_i actual fam eq
      have parsed : quotKindOfStr? (quotientTag q) = some q := by cases q <;> rfl
      have same := Option.some.inj (parsed.symm.trans meaning)
      exact ⟨fam, eq, by rw [same]⟩
    obtain ⟨fam, eq, kind⟩ := form
    exact ⟨old, List.mem_filter.mpr ⟨oldMember, by simp [← denoted.unsafeEq, ← denoted.partialEq, safe, total]⟩,
      fam, eq, names, kind, denoted⟩

private theorem quotient_type_raw_of_model {s : parse.Input}
    {k : Model.KM} {d : env.Decl} {r : Model.Row} {fam eq : Model.Name}
    (inv : Model.KM.Inv k) (logical : r ∈ Model.logical k.toK.entries)
    (meaning : DenotesRow s d r) (kind : r.kind = .quotient .type fam eq) :
    ∃ A B u, RawTermDenotes (termCell s.t.scope) d.ty (.pi A (.pi B (.sort u))) := by
  obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK logical
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨mk, arity, schema, _, _, _⟩ :=
    (quotient_row_schema (inv.base.rows i _ (Model.KM.toK_getElem? atEntry)) inEntry kind).2
  obtain ⟨param, params⟩ := List.length_eq_one_iff.mp arity
  have raw := meaning.type
  simp only [schema, params, Model.canonicalQuotTypeAt] at raw
  cases raw with
  | pi outer alpha first =>
    obtain ⟨A, atA⟩ := denotesTerm_raw alpha
    cases first with
    | pi inner relation final =>
      obtain ⟨B, atB⟩ := denotesTerm_raw relation
      cases final with
      | sort atSort _ =>
        exact ⟨A, B, _, .pi outer atA (.pi inner atB (.sort atSort))⟩

private theorem quotient_constructor_raw_of_model {s : parse.Input}
    {k : Model.KM} {d : env.Decl} {r : Model.Row} {fam eq : Model.Name}
    (inv : Model.KM.Inv k) (logical : r ∈ Model.logical k.toK.entries)
    (meaning : DenotesRow s d r) (kind : r.kind = .quotient .ctor fam eq) :
    ∃ key A B C levels arg1 arg2, DenotesName s key fam ∧
      RawTermDenotes (termCell s.t.scope) d.ty (.pi A (.pi B (.pi C (.app (.app (.const key levels) arg1) arg2)))) ∧
      ∃ old ∈ Model.logical k.toK.entries, old.name = fam ∧ old.kind = .quotient .type fam eq := by
  obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK logical
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨mk, arity, schema, _, _, earlier⟩ :=
    (quotient_row_schema (inv.base.rows i _ (Model.KM.toK_getElem? atEntry)) inEntry kind).2
  obtain ⟨old, logicalBefore, named, tag⟩ := earlier (by decide)
  have oldLogical : old ∈ Model.logical k.toK.entries := by
    obtain ⟨all, safe⟩ := List.mem_filter.mp logicalBefore
    obtain ⟨e, inPrefix, hasRow⟩ := List.mem_flatMap.mp all
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, (List.take_sublist _ _).subset inPrefix, hasRow⟩, safe⟩
  obtain ⟨param, params⟩ := List.length_eq_one_iff.mp arity
  have raw := meaning.type
  simp only [schema, params, Model.canonicalQuotTypeAt] at raw
  cases raw with
  | pi outer alpha first =>
    obtain ⟨A, atA⟩ := denotesTerm_raw alpha
    cases first with
    | pi inner relation second =>
      obtain ⟨B, atB⟩ := denotesTerm_raw relation
      cases second with
      | pi third arg body =>
        obtain ⟨C, atC⟩ := denotesTerm_raw arg
        cases body with
        | app final lhs relationArg =>
          obtain ⟨arg2, atArg2⟩ := denotesTerm_raw relationArg
          cases lhs with
          | app mid head alphaArg =>
            obtain ⟨arg1, atArg1⟩ := denotesTerm_raw alphaArg
            cases head with
            | const atHead familyName _ =>
              exact ⟨_, A, B, C, _, arg1, arg2, familyName,
                .pi outer atA (.pi inner atB (.pi third atC (.app final (.app mid (.const atHead) atArg1) atArg2))),
                old, oldLogical, named, tag⟩

private theorem quotient_constructor_equality {k : Model.KM} (inv : Model.KM.Inv k)
    {fam eq : Model.Name} {ctor family : Model.Row} {otherEq : Model.Name}
    (isFamily : family ∈ Model.logical k.toK.entries) (named : family.name = fam)
    (kind : family.kind = .quotient .type fam eq)
    (isCtor : ctor ∈ Model.logical k.toK.entries)
    (ctorKind : ctor.kind = .quotient .ctor fam otherEq) :
    otherEq = eq := by
  obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK isCtor
  obtain ⟨idx, found⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨owner, ownerMem, r, rowMem, rName, rKind, _⟩ :=
    (inv.quotUnique idx entry found ctor inEntry .ctor fam otherEq ctorKind (by decide)).1
  have row : r ∈ Model.allRows k.toK.entries := by
    rw [Model.allRows_toK]
    exact List.mem_flatMap.mpr ⟨owner, ownerMem, rowMem⟩
  have same := List.inj_on_of_nodup_map (Model.KM.allRows_names_nodup inv)
    row (List.mem_filter.mp isFamily).1 (rName.trans named.symm)
  exact (Model.Kind.quotient.inj (rKind.symm.trans (same ▸ kind))).2.2
private theorem quotient_root_constructor_matches {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d familyRaw ctorRaw : env.Decl} {family ctor : U32}
    {eqKey : Option U32} {fam ctorFam familyEq ctorEq : Model.Name} {rFam rCtor : Model.Row}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (call : quotient.check_primitive s d (toStr "ind") family ctor eqKey = .ok (.Ok (), out))
    (closed : TermClosed s.t d.ty)
    (familyName : DenotesName s family fam) (familyAt : g.rows family = some familyRaw)
    (familyTag : familyRaw.kind = .Quot "type")
    (modelFamily : rFam ∈ Model.logical k.toK.entries) (familyNamed : rFam.name = fam)
    (familyDen : DenotesRow s familyRaw rFam) (familyKind : rFam.kind = .quotient .type fam familyEq)
    (ctorAt : g.rows ctor = some ctorRaw)
    (modelCtor : rCtor ∈ Model.logical k.toK.entries) (ctorDen : DenotesRow s ctorRaw rCtor)
    (ctorKind : rCtor.kind = .quotient .ctor ctorFam ctorEq) :
    rCtor.kind = .quotient .ctor fam familyEq := by
  obtain ⟨other, A, B, C, levels, arg1, arg2, otherName, ctorType, otherModel, otherLogical, namedOther, otherKind⟩ :=
    quotient_constructor_raw_of_model inv modelCtor ctorDen ctorKind
  have effective := otherLogical
  rw [← Model.KM.inv_effectiveRows_safe_eq inv] at effective
  obtain ⟨key, otherRaw, read, meaning⟩ := rep.views.effectiveForward _ (List.mem_filter.mp effective).1
  have atKey : DenotesName s key ctorFam := namedOther ▸ (rep.packed.envRows.names key otherRaw read ▸ meaning.name)
  have otherKey := DenotesName.inj rep.packed.keys.keys atKey otherName
  subst key
  have otherTag : otherRaw.kind = .Quot "type" := by
    have den := meaning.kind
    rw [otherKind] at den
    cases kind : otherRaw.kind <;> rw [kind] at den <;> try exact den.elim
    exact congrArg env.Kind.Quot (quotient_kind_readback den)
  obtain ⟨_, _, _, familyType⟩ := quotient_type_raw_of_model inv modelFamily familyDen familyKind
  obtain ⟨_, _, _, otherType⟩ := quotient_type_raw_of_model inv otherLogical meaning otherKind
  have same := quotient_ind_checked_family call rep.packed.terms.phys.store rep.packed.terms.phys.levels
    rep.packed.terms.phys.inst rep.live closed familyAt familyTag familyType read otherTag otherType ctorAt ctorType
  have sameName := (same ▸ familyName).functional otherName
  have aligned : rCtor.kind = .quotient .ctor fam ctorEq := by rwa [sameName]
  have equality := quotient_constructor_equality inv modelFamily familyNamed familyKind modelCtor aligned
  rwa [← equality]

private theorem quotient_member_checked_root {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d : env.Decl} {sig : Model.Signature}
    {q : Model.QuotKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (root : s.root = true) (isMember : q ≠ .type)
    (denoted : DenotesSig s d sig) (kind : d.kind = .Quot (quotientTag q))
    (call : quotient.declare s d (toStr (quotientTag q)) = .ok (.Ok (), out)) :
    ∃ (checked : parse.Input) (familyName mkName eqName familyEq : Model.Name) (shown family famDisp _mk Eq eqDisp : U32)
      (familyRaw : env.Decl),
      RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesSig checked d sig ∧
      TermClosed checked.t d.ty ∧ sig.params.length = Model.quotArity q ∧
      Model.HasCanonicalEqAt eqName (Model.logical k.toK.entries) ∧ Model.Visible k eqName ∧
      sig.type = Model.canonicalQuotTypeAt q familyName mkName eqName sig.params ∧
      DenotesName checked shown (Model.quotName q) ∧
      (∃ first, parse.views.Input.display_name s d.name = .ok (shown, first)) ∧
      DenotesName checked famDisp `Quot ∧
      parse.views.Input.visible_constant checked famDisp = .ok family ∧
      DenotesName checked family familyName ∧ g.rows family = some familyRaw ∧ familyRaw.kind = .Quot "type" ∧
      (∃ r ∈ Model.logical k.toK.entries, r.name = familyName ∧
        r.kind = .quotient .type familyName familyEq) ∧
      Model.Visible k familyName ∧ k.ownerOf familyName = k.view.map (·.module) ∧
      (q = .ind → (∃ r ∈ Model.logical k.toK.entries, r.name = mkName ∧
        r.kind = .quotient .ctor familyName familyEq)
        ∧ Model.Visible k mkName) ∧
      DenotesName checked eqDisp `Eq ∧ DenotesName checked Eq eqName ∧
      parse.views.Input.visible_constant checked eqDisp = .ok Eq ∧
      (g.rows Eq).isSome ∧ checked.views.visible Eq = .ok true ∧
      parse.views.Input.check_quotient_member checked family (toStr (quotientTag q)) shown = .ok (.Ok ()) ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨spelling, shown, first, family, selected, mk, atMk, eq, atEq, ctor, checked, t,
    closed, primName, displayed, text, familyStage, nameMk, visibleFamily, visibleMk, nameEq,
    visibleEq, _, _, primitive, memberCheck, validate, insert⟩ := quotient_declare_calls call
  obtain ⟨_, displayed⟩ := displayed.resolve_left (fun h => by rw [root] at h; cases h.1)
  have displayFrame := RegisterInstalledProof.display_name_onlyEnv displayed
  have displayKept := (display_name_frame displayed).1.1
  obtain ⟨firstRep, firstGrow⟩ := display_name_repM_sim
    (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep) inv displayed
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at firstRep
  have shownName := quotient_name_from_primitive firstRep.packed.keys.keys primName text
  have notType : toStr (quotientTag q) ≠ toStr "type" := by
    intro same
    have contents := (quotient_wire_tag q).symm.trans
      ((congrArg strToUTF8? same).trans (quotient_wire_tag .type))
    cases q <;> simp [quotientTag] at contents isMember ⊢
  obtain ⟨_, nameFamily⟩ := familyStage.resolve_left (fun h => notType h.1)
  have memberAt := memberCheck notType
  obtain ⟨familyRep, familyGrow, shapeFam, keptFam, famDisp, famDisplay, famRoute, familyName, familyDen, _⟩ :=
    quotient_prerequisite_root_route firstRep (by rw [displayFrame]; exact root)
      (displayName := `Quot) (.inr (.inl ⟨rfl, rfl⟩)) nameFamily
  obtain ⟨mkRep, mkGrow, shapeMk, keptMk, mkDisp, mkDisplay, mkRoute, mkName, mkDen, _⟩ :=
    quotient_prerequisite_root_route familyRep (by rw [shapeFam, displayFrame]; exact root)
      (displayName := `Quot.mk) (.inr (.inr ⟨rfl, rfl⟩)) nameMk
  obtain ⟨eqRep, eqGrow, shapeEq, keptEq, eqDisp, eqDisplay, eqRoute, eqName, eqDen, _⟩ :=
    quotient_prerequisite_root_route mkRep (by rw [shapeMk, shapeFam, displayFrame]; exact root)
      (displayName := `Eq) (.inl ⟨rfl, rfl⟩) nameEq
  have namesGrow := firstGrow.trans (familyGrow.trans (mkGrow.trans eqGrow))
  have sigAt := denoted.mono namesGrow
  have familyAtEq := familyDen.mono (mkGrow.trans eqGrow)
  have ctorAtEq := mkDen.mono eqGrow
  have wellFormed := packed_quotient_row
    ⟨eqRep.packed.keys.keys, eqRep.packed.terms.phys, eqRep.packed.termNames⟩ sigAt kind (by cases q <;> decide)
  have bound {key nm} (den : DenotesName atEq key nm) : key.val < arenaLen atEq.env.names := by
    rw [eqRep.packed.keys.keys.tables.2.2.1]
    cases den <;> exact eqRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  have sound : ∀ key row, g.rows key = some row → row.unsafe_ = false →
      ∃ r ∈ Model.allRows k.toK.entries, DenotesRow atEq row r := by
    intro key row found safe
    obtain ⟨r, mem, den⟩ := eqRep.views.effectiveBackward key row found
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    unfold Model.maskRow at den
    split at den
    · have impossible := den.unsafeEq
      simp [safe] at impossible
    · exact ⟨old, oldMem, den⟩
  have facts := quotient_check_primitive_facts (qk := q) eqRep.packed.terms.phys eqRep.packed.termNames
    eqRep.packed.keys.keys eqRep.packed.envRows eqRep.packed.envNames eqRep.packed.envHandles
    sound inv.base sigAt ⟨wellFormed.handles, wellFormed.names⟩ familyAtEq ctorAtEq
    (by rintro _ ⟨⟩; exact bound eqDen) (quotient_wire_tag q) primitive
  obtain ⟨arity, all⟩ := facts.2.2 rfl
  obtain ⟨canonicalEq, schema⟩ := all eq eqName rfl eqDen
  obtain ⟨checkGrow, checkedRep⟩ := quotient_primitive_live_repM eqRep wellFormed
    (bound familyAtEq) (bound ctorAtEq) (bound eqDen) primitive
  have eqInstalledInModel : eqName ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, _, mem, _, same, _⟩ := canonicalEq
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, same⟩
  have eqSeen := visible_of_dependency_check visibleEq
  have eqVis : Model.Visible k eqName := (model_quotient_dependency eqRep eqDen eqInstalledInModel eqSeen).2
  have eqInstalled : (g.rows eq).isSome := by
    obtain ⟨r, _, mem, _, same, _⟩ := canonicalEq
    have effective := mem
    rw [← Model.KM.inv_effectiveRows_safe_eq inv] at effective
    obtain ⟨key, raw, found, related⟩ := eqRep.views.effectiveForward _ (List.mem_filter.mp effective).1
    have id := DenotesName.inj eqRep.packed.keys.keys eqDen
      (same ▸ (eqRep.packed.envRows.names key raw found ▸ related.name))
    rw [id, found]
    rfl
  obtain ⟨requiredFamily, requiredMk⟩ := quotient_primitive_prerequisites eqRep.packed.envRows primitive
  obtain ⟨rawFamily, familyAt, rawFamilyKind, familySafe, familyTotal⟩ := requiredFamily notType
  obtain ⟨modelFamily, inFamily, storedFamily, familyEq, familyNamed, familyKind, familyRow⟩ :=
    installed_quotient_row (q := .type) eqRep familyAt familyAtEq rawFamilyKind familySafe familyTotal
  obtain ⟨familyEntry, familyPresent, inFamilyEntry⟩ := Model.mem_logical_toK inFamily
  obtain ⟨i, familyIndex⟩ := List.mem_iff_getElem?.mp familyPresent
  have fromLayout := (quotient_row_schema (inv.base.rows i _ (Model.KM.toK_getElem? familyIndex))
    inFamilyEntry familyKind).1 rfl
  have modelFamilyKind : modelFamily.kind = .quotient .type familyName familyEq := by
    rwa [← familyNamed, ← fromLayout]
  have shape := quotient_primitive_frame primitive
  have viewEq : checked.views = s.views := by rw [shape, shapeEq, shapeMk, shapeFam, displayFrame]
  have atMkEq : atEq.views = atMk.views := by rw [shapeEq]
  have familyVisible := visible_of_dependency_check (visibleFamily notType)
  rw [← atMkEq] at familyVisible
  have familyInst : (g.rows family).isSome := Option.isSome_iff_exists.mpr ⟨_, familyAt⟩
  have familyVis : Model.Visible k familyName :=
    (eqRep.views.viewMatch.2.2.2 family familyName familyInst familyAtEq).mp familyVisible
  have familyOwner : k.ownerOf familyName = k.view.map (·.module) := by
    rw [← familyNamed]
    have owner := (check_quotient_member_ok memberAt).1
    rw [shape] at owner
    exact nonroot_quotient_family_owner eqRep familyAt familyRow owner
  have mkFacts (ind : q = .ind) :
      (∃ r ∈ Model.logical k.toK.entries, r.name = mkName ∧
        r.kind = .quotient .ctor familyName familyEq) ∧ Model.Visible k mkName := by
    have tag : toStr (quotientTag q) = toStr "lift" ∨ toStr (quotientTag q) = toStr "ind" :=
      .inr (by rw [ind]; rfl)
    obtain ⟨raw, atRow, isCtor, safe, total⟩ := requiredMk tag
    obtain ⟨r, mem, fam, ctorEq, ctorName, ctorKind, ctorRow⟩ :=
      installed_quotient_row (q := .ctor) eqRep atRow ctorAtEq isCtor safe total
    have indCheck : quotient.check_primitive atEq d (toStr "ind") family mk (.some eq) = .ok (.Ok (), checked) := by
      simpa only [ind, quotientTag] using primitive
    have atType := termClosed_mono (check_closed_ok rep.packed.terms.phys.store closed) namesGrow.2.2.1
    have agrees := quotient_root_constructor_matches eqRep inv indCheck atType familyAtEq familyAt rawFamilyKind
      inFamily familyNamed familyRow modelFamilyKind atRow mem ctorRow ctorKind
    have visible := visible_of_dependency_check (visibleMk tag)
    rw [← atMkEq] at visible
    exact ⟨⟨r, mem, ctorName, agrees⟩, (eqRep.views.viewMatch.2.2.2 mk mkName
      (Option.isSome_iff_exists.mpr ⟨raw, atRow⟩) ctorAtEq).mp visible⟩
  have grown := namesGrow.trans checkGrow
  have declsEq : checked.env.decls = s.env.decls :=
    (congrArg (·.env.decls) shape).trans (keptEq.1.trans (keptMk.1.trans (keptFam.1.trans displayKept.1)))
  have validation := builtins_validate_quotient_terms kind validate
  have final : checked.insert_decl d = .ok (.Ok (), out) := by
    rw [validation] at insert
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok, alloc.sync.Arc.new] using insert
  have tyClosed := check_closed_ok rep.packed.terms.phys.store closed
  have famRouteAt : parse.views.Input.visible_constant checked famDisp = .ok family := by
    have checkedViews : checked.views = selected.views := by rw [shape, shapeEq, shapeMk]
    simpa only [parse.views.Input.visible_constant, checkedViews] using famRoute
  exact ⟨checked, familyName, mkName, eqName, familyEq, shown, family, famDisp, mk, eq, eqDisp, rawFamily,
    checkedRep, grown, viewEq, declsEq, denoted.mono grown, termClosed_mono tyClosed grown.2.2.1,
    arity, canonicalEq, eqVis, schema, shownName.mono (familyGrow.trans (mkGrow.trans (eqGrow.trans checkGrow))),
    ⟨first, displayed⟩, famDisplay.mono (mkGrow.trans (eqGrow.trans checkGrow)), famRouteAt, familyAtEq.mono checkGrow,
    familyAt, rawFamilyKind, ⟨modelFamily, inFamily, familyNamed, modelFamilyKind⟩, familyVis,
    familyOwner, mkFacts, eqDisplay.mono checkGrow, eqDen.mono checkGrow, by rwa [shape], eqInstalled,
    by rwa [shape], memberAt, final⟩

private theorem quotient_root_member_prepared {blake3 : List UInt8 → Model.Digest}
    {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {sig : Model.Signature} {q : Model.QuotKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = true) (rootView : k.isRoot = true → k.view.isSome)
    (isMember : q ≠ .type)
    (denoted : DenotesSig s d sig) (distinct : d.params.val.Nodup)
    (kind : d.kind = .Quot (quotientTag q)) (safe : d.unsafe_ = false) (total : d.«partial» = false)
    (unprotected : lookupDeclInMap s.env.decls d.name = .ok none → Model.isReservedName sig.name = false)
    (buckets : ∀ checked, RepM checked k g ctr →
      ∀ h raw r fam eq, g.rows h = some raw → DenotesRow checked raw r →
      r.kind = .quotient q fam eq →
      (DenotesName checked h (Model.quotName q) ∧ ∀ cs, lookupCopiesMap checked.views.copies h ≠ .ok (some cs)) ∨
      ∃ disp cs, DenotesName checked disp (Model.quotName q) ∧
        lookupCopiesMap checked.views.copies disp = .ok (some cs) ∧ h ∈ cs.val)
    (tether : ∀ checked, RepM checked k g ctr →
      ∀ fam equality, (∃ r ∈ Model.logical k.toK.entries, r.name = fam ∧ r.kind = .quotient .type fam equality) →
      k.ownerOf fam = k.view.map (·.module) →
      ∃ disp key, DenotesName checked disp `Eq ∧ DenotesName checked key equality ∧
        parse.views.Input.visible_constant checked disp = .ok key)
    (call : quotient.declare s d (toStr (quotientTag q)) = .ok (.Ok (), out)) :
    ∃ checked fam eq shown,
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q fam eq, false, false⟩
      let decl : Model.Decl := .quotient sig q
      let entry : Model.MEntry := ⟨⟨decl, [row], true, []⟩, k.view.map (·.module), false⟩
      let k' : Model.KM := { k with entries := k.entries ++ [entry] }
      RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesRow checked d row ∧
      DenotesName checked shown (Model.quotName q) ∧
      (∃ first, parse.views.Input.display_name s d.name = .ok (shown, first)) ∧
      RowOK checked.t checked.env d ∧ RootOK checked d.name d.ty ∧
      Model.KM.Step blake3 k (.session (.declare decl)) .ok k' ∧ QuotEqNameM6 k' ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨checked, fam, mk, eq, storedEq, shown, familyKey, _, ctorKey, eqKey, eqDisp, familyRaw, ready, grown,
    viewsEq, declsEq, sigAt, closed, arity, canonicalEq, eqVisible, schema, shownName, shownAt,
    familyDisplay, familyRoute, familyName, familyAt, familyTag, hasFamily, familyVisible, owner, ctorAligned,
    eqDisplay, eqDenoted, atEq, eqInstalled, eqSeen, guarded, installed⟩ :=
    quotient_member_checked_root rep inv root isMember denoted kind call
  obtain ⟨savedDisp, savedKey, savedDisplay, savedName, savedRoute⟩ := tether checked ready fam storedEq hasFamily owner
  have sameDisplay := DenotesName.inj ready.packed.keys.keys savedDisplay eqDisplay
  have sameKey := Result.ok_injective ((sameDisplay ▸ savedRoute).symm.trans atEq)
  have equality := (sameKey ▸ savedName).functional eqDenoted
  subst storedEq
  let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q fam eq, false, false⟩
  let decl : Model.Decl := .quotient sig q
  let entry : Model.MEntry := ⟨⟨decl, [row], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  have bi : Relator.BiUnique (DenotesName checked) :=
    ⟨fun _ _ _ a b => DenotesName.inj ready.packed.keys.keys a b, fun _ _ _ a b => a.functional b⟩
  have params : sig.params.Nodup := (List.rel_nodup bi sigAt.2.1).mp distinct
  have envCall := insert_decl_env installed
  obtain ⟨vacant, _⟩ := env_insert_rows ready.packed.envRows envCall
  have absent : lookupDeclInMap s.env.decls d.name = .ok none := by
    rw [← declsEq, ready.packed.envRows.map, vacant]
  have notReserved := unprotected absent
  have fresh := install_fresh_name_repM ready.views ready.packed.keys.keys ready.packed.envRows inv sigAt.1 envCall
  have guard : ¬ ∃ old ∈ Model.logical k.toK.entries, ∃ eq', old.kind = .quotient q fam eq' := by
    refine quotient_member_model_excluded_of_readback ready inv isMember guarded
      shownName (fun h raw model eq' found rel tagged => buckets checked ready h raw model fam eq' found rel tagged) ?_
    intro h raw model eq' result logical hit denoted tagged found
    exact quotient_member_family_readback ready inv familyName familyAt familyTag logical denoted tagged isMember found
  have noStandard : (sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) → False := by
    rintro (eq | eq | eq | eq) <;> simp [eq, Model.isReservedName] at notReserved
  have reserved : Model.ReservedOK (Model.allRows k.toK.entries) row := by
    have facts := notReserved
    simp only [Model.isReservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at facts
    simp [row, Model.ReservedOK, facts]
  have layout : Model.RowsOfQuot k.toK.entries sig q (List.singleton row) :=
    ⟨fam, mk, eq, arity, params, fresh, reserved, canonicalEq, fun h => (noStandard h).elim,
      (fun impossible => (isMember impossible).elim), (fun _ => ⟨hasFamily, guard⟩),
      (fun ind => (ctorAligned ind).1), schema, rfl⟩
  have logicalName {nm : Model.Name} (atRow : ∃ r ∈ Model.logical k.toK.entries, r.name = nm) :
      nm ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named⟩ := atRow
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, named⟩
  have familyInstalled : fam ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named, _⟩ := hasFamily
    exact logicalName ⟨r, mem, named⟩
  have eqInstalledInModel : eq ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, _, mem, _, named, _⟩ := canonicalEq
    exact logicalName ⟨r, mem, named⟩
  have ctorFacts (ind : q = .ind) :
      mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k mk := by
    obtain ⟨⟨r, mem, named, _⟩, seen⟩ := ctorAligned ind
    exact ⟨logicalName ⟨r, mem, named⟩, seen⟩
  have step : Model.KM.Step blake3 k (.session (.declare decl)) .ok k' := by
    apply Model.KM.Step.declareNow rep.notFailed.2 (by trivial)
      (show Model.RowsOf k.toK.entries (.quotient sig q) (List.singleton row) from layout)
      (quotient_rows_checks (sp := []) layout)
    · intro _ _ impossible
      cases impossible
    · exact quotient_declare_view rootView schema (fun impossible => (isMember impossible).elim)
        (fun _ => owner) (fun _ => ⟨familyInstalled, familyVisible⟩) ctorFacts ⟨eqInstalledInModel, eqVisible⟩
  have rowDen : DenotesRow checked d row := by
    refine ⟨sigAt.1, sigAt.2.1, sigAt.2.2, ?_, safe, total⟩
    rw [kind]
    cases q <;> rfl
  have nameOK := packed_quotient_row
    ⟨ready.packed.keys.keys, ready.packed.terms.phys, ready.packed.termNames⟩ sigAt kind (by cases q <;> decide)
  have rowOK : RowOK checked.t checked.env d := by
    refine ⟨closed, ?_, ?_, ?_, ?_, (fun _ _ _ => ⟨safe, total⟩), nameOK.names.1, ?_⟩
    · simp [kind]
    · simp [kind]
    · simp [kind]
    · simp [kind]
    · intro text hq
      rw [kind] at hq
      cases hq
      exact ⟨toStr (quotientTag q), strOfString_toStr (lit_fits _ (by cases q <;> decide))⟩
  have rootOK : RootOK checked d.name d.ty :=
    quotient_root_ok ready sigAt.2.2 schema (fun _ => ⟨familyInstalled, familyVisible⟩)
      ctorFacts ⟨eqInstalledInModel, eqVisible⟩
  have modelRoot : k.isRoot = true := rep.views.rootEq.symm.trans root
  have eqGood : IsEqName eq := by
    obtain ⟨r, mem, _, related⟩ := hasFamily
    obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK mem
    simpa only [modelRoot, ↓reduceIte] using quot entry present r inEntry .type fam eq related
  have postQuot : QuotEqNameM6 k' := by
    intro e mem row atRow q fam equality kind
    rcases List.mem_append.mp mem with prior | this
    · exact quot e prior row atRow q fam equality kind
    · cases List.mem_singleton.mp this
      cases List.mem_singleton.mp atRow
      obtain ⟨rfl, rfl, rfl⟩ := Model.Kind.quotient.inj kind
      simpa only [k', modelRoot, ↓reduceIte] using eqGood
  exact ⟨checked, fam, eq, shown, ready, grown, viewsEq, declsEq, rowDen, shownName, shownAt,
    rowOK, rootOK, step, postQuot, installed⟩

private theorem quotient_display_key_stable {s checked first before : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {key shown display : U32}
    {nm : Model.Name}
    (rep : RepM s k g ctr) (ready : RepM checked k g ctr)
    (views : checked.views = s.views)
    (beforeViews : before.views = checked.views) (beforeKeys : before.env.name_keys = checked.env.name_keys)
    (denotes : DenotesName s key nm) (checkedName : DenotesName checked key nm)
    (screen : parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (checkedScreen : parse.views.Input.screen_copy_name checked key = .ok (.Ok ()))
    (origin : parse.views.Input.display_name s key = .ok (shown, first))
    (selected : parse.views.Input.display_name before key = .ok (display, before)) :
    display = shown := by
  by_cases shownExact : shown = key
  · subst shown
    by_contra changed
    have route := screened_copy_display_route ready.packed ready.views beforeViews beforeKeys
      checkedName checkedScreen selected changed
    have present : (∃ disp, lookupModU32 s.views.copy_of key = .ok (some disp)) ∨
        (∃ disp, lookupModU32 s.views.minted key = .ok (some disp)) := by
      rw [← views]
      rcases route with copy | ⟨_, minted⟩
      · exact .inl ⟨display, copy⟩
      · exact .inr ⟨display, minted⟩
    exact (display_name_of_copy_route rep.views rfl present origin).2.1 rfl
  · have fromRoute := screened_copy_display_route rep.packed rep.views rfl rfl
      denotes screen origin shownExact
    rw [← views, ← beforeViews] at fromRoute
    have present : (∃ disp, lookupModU32 before.views.copy_of key = .ok (some disp)) ∨
        (∃ disp, lookupModU32 before.views.minted key = .ok (some disp)) := by
      rcases fromRoute with copy | ⟨_, minted⟩
      · exact .inl ⟨shown, copy⟩
      · exact .inr ⟨shown, minted⟩
    have atRoute := (display_name_of_copy_route ready.views beforeViews present selected).2.2
    rcases fromRoute with oldCopy | ⟨oldNone, oldMinted⟩
    · rcases atRoute with newCopy | ⟨newNone, _⟩
      · exact Option.some.inj (Result.ok_injective (newCopy.symm.trans oldCopy))
      · rw [oldCopy] at newNone
        cases Result.ok_injective newNone
    · rcases atRoute with newCopy | ⟨_, newMinted⟩
      · rw [oldNone] at newCopy
        cases Result.ok_injective newCopy
      · exact Option.some.inj (Result.ok_injective (newMinted.symm.trans oldMinted))

private theorem quotient_root_gate_unprotected
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {raw : declaration.Signature} {q : declaration.QuotientKind}
    (root : s.root = true)
    (fresh : lookupDeclInMap s.env.decls raw.name = .ok none)
    (call : declareReply reply s (.Quotient raw q) = .ok (.Ok (), out)) :
    synthetic.is_protected s.env raw.name = .ok false := by
  rcases declareReplyStages call with ⟨_, impossible, _⟩ | ⟨names, _, flag, _, _, _, _,
    named, vacancy, rootActive, _⟩
  · cases impossible
  · have contents : names.val = [raw.name] := by
      unfold declaration.Declaration.names at named
      obtain ⟨vec, pushed, named⟩ := bind_eq_ok named
      cases Result.ok_injective named
      exact Layered.Check.vec_push_val pushed
    have freshFlag : flag = true := vacancy.mpr (by
      intro key mem
      change key ∈ names.val at mem
      rw [contents] at mem
      cases List.mem_singleton.mp mem
      exact fresh)
    have allowed := (rootActive root).2
    rw [freshFlag] at allowed
    exact root_declaration_unprotected allowed raw.name
      (by rw [Layered.Check.vec_deref_val, contents]; exact List.mem_singleton_self _)

private theorem unprotected_model_name {s : parse.Input} {key : U32} {nm : Model.Name}
    (namesOK : NameTablesOK s.env)
    (denotes : DenotesName s key nm)
    (call : synthetic.is_protected s.env key = .ok false) :
    Model.isReservedName nm = false := by
  cases selected : Model.isReservedName nm
  · rfl
  · obtain ⟨spelling, plain, nonempty, eq, tested⟩ := fixed_reserved_name selected
    obtain ⟨written, atName, bytes⟩ := denotes_display namesOK denotes plain nonempty
    have same : written = spelling :=
      Slice.ext _ _ (List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h) (bytes.trans eq.symm))
    subst written
    have view : verified_arena.Arena.try_get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        s.env.names (UScalar.cast .Usize key) = .ok (some spelling) := by
      apply (arena_cell_try_get (i := UScalar.cast .Usize key)).mp
      rwa [cast_usize_val]
    unfold synthetic.is_protected env.Environment.impl.names at call
    simp only [lift, bind_ok, view, core.option.Option.is_some_and,
      synthetic.is_protected.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcStrBool.call_once,
      alloc.sync.Arc.as_ref] at call
    obtain ⟨fixed, run, next⟩ := bind_eq_ok call
    cases fixed
    case true =>
      simp only [↓reduceIte] at next
      cases Result.ok_injective next
    unfold builtins.fixed_artifact_name at run
    obtain ⟨shape, read, run⟩ := bind_eq_ok run
    rcases tested with quotient | ⟨expected, atShape⟩
    · simp only [quotient, bind_ok] at run
      cases shape <;> cases Result.ok_injective run
    · have eq := Result.ok_injective (read.symm.trans atShape)
      subst shape
      cases Result.ok_injective run

private theorem screen_copy_name_grown {s out : parse.Input} {key : U32} {nm : Model.Name}
    (views : out.views = s.views)
    (old : DenotesName s key nm) (new : DenotesName out key nm)
    (screen : parse.views.Input.screen_copy_name s key = .ok (.Ok ())) :
    parse.views.Input.screen_copy_name out key = .ok (.Ok ()) := by
  have indexed {inp : parse.Input} (denoted : DenotesName inp key nm) :
      ∃ node, verified_arena.Arena.try_get env.NameKey.Insts.Leap_kernelStoragePageRecord
        inp.env.name_keys (UScalar.cast .Usize key) = .ok (some node) := by
    obtain ⟨node, read⟩ : ∃ node, arenaCell inp.env.name_keys key.val = some node := by
      cases denoted <;> exact ⟨_, ‹_›⟩
    exact ⟨node, (arena_cell_try_get (i := UScalar.cast .Usize key)).mp (by rwa [cast_usize_val])⟩
  obtain ⟨_, readOld⟩ := indexed old
  obtain ⟨_, readNew⟩ := indexed new
  have markOld := has_copy_component_of_denotes old
  have markNew := has_copy_component_of_denotes new
  unfold parse.views.Input.screen_copy_name at screen ⊢
  simp only [env.Environment.impl.name_keys, lift, bind_ok, readOld, core.option.Option.is_none,
    Option.isNone, Bool.false_eq_true, ↓reduceIte, markOld] at screen
  simp only [env.Environment.impl.name_keys, lift, bind_ok, readNew, core.option.Option.is_none,
    Option.isNone, Bool.false_eq_true, ↓reduceIte, markNew, views]
  split at screen
  · rename_i marked
    rw [ite_eq_left marked]
    obtain ⟨seen, mint, screen⟩ := bind_eq_ok screen
    rw [mint, bind_ok]
    cases seen
    · simp only [Bool.false_eq_true, ↓reduceIte] at screen ⊢
      obtain ⟨seen, copy, screen⟩ := bind_eq_ok screen
      rw [copy, bind_ok]
      cases seen
      · simp only [Bool.false_eq_true, ↓reduceIte] at screen
        unwind screen
        cases Result.ok_injective screen
      · rfl
    · rfl
  · rename_i unmarked
    rw [ite_eq_right unmarked]

private theorem quotient_member_root_reply_success {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : declaration.Signature} {qk : declaration.QuotientKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = true) (isMember : (quotKindOfRaw qk) ≠ .type)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (call : declareReply reply s (.Quotient raw qk) = .ok (.Ok (), out)) :
    ∃ k' g' d, DenotesDeclaration s (.Quotient raw qk) d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  rcases declareReplyStages call with ⟨_, impossible, _⟩ | ⟨names, types, flag, screen, verdict, body,
    published, named, vacancy, rootActive, screened, dispatched, registered, finish⟩
  · cases impossible
  obtain ⟨verdictEq, returned⟩ := transaction_result_eq finish
  subst verdict
  rcases declare_and_then_reply_cases dispatched with ⟨_, impossible, _⟩ | inner
  · cases impossible
  let before := body.2.2.1
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases quotient_declaration_inner_stages arenas fresh inner with ⟨_, impossible, _⟩ |
    ⟨row, sig, spelling, tag, inserted, rawSig, sigAt, nodup, rawName, rawKind, safe, total, noId, spelled,
      converted, ran, counted⟩
  · cases impossible
  change before = { inserted with count := before.count } at counted
  let q := quotKindOfRaw qk
  have asStr : declaration.QuotientKind.as_str qk = .ok (toStr (quotientTag q)) := by
    cases qk <;> rfl
  have spellingEq := Result.ok_injective (asStr.symm.trans spelled)
  subst spelling
  have tagEq : tag = quotientTag q :=
    stringOfStr_toStr (lit_fits _ (by cases qk <;> decide)) converted
  subst tag
  have rootView : k.isRoot = true → k.view.isSome := by
    intro _
    have active := (rootActive root).1
    cases view : k.view with
    | none => rw [rep.views.viewMatch.1.mpr view] at active; cases active
    | some => rfl
  have unprotected (absent : lookupDeclInMap s.env.decls row.name = .ok none) :
      Model.isReservedName sig.name = false := by
    rw [rawName] at absent
    exact unprotected_model_name arenas.keys.tables rawSig.1 (quotient_root_gate_unprotected root absent call)
  have buckets (checked : parse.Input) (ready : RepM checked k g ctr) h raw r fam eq
      (atRow : g.rows h = some raw) (denoted : DenotesRow checked raw r)
      (kind : r.kind = .quotient (quotKindOfRaw qk) fam eq) :=
    ready.views.quotientDisplay h raw r (quotKindOfRaw qk) fam eq atRow denoted kind isMember
  have tether (checked : parse.Input) (ready : RepM checked k g ctr) fam eqName
      (family : ∃ r ∈ Model.logical k.toK.entries, r.name = fam ∧ r.kind = .quotient .type fam eqName)
      (owner : k.ownerOf fam = k.view.map (·.module)) :
      ∃ disp key, DenotesName checked disp `Eq ∧ DenotesName checked key eqName ∧
        parse.views.Input.visible_constant checked disp = .ok key := by
    obtain ⟨disp, key, _, shown, actual, route, _, _, _, _, _⟩ := ready.views.rootQuotEqTether
      (ready.views.rootEq.trans (rep.views.rootEq.symm.trans root)) fam eqName family owner
    exact ⟨disp, key, shown, actual, route⟩
  obtain ⟨checked, fam, equality, shown, checkedRep, grows, viewsEq, declsEq, modelRow, shownName, ⟨first, showed⟩,
    accepted, typeRoot, step, postQuot, installed⟩ :=
    quotient_root_member_prepared (blake3 := blake3) rep inv quot root rootView isMember sigAt nodup rawKind
      safe total unprotected buckets tether ran
  have envCall := insert_decl_env installed
  obtain ⟨vacant, table, namesKept, _, keysKept, _⟩ := env_insert_rows checkedRep.packed.envRows envCall
  have actualFresh := install_fresh_name_repM checkedRep.views checkedRep.packed.keys.keys
    checkedRep.packed.envRows inv modelRow.name envCall
  let model : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q fam equality, false, false⟩
  let d : Model.Decl := .quotient sig q
  let entry : Model.MEntry := ⟨⟨d, [model], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := Function.update g.rows row.name (some row) }
  have checkedSig : DenotesSig checked row sig := sigAt.mono grows
  have kind_unique {inp : parse.Input} {q' : Model.QuotKind} {fam eq : Model.Name}
      (read : DenotesKind inp row.kind (.quotient q' fam eq)) : q' = q := by
    rw [rawKind] at read
    have parsed : quotKindOfStr? (quotientTag q) = some q := by cases qk <;> rfl
    exact Option.some.inj (read.symm.trans parsed)
  have packedRow := packed_quotient_row
    ⟨checkedRep.packed.keys.keys, checkedRep.packed.terms.phys, checkedRep.packed.termNames⟩ checkedSig rawKind
    (by cases qk <;> decide)
  have identity : DeclIdentityOK checked (k.toK.entries ++ [entry.toEntry])
      (Function.update (fun _ => none) row.name (some row)) := by
    intro h d hd
    by_cases same : h = row.name
    · subst h
      rw [Function.update_self] at hd
      cases Option.some.inj hd
      simp [noId]
    · rw [Function.update_of_ne same] at hd
      cases hd
  have rootOK : ∀ e ∈ declRoots row, RootOK checked row.name e := by
    intro e mem
    have same : e = row.ty := by simpa [declRoots, rawKind] using mem
    subst e
    exact typeRoot
  have installFacts := checked_single_install_frame entry checkedRep
    (repM_active_route_total checkedRep inv) packedRow accepted
    (by intro impossible; rw [total] at impossible; cases impossible)
    (by simp [declMeta, rawKind]) rootOK rfl identity
    (SPOnly.refl checked) (RepStep.refl checked) installed counted
  have installFactsFull := installFacts
  obtain ⟨nextGrow, healthy, packed, partialShape, live, marks, caches, jobs, identityPost⟩ := installFacts
  have viewBefore : before.views = checked.views := by
    rw [counted, (insert_decl_frame installed).1]
  change out = published at returned
  cases view : k.view with
  | none =>
    have active := (rootActive root).1
    rw [rep.views.viewMatch.1.mpr view] at active
    cases active
  | some v =>
    obtain ⟨ord, _, active, _⟩ := checkedRep.views.viewMatch.2.2.1 v view
    have current : body.2.2.1.views.current = some ord := viewBefore.symm ▸ active
    have listNames : names.val = List.singleton row.name ∧ types.val = [] := by
      unfold declaration.Declaration.names at named
      obtain ⟨ns, pushed, result⟩ := bind_eq_ok named
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact ⟨by rw [Layered.Check.vec_push_val pushed, rawName]; rfl, rfl⟩
    have flagTrue : flag = true := vacancy.mpr (by
      intro key member
      have same : key = row.name := by
        change key ∈ names.val at member
        rw [listNames.1] at member
        exact List.mem_singleton.mp member
      subst key
      rw [← declsEq, checkedRep.packed.envRows.map, vacant])
    have register : parse.views.Input.register_installed before names.deref types.deref = .ok out := by
      simpa only [declareSucceeded, flagTrue, Bool.true_eq, true_and, current, Option.isSome_some,
        ↓reduceIte, ← returned] using registered
    have namesEq : names.deref.val = [row.name] := by
      rw [Layered.Check.vec_deref_val]
      exact listNames.1
    have typesEq : types.deref.val = [] := by
      simpa only [Layered.Check.vec_deref_val] using listNames.2
    have screenedOK : screen = .Ok () := by
      cases screen with
      | Ok u => cases u; rfl
      | Err e =>
        simp [declareAndThenReply] at dispatched
        cases dispatched
    have oldScreen := screen_copy_singleton namesEq (screenedOK ▸ screened)
    have screenAt := screen_copy_name_grown viewsEq sigAt.1 checkedSig.1 oldScreen
    have noRec : ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      intro _ _ _ _ _ _ _ shape
      rw [rawKind] at shape
      cases shape
    have noMask : Model.maskRow k.masked model = model := maskRow_of_fresh_name inv view actualFresh.2.1
    have owned : entry.owner = some v.module := by simp [entry, view]
    have memberDisplay : ∀ display,
        parse.views.Input.display_name before row.name = .ok (display, before) →
        ∀ q' fam eq, DenotesKind out row.kind (.quotient q' fam eq) → q' ≠ .type →
          DenotesName out display (Model.quotName q') := by
      intro display selected q' fam eq tagged _
      rw [kind_unique tagged]
      have beforeKeys : before.env.name_keys = checked.env.name_keys := by rw [counted]; exact keysKept
      have stable := quotient_display_key_stable rep checkedRep viewsEq viewBefore beforeKeys
        sigAt.1 checkedSig.1 oldScreen screenAt showed selected
      rw [stable]
      exact shownName.mono (nextGrow.trans (register_installed_sim packed register).1)
    have absent : lookupDeclInMap s.env.decls raw.name = .ok none := by
      rw [← rawName, ← declsEq, checkedRep.packed.envRows.map, vacant]
    have allowedChecked : synthetic.is_protected checked.env row.name = .ok false := by
      rw [protected_name_grown arenas.keys.tables sigAt.1 grows, rawName]
      exact quotient_root_gate_unprotected root absent call
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    obtain ⟨afterGrow, route, post⟩ := register_checked_single entry checkedRep inv view modelRow memberDisplay
      noRec noMask rfl rfl owned (SPOnly.refl checked) installed counted screenAt (fun _ => allowedChecked)
      (fun _ _ kind _ => (isMember (Model.Kind.quotient.inj kind).1).elim)
      namesEq typesEq register hprefixSafe installFactsFull
    refine ⟨k', g', d, ⟨rawSig, rfl⟩, step, grows.trans afterGrow, postQuot, ?_, post⟩
    intro activeView kept display dest namedEq resolved present visible
    have viewsKeep : out.views.current = checked.views.current := by rw [viewsEq]; exact kept
    have beforeRoute : parse.views.Input.visible_constant checked display = .ok dest := by
      simpa only [parse.views.Input.visible_constant, viewsEq] using resolved
    exact route (viewsEq.symm ▸ activeView) viewsKeep display dest (namedEq.mono grows) beforeRoute present
      (viewsEq.symm ▸ visible)

private theorem quotient_type_checked_root {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d : env.Decl} {sig : Model.Signature}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (root : s.root = true)
    (denoted : DenotesSig s d sig) (kind : d.kind = .Quot "type")
    (call : quotient.declare s d (toStr "type") = .ok (.Ok (), out)) :
    ∃ (checked : parse.Input) (eqName : Model.Name) (eqKey eqDisp : U32),
      RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesSig checked d sig ∧
      TermClosed checked.t d.ty ∧ sig.params.length = 1 ∧
      Model.HasCanonicalEqAt eqName (Model.logical k.toK.entries) ∧ Model.Visible k eqName ∧
      sig.type = Model.canonicalQuotTypeAt .type sig.name `Quot.mk eqName sig.params ∧
      DenotesName checked eqDisp `Eq ∧ DenotesName checked eqKey eqName ∧
      parse.views.Input.visible_constant checked eqDisp = .ok eqKey ∧
      (g.rows eqKey).isSome ∧ checked.views.visible eqKey = .ok true ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨spelling, shown, first, family, selected, mk, atMk, eq, atEq, ctor, checked, t,
    closed, primName, displayed, text, familyStage, nameMk, _, _, nameEq,
    visibleEq, _, _, primitive, _, validate, insert⟩ := quotient_declare_calls call
  obtain ⟨_, displayed⟩ := displayed.resolve_left (fun h => by rw [root] at h; cases h.1)
  have displayFrame := RegisterInstalledProof.display_name_onlyEnv displayed
  have displayKept := (display_name_frame displayed).1.1
  obtain ⟨firstRep, firstGrow⟩ := display_name_repM_sim
    (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep) inv displayed
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at firstRep
  obtain ⟨_, famKey, famAt⟩ := familyStage.resolve_right (fun h => h.1 rfl)
  subst family
  subst selected
  obtain ⟨mkRep, mkGrow, shapeMk, keptMk, mkDisp, mkDisplay, mkRoute, mkName, mkDen, _⟩ :=
    quotient_prerequisite_root_route firstRep (by rw [displayFrame]; exact root)
      (displayName := `Quot.mk) (.inr (.inr ⟨rfl, rfl⟩)) nameMk
  obtain ⟨eqRep, eqGrow, shapeEq, keptEq, eqDisp, eqDisplay, eqRoute, eqName, eqDen, _⟩ :=
    quotient_prerequisite_root_route mkRep (by rw [shapeMk, displayFrame]; exact root)
      (displayName := `Eq) (.inl ⟨rfl, rfl⟩) nameEq
  have namesGrow := firstGrow.trans (mkGrow.trans eqGrow)
  have sigAt := denoted.mono namesGrow
  have wellFormed := packed_quotient_row
    ⟨eqRep.packed.keys.keys, eqRep.packed.terms.phys, eqRep.packed.termNames⟩ sigAt kind (by decide)
  have bound {key nm} (den : DenotesName atEq key nm) : key.val < arenaLen atEq.env.names := by
    rw [eqRep.packed.keys.keys.tables.2.2.1]
    cases den <;> exact eqRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  have safe : ∀ key row, g.rows key = some row → row.unsafe_ = false →
      ∃ r ∈ Model.allRows k.toK.entries, DenotesRow atEq row r := by
    intro key row found safe
    obtain ⟨r, mem, den⟩ := eqRep.views.effectiveBackward key row found
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    unfold Model.maskRow at den
    split at den
    · have impossible := den.unsafeEq
      simp [safe] at impossible
    · exact ⟨old, oldMem, den⟩
  have facts := quotient_check_primitive_facts (qk := .type) eqRep.packed.terms.phys eqRep.packed.termNames
    eqRep.packed.keys.keys eqRep.packed.envRows eqRep.packed.envNames eqRep.packed.envHandles
    safe inv.base sigAt ⟨wellFormed.handles, wellFormed.names⟩ sigAt.1 (mkDen.mono eqGrow)
    (by rintro _ ⟨⟩; exact bound eqDen) (quotient_ascii_decode (by decide) (by decide)) primitive
  obtain ⟨arity, all⟩ := facts.2.2 rfl
  obtain ⟨canonicalEq, schema⟩ := all eq eqName rfl eqDen
  obtain ⟨checkGrow, checkedRep⟩ := quotient_primitive_live_repM eqRep wellFormed
    (bound sigAt.1) (bound (mkDen.mono eqGrow)) (bound eqDen) primitive
  have eqInstalled : (g.rows eq).isSome := by
    obtain ⟨rEq, _, mem, _, same, _⟩ := canonicalEq
    have effective : Model.maskRow k.masked rEq ∈ k.effectiveRows :=
      List.mem_map_of_mem (List.mem_filter.mp mem).1
    obtain ⟨key, raw, found, den⟩ := eqRep.views.effectiveForward _ effective
    have namePreserved : (Model.maskRow k.masked rEq).name = rEq.name := by
      unfold Model.maskRow
      split <;> rfl
    have id := DenotesName.inj eqRep.packed.keys.keys eqDen
      ((namePreserved.trans same) ▸ (eqRep.packed.envRows.names key raw found ▸ den.name))
    rw [id, found]
    rfl
  have visible : parse.views.ModuleViews.visible atEq.views eq = .ok true := by
    unfold parse.views.Input.check_dependency_visibility at visibleEq
    obtain ⟨b, seen, outcome⟩ := bind_eq_ok visibleEq
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at outcome
      obtain ⟨_, _, outcome⟩ := bind_eq_ok outcome
      cases Result.ok_injective outcome
    · exact seen
  have modelVisibility := (eqRep.views.viewMatch.2.2.2 _ _ eqInstalled eqDen).mp visible
  have grown := namesGrow.trans checkGrow
  have same := quotient_primitive_frame primitive
  have viewEq : checked.views = s.views := by rw [same, shapeEq, shapeMk, displayFrame]
  have declsEq : checked.env.decls = s.env.decls :=
    (congrArg (·.env.decls) same).trans (keptEq.1.trans (keptMk.1.trans displayKept.1))
  have validation := builtins_validate_quotient_terms kind validate
  have final : checked.insert_decl d = .ok (.Ok (), out) := by
    rw [validation] at insert
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok, alloc.sync.Arc.new] using insert
  have tyClosed := check_closed_ok rep.packed.terms.phys.store closed
  have shapeEqTy : sig.type = Model.canonicalQuotTypeAt .type sig.name `Quot.mk eqName sig.params :=
    schema.trans (by cases sig.params with | nil => rfl | cons u tail => cases tail <;> rfl)
  exact ⟨checked, eqName, eq, eqDisp, checkedRep, grown, viewEq, declsEq, denoted.mono grown,
    termClosed_mono tyClosed grown.2.2.1, arity, canonicalEq, modelVisibility, shapeEqTy,
    eqDisplay.mono checkGrow, eqDen.mono checkGrow, by rwa [same], eqInstalled, by rwa [same], final⟩

private theorem quotient_type_root_reply_success {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : declaration.Signature}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = true)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw .«Type») = .ok (.Ok false))
    (call : declareReply reply s (.Quotient raw .«Type») = .ok (.Ok (), out)) :
    ∃ k' g' d, DenotesDeclaration s (.Quotient raw .«Type») d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  rcases declareReplyStages call with ⟨_, impossible, _⟩ | ⟨names, types, flag, screen, verdict, body,
    published, named, vacancy, rootActive, screened, dispatched, registered, finish⟩
  · cases impossible
  obtain ⟨verdictEq, returned⟩ := transaction_result_eq finish
  subst verdict
  rcases declare_and_then_reply_cases dispatched with ⟨_, impossible, _⟩ | inner
  · cases impossible
  let before := body.2.2.1
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases quotient_declaration_inner_stages arenas fresh inner with ⟨_, impossible, _⟩ |
    ⟨row, sig, spelling, tag, inserted, rawSig, sigAt, nodup, rawName, rawKind, safe, total, noId, spelled,
      converted, ran, counted⟩
  · cases impossible
  change before = { inserted with count := before.count } at counted
  have spellingEq : toStr "type" = spelling := Result.ok_injective spelled
  subst spelling
  have tagEq := lowered_quotient_tag spelled converted
  have tagIsType : tag = "type" := stringOfStr_toStr (lit_fits _ (by decide)) converted
  subst tag
  obtain ⟨checked, eqName, eqKey, eqDisp, checkedRep, grows, viewsEq, declsEq, checkedSig,
    closed, arity, eq, eqVisible, schema, eqDisplay, eqDenoted, atEq, eqInstalled, eqSeen, installed⟩ :=
    quotient_type_checked_root rep inv root sigAt rawKind ran
  have eqNameGood : IsEqName eqName := by
    rcases visible_constant_val atEq with same | ⟨key, resolved, rfl⟩
    · exact .inl (DenotesName.functional (same ▸ eqDenoted) eqDisplay)
    · exact checkedRep.views.eqCopyIsEqName eqKey eqDisp eqName (.inr (.inr resolved)) eqDisplay eqDenoted
  have envCall := insert_decl_env installed
  obtain ⟨vacant, table, namesKept, _, keysKept, _⟩ := env_insert_rows checkedRep.packed.envRows envCall
  have actualFresh := install_fresh_name_repM checkedRep.views checkedRep.packed.keys.keys
    checkedRep.packed.envRows inv checkedSig.1 envCall
  let model : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient .type sig.name eqName, false, false⟩
  let d : Model.Decl := .quotient sig .type
  let entry : Model.MEntry := ⟨⟨d, [model], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := Function.update g.rows row.name (some row) }
  have modelRow : DenotesRow checked row model := by
    refine ⟨checkedSig.1, checkedSig.2.1, checkedSig.2.2, ?_, safe, total⟩
    rw [rawKind]
    rfl
  have paramsDistinct : sig.params.Nodup := by
    have bi : Relator.BiUnique (DenotesName checked) :=
      ⟨fun _ _ _ a b => DenotesName.inj checkedRep.packed.keys.keys a b,
        fun _ _ _ a b => DenotesName.functional a b⟩
    exact (List.rel_nodup bi checkedSig.2.1).mp nodup
  have absent : lookupDeclInMap s.env.decls raw.name = .ok none := by
    rw [← rawName, ← declsEq, checkedRep.packed.envRows.map, vacant]
  have unprotected := quotient_root_gate_unprotected root absent call
  have notReserved := unprotected_model_name arenas.keys.tables rawSig.1 unprotected
  have absentReserved := notReserved
  simp only [Model.isReservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at absentReserved
  have reserved : Model.ReservedOK (Model.allRows k.toK.entries) model := by
    simp [model, Model.ReservedOK, absentReserved]
  have noStandard : (sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) →
      sig.name = `Quot ∧ eqName = `Eq := by
    rintro (q | mk | lift | ind)
    · simp [q, Model.isReservedName] at notReserved
    · simp [mk, Model.isReservedName] at notReserved
    · simp [lift, Model.isReservedName] at notReserved
    · simp [ind, Model.isReservedName] at notReserved
  have rootView : k.isRoot = true → k.view.isSome := by
    intro _
    have active := (rootActive root).1
    cases view : k.view with
    | none => rw [rep.views.viewMatch.1.mpr view] at active; cases active
    | some => rfl
  have step : Model.KM.Step blake3 k (.session (.declare d)) .ok k' :=
    quotient_type_model_step rep.notFailed.2 rootView
      arity paramsDistinct actualFresh eq eqVisible reserved noStandard schema
  have noMember : ∀ (input : parse.Input) q fam eq', DenotesKind input row.kind (.quotient q fam eq') → q = .type := by
    intro input q fam eq' den
    rw [rawKind] at den
    cases Option.some.inj den
    rfl
  have packedRow := packed_quotient_row
    ⟨checkedRep.packed.keys.keys, checkedRep.packed.terms.phys, checkedRep.packed.termNames⟩ checkedSig rawKind (by decide)
  have canEncode : StdModel.strOfString "type" = .ok (toStr "type") := strOfString_toStr (lit_fits _ (by decide))
  have accepted : RowOK checked.t checked.env row := by
    refine ⟨closed, ?_, ?_, ?_, ?_, (fun _ _ _ => ⟨safe, total⟩), packedRow.names.1, ?_⟩
    · simp [rawKind]
    · simp [rawKind]
    · simp [rawKind]
    · simp [rawKind]
    · intro q hq
      rw [rawKind] at hq
      cases hq
      exact ⟨toStr "type", canEncode⟩
  have identity : DeclIdentityOK checked (k.toK.entries ++ [entry.toEntry])
      (Function.update (fun _ => none) row.name (some row)) := by
    intro h d hd
    by_cases same : h = row.name
    · subst h
      rw [Function.update_self] at hd
      cases Option.some.inj hd
      simp [noId]
    · rw [Function.update_of_ne same] at hd
      cases hd
  have noNamedDeps : sig.type = Model.canonicalQuotTypeAt .type `Quot `Quot.mk `Eq sig.params := by
    rw [schema]
    cases sig.params with
    | nil => rfl
    | cons u tail => cases tail <;> rfl
  have typeRoot : RootOK checked row.name row.ty :=
    quotient_type_root_ok checkedSig.2.2 noNamedDeps
  have rootOK : ∀ e ∈ declRoots row, RootOK checked row.name e := by
    intro e mem
    have same : e = row.ty := by simpa [declRoots, rawKind] using mem
    subst e
    exact typeRoot
  have installFacts := checked_single_install_frame entry checkedRep
    (repM_active_route_total checkedRep inv) packedRow accepted
    (by intro impossible; rw [total] at impossible; cases impossible)
    (by simp [declMeta, rawKind]) rootOK rfl identity
    (SPOnly.refl checked) (RepStep.refl checked) installed counted
  have installFactsFull := installFacts
  obtain ⟨nextGrow, healthy, packed, partialShape, live, marks, caches, jobs, identityPost⟩ := installFacts
  have viewBefore : before.views = checked.views := by
    rw [counted, (insert_decl_frame installed).1]
  have postQuot : QuotEqNameM6 k' := by
    intro e mem r atRow q fam equality kind
    rcases List.mem_append.mp mem with prior | this
    · exact quot e prior r atRow q fam equality kind
    · cases List.mem_singleton.mp this
      cases List.mem_singleton.mp atRow
      obtain ⟨rfl, rfl, rfl⟩ := Model.Kind.quotient.inj kind
      have modelRoot : k.isRoot = true := rep.views.rootEq.symm.trans root
      simpa only [k', modelRoot, ↓reduceIte] using eqNameGood
  change out = published at returned
  cases view : k.view with
  | none =>
    have current := (rootActive root).1
    rw [rep.views.viewMatch.1.mpr view] at current
    cases current
  | some v =>
    obtain ⟨ord, _, active, _⟩ := checkedRep.views.viewMatch.2.2.1 v view
    have current : body.2.2.1.views.current = some ord := viewBefore.symm ▸ active
    have listNames : names.val = List.singleton row.name ∧ types.val = [] := by
      unfold declaration.Declaration.names at named
      obtain ⟨ns, pushed, result⟩ := bind_eq_ok named
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact ⟨by rw [Layered.Check.vec_push_val pushed, rawName]; rfl, rfl⟩
    have flagTrue : flag = true := vacancy.mpr (by
      intro key member
      have same : key = row.name := by
        change key ∈ names.val at member
        rw [listNames.1] at member
        exact List.mem_singleton.mp member
      subst key
      rw [← declsEq, checkedRep.packed.envRows.map, vacant])
    have register : parse.views.Input.register_installed before names.deref types.deref = .ok out := by
      simpa only [declareSucceeded, flagTrue, Bool.true_eq, true_and, current, Option.isSome_some,
        ↓reduceIte, ← returned] using registered
    have namesEq : names.deref.val = [row.name] := by
      rw [Layered.Check.vec_deref_val]
      exact listNames.1
    have typesEq : types.deref.val = [] := by
      simpa only [Layered.Check.vec_deref_val] using listNames.2
    have screenedOK : screen = .Ok () := by
      cases screen with
      | Ok u => cases u; rfl
      | Err e =>
        simp [declareAndThenReply] at dispatched
        cases dispatched
    have oldScreen := screen_copy_singleton namesEq (screenedOK ▸ screened)
    have screenAt := screen_copy_name_grown viewsEq sigAt.1 checkedSig.1 oldScreen
    have noRec : ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      intro _ _ _ _ _ _ _ shape
      rw [rawKind] at shape
      cases shape
    have noMask : Model.maskRow k.masked model = model := maskRow_of_fresh_name inv view actualFresh.2.1
    have owned : entry.owner = some v.module := by simp [entry, view]
    have allowedChecked : synthetic.is_protected checked.env row.name = .ok false := by
      rw [protected_name_grown arenas.keys.tables sigAt.1 grows, rawName]
      exact unprotected
    obtain ⟨afterGrow, route, post⟩ := register_checked_single entry checkedRep inv view modelRow
      (fun _ _ _ _ _ kind other => (other (noMember out _ _ _ kind)).elim)
      noRec noMask rfl rfl owned (SPOnly.refl checked) installed counted screenAt (fun _ => allowedChecked)
      (fun _ _ kind _ => by
        obtain ⟨_, _, rfl⟩ := Model.Kind.quotient.inj kind
        obtain ⟨rEq, rRefl, hrEqLog, _, hrEqName, _, ⟨rec_, refl_, res_, idx_, hrEqKind⟩, _⟩ := eq
        have hrEqEff : rEq ∈ k.effectiveRows :=
          (List.mem_filter.mp ((Model.KM.inv_effectiveRows_safe_eq inv).symm ▸ hrEqLog)).1
        obtain ⟨hEq, dEq, hdEq, hdenEq⟩ := checkedRep.views.effectiveForward rEq hrEqEff
        have hEqKey : hEq = eqKey := DenotesName.inj checkedRep.packed.keys.keys
          (checkedRep.packed.envRows.names hEq dEq hdEq ▸ hdenEq.name) (hrEqName ▸ eqDenoted)
        subst hEq
        have hnoAx : dEq.kind ≠ .Axiom := fun hk => by
          have h := hdenEq.kind; rw [hk, hrEqKind] at h; cases h
        have hnoOp : dEq.kind ≠ .Opaque := fun hk => by
          have h := hdenEq.kind; rw [hk, hrEqKind] at h; cases h
        have hcoEq : eqKey ≠ eqDisp → lookupModU32 checked.views.copy_of eqKey = .ok (some eqDisp) := by
          intro hne
          rcases visible_constant_val atEq with same | ⟨key, resolved, hkEq⟩
          · exact (hne same).elim
          · subst key
            rcases (checkedRep.views.displayRouting.2.1 eqDisp eqKey resolved).2.1 with same | hco | hmi
            · exact (hne same).elim
            · exact hco
            · exact checkedRep.views.eqMintedInstalledCopyOf eqKey eqDisp hmi eqDisplay eqInstalled
        exact ⟨eqDisp, eqKey, dEq, eqDisplay, eqDenoted, atEq, hdEq, hnoAx, hnoOp, eqSeen, hcoEq⟩)
      namesEq typesEq register
      (checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc)
      installFactsFull
    refine ⟨k', g', d, ⟨rawSig, rfl⟩, step, grows.trans afterGrow, postQuot, ?_, post⟩
    intro activeView kept display dest namedEq resolved present visible
    have viewsKeep : out.views.current = checked.views.current := by rw [viewsEq]; exact kept
    have beforeRoute : parse.views.Input.visible_constant checked display = .ok dest := by
      simpa only [parse.views.Input.visible_constant, viewsEq] using resolved
    exact route (viewsEq.symm ▸ activeView) viewsKeep display dest (namedEq.mono grows) beforeRoute present
      (viewsEq.symm ▸ visible)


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
          | Unsafe | Partial =>
            obtain ⟨k', g', d, denotes, step, growth, quot, routes, post⟩ :=
              mutual_declaration_success hrep hinv hquot fresh hcall
            exact ⟨k', g', growth, fun _ => ⟨d, denotes, quot, routes, step, post⟩,
              fun _ impossible => by cases impossible⟩
      · by_cases quotDecl : ∃ sig kind, raw = .Quotient sig kind
        · obtain ⟨sig, kind, rfl⟩ := quotDecl
          cases r with
          | Err err =>
            obtain ⟨k', g', growth, stepped, live, failed⟩ :=
              quotient_declaration_reply_refusal (blake3 := blake3) hrep hinv fresh hcall
            exact ⟨k', g', growth, (fun impossible => by cases impossible), fun _ _ => ⟨stepped, live, failed⟩⟩
          | Ok answer =>
            cases answer
            have success : ∃ k' g' d, DenotesDeclaration s (.Quotient sig kind) d ∧
                Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s s' ∧
                QuotEqNameM6 k' ∧ EqRoutePreserved s s' g.rows ∧ RepM s' k' g' ctr := by
              by_cases isType : kind = .«Type»
              · subst kind
                by_cases nonRoot : s.root = false
                · exact quotient_type_nonroot_reply_success hrep hinv hquot nonRoot fresh hcall
                · exact quotient_type_root_reply_success hrep hinv hquot
                    (Bool.eq_true_of_not_eq_false nonRoot) fresh hcall
              · have isMember : quotKindOfRaw kind ≠ .type := by
                  cases kind <;> simp_all [quotKindOfRaw]
                by_cases nonRoot : s.root = false
                · exact quotient_member_nonroot_reply_success hrep hinv hquot nonRoot isMember fresh hcall
                · exact quotient_member_root_reply_success hrep hinv hquot
                    (Bool.eq_true_of_not_eq_false nonRoot) isMember fresh hcall
            obtain ⟨k', g', d, denotes, step, growth, quot, routes, post⟩ := success
            exact ⟨k', g', growth, fun _ => ⟨d, denotes, quot, routes, step, post⟩,
              fun _ impossible => by cases impossible⟩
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

/-! ## Generated-run module caller connecting `ModuleDeclare` to `inductive_checked_block_runP`

Connects the module declaration path under `RepM` directly to the shared view-neutral checked-block
core `inductive_checked_block_runP` (`CheckedBlock.lean`), handling refusal (`NeutralFailCore` +
`BlockPackedFrame` → `RepMFailed`) and fresh inductive acceptance (rebuilding `RepPacked`, deriving
the output-arena declaration-count room bound via `effectiveRows_room_at_output_names` for the
conditional `mapLen` clause, and closing inactive views via `append_inactive_block_views_grow`).
-/

section InductiveRunM6

open Leap.Statement Leap.Host Leap.Host.PureRun

/-- A packed module input supplies the view-neutral checked-block input `BlockInputNeutral` at its
effective model rows (`stateful-layer-m6.md` §5.2). -/
theorem BlockInputNeutral.of_repM {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) :
    BlockInputNeutral s k.toK g k.effectiveRows := by
  have nameTotal : NameMapTotal s.env := fun text => hrep.packed.nameMapFlat.total text trivial
  have routeTotal : SpellingRouteTotal s := repM_active_route_total hrep hinv
  have maskName (r : Model.Row) : (Model.maskRow k.masked r).name = r.name := by
    unfold Model.maskRow
    split <;> rfl
  refine
    { store := hrep.packed.storeCore
      partialShape := hrep.partialShape
      live := hrep.live
      checkers := EnvOK.of_live_cached hrep.live hrep.caches.cached nameTotal routeTotal
      identity := hrep.identityOK
      unpoisoned := hrep.notFailed.1
      forward := hrep.views.effectiveForward
      backward := hrep.views.effectiveBackward
      rowsSafe := Model.KM.inv_effectiveRows_safe_eq hinv
      rowNames := fun nm => by
        simp only [Model.KM.effectiveRows, List.map_map, Function.comp_def, maskName]
      safeRefs := hrep.safeRowRefs_logical hinv
      strLitSafe := fun r hrLog hstr nm hnm => by
        obtain ⟨hrAll, hsafe⟩ := List.mem_filter.mp hrLog
        obtain ⟨e0, he0, hre0⟩ := List.mem_flatMap.mp hrAll
        obtain ⟨me, hme, rfl⟩ := List.mem_map.mp he0
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hme
        have hall := hinv.strLitSafe j _ (List.getElem?_eq_getElem hj) ⟨r, hre0, hsafe, hstr⟩
        obtain ⟨rx, hrxTake, hrxNm⟩ := List.mem_map.mp (hall nm hnm).1
        obtain ⟨hrxFlat, hrxS⟩ := List.mem_filter.mp hrxTake
        obtain ⟨eT, heT, hrxE⟩ := List.mem_flatMap.mp hrxFlat
        exact List.mem_map.mpr
          ⟨rx, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨eT, List.mem_of_mem_take heT, hrxE⟩, hrxS⟩, hrxNm⟩
      caches := hrep.caches
      jobs := hrep.jobs
      marks :=
        { holders := hrep.packed.unleased.1
          savedUndo := hrep.packed.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          journaled := hrep.marks.journaled
          readers := hrep.marks.readers
          transaction := hrep.marks.transaction
          depUndo := hrep.marks.depUndo
          outermost := hrep.marks.outermost }
      context := ContextWellFormed.of_cached hrep.caches.cached
      views :=
        { localMap := fun _ _ _ fm hfm => by rw [hrep.views.localFlatNone] at hfm; cases hfm
          closures := fun _ _ => hrep.views.viewsBases.2
          copyMapsUnpacked := hrep.views.copyMapsUnpacked }
      nameMapTotal := nameTotal
      spellingRoute := routeTotal }

/-- A packed module input supplies the reads needed by `identical_redeclaration_reads_src`. -/
theorem IdenticalReads.of_repM {o : Option InputId} {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) : IdenticalReads o s where
  levels := hrep.packed.terms.phys.levels.mem
  scope := hrep.packed.terms.phys.store.terms.store
  keys := hrep.packed.keys.keys.tables.2.1
  names := hrep.packed.keys.keys.tables.1
  declMap := fun fm hfm => (hrep.packed.declsFlat.flatOK fm hfm).1
  identity := fun hq hrun =>
    declaration_identity_src (fun fm hfm => (hrep.packed.declsFlat.flatOK fm hfm).1)
      hrep.views.identitiesFlatOK hq hrun

/-- Transport `RepMarksM` across the view-neutral checked-block frame when only `rows` and
`k.failed` change (refusal path). -/
theorem RepMarksM.of_block_frame_fail {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rows' : U32 → Option env.Decl}
    (hmarks : RepMarksM s k g ctr)
    (grow : ArenasExtend s s')
    (bf : BlockFrame s s') (pf : BlockPackedFrame s s')
    (bmr : BlockMarksReads s' g) (bmk : BlockMarksKept s s') :
    RepMarksM s' { k with failed := true } { g with rows := rows' } ctr where
  mark := hmarks.mark
  readers := bmr.readers
  transaction := bmr.transaction
  parents := hmarks.parents
  owners := hmarks.owners
  journaled := bmr.journaled
  modules := by rw [bf.1]; exact hmarks.modules
  ordinals := by rw [bf.1]; exact hmarks.ordinals
  artifacts := by rw [bf.1]; exact hmarks.artifacts
  copies := by rw [bf.1]; exact hmarks.copies
  copyOf := by rw [bf.1]; exact hmarks.copyOf
  ownerUndo := by rw [bf.1]; exact hmarks.ownerUndo
  repeatedWF := by rw [bf.1]; exact hmarks.repeatedWF
  parentsIdentitiesWF := by rw [bf.1]; exact hmarks.parentsIdentitiesWF
  viewChain := by rw [bf.1]; exact hmarks.viewChain
  chain := by
    obtain ⟨earlier, _, related⟩ := List.pairwise_append.mp hmarks.chain
    refine List.pairwise_append.mpr ⟨earlier, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    exact (related a ha s.t (List.mem_singleton_self _)).trans grow.1
  nameChain := by
    obtain ⟨earlier, _, related⟩ := List.pairwise_append.mp hmarks.nameChain
    refine List.pairwise_append.mpr ⟨earlier, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    have hr := related a ha s.env (List.mem_singleton_self _)
    exact ⟨hr.1.trans grow.2.1.1, hr.2.trans grow.2.1.2⟩
  depUndo := bmr.depUndo
  outermost := bmr.outermost
  depUndoDesc := hmarks.depUndoDesc
  outermostUndo := hmarks.outermostUndo
  constant := fun m hm =>
    let ⟨h1, h2, h3⟩ := hmarks.constant m hm
    ⟨h1.trans bmk.1.symm, h2.trans bf.2.1.symm, h3.trans bmk.2.symm⟩
  natives := fun m hm => by rw [bf.1]; exact hmarks.natives m hm
  savedBaseLen := fun m hm =>
    pf.terms.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hmarks.savedBaseLen m hm)
  savedPackedHints := fun m hm =>
    pf.terms.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hmarks.savedPackedHints m hm)
  savedBaseImage := fun m hm img himg =>
    (hmarks.savedBaseImage m hm img himg).of_blockPackedFrame pf
  model := { hmarks.model.of_same_entries_marks (k' := { k with failed := true }) rfl rfl rfl with }
  markViews := fun i m mk hm hmk => by
    obtain ⟨hcur, hrv⟩ := hmarks.markViews i m mk hm hmk
    exact ⟨hcur, { hrv with }⟩
  rootView := fun i m mk hm hmk hvw => bf.2.2.1.trans (hmarks.rootView i m mk hm hmk hvw)

/-- Transport `RepMarksM` across the view-neutral checked-block frame when appending one checked
entry `entry` (acceptance path, before any `register_installed`). -/
theorem RepMarksM.of_block_frame_accept {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rows' : U32 → Option env.Decl} {entry : Model.MEntry}
    (hmarks : RepMarksM s k g ctr)
    (grow : ArenasExtend s s')
    (bf : BlockFrame s s') (pf : BlockPackedFrame s s')
    (bmr : BlockMarksReads s' g) (bmk : BlockMarksKept s s') :
    RepMarksM s' { k with entries := k.entries ++ [entry] } { g with rows := rows' } ctr := by
  have htake : ∀ mk ∈ k.marks, (k.entries ++ [entry]).take mk.len = k.entries.take mk.len :=
    fun mk hmk => List.take_append_of_le_length (hmarks.model.markBounds mk hmk)
  have htakeToK : ∀ mk ∈ k.marks,
      ({ k with entries := k.entries ++ [entry] } : Model.KM).toK.entries.take mk.len =
      k.toK.entries.take mk.len := fun mk hmk => by
    simp only [Model.KM.toK, ← List.map_take, htake mk hmk]
  refine
    { mark := hmarks.mark
      readers := bmr.readers
      transaction := bmr.transaction
      parents := hmarks.parents
      owners := hmarks.owners
      journaled := bmr.journaled
      modules := by rw [bf.1]; exact hmarks.modules
      ordinals := by rw [bf.1]; exact hmarks.ordinals
      artifacts := by rw [bf.1]; exact hmarks.artifacts
      copies := by rw [bf.1]; exact hmarks.copies
      copyOf := by rw [bf.1]; exact hmarks.copyOf
      ownerUndo := by rw [bf.1]; exact hmarks.ownerUndo
      repeatedWF := by rw [bf.1]; exact hmarks.repeatedWF
      parentsIdentitiesWF := by rw [bf.1]; exact hmarks.parentsIdentitiesWF
      viewChain := by rw [bf.1]; exact hmarks.viewChain
      chain := by
        obtain ⟨earlier, _, related⟩ := List.pairwise_append.mp hmarks.chain
        refine List.pairwise_append.mpr ⟨earlier, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        cases List.mem_singleton.mp hb
        exact (related a ha s.t (List.mem_singleton_self _)).trans grow.1
      nameChain := by
        obtain ⟨earlier, _, related⟩ := List.pairwise_append.mp hmarks.nameChain
        refine List.pairwise_append.mpr ⟨earlier, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        cases List.mem_singleton.mp hb
        have hr := related a ha s.env (List.mem_singleton_self _)
        exact ⟨hr.1.trans grow.2.1.1, hr.2.trans grow.2.1.2⟩
      depUndo := bmr.depUndo
      outermost := bmr.outermost
      depUndoDesc := hmarks.depUndoDesc
      outermostUndo := hmarks.outermostUndo
      constant := fun m hm =>
        let ⟨h1, h2, h3⟩ := hmarks.constant m hm
        ⟨h1.trans bmk.1.symm, h2.trans bf.2.1.symm, h3.trans bmk.2.symm⟩
      natives := fun m hm => by rw [bf.1]; exact hmarks.natives m hm
      savedBaseLen := fun m hm =>
        pf.terms.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hmarks.savedBaseLen m hm)
      savedPackedHints := fun m hm =>
        pf.terms.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hmarks.savedPackedHints m hm)
      savedBaseImage := fun m hm img himg =>
        (hmarks.savedBaseImage m hm img himg).of_blockPackedFrame pf
      model :=
        { lenEq := hmarks.model.lenEq
          markBounds := fun mk hmk =>
            Nat.le_trans (hmarks.model.markBounds mk hmk) (by simp)
          markDesc := hmarks.model.markDesc
          markArtBounds := hmarks.model.markArtBounds
          markArtDesc := hmarks.model.markArtDesc
          markIdentity := fun i hi => by
            have hmkMem : k.marks[i]'(hmarks.model.lenEq ▸ hi) ∈ k.marks := List.getElem_mem _
            change DeclIdentityOK (g.marks[i]'hi).inpC
              (({ k with entries := k.entries ++ [entry] } : Model.KM).toK.entries.take
                (k.marks[i]'(hmarks.model.lenEq ▸ hi)).len) (g.marks[i]'hi).rowsC
            rw [htakeToK _ hmkMem]
            exact hmarks.model.markIdentity i hi
          markChecked := fun i hi e he => by
            have hmkMem : k.marks[i]'(hmarks.model.lenEq ▸ hi) ∈ k.marks := List.getElem_mem _
            change e ∈ (k.entries ++ [entry]).take (k.marks[i]'(hmarks.model.lenEq ▸ hi)).len at he
            rw [htake _ hmkMem] at he
            exact hmarks.model.markChecked i hi e he }
      markViews := fun i m mk hm hmk => by
        obtain ⟨hcur, hrv⟩ := hmarks.markViews i m mk hm hmk
        refine ⟨hcur, ?_⟩
        have hmkMem : mk ∈ k.marks := List.mem_of_getElem? hmk
        have hteq := htake mk hmkMem
        dsimp only
        rw [hteq]
        exact hrv
      rootView := fun i m mk hm hmk hvw => bf.2.2.1.trans (hmarks.rootView i m mk hm hmk hvw) }

/-- Every row of an accepted inductive block is a former, constructor, or recursor — never a
quotient — and the block is nonempty (`b.types ≠ []`). -/
private theorem inductive_rowsOf_no_quotient_and_nonempty {es : List Model.Entry}
    {b : Model.BlockDecl} {rs : List Model.Row}
    (hrows : Model.RowsOf es (.inductive b.params b.types) rs) :
    0 < rs.length ∧ ∀ r ∈ rs, ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName := by
  have hnonempty_and_kinds :
      ∀ {rs : List Model.Row},
        (∃ syn, Model.BlockLayoutPos (Model.logical es) b syn rs) ∨ Model.BlockUnsafeLayout b rs →
        0 < rs.length ∧ ∀ r ∈ rs, ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName := by
    intro rs' hlay
    have hpos : 0 < rs'.length := by
      rcases hlay with ⟨syn, hbl⟩ | ⟨_, _, _, _, _, _, hne, _, _, _, _, _, hlen, _⟩
      · have hne : 0 < b.types.length := List.length_pos_iff.mpr hbl.1
        have hlen := hbl.2.2.2.2.2.2.2.2.2.1
        omega
      · have hne' : 0 < b.types.length := List.length_pos_iff.mpr hne
        omega
    refine ⟨hpos, fun r hr qk fam eqName hq => ?_⟩
    obtain ⟨idx, hidx, hrAt⟩ := List.getElem_of_mem hr
    rcases hlay with ⟨syn, hbl⟩ | ⟨ps, nst, rec_, refl_, res, idxLs, hne, _, _, _, _, _, hlen, hform, hctors, hprim, haux, _⟩
    · have hlen := hbl.2.2.2.2.2.2.2.2.2.1
      have hform := hbl.2.2.2.2.2.2.2.2.2.2.1
      have hctors := hbl.2.2.2.2.2.2.2.2.2.2.2.1
      have hgen : Model.GenRestoreOK (Model.logical es) b syn rs' :=
        hbl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      by_cases h1 : idx < b.types.length
      · obtain ⟨r0, hr0, _, _, _, hk⟩ := hform ⟨idx, h1⟩
        rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hr0
        rw [← hr0, hrAt, hq] at hk; cases hk
      · by_cases h2 : idx < b.types.length + Model.totalCtorsT b
        · have hsub : idx - b.types.length < ((rs'.drop b.types.length).take (Model.totalCtorsT b)).length := by
            rw [List.length_take, List.length_drop]; omega
          have hmemC : rs'[idx] ∈ (rs'.drop b.types.length).take (Model.totalCtorsT b) := by
            have hget : ((rs'.drop b.types.length).take (Model.totalCtorsT b))[idx - b.types.length]'hsub = rs'[idx] := by
              rw [List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [← hget]; exact List.getElem_mem hsub
          obtain ⟨ic, _, _, hk⟩ := Model.forall₂_mem_right hctors hmemC
          rw [hrAt, hq] at hk; cases hk
        · obtain ⟨_, _, _, _, _, _, _, hinst⟩ := hgen
          obtain ⟨hlenG, hrecs⟩ := hinst
          have hsub : idx - (b.types.length + Model.totalCtorsT b) < syn.restored.length := by omega
          obtain ⟨r0, hr0, _, _, _, _, _, _, _, hk, _⟩ := hrecs ⟨idx - (b.types.length + Model.totalCtorsT b), hsub⟩
          have hsum : b.types.length + Model.totalCtorsT b + (idx - (b.types.length + Model.totalCtorsT b)) = idx := by omega
          rw [hsum, List.getElem?_eq_getElem hidx, hrAt, Option.some.injEq] at hr0
          rw [← hr0, hq] at hk; cases hk
    · by_cases h1 : idx < b.types.length
      · obtain ⟨r0, _, hr0, _, _, hk⟩ := hform ⟨idx, h1⟩
        rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hr0
        rw [← hr0, hrAt, hq] at hk; cases hk
      · by_cases h2 : idx < b.types.length + Model.totalCtorsT b
        · have hsub : idx - b.types.length < ((rs'.drop b.types.length).take (Model.totalCtorsT b)).length := by
            rw [List.length_take, List.length_drop]; omega
          have hmemC : rs'[idx] ∈ (rs'.drop b.types.length).take (Model.totalCtorsT b) := by
            have hget : ((rs'.drop b.types.length).take (Model.totalCtorsT b))[idx - b.types.length]'hsub = rs'[idx] := by
              rw [List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [← hget]; exact List.getElem_mem hsub
          obtain ⟨ic, _, _, hk⟩ := Model.forall₂_mem_right hctors hmemC
          rw [hrAt, hq] at hk; cases hk
        · by_cases h3 : idx < b.types.length + Model.totalCtorsT b + b.types.length
          · have hsub : idx - (b.types.length + Model.totalCtorsT b) < b.types.length := by omega
            obtain ⟨r0, hr0, _, _, _, _, _, _, _, hk⟩ := hprim ⟨idx - (b.types.length + Model.totalCtorsT b), hsub⟩
            have hsum : b.types.length + Model.totalCtorsT b + (idx - (b.types.length + Model.totalCtorsT b)) = idx := by omega
            rw [hsum, List.getElem?_eq_getElem hidx, hrAt, Option.some.injEq] at hr0
            rw [← hr0, hq] at hk; cases hk
          · have hsub : idx - (b.types.length + Model.totalCtorsT b + b.types.length) < nst := by omega
            obtain ⟨r0, _, _, hr0, _, _, _, _, _, _, _, _, hk⟩ := haux ⟨idx - (b.types.length + Model.totalCtorsT b + b.types.length), hsub⟩
            have hsum : b.types.length + Model.totalCtorsT b + b.types.length +
                (idx - (b.types.length + Model.totalCtorsT b + b.types.length)) = idx := by omega
            rw [hsum, List.getElem?_eq_getElem hidx, hrAt, Option.some.injEq] at hr0
            rw [← hr0, hq] at hk; cases hk
  simp only [Model.RowsOf, Model.BlockRows] at hrows
  obtain ⟨_, _, hlay⟩ := hrows
  split at hlay
  · exact hnonempty_and_kinds (.inr hlay)
  · obtain ⟨syn, hbl⟩ := hlay
    exact hnonempty_and_kinds (.inl ⟨syn, hbl⟩)

/-- Assemble `Model.DeclareViewOK` for an accepted inductive block from `BlockResolutionWitness`. -/
private theorem declareViewOK_of_block_resolution {s out : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {b : Model.BlockDecl} {sp : List Model.Name} {rs : List Model.Row}
    (hrep : RepM s k g ctr) (grow : ArenasExtend s out)
    (hrootView : k.isRoot = true → k.view.isSome)
    (hrows : Model.RowsOf k.toK.entries (.inductive b.params b.types) rs)
    (hw : BlockResolutionWitness s out g.rows b sp rs) :
    Model.DeclareViewOK k (.inductive b.params b.types) sp rs := by
  have visOfDecl : ∀ {h n}, DenotesName out h n → Declared s h →
      n ∈ (Model.allRows k.toK.entries).map (·.name) ∧ Model.Visible k n := by
    intro h n hden hdec
    obtain ⟨raw, hcall⟩ := hdec
    obtain ⟨hvis, hfound⟩ := get_dependency_fields hcall
    have hhit := (env_get_rows hrep.packed.envRows h raw).mp hfound
    obtain ⟨rEff, hrEffMem, hrEffDen⟩ := hrep.views.effectiveBackward h raw hhit
    have hdenS : DenotesName s h rEff.name := (hrep.packed.envRows.names h raw hhit) ▸ hrEffDen.name
    have hsame : rEff.name = n := (hdenS.mono grow).functional hden
    exact hrep.views.visibleModelRow hrep.packed.envRows (hsame ▸ hdenS) ⟨raw, hcall⟩
  have visOfSafeLit : ∀ {h d0 nm}, DenotesName out h nm → g.rows h = some d0 →
      d0.unsafe_ = false → d0.«partial» = false → s.views.visible h = .ok true →
      nm ∈ (Model.logical k.toK.entries).map (·.name) ∧ Model.Visible k nm := by
    intro h d0 nm hden hrow hu hp hvis
    obtain ⟨rEff, hrEffMem, hrEffDen⟩ := hrep.views.effectiveBackward h d0 hrow
    have hdenS : DenotesName s h rEff.name := (hrep.packed.envRows.names h d0 hrow) ▸ hrEffDen.name
    have hsame : rEff.name = nm := (hdenS.mono grow).functional hden
    have hsafeEff : rEff.safe = true := by
      simp [Model.Row.safe, hrEffDen.unsafeEq.symm.trans hu, hrEffDen.partialEq.symm.trans hp]
    obtain ⟨r0, hr0All, hr0Eq⟩ := List.mem_map.mp hrEffMem
    have hsafe0 : r0.safe = true := by
      unfold Model.maskRow at hr0Eq
      split at hr0Eq
      · rw [← hr0Eq] at hsafeEff; simp [Model.Row.safe] at hsafeEff
      · rw [hr0Eq]; exact hsafeEff
    have hr0Nm : r0.name = nm := by
      have hm : (Model.maskRow k.masked r0).name = r0.name := by unfold Model.maskRow; split <;> rfl
      rw [← hm, hr0Eq, hsame]
    refine ⟨List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0All, hsafe0⟩, hr0Nm⟩, ?_⟩
    exact (hrep.views.viewMatch.2.2.2 h nm (by simp [hrow]) (hsame ▸ hdenS)).mp hvis
  refine ⟨hrootView, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hfix, hsp, h, hden, hdec⟩ := hw.spelled n hn
    obtain ⟨hmem, hvis⟩ := visOfDecl hden hdec
    exact ⟨hfix, hsp, hmem, hvis⟩
  · intro n hn
    rcases hw.deps n hn with hmem | ⟨h, hden, hdec⟩
    · exact .inr hmem
    · exact .inl (visOfDecl hden hdec)
  · intro r hr qk fam eqName hq _
    exact ((inductive_rowsOf_no_quotient_and_nonempty hrows).2 r hr qk fam eqName hq).elim
  · intro hnat nm hnm
    obtain ⟨h, d0, hden, hrow, hu, hp, hvis⟩ := hw.natLit hnat nm hnm
    exact visOfSafeLit hden hrow hu hp hvis
  · intro hstr nm hnm
    obtain ⟨h, d0, hden, hrow, hu, hp, hvis⟩ := hw.strLit hstr nm hnm
    exact visOfSafeLit hden hrow hu hp hvis

/-- Extend `PrefixSafeRowRefs` when appending a checked inductive entry whose full logical rows
satisfy `SafeRowRefs`. -/
private theorem prefixSafeRowRefs_append_inductive {es : List Model.Entry} {eNew : Model.Entry}
    (hprev : PrefixSafeRowRefs es)
    (hsafe : SafeRowRefs (Model.logical (es ++ [eNew]))) :
    PrefixSafeRowRefs (es ++ [eNew]) := by
  intro i e hi ⟨e₀, he₀, hfalse⟩ r hr huns hpar hkind ex hex n hn
  by_cases hlt : i < es.length
  · rw [List.getElem?_append_left hlt] at hi
    have htake : (es ++ [eNew]).take (i + 1) = es.take (i + 1) :=
      List.take_append_of_le_length (Nat.succ_le_of_lt hlt)
    rw [htake] at he₀ ⊢
    exact hprev i e hi ⟨e₀, he₀, hfalse⟩ r hr huns hpar hkind ex hex n hn
  · have hge : es.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hi
    cases hsub : i - es.length with
    | zero =>
      rw [hsub] at hi
      cases Option.some.inj hi
      have htake : (es ++ [eNew]).take (i + 1) = es ++ [eNew] := by
        apply List.take_of_length_le
        simp; omega
      rw [htake]
      have hrLog : r ∈ Model.logical (es ++ [eNew]) :=
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨eNew, by simp, hr⟩, by simp [huns, hpar]⟩
      exact hsafe r hrLog huns hkind ex hex n hn
    | succ k =>
      rw [hsub] at hi
      cases hi

/-- Refusal path from `inductive_checked_block_runP` (`NeutralFailCore` + `BlockPackedFrame`)
through `finish_package` and `transaction_result` into `RepMFailed`. -/
theorem inductive_add_typed_repM_refusal {blake3 : List UInt8 → Model.Digest}
    {s s₁ s₂ s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {err : error_ast.Error error.Diagnostic} {r₂ r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr)
    (hfail : NeutralFailCore s s₁ g k.effectiveRows)
    (hpf : BlockPackedFrame s s₁)
    (hfin : parse.Input.finish_package s₁ (.Err err) = .ok (r₂, s₂))
    (htx : parse.transaction.Input.transaction_result s₂ r₂ = .ok (r', s')) :
    r' = .Err err ∧ ArenasExtend s s' ∧
      ∃ g', Model.KM.Step blake3 k (.session (.declare (.inductive 0 List.nil))) .err { k with failed := true } ∧
        RepMFailed s' { k with failed := true } g' ctr := by
  obtain ⟨r₂Eq, -, s₂Eq, -⟩ := finish_package_frame (s₀ := s) (k := k.toK) (g := g) (ctr := ctr) hfin
  subst r₂Eq
  have hs₂ : s₂ = s₁ := s₂Eq err rfl
  obtain ⟨r'Eq, hs'⟩ := transaction_result_eq htx
  subst r'Eq
  have hs'Eq : s' = { s₁ with transaction_failed := true } := by
    simpa only [hs₂, failOn, Bool.false_eq_true, ↓reduceIte] using hs'
  obtain ⟨rows', hcore', hfwd'⟩ := hfail.table
  have hpacked₁ : RepPacked s₁ rows' := hrep.packed.of_blockPackedFrame hcore' hpf hfail.frame
  have hmarks₁ : RepMarksM s₁ { k with failed := true } { g with rows := rows' } ctr :=
    hrep.marks.of_block_frame_fail hfail.grow hfail.frame hpf hfail.marks hfail.kept
  have hnamesLe : arenaLen s.env.names ≤ arenaLen s₁.env.names := by
    have le := hfail.grow.2.1.1.length_le
    rwa [arenaVals_length hrep.packed.keys.keys.tables.1, arenaVals_length hcore'.keys.tables.1] at le
  have hrouting₁ :
      (∀ n h, lookupModU32 s₁.views.«local» n = .ok (some h) → h.val < arenaLen s₁.env.names) ∧
      (∀ d cs, lookupCopiesMap s₁.views.copies d = .ok (some cs) → ∀ h ∈ cs.val, h.val < arenaLen s₁.env.names) := by
    rw [hfail.frame.1]
    exact ⟨fun n h hr => Nat.lt_of_lt_of_le (hrep.views.displayRouting.2.1 n h hr).1 hnamesLe,
      fun d cs hr h hm => Nat.lt_of_lt_of_le (hrep.views.displayRouting.2.2.2 d cs hr h hm).1 hnamesLe⟩
  have hpacked' : RepPacked s' rows' := by
    rw [hs'Eq]
    refine { hpacked₁ with bounded := { hpacked₁.bounded with }, baseCoherence := ?_ }
    obtain ⟨img, paired, base⟩ := hpacked₁.baseCoherence
    refine ⟨img, paired, fun image equal => ?_⟩
    obtain ⟨witness⟩ := base image equal
    exact ⟨{ witness with }⟩
  have hmarks' : RepMarksM s' { k with failed := true } { g with rows := rows' } ctr := by
    rw [hs'Eq]
    exact { hmarks₁ with }
  have hgrow₁ : ArenasExtend s₁ s' := by rw [hs'Eq]; exact ArenasExtend.refl s₁
  have hgrow' : ArenasExtend s s' := hfail.grow.trans hgrow₁
  refine ⟨rfl, hgrow', { g with rows := rows' }, .declareRefused, ?_⟩
  refine
    { failed := ⟨by rw [hs'Eq], rfl⟩
      packed := hpacked'
      effectiveForward := fun r hr => by
        obtain ⟨h, raw, found, den⟩ := hfwd' r hr
        exact ⟨h, raw, found, den.mono hgrow₁⟩
      routingBounds := by rw [hs'Eq]; exact hrouting₁
      marks := hmarks'
      caches := by
        rw [hs'Eq]
        exact ⟨hfail.caches.baseHolder, hfail.caches.constant⟩
      localFlatNone := by rw [hs'Eq, hfail.frame.1]; exact hrep.views.localFlatNone }

/-- Acceptance path from `inductive_checked_block_runP` under an inactive (`k.view = none`),
non-root (`s.root = false`) view through `finish_package` and `transaction_result`, exercising
`RepPacked.of_blockPackedFrame`, `effectiveRows_room_at_output_names`, the conditional `mapLen`
clause of `inductive_checked_block_runP`, and `append_inactive_block_views_grow`. -/
theorem inductive_add_typed_repM_inactive_success {blake3 : List UInt8 → Model.Digest}
    {s s₁ s₂ s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    {o : Option InputId} {q : Cursor pureSignature}
    {r₂ r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hinactive : k.view = none)
    (hnonroot : s.root = false)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (.Ok (), s₁))
    (hfin : parse.Input.finish_package s₁ (.Ok ()) = .ok (r₂, s₂))
    (htx : parse.transaction.Input.transaction_result s₂ r₂ = .ok (r', s')) :
    r' = .Ok () ∧
      ∃ k' g' d, DenotesDeclaration s (.Inductive block) d ∧
        QuotEqNameM6 k' ∧ EqRoutePreserved s s' g.rows ∧
        Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
        ArenasExtend s s' ∧ RepM s' k' g' ctr := by
  obtain ⟨b, sp, rs, raws, rows', hden, hsp, hunp, hfor2, hfresh, htable, hnodup, hrowsOf, hchecks,
    hcone, hsafeRefs, _hmentions, hwitness, hcore, hps, hlive, hcaches, hjobs, hident, _hspk, _hcached,
    hgrow, hbf, hbmr, hbmk, hpf, hcount, _hphys⟩ :=
    (inductive_checked_block_runP (BlockInputNeutral.of_repM hrep hinv) hinv.base hq hrun).1 rfl
  obtain ⟨r₂Eq, s₂Ok, -, -⟩ := finish_package_frame (s₀ := s) (k := k.toK) (g := g) (ctr := ctr) hfin
  subst r₂Eq
  have hs₂ : s₂ = { s₁ with count := Std.Usize.wrapping_add s₁.count 1#usize } := s₂Ok rfl
  obtain ⟨r'Eq, hs'⟩ := transaction_result_eq htx
  subst r'Eq
  have hs'Eq : s' = { s₁ with count := Std.Usize.wrapping_add s₁.count 1#usize } := by
    simpa only [failOn, hs₂] using hs'
  have hpacked₁ : RepPacked s₁ rows' := hrep.packed.of_blockPackedFrame hcore hpf hbf
  have hnamesLe : arenaLen s.env.names ≤ arenaLen s₁.env.names := by
    have le := hgrow.2.1.1.length_le
    rwa [arenaVals_length hrep.packed.keys.keys.tables.1, arenaVals_length hcore.keys.tables.1] at le
  have hlevelsLe : arenaLen s.t.u.levels ≤ arenaLen s₁.t.u.levels := by
    have le := hgrow.1.levels.length_le
    rwa [arenaVals_length hrep.packed.terms.phys.levels.mem, arenaVals_length hcore.terms.levels.mem] at le
  obtain ⟨nd, no, hnd, hno, hndEq, hle⟩ := hrep.views.declarationCounts
  have hrawBound : ∀ key ∈ raws.map (·.name), key.val < arenaLen s₁.env.names := by
    intro key hkey
    obtain ⟨raw, hrawMem, rfl⟩ := List.mem_map.mp hkey
    have hhit : rows' raw.name = some raw := (htable raw.name raw).mpr (.inr ⟨hrawMem, rfl⟩)
    exact (hcore.envNames raw.name raw hhit).1
  have hroom : k.effectiveRows.length + raws.length ≤ Usize.max := by
    have h := effectiveRows_room_at_output_names hrep hinv hnamesLe hpacked₁.bounded.names
      hnodup (fun key hkey => by
        obtain ⟨raw, hrawMem, rfl⟩ := List.mem_map.mp hkey
        exact hfresh raw hrawMem) hrawBound
    simpa only [List.length_map] using h
  obtain ⟨nd', hnd', hnd'Val⟩ := hcount nd hnd (by rw [hndEq]; exact hroom)
  have hlenEq : raws.length = rs.length := hfor2.length_eq
  obtain ⟨hrsPos, hnoQuot⟩ := inductive_rowsOf_no_quotient_and_nonempty hrowsOf
  let d : Model.Decl := .inductive b.params b.types
  let entry : Model.MEntry := ⟨⟨d, rs, true, sp⟩, none, false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := rows' }
  have hkRootFalse : k.isRoot = false := by
    rw [← hrep.views.rootEq]; exact hnonroot
  have hviewOK : Model.DeclareViewOK k d sp rs :=
    declareViewOK_of_block_resolution hrep hgrow (fun hr => by rw [hkRootFalse] at hr; cases hr)
      hrowsOf hwitness
  have hstep : Model.KM.Step blake3 k (.session (.declare (.inductive b.params b.types))) .ok k' := by
    have hownerEq : k.view.map (·.module) = none := by simp [hinactive]
    change Model.KM.Step blake3 k (.session (.declare (.inductive b.params b.types))) .ok
      { k with entries := k.entries ++ [⟨⟨.inductive b.params b.types, rs, true, sp⟩, none, false⟩] }
    rw [← hownerEq]
    exact Model.KM.Step.declareNow hrep.notFailed.2 (by simp [Model.Immediate]) hrowsOf hchecks
      (fun np types heq hsafe => by
        cases heq
        exact hcone hsafe) hviewOK
  have hgrow₁ : ArenasExtend s₁ s' := by rw [hs'Eq]; exact ArenasExtend.refl s₁
  have hgrow₁Back : ArenasExtend s' s₁ := by rw [hs'Eq]; exact ArenasExtend.refl s₁
  have hnoQuotRaw : ∀ raw ∈ raws, ∀ q fam eq, DenotesKind s' raw.kind (.quotient q fam eq) → q ≠ .type →
      DenotesName s' raw.name (Model.quotName q) ∧ QuotientCandidate s' raw.name raw.name := by
    intro raw hraw q fam eq hdk _
    obtain ⟨r, hrMem, hrDen⟩ := Model.forall₂_mem_left hfor2 hraw
    have hk := (hrDen.mono hgrow₁).kind
    cases hrk : r.kind with
    | quotient q' fam' eq' => exact (hnoQuot r hrMem q' fam' eq' hrk).elim
    | «axiom» | «opaque» | definition _ _ | former _ _ _ _ _ _ _ _ _ | ctor _ _ _ | recursor _ _ _ _ _ _ _ =>
      cases hrawk : raw.kind <;> rw [hrawk] at hdk hk <;> rw [hrk] at hk <;>
        simp [DenotesKind] at hdk hk
  have hviews' : RepViews s' k' rows' :=
    append_inactive_block_views_grow hrep.views hrep.packed.envRows (by rw [hs'Eq]; exact hcore.keys)
      hinv hinactive (by rw [hs'Eq]; exact hbf.1) (by rw [hs'Eq]; exact hbf.2.1)
      (hgrow.trans hgrow₁) (by rw [hs'Eq]; exact hnamesLe) (by rw [hs'Eq]; exact hlevelsLe)
      hfresh (hfor2.imp fun _ _ hd => hd.mono hgrow₁) hnoQuotRaw htable rfl hnonroot
      ⟨nd', no, by rw [hs'Eq]; exact hnd', by rw [hs'Eq]; exact hbf.1.symm ▸ hno,
        by rw [hnd'Val, hndEq, hlenEq], by omega⟩
  have hmarks₁ : RepMarksM s₁ k' g' ctr :=
    hrep.marks.of_block_frame_accept hgrow hbf hpf hbmr hbmk
  have hquot' : QuotEqNameM6 k' := by
    intro e he r hr qk fam eqName hq
    rcases List.mem_append.mp he with hold | hnew
    · exact hquot e hold r hr qk fam eqName hq
    · cases List.mem_singleton.mp hnew
      exact (hnoQuot r hr qk fam eqName hq).elim
  have hprefix' : PrefixSafeRowRefs k'.toK.entries := by
    have htoK : k'.toK.entries = k.toK.entries ++ [entry.toEntry] := by simp [k', Model.KM.toK]
    rw [htoK]
    exact prefixSafeRowRefs_append_inductive hrep.prefixSafeRowRefs hsafeRefs
  have hcounted : RepFieldsEq s₁ s' := hs'Eq.symm ▸ RepFieldsEq.of_count (Std.Usize.wrapping_add s₁.count 1#usize)
  have hpacked' : RepPacked s' rows' := by
    rw [hs'Eq]
    refine { hpacked₁ with bounded := { hpacked₁.bounded with }, baseCoherence := ?_ }
    obtain ⟨img, paired, base⟩ := hpacked₁.baseCoherence
    refine ⟨img, paired, fun image equal => ?_⟩
    obtain ⟨witness⟩ := base image equal
    exact ⟨{ witness with }⟩
  have hmarks' : RepMarksM s' k' g' ctr := by
    rw [hs'Eq]
    exact { hmarks₁ with }
  have hcaches' : RepCaches s' g' :=
    hcaches.of_repStep (hs'Eq.symm ▸ RepStep.of_count (Std.Usize.wrapping_add s₁.count 1#usize))
  have hjobs' : RepJobs s' k'.toK g' := by
    have htoK : k'.toK = { k.toK with entries := k.toK.entries ++ [entry.toEntry] } := by
      simp [k', Model.KM.toK]
    rw [htoK]
    exact hjobs.of_repFields hcounted
  have hident' : DeclIdentityOK s' k'.toK.entries g'.rows := by
    have htoK : k'.toK.entries = k.toK.entries ++ [entry.toEntry] := by simp [k', Model.KM.toK]
    rw [htoK]
    exact hident.of_arenasExtend hgrow₁
  have hrep' : RepM s' k' g' ctr :=
    { notFailed := ⟨by rw [hs'Eq]; exact hunp, hrep.notFailed.2⟩
      packed := hpacked'
      partialShape := by rw [hs'Eq]; exact hps
      live := by rw [hs'Eq]; exact hlive
      views := hviews'
      marks := hmarks'
      caches := hcaches'
      jobs := hjobs'
      identityOK := hident'
      prefixSafeRowRefs := hprefix' }
  have hidleS : s.views.current = none := hrep.views.viewMatch.1.mpr hinactive
  refine ⟨rfl, k', g', d, hden, hquot', (fun hact => by simp [hidleS] at hact), hstep,
    hgrow.trans hgrow₁, hrep'⟩

end InductiveRunM6

end Layered.Stateful
