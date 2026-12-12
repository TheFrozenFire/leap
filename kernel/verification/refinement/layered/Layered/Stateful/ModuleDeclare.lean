import Layered.Stateful.ModuleImport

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
  have noRefs : sig.type.mentions = [] := by
    rw [schema]
    cases params : sig.params with
    | nil => simp [params] at arity
    | cons u rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa [params] using arity)
      subst rest
      rfl
  obtain ⟨eqRow, _, member, _, named, _⟩ := canonicalEq
  have eqInstalled : eq ∈ (Model.allRows k.toK.entries).map Model.Row.name :=
    List.mem_map.mpr ⟨eqRow, (List.mem_filter.mp member).1, named⟩
  have checks := quotient_rows_checks (sp := []) (show Model.RowsOfQuot k.toK.entries sig .type (List.singleton row) from layout)
  apply Model.KM.Step.declareNow healthy (by trivial) layout checks
  · intro _ _ impossible
    cases impossible
  · refine ⟨rootView, by simp, ?_, ?_⟩
    · intro n mem
      change n ∈ sig.type.mentions ++ (row.refs ++ []) at mem
      simp only [row, Model.Row.refs, Model.Kind.refs, noRefs, List.nil_append,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inr (List.mem_singleton_self _)
      · exact .inl ⟨eqInstalled, eqVisible⟩
    · intro r hr q fam eqName kind other
      cases List.mem_singleton.mp hr
      have tag : Model.QuotKind.type = q := (Model.Kind.quotient.inj kind).1
      exact (other tag.symm).elim

private def QuotientTypeFragment : Model.Term → Prop
  | .bound _ | .sort _ => True
  | .pi a b => QuotientTypeFragment a ∧ QuotientTypeFragment b
  | _ => False

private theorem quotient_type_root_ok {s : parse.Input} {root self : U32}
    {sig : Model.Signature}
    (denotes : DenotesTerm s root sig.type)
    (schema : sig.type = Model.canonicalQuotTypeAt .type `Quot `Quot.mk `Eq sig.params) :
    RootOK s self root := by
  have fragment : QuotientTypeFragment sig.type := by
    rw [schema]
    cases params : sig.params with
    | nil => trivial
    | cons u rest =>
      cases rest <;> trivial
  have child {key c : U32} {tm : Model.Term} {node : expr_ast.Node}
      (den : DenotesTerm s key tm) (form : QuotientTypeFragment tm)
      (read : termCell s.t.scope key.val = some node) (mem : c ∈ nodeChildren node) :
      ∃ sub, DenotesTerm s c sub ∧ QuotientTypeFragment sub := by
    cases den <;> simp only [QuotientTypeFragment] at form
    all_goals try exact form.elim
    case bound found =>
      rw [read] at found
      cases found
      simp [nodeChildren] at mem
    case sort level found =>
      rw [read] at found
      cases found
      simp [nodeChildren] at mem
    case pi domain body found =>
      rw [read] at found
      cases found
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, domain, form.1⟩
      · exact ⟨_, body, form.2⟩
  have constAbsent {key n : U32} (reaches : ConstReach (termCell s.t.scope) key n) :
      ∀ tm, DenotesTerm s key tm → QuotientTypeFragment tm → False := by
    induction reaches with
    | here cell mem =>
      intro tm den good
      cases den <;> simp only [QuotientTypeFragment] at good
      all_goals try exact good.elim
      all_goals
        rename_i found
        first
        | rw [cell] at found; cases found; simp [nodeConsts] at mem
        | rename_i atNode _; rw [cell] at atNode; cases atNode; simp [nodeConsts] at mem
        | rename_i atNode _ _; rw [cell] at atNode; cases atNode; simp [nodeConsts] at mem
    | child cell mem _ ih =>
      intro tm den good
      obtain ⟨sub, subDen, subGood⟩ := child den good cell mem
      exact ih sub subDen subGood
  have subterm {key} (below : NodeBelow (termCell s.t.scope) root key) :
      ∃ tm, DenotesTerm s key tm ∧ QuotientTypeFragment tm := by
    induction below with
    | root => exact ⟨_, denotes, fragment⟩
    | child _ cell mem ih =>
      obtain ⟨tm, den, good⟩ := ih
      exact child den good cell mem
  refine ⟨fun _ h => (constAbsent h _ denotes fragment).elim, ?_⟩
  rintro nm ⟨key, below, ⟨⟨n, cell⟩, _⟩ | ⟨⟨str, cell⟩, _⟩⟩
  all_goals
    obtain ⟨tm, den, good⟩ := subterm below
    cases den <;> simp only [QuotientTypeFragment] at good
    all_goals try exact good.elim
    all_goals
      first
      | rename_i found; rw [cell] at found; cases found
      | rename_i found _; rw [cell] at found; cases found
      | rename_i found _ _; rw [cell] at found; cases found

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
    (SPOnly.refl checked) checkedRep.caches.literals installed counted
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
      obtain ⟨nd, no, rd, ro, count, bound⟩ := checkedRep.views.declarationCounts
      have lookupVacant : lookupDeclInMap checked.env.decls row.name = .ok none := by
        rw [checkedRep.packed.envRows.map, vacant]
      obtain ⟨next, nextRead, nextCount⟩ := env_insert_count rd lookupVacant
        (count.symm ▸ effectiveRows_room_at_fresh_key checkedRep inv vacant packedRow.names.1) envCall
      exact ⟨next, no, by rwa [counted], viewBefore.symm ▸ ro,
        nextCount.trans (congrArg (· + 1) count), by omega⟩
    rw [final]
    exact ⟨k', g', d, ⟨rawSig, rfl⟩, step, grows.trans nextGrow, postQuot,
      (fun active => by simp [idle] at active),
      ⟨⟨healthy, rep.notFailed.2⟩, packed, partialShape, live, views, marks, caches, jobs, identityPost⟩⟩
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
    have noMask : Model.maskRow k.masked model = model := by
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
        exact (actualFresh.2.1 (List.mem_map.mpr ⟨former, formerMem, formerName.trans (beq_iff_eq.mp same)⟩)).elim
      · rfl
    have owned : entry.owner = some v.module := by simp [entry, view]
    obtain ⟨afterGrow, route, post⟩ := register_checked_single entry checkedRep inv view modelRow
      (fun _ _ _ _ _ kind other => (other (noMember out _ _ _ kind)).elim) noRec noMask
      rfl rfl owned (SPOnly.refl checked) installed counted screenAt namesEq typesEq register installFactsFull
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
  obtain ⟨_, _, _, _, shape⟩ := layout
  subst rs
  refine ⟨rootView, by simp, ?_, ?_⟩
  · intro n refs
    simp only [Model.Decl.mentions, List.flatMap_map, Function.comp_def, Model.Row.refs, Model.Kind.refs,
      List.mem_append, or_self, List.mem_flatMap, List.map_map] at refs ⊢
    obtain ⟨v, atValue, referred⟩ := refs
    exact mutual_member_model_refs rep aligned roots v atValue n (List.mem_append.mpr referred)
  · intro r found _ _ _ kind _
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
    cases kind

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
    have active := rootActive (rep.views.rootEq.trans root)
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
  have noMember (d : env.Decl) (mem : d ∈ raws) (input : parse.Input) (q : Model.QuotKind) (fam eq : Model.Name)
      (den : DenotesKind input d.kind (.quotient q fam eq)) : q = .type := by
    obtain ⟨_, _, kind⟩ := definitions d mem
    rw [kind] at den
    exact den.elim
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
    have fits := effectiveRows_room_at_fresh_keys rep inv unique
      (fun key mem => by obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem; exact (valid q found).1)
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
        (fun d mem _ _ _ kind other => (other (noMember d mem before _ _ _ kind)).elim)
        rowLookup (by simp [entry, view]) ⟨next, no, nextCount, viewsEq.symm ▸ ro, length, by omega⟩
    rw [final]
    exact ⟨k', g', d, ⟨decoded, rfl⟩, step, growth, postQuot, (fun active => by simp [idle] at active),
      ⟨⟨healthy, rep.notFailed.2⟩, packed, closed.partialShape, live, views, marks, caches, jobs', identities⟩⟩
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
    have maskFree (r : Model.Row) (fresh : r.name ∉ (Model.allRows k.toK.entries).map Model.Row.name) :
        Model.maskRow k.masked r = r := by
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
    have modelFresh (r : Model.Row) (mem : r ∈ entry.rows) :
        r.name ∉ (Model.allRows k.toK.entries).map Model.Row.name := by
      change r ∈ modelRows at mem
      rw [modelLayout.2.2.2.2] at mem
      obtain ⟨value, atValue, rfl⟩ := List.mem_map.mp mem
      exact (modelLayout.2.2.2.1 value atValue).2.1.2.1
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
    obtain ⟨growth, eqRoute, post⟩ :=
      register_checked_block entry rep inv view viewsEq rootEq rootViewEq termEq namesEq keysEq nameMap fpEq
        rowFresh rowOrder rowLookup noMember noRecursor (fun r mem => maskFree r (modelFresh r mem))
        modelFresh rfl owned registeredNames typesEq distinct screenFact nextCount length register
        ⟨healthy, packed, closed.partialShape, live, marks, caches, jobs', identities⟩
    exact ⟨k', g', d, ⟨decoded, rfl⟩, step, growth, postQuot, eqRoute, post⟩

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
            cases kind with
            | «Type» =>
              by_cases nonRoot : s.root = false
              · obtain ⟨k', g', d, denotes, step, growth, quot, routes, post⟩ :=
                  quotient_type_nonroot_reply_success hrep hinv hquot nonRoot fresh hcall
                exact ⟨k', g', growth, fun _ => ⟨d, denotes, quot, routes, step, post⟩,
                  fun _ impossible => by cases impossible⟩
              · sorry
            | Constructor | Lift | Induction => sorry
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
