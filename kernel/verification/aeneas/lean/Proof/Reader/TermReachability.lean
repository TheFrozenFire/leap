import Proof.Terms.IndexBound
import Proof.Reader.NameCoherence
import Proof.Reader.LevelRecords
import Proof.Reader.NameFrames
import Proof.Reader.NameRecords

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
namespace Kernel.Proof.Reader

open Terms

noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Successful term requests remain reachable after structural names are appended. -/
theorem reachable_names_mono {before after : env.Environment} {locals terms}
    (reachable : StoreReachable before locals terms)
    (growth : ArenaExtends before.name_keys after.name_keys) : StoreReachable after locals terms := by
  have readings (t : term.Terms) : ReadingExtends t t before after := ⟨.refl _, .refl _, growth⟩
  induction reachable with
  | initial call => exact .initial call
  | node _ read call ih => exact .node ih (read.mono (readings _)) call
  | import_node _ read call ih => exact .import_node ih (read.mono (readings _)) call
  | append _ read free earlier metadata call ih => exact .append ih (read.mono (readings _)) free earlier metadata call
  | shift _ read call ih => exact .shift ih (read.mono (readings _)) call
  | subst _ read arg call ih => exact .subst ih (read.mono (readings _)) (arg.mono (readings _)) call
  | set_arguments _ args call ih => exact .set_arguments ih (args.imp (fun _ _ r => r.mono (readings _))) call
  | block _ read args call ih => exact .block ih (read.mono (readings _)) (args.imp (fun _ _ r => r.mono (readings _))) call
  | many _ read args call ih => exact .many ih (read.mono (readings _)) (args.imp (fun _ _ r => r.mono (readings _))) call
  | close _ read target call ih => exact .close ih (read.mono (readings _)) (target.mono (readings _)) call
  | subst_at _ read arg call ih => exact .subst_at ih (read.mono (readings _)) (arg.mono (readings _)) call
  | subst_many _ read args call ih => exact .subst_many ih (read.mono (readings _)) (args.imp (fun _ _ r => r.mono (readings _))) call
  | abstract_free _ assigned read call ih => exact .abstract_free ih assigned (read.mono (readings _)) call
  | abstract_range _ read call ih => exact .abstract_range ih (read.mono (readings _)) call
  | instantiate_levels _ read free params args call ih =>
    exact .instantiate_levels ih (read.mono (readings _)) free
      (params.imp (fun _ _ r => by
        obtain ⟨ln, reading, equal⟩ := r
        exact ⟨ln, reading.mono growth, equal⟩))
      (args.imp (fun _ _ r => r.mono growth (.refl _))) call
  | apps _ read args call ih => exact .apps ih (read.mono (readings _)) (args.imp (fun _ _ r => r.mono (readings _))) call
  | levels _ valid extended ih => exact .levels ih (universes_wf_names_mono valid growth) extended
  | reserve _ call ih => exact .reserve ih call
  | freeze _ call ih => exact .freeze ih call
  | fork _ call ih => exact .fork ih call
  | rewind _ _ nodes metadata levels checkpoint call ih ih' => exact .rewind ih ih' nodes metadata levels checkpoint call

/-- Reader-owned term storage facts needed for default checker initialization. -/
theorem reachable_checker_storage {before : parse.Input} {assignment}
    (names : NamesCoherent before.env) (reachable : StoreReachable before.env assignment before.t) :
    TermsWF before.t before.env assignment ∧ (arenaData before.t.scope.nodes).length ≤ U32.max :=
  ⟨(reachable.invariant names.namesInjective).terms, reachable.node_count_bound⟩

/-- Input creation supplies the complete reachable term-store invariant for its new environment. -/
theorem input_new_term_reachable {threads initial assignment}
    (created : parse.Input.new threads = ok initial) : StoreReachable initial.env assignment initial.t := by
  unfold parse.Input.new at created
  obtain ⟨terms, termCall, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  exact .initial termCall

/-- Name-record installation leaves term storage unchanged. -/
theorem name_record_terms_frame {before after : parse.Input} {index parent part}
    (called : parse.Input.name_record before index parent part = ok (.Ok (), after)) : after.t = before.t := by
  unfold parse.Input.name_record at called
  repeat' dependency_step called
  all_goals cases Result.ok_injective called <;> rfl

/-- Name installation retains reachable term storage under the extended name arena. -/
theorem name_record_reachable {before after : parse.Input} {assignment index parent part}
    (reachable : StoreReachable before.env assignment before.t)
    (growth : ArenaExtends before.env.name_keys after.env.name_keys)
    (called : parse.Input.name_record before index parent part = ok (.Ok (), after)) :
    StoreReachable after.env assignment after.t := by
  rw [name_record_terms_frame called]
  exact reachable_names_mono reachable growth

/-- Successful resolved universe records preserve reachable term storage and its complete invariants. -/
theorem level_record_reachable {before after : parse.Input} {tables index number source record assignment}
    (tablesRead : RecordTablesRead before tables) (names : NamesCoherent before.env)
    (reachable : StoreReachable before.env assignment before.t)
    (indexRead : IndexValue index number) (fresh : tables.levels number = none)
    (sourceRead : LevelRecordReads tables record source)
    (called : parse.Input.level_record before index record = ok (.Ok (), after)) :
    StoreReachable after.env assignment after.t := by
  have wellformed := (reachable.invariant names.namesInjective).terms.levels
  have afterLevels := (level_record_tables tablesRead wellformed indexRead fresh sourceRead called).2
  unfold parse.Input.level_record at called
  obtain ⟨duplicate, _, called⟩ := bind_eq_ok called
  cases duplicate with
  | true =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
  | false =>
    cases sourceRead with
    | succ argRead argAt =>
      obtain ⟨result, lookup, called⟩ := bind_eq_ok called
      cases result with
      | Err error => simp at called
      | Ok handle =>
        obtain ⟨⟨_, terms⟩, built, called⟩ := bind_eq_ok called
        obtain ⟨_, _, called⟩ := bind_eq_ok called
        cases Result.ok_injective called
        obtain ⟨_, _, _, reading, _⟩ := level_index_reads tablesRead argRead lookup
        unfold term.Terms.succ at built
        obtain ⟨⟨_, universes⟩, levelCall, built⟩ := bind_eq_ok built
        cases Result.ok_injective built
        exact .levels reachable afterLevels (Levels.succ_spec wellformed.storage reading levelCall).1
    | param argRead argAt =>
      obtain ⟨result, lookup, called⟩ := bind_eq_ok called
      cases result with
      | Err error => simp at called
      | Ok handle =>
        obtain ⟨⟨_, terms⟩, built, called⟩ := bind_eq_ok called
        obtain ⟨_, _, called⟩ := bind_eq_ok called
        cases Result.ok_injective called
        obtain ⟨_, _, ln, reading, _⟩ := name_index_reads tablesRead argRead lookup
        unfold term.Terms.level at built
        obtain ⟨⟨_, universes⟩, levelCall, built⟩ := bind_eq_ok built
        cases Result.ok_injective built
        exact .levels reachable afterLevels (Levels.level_spec wellformed.storage (.param reading) levelCall).1
    | max aRead bRead aAt bAt =>
      obtain ⟨result, lookupA, called⟩ := bind_eq_ok called
      cases result with
      | Err error => simp at called
      | Ok a =>
        obtain ⟨result, lookupB, called⟩ := bind_eq_ok called
        cases result with
        | Err error => simp at called
        | Ok b =>
          obtain ⟨⟨_, terms⟩, built, called⟩ := bind_eq_ok called
          obtain ⟨_, _, called⟩ := bind_eq_ok called
          cases Result.ok_injective called
          obtain ⟨_, _, _, readingA, _⟩ := level_index_reads tablesRead aRead lookupA
          obtain ⟨_, _, _, readingB, _⟩ := level_index_reads tablesRead bRead lookupB
          unfold term.Terms.max at built
          obtain ⟨⟨_, universes⟩, levelCall, built⟩ := bind_eq_ok built
          cases Result.ok_injective built
          exact .levels reachable afterLevels (Levels.max_spec wellformed readingA readingB levelCall).2.1
    | imax aRead bRead aAt bAt =>
      obtain ⟨result, lookupA, called⟩ := bind_eq_ok called
      cases result with
      | Err error => simp at called
      | Ok a =>
        obtain ⟨result, lookupB, called⟩ := bind_eq_ok called
        cases result with
        | Err error => simp at called
        | Ok b =>
          obtain ⟨⟨_, terms⟩, built, called⟩ := bind_eq_ok called
          obtain ⟨_, _, called⟩ := bind_eq_ok called
          cases Result.ok_injective called
          obtain ⟨_, _, _, readingA, _⟩ := level_index_reads tablesRead aRead lookupA
          obtain ⟨_, _, _, readingB, _⟩ := level_index_reads tablesRead bRead lookupB
          unfold term.Terms.imax at built
          obtain ⟨⟨_, universes⟩, levelCall, built⟩ := bind_eq_ok built
          cases Result.ok_injective built
          exact .levels reachable afterLevels (Levels.imax_spec wellformed readingA readingB levelCall).2.1

end
end Kernel.Proof.Reader
