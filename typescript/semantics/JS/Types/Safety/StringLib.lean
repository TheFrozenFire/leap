import JS.Types.Safety.MathLib
import JS.Types.Safety.Method

/-!
# The contracts of the string methods

The string methods the library types admit (`stringMethod`) satisfy their contracts against their
implementations: on a string receiver, with string and optional Number arguments, they run no
code, change nothing and return a primitive of the result type.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)

section pure

variable {W : StoreTy} {s : State}

/-- A built-in function that, on a receiver and arguments of its parameter types, runs no code,
changes nothing and returns a primitive of its result type satisfies its contract. -/
theorem builtinOK_pure {name : String} {recv res : Ty} {ps : List Ty} {f : CallFn → Value → List Value → M Value}
    (hb : findBuiltin name = some { name := name, call := fun _ => f })
    (hrun : ∀ (W : StoreTy) (s : State) (call : CallFn) (thisV : Value) (args : List Value), StoreOK W s →
      ValueHasType W thisV recv → ArgsHaveTypes W args ps none →
      ∃ v, run (f call thisV args) s = (.ok v, s) ∧ ValueHasType W v res ∧ v.Valid s) :
    BuiltinOK name (.fn [] recv ps none res) := by
  intro tps recv' ps' rest res' σ hF hσ W s k l o thisV args hs _ ho hk hthis _ hargs _
  simp only [Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  have := typed_fn_nil hσ
  subst this
  simp only [Ty.subst_nil, Option.map_none, List.map_id'] at hthis hargs ⊢
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
    show CallOutcome W s res (run (callFunction (k + 1) (.object l) thisV args) s) ∧
      KeepsClosures s (run (callFunction (k + 1) (.object l) thisV args) s)
    rw [run_callFunction_builtin ho hk hb]
    obtain ⟨v, hv, hvt, hvv⟩ := hrun W s (callFunction k) thisV args hs hthis (by simpa using hargs)
    rw [hv]
    exact CallOutcome.unchanged hs hvt hvv

theorem run_receiver_string {call : CallFn} (x : JSString) :
    run (Builtins.String.receiver call (.string x)) s = (.ok x, s) := rfl

/-- An optional Number converts to a Number without running code. -/
theorem run_toNumber_opt {call : CallFn} {v : Value} (hv : ValueHasType W v optNumber) :
    ∃ n, run (toNumber call v) s = (.ok n, s) := by
  simp only [optNumber, ValueHasType, AnyHasType] at hv
  rcases hv with ⟨n, rfl⟩ | hv
  · exact ⟨n, by simp [toNumber, run_pure]⟩
  · rcases hv with rfl | hv
    · exact ⟨.nan, by simp [toNumber, run_pure]⟩
    · simp at hv

theorem args_two {args : List Value} {p q : Ty} (h : ArgsHaveTypes W args [p, q] none) :
    ValueHasType W (arg args 0) p ∧ ValueHasType W (arg args 1) q := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact ⟨h p (by simp), h q (by simp)⟩
  · exact ⟨h.1, h.2 q (by simp)⟩
  · exact ⟨h.1, h.2.1⟩

theorem args_one {args : List Value} {p : Ty} (h : ArgsHaveTypes W args [p] none) :
    ValueHasType W (arg args 0) p := by
  rcases args with _ | ⟨a, rest⟩
  · exact h p (by simp)
  · exact h.1

end pure

set_option maxRecDepth 100000 in
theorem findBuiltin_stringSection (slice : Bool) :
    findBuiltin ("String.prototype." ++ if slice then "slice" else "substring") =
      some { name := "String.prototype." ++ if slice then "slice" else "substring",
             call := fun _ => Builtins.String.stringSection slice } := by
  cases slice <;> rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_charCodeAt :
    findBuiltin "String.prototype.charCodeAt" =
      some { name := "String.prototype.charCodeAt", call := fun _ => Builtins.String.character "charCodeAt" } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_search {m : String}
    (h : m ∈ ["indexOf", "lastIndexOf", "includes", "startsWith", "endsWith"]) :
    findBuiltin ("String.prototype." ++ m) =
      some { name := "String.prototype." ++ m, call := fun _ => Builtins.String.search m } := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `slice` and `substring` of strings. -/
theorem builtinOK_stringSection (slice : Bool) :
    BuiltinOK ("String.prototype." ++ if slice then "slice" else "substring")
      (.fn [] .string [optNumber, optNumber] none .string) := by
  refine builtinOK_pure (findBuiltin_stringSection slice) fun W s call thisV args _ hthis hargs => ?_
  obtain ⟨x, rfl⟩ := hthis
  obtain ⟨ha, hb⟩ := args_two hargs
  obtain ⟨n₀, h₀⟩ := run_toNumber_opt (s := s) (call := call) ha
  obtain ⟨n₁, h₁⟩ := run_toNumber_opt (s := s) (call := call) hb
  by_cases hu : (arg args 1 == .undefined) = true <;>
    simp [Builtins.String.stringSection, run_bind, Logic.run_map, run_receiver_string, h₀, h₁, hu,
      ValueHasType, Value.Valid]

/-- `charCodeAt` of strings. -/
theorem builtinOK_charCodeAt :
    BuiltinOK "String.prototype.charCodeAt" (.fn [] .string [optNumber] none .number) := by
  refine builtinOK_pure findBuiltin_charCodeAt fun W s call thisV args _ hthis hargs => ?_
  obtain ⟨x, rfl⟩ := hthis
  obtain ⟨n₀, h₀⟩ := run_toNumber_opt (s := s) (call := call) (args_one hargs)
  simp only [Builtins.String.character, run_bind, run_receiver_string, h₀]
  split <;> (split <;> simp [run_pure, ValueHasType, Value.Valid])

/-- `indexOf`, `lastIndexOf`, `includes`, `startsWith` and `endsWith` of strings. -/
theorem builtinOK_search {m : String} (h : m ∈ ["indexOf", "lastIndexOf", "includes", "startsWith", "endsWith"])
    {res : Ty} (hres : res = if m ∈ ["indexOf", "lastIndexOf"] then .number else .boolean) :
    BuiltinOK ("String.prototype." ++ m) (.fn [] .string [.string, optNumber] none res) := by
  refine builtinOK_pure (findBuiltin_search h) fun W s call thisV args _ hthis hargs => ?_
  obtain ⟨x, rfl⟩ := hthis
  obtain ⟨ha, hb⟩ := args_two hargs
  obtain ⟨y, hy⟩ := ha
  obtain ⟨n₁, h₁⟩ := run_toNumber_opt (s := s) (call := call) hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst hres
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [Builtins.String.search, Builtins.String.isRegExp, run_bind, Logic.run_map, run_receiver_string, hy, h₁,
      toJSString, primitiveToString, Builtins.String.searchResult] <;>
    (try split) <;> simp [ValueHasType, Value.Valid]

/-- Every string method the library admits satisfies its contract. -/
theorem builtinOK_stringMethod {m : String} {F : Ty} (h : stringMethod m = some F) :
    BuiltinOK ("String.prototype." ++ m) F := by
  rcases stringMethod_name h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [stringMethod, Option.some.injEq] at h <;> subst h
  · exact builtinOK_stringSection true
  · exact builtinOK_stringSection false
  · exact builtinOK_charCodeAt
  all_goals exact builtinOK_search (by simp) (by simp)

end JS.Types
