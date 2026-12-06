import Layered.Check.RawInstall
import Layered.Check.DepForLiterals
import Layered.Check.InstallUninterpreted
import Layered.Check.CommitRewind
import Layered.Check.NdjsonInstall
import Layered.Check.FlushFields
import Layered.Session.Declare
import LeapRefinement.Models.Host
import LeapRefinement.Host.DiagnosticMapErr

/-!
# Closed Declarations across `install` (`parse.rs:1121-1239`)

`install` admits a row only after walking its type and its value: the dependency walk of a safe row checks every
constant and literal below each root against the marks, and the structural walk of an unsafe or partial row checks
them without marks, letting a definition's body name the row itself. So the installed row's constants are declared
once it is inserted and its literals' support names are spelled; every older row keeps its declarations and
spellings, and the marks stay closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### The structural walk (`check_uninterpreted_expr`, `parse.rs:1375-1457`) -/

/-- What the structural walk checks of a node it pops: each constant is declared or a member of the scope, and the
literal support is spelled. -/
abbrev UninterpGood (inp : parse.Input) (scope : List (U32 × Usize)) (x : expr_ast.Node) : Prop :=
  (∀ n ∈ nodeConsts x, Declared inp n ∨ ∃ p ∈ scope, p.1 = n) ∧ LitSpelled inp.env x

/-- Every visited node is a checked node whose children are visited or pending. -/
def UClosed (inp : parse.Input) (scope : List (U32 × Usize))
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) (todo : List U32) :
    Prop :=
  ∀ u, hashSetMem seen u → ∃ x, arenaCell inp.t.scope.nodes u.val = some x ∧ UninterpGood inp scope x ∧
    ∀ c ∈ nodeChildren x, hashSetMem seen c ∨ c ∈ todo

abbrev USeen := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

theorem useen_insert {seen seen1 : USeen} {e : U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen e = Result.ok (b, seen1)) :
    (b = false → hashSetMem seen e) ∧ ∀ u, hashSetMem seen1 u ↔ u = e ∨ hashSetMem seen u := by
  obtain ⟨hfr, hmem, hother⟩ := hashSet_insert_spec _ _ _ eqSpec_u32 _ _ _ _ h
  refine ⟨fun hb => ?_, fun u => ?_⟩
  · subst hb
    unfold hashSetMem
    cases hl : (seen.map.contents.lookup e) with
    | none => rw [hl] at hfr; cases hfr
    | some _ => rfl
  · by_cases hu : u = e
    · subst hu; exact ⟨fun _ => .inl rfl, fun _ => hmem⟩
    · rw [hother u hu]; exact ⟨.inr, fun h => h.resolve_left hu⟩

/-- Popping a visited node keeps the walk closed. -/
theorem uclosed_skip {inp : parse.Input} {scope : List (U32 × Usize)} {seen seen1 : USeen} {tail : List U32}
    {e root : U32} (hcl : UClosed inp scope seen (tail ++ [e])) (he : hashSetMem seen e)
    (hmem : ∀ u, hashSetMem seen1 u ↔ u = e ∨ hashSetMem seen u)
    (hroot : hashSetMem seen root ∨ root ∈ tail ++ [e]) :
    UClosed inp scope seen1 tail ∧ (hashSetMem seen1 root ∨ root ∈ tail) := by
  have back : ∀ u, hashSetMem seen1 u → hashSetMem seen u := fun u hu =>
    ((hmem u).mp hu).elim (fun h => h ▸ he) id
  have fwd : ∀ u, hashSetMem seen u → hashSetMem seen1 u := fun u hu => (hmem u).mpr (.inr hu)
  have step : ∀ c, hashSetMem seen c ∨ c ∈ tail ++ [e] → hashSetMem seen1 c ∨ c ∈ tail := by
    intro c hc
    rcases hc with hc | hc
    · exact .inl (fwd c hc)
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inr hc
      · rw [List.mem_singleton.mp hc]; exact .inl (fwd e he)
  refine ⟨fun u hu => ?_, step root hroot⟩
  obtain ⟨x, hx, hg, hch⟩ := hcl u (back u hu)
  exact ⟨x, hx, hg, fun c hc => step c (hch c hc)⟩

/-- Checking a fresh node and pushing its children keeps the walk closed. -/
theorem uclosed_fresh {inp : parse.Input} {scope : List (U32 × Usize)} {seen seen1 : USeen} {tail todo' : List U32}
    {e root : U32} {x : expr_ast.Node} (hcl : UClosed inp scope seen (tail ++ [e]))
    (hmem : ∀ u, hashSetMem seen1 u ↔ u = e ∨ hashSetMem seen u)
    (hx : arenaCell inp.t.scope.nodes e.val = some x) (hg : UninterpGood inp scope x)
    (htail : ∀ c ∈ tail, c ∈ todo') (hch : ∀ c ∈ nodeChildren x, c ∈ todo')
    (hroot : hashSetMem seen root ∨ root ∈ tail ++ [e]) :
    UClosed inp scope seen1 todo' ∧ (hashSetMem seen1 root ∨ root ∈ todo') := by
  have fwd : ∀ u, hashSetMem seen u → hashSetMem seen1 u := fun u hu => (hmem u).mpr (.inr hu)
  have step : ∀ c, hashSetMem seen c ∨ c ∈ tail ++ [e] → hashSetMem seen1 c ∨ c ∈ todo' := by
    intro c hc
    rcases hc with hc | hc
    · exact .inl (fwd c hc)
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inr (htail c hc)
      · rw [List.mem_singleton.mp hc]; exact .inl ((hmem e).mpr (.inl rfl))
  refine ⟨fun u hu => ?_, step root hroot⟩
  rcases (hmem u).mp hu with rfl | hu
  · exact ⟨x, hx, hg, fun c hc => .inr (hch c hc)⟩
  · obtain ⟨y, hy, hg', hch'⟩ := hcl u hu
    exact ⟨y, hy, hg', fun c hc => step c (hch' c hc)⟩

/-- A closed walk with nothing pending: every constant below a visited node is declared or in scope. -/
theorem UClosed.reach {inp : parse.Input} {scope : List (U32 × Usize)} {seen : USeen}
    (h : UClosed inp scope seen ([])) {u n : U32} (hr : ConstReach (arenaCell inp.t.scope.nodes) u n) :
    hashSetMem seen u → Declared inp n ∨ ∃ p ∈ scope, p.1 = n := by
  induction hr with
  | here hx hn =>
    intro hm
    obtain ⟨x, hx', hg, -⟩ := h _ hm
    rw [hx] at hx'; cases hx'
    exact hg.1 _ hn
  | child hx hc _ ih =>
    intro hm
    obtain ⟨x, hx', -, hch⟩ := h _ hm
    rw [hx] at hx'; cases hx'
    exact ih ((hch _ hc).resolve_right List.not_mem_nil)

/-- A closed walk with nothing pending: every literal below a visited node has its support spelled. -/
theorem UClosed.literal {inp : parse.Input} {scope : List (U32 × Usize)} {seen : USeen}
    (h : UClosed inp scope seen ([])) {u : U32} (hm : hashSetMem seen u) {nm : Lean.Name}
    (hl : LiteralAt (arenaCell inp.t.scope.nodes) u nm) : Spelled inp.env nm := by
  obtain ⟨e, below, needs⟩ := hl
  have hit : hashSetMem seen e := by
    clear needs
    induction below with
    | root => exact hm
    | child _ cell mem ih =>
      obtain ⟨x, hx, -, hch⟩ := h _ ih
      rw [cell] at hx; cases hx
      exact (hch _ mem).resolve_right List.not_mem_nil
  obtain ⟨x, hx, hg, -⟩ := h _ hit
  rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨s, cell⟩, mem⟩
  · rw [cell] at hx; cases hx; exact hg.2 nm mem
  · rw [cell] at hx; cases hx; exact hg.2 nm mem

theorem scope_find {scope : Slice (U32 × Usize)} {nm : U32} {p : U32 × Usize} {it' : core.slice.iter.Iter (U32 × Usize)}
    {it : core.slice.iter.Iter (U32 × Usize)} (hit : core.slice.Slice.iter scope = Result.ok it)
    (h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
      parse.Input.check_uninterpreted_expr.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32UsizeBool
      it nm = Result.ok (some p, it')) : ∃ q ∈ scope.val, q.1 = nm := by
  have hq := find_some_spec (Q := fun q : U32 × Usize => q.1 = nm) (fun x b p' hc => by
    simp only [parse.Input.check_uninterpreted_expr.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32UsizeBool.call_mut,
      lift, bind_ok] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    exact ⟨rfl, fun hb => by simpa using hb⟩) h
  have hrest : sliceRest it = scope.val := by
    unfold core.slice.Slice.iter at hit
    cases Result.ok_injective hit
    simp [sliceRest]
  exact ⟨p, hrest ▸ hq.1, hq.2⟩

/-- The structural walk's loop returns an error input only with an error. -/
theorem uninterp_loop_inr (params : Slice U32) (scope : Slice (U32 × Usize)) (root : U32) (rej : Bool)
    (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (seen : USeen)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rej m seen = Result.ok res →
      ∀ p, res = .inr p → ∃ e, p.1 = .Err e := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h p hp
  unwind h using [check_uninterpreted_expr_loop0_loop0_eq']
  all_goals first
    | (cases Result.ok_injective h; cases hp; done)
    | (cases Result.ok_injective h; cases hp; exact ⟨_, rfl⟩)
    | exact ih _ _ _ _ h p hp

/-- The structural walk's loop (`parse.rs:1391-1457`): when it returns, the visited set is closed, contains the
root, and the input differs from the start only in its string-package flag, which is set only after the string
support was checked. -/
theorem uninterp_loop_ok (inp0 : parse.Input) (params : Slice U32) (scope : Slice (U32 × Usize)) (root : U32)
    (rej : Bool) (m : scope_backend.Meta) (hnt : NameTablesOK inp0.env) (hwf : InMemoryArenaWF inp0.t.scope.nodes) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (seen : USeen)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rej m seen = Result.ok res →
      ∀ out, res = .inl out → SPOnly self inp0 →
      (self.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) →
      UClosed inp0 scope.val seen todo.val → (hashSetMem seen root ∨ root ∈ todo.val) →
      SPOnly out inp0 ∧ (out.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) ∧
        ∃ seen' : USeen, UClosed inp0 scope.val seen' ([]) ∧ hashSetMem seen' root := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h out hout hsp hc hcl hroot
  obtain ⟨⟨o, ret1⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨htd, ho⟩ := vec_pop_last hpop
  obtain ⟨sp0, rfl⟩ := hsp
  cases o with
  | none =>
    cases Result.ok_injective h
    cases hout
    have hnil : todo.val = [] := List.getLast?_eq_none_iff.mp ho.symm
    rw [hnil] at hcl hroot
    exact ⟨⟨sp0, rfl⟩, hc, seen, hcl, hroot.resolve_right List.not_mem_nil⟩
  | some e =>
    have htodo : todo.val = ret1.val ++ [e] := by
      rw [htd]
      exact (List.dropLast_append_getLast? e ho.symm).symm
    rw [htodo] at hcl hroot
    obtain ⟨⟨b, seen1⟩, hins, h⟩ := bind_eq_ok h
    obtain ⟨hold, hmem⟩ := useen_insert hins
    cases b with
    | false =>
      simp only at h
      obtain ⟨hcl', hroot'⟩ := uclosed_skip hcl (hold rfl) hmem hroot
      exact ih ret1 _ seen1 res h out hout ⟨sp0, rfl⟩ hc hcl' hroot'
    | true =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs
      cases Result.ok_injective hs
      obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
      simp only [lift] at hidx
      cases Result.ok_injective hidx
      obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
      have hcell : arenaCell inp0.t.scope.nodes e.val = some nd := by
        have hc0 := arena_index_cell hwf hnd
        rwa [U32.cast_Usize_val_eq] at hc0
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have fin : ∀ self' todo', s1 = .inr (.inl (self', seen1, todo')) →
          loop todo' self' root rej m seen1 = Result.ok res := by
        intro self' todo' he
        subst he
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs3
        exact h
      have fin2 : ∀ a b1, s1 = .inl (seen1, ret1, a, b1) → ∃ todo' : alloc.vec.Vec U32,
          todo'.val = ret1.val ++ [a, b1] ∧ loop todo' { inp0 with string_package := sp0 } root rej m seen1 = Result.ok res := by
        intro a b1 he
        subst he
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        obtain ⟨t1, hp1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs3
        exact ⟨t2, by rw [vec_push hp2, vec_push hp1]; simp, h⟩
      have fin_err : ∀ p, s1 = .inr (.inr p) → False := by
        intro p he
        subst he
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs2
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        cases Result.ok_injective hs3
        cases Result.ok_injective h
        cases hout
      have close : ∀ (self' : parse.Input) (todo' : alloc.vec.Vec U32),
          loop todo' self' root rej m seen1 = Result.ok res → SPOnly self' inp0 →
          (self'.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) →
          UninterpGood inp0 scope.val nd →
          (∀ c ∈ ret1.val, c ∈ todo'.val) → (∀ c ∈ nodeChildren nd, c ∈ todo'.val) →
          SPOnly out inp0 ∧ (out.string_package = true → ∀ nm ∈ strLitNames, Spelled inp0.env nm) ∧
            ∃ seen' : USeen, UClosed inp0 scope.val seen' ([]) ∧ hashSetMem seen' root := by
        intro self' todo' hl hsp' hc' hg ht hch
        obtain ⟨hcl', hroot'⟩ := uclosed_fresh hcl hmem hcell hg ht hch hroot
        exact ih todo' self' seen1 res hl out hout hsp' hc' hcl' hroot'
      have hdecl : ∀ {n : U32} {d : env.Decl},
          parse.views.Input.get_dependency { inp0 with string_package := sp0 } n = Result.ok (.Ok d) → Declared inp0 n :=
        fun hr => (declared_congr (inp := inp0) (inp' := { inp0 with string_package := sp0 }) rfl rfl).mp ⟨_, hr⟩
      cases nd with
      | «Sort» level =>
        obtain ⟨b1, -, hs1⟩ := bind_eq_ok hs1
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hs1
          exact close _ ret1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
            ⟨by simp [nodeConsts], trivial⟩ (fun _ h => h) (by simp [nodeChildren])
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
          exact (fin_err _ (Result.ok_injective hs1).symm).elim
      | Bound k | Free k =>
        exact close _ ret1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
          ⟨by simp [nodeConsts], trivial⟩ (fun _ h => h) (by simp [nodeChildren])
      | App a b1 | Lam a b1 | Pi a b1 =>
        obtain ⟨todo', hv, hl⟩ := fin2 a b1 (Result.ok_injective hs1).symm
        exact close _ todo' hl ⟨sp0, rfl⟩ hc ⟨by simp [nodeConsts], trivial⟩
          (fun c h => by rw [hv]; exact List.mem_append_left _ h) (fun c h => by rw [hv]; exact List.mem_append_right _ h)
      | Let a b1 c =>
        obtain ⟨r2, hp2, hs1⟩ := bind_eq_ok hs1
        obtain ⟨r3, hp3, hs1⟩ := bind_eq_ok hs1
        obtain ⟨r4, hp4, hs1⟩ := bind_eq_ok hs1
        have hv : r4.val = ret1.val ++ [a, b1, c] := by rw [vec_push hp4, vec_push hp3, vec_push hp2]; simp
        exact close _ r4 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc ⟨by simp [nodeConsts], trivial⟩
          (fun c h => by rw [hv]; exact List.mem_append_left _ h) (fun c h => by rw [hv]; exact List.mem_append_right _ h)
      | Nat k =>
        obtain ⟨sl, hsl, hs1⟩ := bind_eq_ok hs1
        simp only [lift] at hsl
        cases Result.ok_injective hsl
        obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok u =>
          cases u
          exact close _ ret1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
            ⟨by simp [nodeConsts], nat_dependencies_spelled (input := { inp0 with string_package := sp0 }) hnt hr⟩ (fun _ h => h) (by simp [nodeChildren])
        | Err e1 => exact (fin_err _ (Result.ok_injective hs1).symm).elim
      | Str x =>
        obtain ⟨⟨r, self1⟩, hr, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok u =>
          cases u
          have hsp1 := string_literal_support_sp hr
          have hsup := string_support_spelled (input := { inp0 with string_package := sp0 }) hnt hc hr
          exact close self1 ret1 (fin _ _ (Result.ok_injective hs1).symm) (SPOnly.trans hsp1 ⟨sp0, rfl⟩)
            (fun _ => hsup) ⟨by simp [nodeConsts], hsup⟩ (fun _ h => h) (by simp [nodeChildren])
        | Err e1 => exact (fin_err _ (Result.ok_injective hs1).symm).elim
      | Proj nm k arg =>
        obtain ⟨a', -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨i1, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨o1, -, hs1⟩ := bind_eq_ok hs1
        split at hs1
        · obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
          exact (fin_err _ (Result.ok_injective hs1).symm).elim
        · obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2
            exact (fin_err _ (Result.ok_injective hs1).symm).elim
          | Ok val =>
            obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
            have hs3' : s3 = .inl (seen1, ret1) ∨ ∃ r1, s3 = .inr r1 := by
              unwind hs3
              all_goals first
                | (cases Result.ok_injective hs3; exact .inl rfl)
                | (cases Result.ok_injective hs3; exact .inr ⟨_, rfl⟩)
            rcases hs3' with rfl | ⟨r1, rfl⟩
            · obtain ⟨t1, hp1, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2
              exact close _ t1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
                ⟨fun n hn => by
                  simp only [nodeConsts, List.mem_singleton] at hn
                  subst hn
                  exact .inl (hdecl hr), trivial⟩
                (fun c h => by rw [vec_push hp1]; exact List.mem_append_left _ h)
                (fun c h => by rw [vec_push hp1]; exact List.mem_append_right _ h)
            · cases Result.ok_injective hs2
              exact (fin_err _ (Result.ok_injective hs1).symm).elim
      | Const nm levels =>
        obtain ⟨a', -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨i1, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨o1, -, hs1⟩ := bind_eq_ok hs1
        split at hs1
        · obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
          exact (fin_err _ (Result.ok_injective hs1).symm).elim
        · obtain ⟨it, hit, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨o2, it2⟩, hfind, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          have hs2' : (∃ ar, s2 = .inl (seen1, ret1, ar) ∧ (Declared inp0 nm ∨ ∃ p ∈ scope.val, p.1 = nm)) ∨
              ∃ p, s2 = .inr p := by
            cases o2 with
            | some p =>
              cases Result.ok_injective hs2
              exact .inl ⟨_, rfl, .inr (scope_find hit hfind)⟩
            | none =>
              unwind hs2
              all_goals first
                | (cases Result.ok_injective hs2; exact .inr ⟨_, rfl⟩)
                | (cases Result.ok_injective hs2; exact .inl ⟨_, rfl, .inl (hdecl ‹_›)⟩)
          rcases hs2' with ⟨ar, rfl, hd⟩ | ⟨p, rfl⟩
          · obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
            have hs3' : s3 = .inr ({ inp0 with string_package := sp0 }, seen1, ret1) ∨ ∃ r0 t0, s3 = .inl (r0, t0) := by
              unwind hs3 using [check_uninterpreted_expr_loop0_loop0_eq']
              all_goals first
                | (cases Result.ok_injective hs3; exact .inr ⟨_, _, rfl⟩)
                | (cases Result.ok_injective hs3; simp only [ueOut] at *; subst_vars; exact .inl rfl)
            rcases hs3' with rfl | ⟨r0, t0, rfl⟩
            · exact close _ ret1 (fin _ _ (Result.ok_injective hs1).symm) ⟨sp0, rfl⟩ hc
                ⟨fun n hn => by
                  simp only [nodeConsts, List.mem_singleton] at hn
                  subst hn
                  exact hd, trivial⟩ (fun _ h => h) (by simp [nodeChildren])
            · exact (fin_err _ (Result.ok_injective hs1).symm).elim
          · obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs3
            exact (fin_err _ (Result.ok_injective hs1).symm).elim

/-- `check_uninterpreted_expr` (`parse.rs:1375-1457`): when it accepts, every constant below the root is declared or
a member of the scope, every literal below it has its support spelled, and only the string-package flag changes,
set only after the string support was checked. -/
theorem uninterp_ok {self self' : parse.Input} {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)}
    {rej : Bool} (hnt : NameTablesOK self.env) (hwf : InMemoryArenaWF self.t.scope.nodes)
    (hc : self.string_package = true → ∀ nm ∈ strLitNames, Spelled self.env nm)
    (h : parse.Input.check_uninterpreted_expr self root params scope rej = Result.ok (.Ok (), self')) :
    SPOnly self' self ∧ (self'.string_package = true → ∀ nm ∈ strLitNames, Spelled self.env nm) ∧
      (∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n ∨ ∃ p ∈ scope.val, p.1 = n) ∧
      (∀ nm, LiteralAt (arenaCell self.t.scope.nodes) root nm → Spelled self.env nm) := by
  unfold parse.Input.check_uninterpreted_expr at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs
  cases Result.ok_injective hs
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨mt, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨e, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · split at h
    · obtain ⟨e, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    · obtain ⟨seen, hseen, h⟩ := bind_eq_ok h
      obtain ⟨y, hy, h⟩ := bind_eq_ok h
      obtain ⟨res, hres, h⟩ := bind_eq_ok h
      obtain ⟨s0, hs0, hemp⟩ := hashSet_default_spec (T := U32) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
        (by unfold rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default; rfl)
      rw [hs0] at hseen
      have hss := Result.ok_injective hseen
      subst hss
      simp only [lift] at hy
      cases Result.ok_injective hy
      have hroot : root ∈ (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize ([root])))).val := by
        exact List.mem_singleton_self root
      cases res with
      | inr p =>
        obtain ⟨e, he⟩ := uninterp_loop_inr params scope root rej mt _ _ _ _ hres p rfl
        cases Result.ok_injective h
        cases he
      | inl self1 =>
        cases Result.ok_injective h
        obtain ⟨hsp, hc', seen', hcl, hm⟩ := uninterp_loop_ok self params scope root rej mt hnt hwf _ self s0 _ hres _ rfl
          (SPOnly.refl self) hc (fun u hu => absurd hu (hemp u)) (.inr hroot)
        exact ⟨hsp, hc', fun n hr => hcl.reach hr hm, fun nm hl => hcl.literal hm hl⟩

/-! ### The checks of `install` -/

/-- What the checks of `install` keep: the input's core, the dependency mode, and closed marks with their literal
support. -/
structure IChecked (inp s : parse.Input) : Prop where
  core : InputInstallCoreEq s inp
  mode : s.recording_deps = inp.recording_deps
  closed : DepClosed s
  literals : LiteralAdmission s

/-- A root whose constants are declared or are the row `self` itself, and whose literals have their support
spelled. -/
def RootOK (inp : parse.Input) (self root : U32) : Prop :=
  (∀ n, ConstReach (arenaCell inp.t.scope.nodes) root n → Declared inp n ∨ n = self) ∧
    ∀ nm, LiteralAt (arenaCell inp.t.scope.nodes) root nm → Spelled inp.env nm

theorem LiteralAdmission.tables {a b : parse.Input} (eq : DepTablesEq b a) (flag : b.string_package = a.string_package)
    (lit : LiteralAdmission a) : LiteralAdmission b := by
  obtain ⟨ht, he, _, hr, ho, hd⟩ := eq
  refine ⟨fun h => he ▸ lit.cached (flag ▸ h), fun root nm marked literal => ?_⟩
  apply he ▸ lit.memo root nm _ (ht ▸ literal)
  simpa only [DepMarked, hr, ho, hd] using marked

theorem IChecked.t {inp s : parse.Input} (hk : IChecked inp s) : s.t = inp.t := hk.core.1

theorem IChecked.env {inp s : parse.Input} (hk : IChecked inp s) : s.env = inp.env := hk.core.2.1

theorem IChecked.views {inp s : parse.Input} (hk : IChecked inp s) : s.views = inp.views :=
  hk.core.2.2.2.2.2.2.2.2.2.2.2.1

theorem IChecked.declared {inp s : parse.Input} (hk : IChecked inp s) {n : U32} (h : Declared s n) : Declared inp n :=
  (declared_congr hk.views hk.env).mp h

theorem IChecked.tables {inp s s' : parse.Input} (hk : IChecked inp s) (hc : InputInstallCoreEq s' s)
    (ht : DepTablesEq s' s) (flag : s'.string_package = s.string_package) : IChecked inp s' :=
  ⟨hc.trans hk.core, ht.2.2.2.1.trans hk.mode, hk.closed.tables ht, LiteralAdmission.tables ht flag hk.literals⟩

private theorem universe_scope_flag {a b : parse.Input} {root : U32} {params : Slice U32} {nm : U32}
    (call : parse.Input.check_universe_scope a root params nm = Result.ok (.Ok (), b)) :
    b.string_package = a.string_package := by
  have within {i j : parse.Input} {root params flag} (h : parse.Input.params_within_fast i root params = Result.ok (flag, j)) :
      j.string_package = i.string_package := by
    change (restoreUniverseScopeCaches i j).string_package = _
    rw [params_within_fast_frame h]
  unfold parse.Input.check_universe_scope at call
  unwind call using [within]
  all_goals first
    | (simp at call; done)
    | (cases (Prod.mk.inj (Result.ok_injective call)).1; done)
    | (cases Result.ok_injective call; clear_steps; simp_all only)

theorem IChecked.scope {inp s s' : parse.Input} {root : U32} {params : Slice U32} {nm : U32} (hk : IChecked inp s)
    (h : parse.Input.check_universe_scope s root params nm = Result.ok (.Ok (), s')) : IChecked inp s' :=
  hk.tables (check_universe_scope_install_core h) (universe_scope_tables h) (universe_scope_flag h)

theorem IChecked.dep {inp s s' : parse.Input} {root self : U32} (hk : IChecked inp s) (hplain : inp.recording_deps = false)
    (hnt : NameTablesOK inp.env) (hwf : InMemoryArenaWF inp.t.scope.nodes)
    (h : parse.Input.check_dependencies s root = Result.ok (.Ok (), s')) : IChecked inp s' ∧ RootOK inp self root := by
  have ht := hk.t
  have he := hk.env
  have hwf' : InMemoryArenaWF s.t.scope.nodes := ht ▸ hwf
  obtain ⟨-, -, -, hr, hdc', hreach, -⟩ := dep_ok hwf' hk.closed h
  obtain ⟨-, hlit', hroot⟩ := plain_dependencies_literals (hk.mode.trans hplain) (he ▸ hnt) hwf' hk.closed hk.literals h
  refine ⟨⟨(check_dependencies_install_core h).trans hk.core, hr.trans hk.mode, hdc', hlit'⟩,
    fun n hn => .inl (hk.declared (hreach n (ht ▸ hn))), fun nm hl => he ▸ hroot nm (ht ▸ hl)⟩

theorem IChecked.dep_for {inp s s' : parse.Input} {root owner self : U32} (hk : IChecked inp s)
    (hid : owner ≠ core.num.U32.MAX) (hrec : s.recording_deps = true)
    (hnt : NameTablesOK inp.env) (hwf : InMemoryArenaWF inp.t.scope.nodes)
    (h : parse.Input.check_dependencies_for s root owner = Result.ok (.Ok (), s')) :
    IChecked inp s' ∧ RootOK inp self root := by
  have ht := hk.t
  have he := hk.env
  have hwf' : InMemoryArenaWF s.t.scope.nodes := ht ▸ hwf
  obtain ⟨-, -, -, hr, hdc', hreach⟩ := dep_for_closed h hid hwf' hk.closed hrec
  obtain ⟨hlit', hroot⟩ := dep_for_literals hid hrec (he ▸ hnt) hwf' hk.closed hk.literals h
  refine ⟨⟨(check_dependencies_for_install_core h).trans hk.core, hr.trans hk.mode, hdc', hlit'⟩,
    fun n hn => .inl (hk.declared (hreach n (ht ▸ hn))), fun nm hl => he ▸ hroot nm (ht ▸ hl)⟩

theorem IChecked.uninterp {inp s s' : parse.Input} {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)}
    {rej : Bool} (hk : IChecked inp s) (hnt : NameTablesOK inp.env) (hwf : InMemoryArenaWF inp.t.scope.nodes)
    (h : parse.Input.check_uninterpreted_expr s root params scope rej = Result.ok (.Ok (), s')) :
    IChecked inp s' ∧ (∀ n, ConstReach (arenaCell inp.t.scope.nodes) root n → Declared inp n ∨ ∃ p ∈ scope.val, p.1 = n) ∧
      ∀ nm, LiteralAt (arenaCell inp.t.scope.nodes) root nm → Spelled inp.env nm := by
  have ht := hk.t
  have he := hk.env
  obtain ⟨⟨sp, hsp⟩, hc', hreach, hlits⟩ := uninterp_ok (he ▸ hnt) (ht ▸ hwf) hk.literals.cached h
  have core' := check_uninterpreted_expr_install_core h
  subst hsp
  refine ⟨⟨core'.trans hk.core, hk.mode, hk.closed.tables ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hc', fun root nm m l => hk.literals.memo root nm m l⟩⟩, fun n hn => ?_, fun nm hl => he ▸ hlits nm (ht ▸ hl)⟩
  rcases hreach n (ht ▸ hn) with hd | hs
  · exact .inl (hk.declared hd)
  · exact .inr hs

/-! ### Inserting the row -/

theorem map_err_ok_inv {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {r : core.result.Result T E}
    {f : O} {y : T} (h : core.result.Result.map_err inst r f = Result.ok (.Ok y)) : r = .Ok y := by
  cases r with
  | Ok v => cases Result.ok_injective h; rfl
  | Err e =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

theorem spelled_insert {a b : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl} {nm : Lean.Name}
    (hrows : EnvRows a rows) (call : Kernel.env.Environment.insert a d = Result.ok (.Ok (), b)) (sp : Spelled a nm) :
    Spelled b nm := by
  obtain ⟨n, x, lookup, denotes, row⟩ := sp
  obtain ⟨fresh, env', _, names, keys, _⟩ := env_insert_rows hrows call
  have found := Result.ok_injective ((hrows.map n).symm.trans row)
  have different : n ≠ d.name := by rintro rfl; rw [fresh] at found; cases found
  exact ⟨n, x, by simpa only [nameGet, names] using lookup, keys ▸ denotes, by
    rw [env'.map, Function.update_of_ne different, found]⟩

/-- Inserting a fresh plain row keeps the declarations closed when the row's constants are declared, or are the row
itself, and its literals are spelled. -/
theorem DeclsClosed.insert_row {t : term.Terms} {a b : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : DeclsClosed t a) (hrows : EnvRows a rows) (out : EnvRows b (Function.update rows d.name (some d)))
    (fresh : rows d.name = none) (map : b.name_map = a.name_map) (keys : b.name_keys = a.name_keys)
    (part : d.«partial» = true → plainKind d.kind) (hmeta : declMeta d = [])
    (consts : ∀ root ∈ declRoots d, ∀ n, ConstReach (arenaCell t.scope.nodes) root n →
      (∃ x, rows n = some x) ∨ n = d.name)
    (literals : ∀ root ∈ declRoots d, ∀ nm, LiteralAt (arenaCell t.scope.nodes) root nm → Spelled a nm) :
    DeclsClosed t b := by
  have keep {n x} (hw : rows n = some x) : lookupDeclInMap b.decls n = Result.ok (some x) := by
    have ne : n ≠ d.name := by rintro rfl; rw [fresh] at hw; cases hw
    rw [out.map, Function.update_of_ne ne, hw]
  have self_row : lookupDeclInMap b.decls d.name = Result.ok (some d) := by
    rw [out.map, Function.update_self]
  have liftRow {n x} (hit : lookupDeclInMap a.decls n = Result.ok (some x)) :=
    keep (Result.ok_injective ((hrows.map n).symm.trans hit))
  have liftExists {n} : (∃ x, lookupDeclInMap a.decls n = Result.ok (some x)) →
      ∃ x, lookupDeclInMap b.decls n = Result.ok (some x) :=
    fun ⟨x, hit⟩ => ⟨x, liftRow hit⟩
  have spell {nm} : Spelled a nm → Spelled b nm := by
    rintro ⟨n, x, text, den, row⟩
    exact ⟨n, x, by simpa only [nameGet, map] using text, keys ▸ den, liftRow row⟩
  have source {m x} (hit : lookupDeclInMap b.decls m = Result.ok (some x)) :
      x = d ∨ lookupDeclInMap a.decls m = Result.ok (some x) := by
    have hx := Result.ok_injective ((out.map m).symm.trans hit)
    by_cases ne : m = d.name
    · subst m; simp only [Function.update_self, Option.some.injEq] at hx; exact .inl hx.symm
    · exact .inr (by rw [hrows.map, ← Function.update_of_ne ne (some d) rows, hx])
  constructor
  · intro n x hit hp; rcases source hit with rfl | old
    · exact part hp
    · exact h.partialShape n x old hp
  · intro m x hit root mem n dep; rcases source hit with rfl | old
    · rcases consts root mem n dep with ⟨x', hx⟩ | rfl
      · exact ⟨x', keep hx⟩
      · exact ⟨_, self_row⟩
    · exact liftExists (h.consts m x old root mem n dep)
  · intro m x hit n mem; rcases source hit with rfl | old
    · rw [hmeta] at mem; cases mem
    · exact liftExists (h.blockMeta m x old n mem)
  · intro m x hit root mem e k below cell nm need; apply spell
    rcases source hit with rfl | old
    · exact literals root mem nm ⟨e, below, .inl ⟨⟨k, cell⟩, need⟩⟩
    · exact h.nat m x old root mem e k below cell nm need
  · intro m x hit root mem e val below cell nm need; apply spell
    rcases source hit with rfl | old
    · exact literals root mem nm ⟨e, below, .inr ⟨⟨val, cell⟩, need⟩⟩
    · exact h.str m x old root mem e val below cell nm need

/-- The three facts after inserting a checked plain row into the environment of the checked input `s`, into an input
`b` that keeps the cells, views and dependency tables of `s`. -/
theorem insert_facts {inp s b : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hrows : EnvRows inp.env rows) (hdc : DeclsClosed inp.t inp.env)
    (hts : s.t = inp.t) (hes : s.env = inp.env) (hcl : DepClosed s) (hlt : LiteralAdmission s)
    (plain : plainKind d.kind) (hroots : ∀ root ∈ declRoots d, RootOK inp d.name root)
    (hins : Kernel.env.Environment.insert s.env d = Result.ok (.Ok (), b.env))
    (ht : b.t = s.t) (hv : b.views = s.views) (hr : b.recording_deps = s.recording_deps)
    (ho : b.dep_graph.owner = s.dep_graph.owner) (hd : b.dependencies = s.dependencies)
    (hf : b.string_package = s.string_package) :
    DeclsClosed b.t b.env ∧ DepClosed b ∧ LiteralAdmission b := by
  have hrows' : EnvRows s.env rows := hes ▸ hrows
  obtain ⟨fresh, out, -, map, keys, -⟩ := env_insert_rows hrows' hins
  have spell {nm} (sp : Spelled s.env nm) : Spelled b.env nm := spelled_insert hrows' hins sp
  refine ⟨?_, ?_, ?_⟩
  · rw [ht, hts]
    have hmeta : declMeta d = [] := by
      unfold declMeta
      revert plain
      cases d.kind <;> simp [plainKind]
    refine DeclsClosed.insert_row (hes ▸ hdc) hrows' out fresh map keys (fun _ => plain) hmeta (fun root mem n hn => ?_)
      (fun root mem nm hl => (hroots root mem).2 nm hl |> (hes ▸ ·))
    rcases (hroots root mem).1 n hn with hdn | rfl
    · exact .inl (declared_rows hrows hdn)
    · exact .inr rfl
  · exact hcl.grow (hts ▸ hok) (by rw [ht]; exact ArenaExtends.refl _)
      (declared_insert hrows' hv hins) hr ho hd
  · refine ⟨fun hfl => fun nm mem => spell (hlt.cached (hf ▸ hfl) nm mem), fun root nm marked literal => ?_⟩
    have m' : DepMarked s root := by simpa only [DepMarked, hr, ho, hd] using marked
    exact spell (hlt.memo root nm m' (ht ▸ literal))

/-! ### A full batch -/

theorem settle_map_err_ok {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {t t' : term.Terms}
    (h : core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t')) : r = .Ok () ∧ t' = t := by
  cases r with
  | Ok u =>
    rw [Leap.Host.mapErrDiag_ok] at h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | Err e =>
    rw [Leap.Host.mapErrDiag_err] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- A submission (`parse.rs:1979-2050`) keeps the three facts: it keeps the cells, the declarations, the name tables
and the views, may only empty the owner table, and keeps the string-package flag. -/
theorem submit_facts (hArc : ArcBaseGetMutLaw) {a b : parse.Input} {budget : Usize}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (hdc : DeclsClosed a.t a.env) (hdep : DepClosed a) (hlit : LiteralAdmission a)
    (h : parse.Input.submit a budget = Result.ok (.Ok (), b)) :
    DeclsClosed b.t b.env ∧ DepClosed b ∧ LiteralAdmission b := by
  obtain ⟨-, -, hrd, hdeps, hown, -, -, -, hcells, -, hdecls, hmap, -, -, -, hkeys, -, -⟩ :=
    submit_dep_frame (fun r t t' hh => settle_map_err_ok hh) hArc hok hlw hinst hnt h
  have hfn : arenaCell b.t.scope.nodes = arenaCell a.t.scope.nodes := funext hcells
  have hkn : arenaCell b.env.name_keys = arenaCell a.env.name_keys := funext hkeys
  have spell {nm} : Spelled a.env nm → Spelled b.env nm := by
    simpa only [Spelled, nameGet, hdecls, hmap, hkn] using (id : Spelled a.env nm → Spelled a.env nm)
  have hflag := submit_literal_flag (fun r t t' hh => settle_map_err_ok hh) h
  refine ⟨?_, (submit_depClosed (fun r t t' hh => settle_map_err_ok hh) hArc hok hlw hinst hnt hdep h).1, ?_⟩
  · obtain ⟨shape, consts, blockMeta, nat, str⟩ := hdc.of_cells hfn
    exact ⟨by simpa only [PartialShape, hdecls] using shape,
      by simpa only [hdecls] using consts, by simpa only [hdecls] using blockMeta,
      fun m d hit root mem i k below read nm hm => spell (nat m d (hdecls ▸ hit) root mem i k below read nm hm),
      fun m d hit root mem i k below read nm hm => spell (str m d (hdecls ▸ hit) root mem i k below read nm hm)⟩
  · refine ⟨fun hf nm mem => spell (hlit.cached (hflag ▸ hf) nm mem), fun root nm marked literal => ?_⟩
    have m' : DepMarked a root := by
      unfold DepMarked at marked ⊢
      rw [hrd] at marked
      cases hr : a.recording_deps with
      | true =>
        simp only [hr, ↓reduceIte] at marked ⊢
        rcases hown with hown | hown
        · rwa [hown] at marked
        · obtain ⟨o, ho, -⟩ := marked
          rw [hown] at ho
          cases ho
      | false =>
        simp only [hr, Bool.false_eq_true, ↓reduceIte] at marked ⊢
        rwa [hdeps] at marked
    exact spell (hlit.memo root nm m' (hfn ▸ literal))

theorem fingerprint_flag {self self' : parse.Input} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of self e = Result.ok (r, self')) :
    self'.string_package = self.string_package := by
  unfold declaration.identical.fingerprint_of at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

/-! ### `install` -/

/-- `install` (`parse.rs:1121-1239`) keeps the declarations closed, the dependency marks closed and their literal
support: the installed row's type and value were walked, its kind is plain and holds the walked value, and a
definition's body may name the row itself only on the structural walk of an unsafe or partial row, where the
inserted row declares it. A full batch is submitted, which keeps all three. -/
theorem install_declsClosed (hArc : ArcBaseGetMutLaw) {inp out : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (hkind : d.kind = .Axiom ∨ (∃ v hh, d.kind = .Definition v hh ∧ value = some v) ∨ d.kind = .Opaque)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  have hwf := hok.terms.nodesWF
  have hrows := henv.table
  have plain : plainKind d.kind := by
    rcases hkind with h1 | ⟨_, _, h1, _⟩ | h1 <;> simp [plainKind, h1]
  have hroots : ∀ root ∈ declRoots d, root ∈ d.ty :: value.toList := by
    intro root mem
    rcases hkind with h1 | ⟨v, _, h1, hv⟩ | h1
    · simp only [declRoots, h1, List.mem_singleton] at mem
      exact mem ▸ List.mem_cons_self
    · simp only [declRoots, h1, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact List.mem_cons_self
      · simp [hv]
    · simp only [declRoots, h1, List.mem_singleton] at mem
      exact mem ▸ List.mem_cons_self
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0
  case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b0, _, h⟩ := bind_eq_ok h
  cases b0
  case true =>
    simp only [↓reduceIte] at h
    iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b1, _, h⟩ := bind_eq_ok h
  cases b1
  case true =>
    simp only [↓reduceIte] at h
    iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨r1, _, h⟩ := bind_eq_ok h
  cases r1
  case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨sVal, hsVal, h⟩ := bind_eq_ok h
  cases sVal
  case inr p =>
    have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
    have hErr : ∃ e, p.1 = .Err e := by
      cases value with
      | none => cases Result.ok_injective hsVal
      | some v =>
        obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
        cases r2 with
        | Ok _ => cases Result.ok_injective hsVal
        | Err e => cases Sum.inr.inj (Result.ok_injective hsVal); exact ⟨e, rfl⟩
    obtain ⟨_, he⟩ := hErr
    rw [he] at hp1
    cases hp1
  rename_i value1
  have hv1 : value1 = value := by
    cases value with
    | none => exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
    | some v =>
      obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
      cases r2 with
      | Ok _ => exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
      | Err _ => cases Result.ok_injective hsVal
  subst value1
  obtain ⟨unint, hun, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inr p =>
    exfalso
    have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
    unwind hs1
    all_goals first
      | (simp at hs1; done)
      | (cases Result.ok_injective hs1; done)
      | (have h0 := Sum.inr.inj (Result.ok_injective hs1); rw [← h0] at hp1; cases hp1)
  | inl tup =>
  obtain ⟨self1, k, value2⟩ := tup
  have K0 : IChecked inp inp := ⟨InputInstallCoreEq.refl _, rfl, hdep, hlit⟩
  have hA : IChecked inp self1 ∧ k = d.kind ∧ value2 = value ∧
      ∀ root ∈ d.ty :: value.toList, RootOK inp d.name root := by
    have kindOf : ∀ {k' : env.Kind} {b2 : Bool},
        (match d.kind with
          | env.Kind.Axiom => Result.ok (env.Kind.Axiom, false)
          | env.Kind.Definition _ _ => Result.ok (d.kind, true)
          | env.Kind.Opaque => Result.ok (env.Kind.Opaque, false)
          | _ => Result.ok (d.kind, false) : Result (env.Kind × Bool)) = Result.ok (k', b2) → k' = d.kind := by
      intro k' b2 hkb
      split at hkb <;> cases Result.ok_injective hkb <;> first | rfl | exact (‹d.kind = _›).symm
    split at hs1
    · -- the structural walks of an unsafe or partial row
      obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
      simp only [lift] at hs3
      cases Result.ok_injective hs3
      obtain ⟨⟨r2, sA⟩, hu1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨r3, hr3, hs1⟩ := bind_eq_ok hs1
      cases r3 with
      | Err e => cases Result.ok_injective hs1
      | Ok u =>
        cases u
        rw [map_err_ok_inv hr3] at hu1
        obtain ⟨KA, hreachA, hlitA⟩ := K0.uninterp hnt hwf hu1
        have rootTy : RootOK inp d.name d.ty :=
          ⟨fun n hn => (hreachA n hn).elim .inl (fun ⟨p, hp, _⟩ => absurd hp (by simp [Array.to_slice, Std.Array.empty])),
            hlitA⟩
        cases value with
        | none =>
          cases Result.ok_injective hs1
          exact ⟨KA, rfl, rfl, fun root mem => by
            simp only [Option.toList, List.mem_singleton] at mem
            subst mem
            exact rootTy⟩
        | some v2 =>
          obtain ⟨⟨k', b2⟩, hkb, hs1⟩ := bind_eq_ok hs1
          obtain ⟨scope, hsc, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨r4, sB⟩, hu2, hs1⟩ := bind_eq_ok hs1
          obtain ⟨r5, hr5, hs1⟩ := bind_eq_ok hs1
          cases r5 with
          | Err e => cases Result.ok_injective hs1
          | Ok u =>
            cases u
            rw [map_err_ok_inv hr5] at hu2
            cases Result.ok_injective hs1
            have hscope : ∀ p ∈ scope.val, p.1 = d.name := by
              intro p hp
              split at hsc
              · cases Result.ok_injective hsc
                simp [Array.to_slice, Array.make] at hp
                simp [hp]
              · cases Result.ok_injective hsc
                simp [Array.to_slice, Std.Array.empty] at hp
            obtain ⟨KB, hreachB, hlitB⟩ := KA.uninterp hnt hwf hu2
            refine ⟨KB, kindOf hkb, rfl, fun root mem => ?_⟩
            rcases List.mem_cons.mp mem with rfl | mem
            · exact rootTy
            · simp only [Option.toList, List.mem_singleton] at mem
              subst mem
              exact ⟨fun n hn => (hreachB n hn).imp id (fun ⟨p, hp, hpn⟩ => hpn.symm.trans (hscope p hp)), hlitB⟩
    · rename_i hunf
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      have hs2e : s2 = .inl (self1, k, value2) := by cases s2 <;> exact Result.ok_injective hs1
      subst hs2e
      split at hs2
      · rename_i hrec
        obtain ⟨job_idx, hj, hs2⟩ := bind_eq_ok hs2
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨sv, iv, ov⟩, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨r2, sA⟩, hd1, hs2⟩ := bind_eq_ok hs2
        cases r2
        case Err => cases Result.ok_injective hs2
        have hji := next_job_index_not_max hj
        have K1 : IChecked inp
            ({ inp with dep_graph := { inp.dep_graph with stamp := sv, in_deg := iv, out_deg := ov } } : parse.Input) :=
          K0.tables (InputInstallCoreEq.refl _) (DepTablesEq.refl _) rfl
        obtain ⟨K2, rTy⟩ := K1.dep_for (self := d.name) hji hrec hnt hwf hd1
        obtain ⟨⟨r3, sB⟩, hu1, hs2⟩ := bind_eq_ok hs2
        cases r3
        case Err => cases Result.ok_injective hs2
        have K3 := K2.scope hu1
        obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
        have hs4e : s4 = .inl (self1, k, value2) := by cases s4 <;> exact Result.ok_injective hs2
        subst hs4e
        cases value with
        | none =>
          cases Result.ok_injective hs4
          exact ⟨K3, rfl, rfl, fun root mem => by
            simp only [Option.toList, List.mem_singleton] at mem
            subst mem
            exact rTy⟩
        | some v =>
          obtain ⟨⟨r4, sC⟩, hd2, hs4⟩ := bind_eq_ok hs4
          cases r4
          case Err => cases Result.ok_injective hs4
          obtain ⟨K4, rV⟩ := K3.dep_for (self := d.name) hji (K3.mode.trans hrec) hnt hwf hd2
          obtain ⟨⟨k', b2⟩, hkb, hs4⟩ := bind_eq_ok hs4
          have roots : ∀ root ∈ d.ty :: (some v).toList, RootOK inp d.name root := fun root mem => by
            rcases List.mem_cons.mp mem with rfl | mem
            · exact rTy
            · simp only [Option.toList, List.mem_singleton] at mem
              subst mem
              exact rV
          simp only [Aeneas.Std.uncurry_apply_pair] at hs4
          split at hs4
          · obtain ⟨⟨r5, sD⟩, hu2, hs4⟩ := bind_eq_ok hs4
            cases r5
            case Err => cases Result.ok_injective hs4
            cases Result.ok_injective hs4
            exact ⟨K4.scope hu2, kindOf hkb, rfl, roots⟩
          · cases Result.ok_injective hs4
            exact ⟨K4, kindOf hkb, rfl, roots⟩
      · rename_i hrec
        have hplain : inp.recording_deps = false := by simpa using hrec
        obtain ⟨⟨r2, sA⟩, hd1, hs2⟩ := bind_eq_ok hs2
        cases r2
        case Err => cases Result.ok_injective hs2
        obtain ⟨K2, rTy⟩ := K0.dep (self := d.name) hplain hnt hwf hd1
        obtain ⟨⟨r3, sB⟩, hu1, hs2⟩ := bind_eq_ok hs2
        cases r3
        case Err => cases Result.ok_injective hs2
        have K3 := K2.scope hu1
        cases value with
        | none =>
          cases Result.ok_injective hs2
          exact ⟨K3, rfl, rfl, fun root mem => by
            simp only [Option.toList, List.mem_singleton] at mem
            subst mem
            exact rTy⟩
        | some v =>
          obtain ⟨⟨r4, sC⟩, hd2, hs2⟩ := bind_eq_ok hs2
          cases r4
          case Err => cases Result.ok_injective hs2
          obtain ⟨K4, rV⟩ := K3.dep (self := d.name) hplain hnt hwf hd2
          obtain ⟨⟨k', b2⟩, hkb, hs2⟩ := bind_eq_ok hs2
          have roots : ∀ root ∈ d.ty :: (some v).toList, RootOK inp d.name root := fun root mem => by
            rcases List.mem_cons.mp mem with rfl | mem
            · exact rTy
            · simp only [Option.toList, List.mem_singleton] at mem
              subst mem
              exact rV
          simp only [Aeneas.Std.uncurry_apply_pair] at hs2
          split at hs2
          · obtain ⟨⟨r5, sD⟩, hu2, hs2⟩ := bind_eq_ok hs2
            cases r5
            case Err => cases Result.ok_injective hs2
            cases Result.ok_injective hs2
            exact ⟨K4.scope hu2, kindOf hkb, rfl, roots⟩
          · cases Result.ok_injective hs2
            exact ⟨K4, kindOf hkb, rfl, roots⟩
  obtain ⟨K1, hkd, -, roots⟩ := hA
  have plain' : ∀ o : Option (alloc.sync.Arc env.Identity), plainKind ({ d with kind := k, identity := o } : env.Decl).kind :=
    fun _ => by rw [hkd]; exact plain
  have hroots' : ∀ o : Option (alloc.sync.Arc env.Identity), ∀ root ∈ declRoots ({ d with kind := k, identity := o } : env.Decl),
      RootOK inp d.name root := fun o root mem => by
    rw [hkd] at mem
    exact roots root (hroots root mem)
  -- the tail: an identity, then the row and, for a checked declaration, its job
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases s2 with
  | inr p =>
    exfalso
    have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
    unwind hs2
    all_goals first
      | (simp at hs2; done)
      | (cases Result.ok_injective hs2; done)
      | (have h0 := Sum.inr.inj (Result.ok_injective hs2); rw [← h0] at hp1; cases hp1)
  | inl q =>
  obtain ⟨self2, o⟩ := q
  have hF2 : TailFrame self2 self1 := by
    unwind hs2 using [fingerprint_of_frame]
    all_goals first
      | (simp at hs2; done)
      | (cases Result.ok_injective hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      | (cases Result.ok_injective hs2; clear_steps; simp_all only [TailFrame, MapsKeep, and_true])
  have hf2 : self2.string_package = self1.string_package := by
    unwind hs2 using [fingerprint_flag]
    all_goals first
      | (simp at hs2; done)
      | (cases Result.ok_injective hs2; rfl)
      | (cases Result.ok_injective hs2; clear_steps; simp_all only)
  obtain ⟨ht2, he2, hv2, hr2, hg2, hd2, -, -, -⟩ := hF2
  dsimp only at h
  split at h
  · -- an uninterpreted row
    rename_i hun1
    have hfl : d.unsafe_ = true ∨ d.«partial» = true := by
      cases hu : d.unsafe_
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hun
        exact .inr ((Result.ok_injective hun).trans hun1)
      · exact .inl rfl
    obtain ⟨⟨ctx', self3⟩, hctx, h⟩ := bind_eq_ok h
    obtain ⟨ht3, he3, hv3, hr3, hg3, hd3, -, -, -⟩ := views_context_frame hctx
    have hf3 : self3.string_package = self2.string_package := by
      obtain ⟨shape, -⟩ := input_context_progress hctx
      rw [shape]
    simp only [lift, bind_ok] at h
    obtain ⟨⟨r2, t1⟩, hval1, h⟩ := bind_eq_ok h
    cases r2
    case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
    obtain ⟨⟨r3, e⟩, hins, h⟩ := bind_eq_ok h
    cases r3
    case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
    cases (Prod.mk.inj (Result.ok_injective h)).2
    have ht1 : t1 = self3.t := validate_flagged_terms (d := { d with kind := k, identity := o }) hfl hval1
    have eq31 : DepTablesEq self3 self1 :=
      ⟨ht3.trans ht2, he3.trans he2, hv3.trans hv2, hr3.trans hr2, by rw [hg3, hg2], hd3.trans hd2⟩
    exact insert_facts (d := { d with kind := k, identity := o }) hok hrows hdc ((ht3.trans ht2).trans K1.t)
      ((he3.trans he2).trans K1.env) (K1.closed.tables eq31) (LiteralAdmission.tables eq31 (hf3.trans hf2) K1.literals)
      (plain' o) (hroots' o) hins ht1 rfl rfl rfl rfl rfl
  · -- a checked row and its job
    obtain ⟨job_idx, -, h⟩ := bind_eq_ok h
    obtain ⟨dg, hdg, h⟩ := bind_eq_ok h
    have hdgo : dg.owner = self2.dep_graph.owner := by
      split at hdg
      · obtain ⟨_, -, hdg⟩ := bind_eq_ok hdg
        obtain ⟨_, -, hdg⟩ := bind_eq_ok hdg
        obtain ⟨_, -, hdg⟩ := bind_eq_ok hdg
        cases Result.ok_injective hdg
        rfl
      · cases Result.ok_injective hdg
        rfl
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.new] at hd1
    cases Result.ok_injective hd1
    obtain ⟨⟨ctx', self3⟩, hctx, h⟩ := bind_eq_ok h
    obtain ⟨ht3, he3, hv3, hr3, hg3, hd3, -, -, -⟩ := views_context_frame hctx
    have hf3 : self3.string_package = self2.string_package := by
      obtain ⟨shape, -⟩ := input_context_progress hctx
      rw [shape]
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.clone] at ha1
    cases Result.ok_injective ha1
    obtain ⟨⟨r2, e⟩, hins, h⟩ := bind_eq_ok h
    cases r2
    case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
    obtain ⟨l, -, h⟩ := bind_eq_ok h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    have hins' := insert_arc_new hins
    have eq31 : DepTablesEq self3 self1 :=
      ⟨ht3.trans ht2, he3.trans he2, hv3.trans hv2, hr3.trans hr2,
        by rw [hg3]; exact hdgo.trans (by rw [hg2]), hd3.trans hd2⟩
    have hts : self3.t = inp.t := (ht3.trans ht2).trans K1.t
    have hes : self3.env = inp.env := (he3.trans he2).trans K1.env
    have hX : ∀ b : parse.Input, b.t = self3.t → b.env = e → b.views = self3.views →
        b.recording_deps = self3.recording_deps → b.dep_graph.owner = self3.dep_graph.owner →
        b.dependencies = self3.dependencies → b.string_package = self3.string_package →
        DeclsClosed b.t b.env ∧ DepClosed b ∧ LiteralAdmission b := by
      intro b hbt hbe hbv hbr hbo hbd hbf
      exact insert_facts (d := { d with kind := k, identity := o }) hok hrows hdc hts hes (K1.closed.tables eq31)
        (LiteralAdmission.tables eq31 (hf3.trans hf2) K1.literals) (plain' o) (hroots' o) (by rw [hbe]; exact hins')
        hbt hbv hbr hbo hbd hbf
    split at h
    · obtain ⟨i1, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact hX _ rfl rfl rfl rfl rfl rfl rfl
    · split at h
      · obtain ⟨i1, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨r3, self4⟩, hsub, h⟩ := bind_eq_ok h
        cases r3
        case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
        obtain ⟨i2, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        obtain ⟨hA, hB, hC⟩ := hX { self3 with env := e, jobs := v } rfl rfl rfl rfl rfl rfl rfl
        have hrows3 : EnvRows self3.env rows := by rw [hes]; exact hrows
        have hnt3 : NameTablesOK self3.env := by rw [hes]; exact hnt
        have hok3 : StoreOK self3.t.u.levels self3.t.scope := by rw [hts]; exact hok
        have hlw3 : LevelArenaWF self3.t.u.levels := by rw [hts]; exact hlw
        have hinst3 : InstOK self3.t := by rw [hts]; exact hinst
        obtain ⟨-, -, names, map, keys, intern⟩ := env_insert_rows hrows3 hins'
        have hntX : NameTablesOK e := hnt3.congr names map keys intern
        obtain ⟨sA, sB, sC⟩ := submit_facts hArc (a := { self3 with env := e, jobs := v }) hok3 hlw3
          hinst3 hntX.flush hA hB hC hsub
        exact ⟨sA, sB.tables ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, LiteralAdmission.tables (a := self4) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl sC⟩
      · obtain ⟨i1, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        exact hX _ rfl rfl rfl rfl rfl rfl rfl

end Layered.Check
