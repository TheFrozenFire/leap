import Layered.Check.BlockDecls
import Layered.Check.MetaStore

/-!
# Closed Declarations across a Mutual Block

`mutual_definition_block` builds the members of an unsafe or partial block, and `mutual_definitions` walks each
member's type structurally and its value with the block's names in scope before inserting every member. The walks
read the input's store and environment, so a member's constants are declared or members of the block and its literals
have their support spelled; with every member inserted, the declarations stay closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- What the walks of `mutual_definitions` establish of a member: its type names declared constants, its value
declared constants or names in scope, and the literals of both have their support spelled. -/
def MemberRoots (inp : parse.Input) (scope : List (U32 × Usize)) (q : env.Decl × U32) : Prop :=
  (∀ n, ConstReach (termCell inp.t.scope) q.1.ty n → Declared inp n) ∧
  (∀ n, ConstReach (termCell inp.t.scope) q.2 n → Declared inp n ∨ ∃ p ∈ scope, p.1 = n) ∧
  (∀ nm, LiteralAt (termCell inp.t.scope) q.1.ty nm → Spelled inp.env nm) ∧
  (∀ nm, LiteralAt (termCell inp.t.scope) q.2 nm → Spelled inp.env nm)

private theorem call_of_map_err {T E F O : Type} {inst : core.ops.function.FnOnce O E F}
    {x : Result (core.result.Result T E × parse.Input)} {r : core.result.Result T E} {s : parse.Input} {f : O} {v : T}
    (hc : x = Result.ok (r, s)) (hm : core.result.Result.map_err inst r f = Result.ok (.Ok v)) :
    x = Result.ok (.Ok v, s) := by
  rw [map_err_ok_inv hm] at hc
  exact hc

/-- The insertions of `mutual_definitions` keep the string-package flag. -/
theorem mutual_insert_loop_flag (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok res →
      (litOut res).string_package = self.string_package := by
  sorry

/-- The checking loop of `mutual_definitions` (`parse.rs:1291-1305`): every member's walks read the input's store and
environment, which the loop keeps up to the captured context and the string-package flag, whose support it spells. -/
theorem mutual_roots_loop {inp : parse.Input} (hnt : NameTablesOK inp.env) (hwf : TermStoreWF inp.t.scope)
    (decls : alloc.vec.Vec (env.Decl × U32)) (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize))
    (hfl : ∀ q ∈ decls.val, q.1.unsafe_ = true ∨ q.1.«partial» = true) :
    ∀ (self : parse.Input) (iter : core.slice.iter.Iter (env.Decl × U32)) res,
      parse.Input.mutual_definitions_loop0 self decls names scope iter = Result.ok res →
      SPCapture self inp → (self.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm) →
      (∀ p ∈ sliceRest iter, p ∈ decls.val) →
      ∀ inp', (res = .inr inp' ∨ res = .inl (.Ok (), inp')) →
      (∀ q ∈ sliceRest iter, MemberRoots inp scope.val q) ∧
      ∃ selfE : parse.Input, SPCapture selfE inp ∧
        (selfE.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm) ∧
        ∃ iter2, alloc.vec.IntoIteratorVec.into_iter decls = Result.ok iter2 ∧
          parse.Input.mutual_definitions_loop0_loop0 iter2 selfE names scope = Result.ok (.inl inp') := by
  sorry

/-- `Input::mutual_definitions` (`parse.rs:1284-1309`) on unsafe or partial members: every member's walks read the
input, with the members' names in scope for its value, and the string-package flag it leaves has its support spelled.
-/
theorem mutual_definitions_roots {inp out : parse.Input} {decls : alloc.vec.Vec (env.Decl × U32)}
    (hnt : NameTablesOK inp.env) (hwf : TermStoreWF inp.t.scope)
    (hsp : inp.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm)
    (hfl : ∀ q ∈ decls.val, q.1.unsafe_ = true ∨ q.1.«partial» = true)
    (h : parse.Input.mutual_definitions inp decls = Result.ok (.Ok (), out)) :
    (∀ q ∈ decls.val, MemberRoots inp (decls.val.map fun q => (q.1.name, alloc.vec.Vec.len q.1.params)) q) ∧
      (out.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm) := by
  unfold parse.Input.mutual_definitions at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  obtain ⟨names, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨e, -, h⟩ := bind_eq_ok h
    exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi1
  cases Result.ok_injective hi1
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm1
  cases Result.ok_injective hm1
  obtain ⟨scope, hscope, h⟩ := bind_eq_ok h
  have hsv : scope.val = decls.val.map (fun q => (q.1.name, alloc.vec.Vec.len q.1.params)) := by
    have := collect_map_slice (g := fun q : env.Decl × U32 => (q.1.name, alloc.vec.Vec.len q.1.params))
      (fun _ x => ⟨(), rfl⟩) hscope
    simpa [sliceRest, vec_deref_val] using this
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  have hsr : sliceRest iter = decls.val := by
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at hiter
    cases Result.ok_injective hiter
    simp only [sliceRest, List.drop_zero]
    rfl
  have hres : s3 = .inr out ∨ s3 = .inl (.Ok (), out) := by
    rcases s3 with p | self1
    · simp only at h
      cases Result.ok_injective h
      exact .inr rfl
    · simp only at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl rfl
  obtain ⟨hroots, selfE, -, hspE, iter2, -, hl2⟩ := mutual_roots_loop hnt hwf decls names scope hfl inp iter s3 hs3
    (SPCapture.refl _) hsp (fun q hq => by rw [hsr] at hq; exact hq) out hres
  have hfo : out.string_package = selfE.string_package := mutual_insert_loop_flag names scope _ _ _ hl2
  refine ⟨fun q hq => ?_, fun h' => hspE (hfo ▸ h')⟩
  rw [← hsv]
  exact hroots q (by rw [hsr]; exact hq)

/-- `Input::mutual_definition_block` (`declaration.rs:310-338`) builds the block's members from its records, as
unsafe or partial definitions of their values, and hands them to `mutual_definitions`. -/
theorem mutual_definition_block_calls {inp out : parse.Input} {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), out)) :
    ∃ (u p : Bool) (decls : alloc.vec.Vec (env.Decl × U32)),
      ((sf = .Unsafe ∧ u = true ∧ p = false) ∨ (sf = .Partial ∧ u = false ∧ p = true)) ∧
      List.Forall₂ (FromDef inp.env u p) defs.val decls.val ∧
      parse.Input.mutual_definitions inp decls = Result.ok (.Ok (), out) := by
  have fin : ∀ (u p : Bool) (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) res,
      alloc.vec.IntoIteratorVec.into_iter defs = Result.ok iter →
      declaration.Input.mutual_definition_block_loop iter inp sf u p
        (alloc.vec.Vec.with_capacity (env.Decl × U32) (alloc.vec.Vec.len defs)) = Result.ok res →
      res = .inl (.Ok (), out) →
      ∃ decls : alloc.vec.Vec (env.Decl × U32), List.Forall₂ (FromDef inp.env u p) defs.val decls.val ∧
        parse.Input.mutual_definitions inp decls = Result.ok (.Ok (), out) := by
    intro u p iter res hii hl hres
    have hiv : iter.val = defs.val := by
      unfold alloc.vec.IntoIteratorVec.into_iter at hii
      cases Result.ok_injective hii
      rfl
    obtain ⟨ds', new, heq, hf, hmd⟩ := mutual_block_loop_ok _ _ _ _ _ _ _ hl out hres
    have hnew : ds'.val = new := by simpa [alloc.vec.Vec.with_capacity] using heq
    rw [hiv, ← hnew] at hf
    exact ⟨ds', hf, hmd⟩
  unfold declaration.Input.mutual_definition_block at h
  unwind h
  all_goals first
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1
        (mutual_block_loop_err _ _ _ _ _ _ _ (by assumption) _ rfl)
    | (obtain ⟨decls, hg, hmd⟩ := fin _ _ _ _ (by assumption) (by assumption) (by cases Result.ok_injective h; rfl)
       exact ⟨_, _, decls, .inl ⟨rfl, rfl, rfl⟩, hg, hmd⟩)
    | (obtain ⟨decls, hg, hmd⟩ := fin _ _ _ _ (by assumption) (by assumption) (by cases Result.ok_injective h; rfl)
       exact ⟨_, _, decls, .inr ⟨rfl, rfl, rfl⟩, hg, hmd⟩)

/-- Every key of the updates has a row after them. -/
theorem foldl_update_member {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (R : U32 → Option env.Decl) (x : α), x ∈ xs →
      ∃ d, xs.foldl (fun (r : U32 → Option env.Decl) (y : α) => Function.update r (key y) (some (val y))) R (key x) =
        some d
  | [], _, _, h => nomatch h
  | y :: ys, R, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact foldl_update_isSome key val ys ⟨val x, Function.update_self _ _ _⟩
    · exact foldl_update_member key val ys _ x h

/-- A spelling stays when the name tables stay and the earlier rows stay. -/
theorem Spelled.of_rows {ev0 ev : env.Environment} {rows R : U32 → Option env.Decl} {nm : Lean.Name}
    (h0 : EnvRows ev0 rows) (h : EnvRows ev R) (hkeep : ∀ n d, rows n = some d → R n = some d)
    (hmap : ev.name_map = ev0.name_map) (hkeys : ev.name_keys = ev0.name_keys) (sp : Spelled ev0 nm) :
    Spelled ev nm := by
  obtain ⟨n, d, hg, hk, hl⟩ := sp
  refine ⟨n, d, ?_, by rw [hkeys]; exact hk, ?_⟩
  · unfold nameGet at hg ⊢
    rw [hmap]
    exact hg
  · rw [h.map, hkeep n d (Result.ok_injective ((h0.map n).symm.trans hl))]

/-- An unsafe or partial mutual block (`declaration.rs:310-338`) keeps the declarations closed and the literal
support admitted: every member's type names declared constants, its value declared constants or members of the
block, its literals have their support spelled, and every member is inserted. -/
theorem mutual_definition_block_facts {inp out : parse.Input} {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hlit : LiteralAdmission inp)
    (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), out)) :
    DeclsClosed out.t out.env ∧ LiteralAdmission out := by
  sorry

end Layered.Check
