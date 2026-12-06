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
  (∀ n, ConstReach (arenaCell inp.t.scope.nodes) q.1.ty n → Declared inp n) ∧
  (∀ n, ConstReach (arenaCell inp.t.scope.nodes) q.2 n → Declared inp n ∨ ∃ p ∈ scope, p.1 = n) ∧
  (∀ nm, LiteralAt (arenaCell inp.t.scope.nodes) q.1.ty nm → Spelled inp.env nm) ∧
  (∀ nm, LiteralAt (arenaCell inp.t.scope.nodes) q.2 nm → Spelled inp.env nm)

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
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | exact (ih _ _ _ h).trans rfl

/-- The checking loop of `mutual_definitions` (`parse.rs:1291-1305`): every member's walks read the input's store and
environment, which the loop keeps up to the captured context and the string-package flag, whose support it spells. -/
theorem mutual_roots_loop {inp : parse.Input} (hnt : NameTablesOK inp.env) (hwf : InMemoryArenaWF inp.t.scope.nodes)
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
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih self iter res h hsc hsp hsub inp' hres
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨ho, hrest⟩ := slice_next_rest hn
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases hsl : sliceRest iter with
  | nil =>
    rw [hsl, List.head?_nil] at ho
    subst ho
    obtain ⟨iter2, hi2, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases s1 with
    | inr p =>
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases hres
        exact absurd rfl (mutual_insert_loop_err names scope _ _ _ hs1 inp')
    | inl self1 =>
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
        exact ⟨fun q hq => (by cases hq), self, hsc, hsp, iter2, hi2, hs1⟩
      · cases hres
  | cons p rest =>
    rw [hsl, List.head?_cons] at ho
    subst ho
    obtain ⟨d, value⟩ := p
    have hpd : (d, value) ∈ decls.val := hsub _ (by rw [hsl]; exact .head _)
    have key : ∀ x, s = .inr (.inl x) → ∃ (self1 self2 self3 : parse.Input) (ctx : synthetic.Context)
        (t' : term.Terms) (ps ps' : Slice U32) (sc0 sc1 : Slice (U32 × Usize)) (rej rej' : Bool),
        x = ({ self3 with t := t' }, decls, names, scope, iter1) ∧
        parse.Input.check_uninterpreted_expr self d.ty ps sc0 rej = Result.ok (.Ok (), self1) ∧
        parse.Input.check_uninterpreted_expr self1 value ps' sc1 rej' = Result.ok (.Ok (), self2) ∧
        parse.views.Input.context self2 = Result.ok (ctx, self3) ∧
        builtins.validate self3.t self3.env ctx d = Result.ok (.Ok (), t') ∧
        sc0.val = ([]) ∧ sc1.val = scope.val := by
      intro x hx
      subst hx
      simp only [lift, alloc.sync.Arc.deref, bind_ok] at hs
      unwind hs
      all_goals first
        | (cases Result.ok_injective hs
           exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, call_of_map_err ‹_› ‹_›, call_of_map_err ‹_› ‹_›, ‹_›, ‹_›,
             by simp [Array.to_slice, Std.Array.empty], by rw [vec_deref_val]⟩)
        | cases Result.ok_injective hs
    have hnot : ∀ y, s ≠ .inr (.inr y) := by
      intro y hy
      subst hy
      unwind hs
      all_goals cases Result.ok_injective hs
    have hinl : ∀ q, s = .inl q → q.1 ≠ .Ok () := by
      intro q hq
      subst hq
      unwind hs
      all_goals first
        | (cases Result.ok_injective hs; exact err_ne_ok)
        | cases Result.ok_injective hs
    rcases s with q | x | y
    · simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases hres
        exact absurd rfl (hinl _ rfl)
    · obtain ⟨self1, self2, self3, ctx, t', ps, ps', sc0, sc1, rej, rej', rfl, hu1, hu2, hcap, hv, hsc0, hsc1⟩ :=
        key _ rfl
      simp only at h
      have hsc' := hsc
      obtain ⟨sp0, cx0, src0, rst0, gen0, hself⟩ := hsc'
      have he : self.env = inp.env := by rw [hself]
      have ht : self.t = inp.t := by rw [hself]
      have hvw : self.views = inp.views := by rw [hself]
      have hntS : NameTablesOK self.env := he ▸ hnt
      have hwfS : InMemoryArenaWF self.t.scope.nodes := ht ▸ hwf
      obtain ⟨⟨sp1, rfl⟩, hc1, hr1, hl1⟩ := uninterp_ok hntS hwfS (fun h' nm m => he ▸ hsp h' nm m) hu1
      obtain ⟨⟨sp2, rfl⟩, hc2, hr2, hl2⟩ := uninterp_ok (self := { self with string_package := sp1 }) hntS hwfS hc1 hu2
      have hflag3 : self3.string_package = sp2 := by
        obtain ⟨shape, -⟩ := input_context_progress hcap
        rw [shape]
      have ht' : t' = self3.t := validate_flagged_terms (hfl _ hpd) hv
      subst ht'
      have hc3 : SPCapture { self3 with t := self3.t } inp :=
        (SPCapture.of_capture hcap).trans ((SPCapture.of_sp (b := self) ⟨sp2, rfl⟩).trans hsc)
      have hsp3 : self3.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm := fun h' nm m =>
        he ▸ (hc2 (hflag3 ▸ h') nm m : Spelled self.env nm)
      obtain ⟨hroots, selfE, hscE, hspE, iter2, hi2, hl2'⟩ := ih _ _ _ h hc3 hsp3
        (fun q hq => hsub q (by rw [hsl]; rw [hrest, hsl] at hq; exact .tail _ hq)) inp' hres
      refine ⟨fun q hq => ?_, selfE, hscE, hspE, iter2, hi2, hl2'⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨fun n hn => ?_, fun n hn => ?_, fun nm hl => ?_, fun nm hl => ?_⟩
        · have hn' : ConstReach (arenaCell self.t.scope.nodes) d.ty n := ht ▸ hn
          rcases hr1 n hn' with hd | ⟨p, hp, -⟩
          · exact (declared_congr hvw he).mp hd
          · rw [hsc0] at hp
            cases hp
        · have hn' : ConstReach (arenaCell self.t.scope.nodes) value n := ht ▸ hn
          rcases hr2 n hn' with hd | ⟨p, hp, hpn⟩
          · exact .inl ((declared_congr hvw he).mp hd)
          · rw [hsc1] at hp
            exact .inr ⟨p, hp, hpn⟩
        · have hl' : LiteralAt (arenaCell self.t.scope.nodes) d.ty nm := ht ▸ hl
          exact he ▸ hl1 nm hl'
        · have hl' : LiteralAt (arenaCell self.t.scope.nodes) value nm := ht ▸ hl
          exact he ▸ (hl2 nm hl' : Spelled self.env nm)
      · exact hroots q (by rw [hrest, hsl]; exact hq)
    · exact absurd rfl (hnot y)

end Layered.Check
