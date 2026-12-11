import Layered.Check.EnvOKSteps
import Layered.Check.QuotientCalls

/-!
# Declaring a Quotient Primitive Is Sound

An accepted `quotient::declare` installs a safe primitive named after its kind,
with one universe parameter (two for `Quot.lift`), whose type, in the input's term store, is the
canonical quotient signature for its kind over its own name or the resolved family and the names of `Quot.mk` and `Eq`. The
primitives it depends on are installed and safe, and `Eq` is an inductive with the canonical type
whose single constructor has the canonical `Eq.refl` type. The environment invariant holds of the
new environment. Both checkers start from private default stores. The package store is preserved, and in every world matching the signature checker the type infers to a sort.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem quotient_name_of {x : Str}
    (hx : x = toStr "Quot" ∨ x = toStr "Quot.mk" ∨ x = toStr "Quot.lift" ∨ x = toStr "Quot.ind") :
    builtins.quotient_name x = Result.ok true := by
  unfold builtins.quotient_name
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- `Checker::new` over a term store and environment, without overlays. -/
private theorem checker_new_fields {t : term.Terms} {ev : env.Environment} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {ck : check.Checker}
    (h : check.Checker.new t ev synthetic.Context.LIVE s params = Result.ok ck) :
    ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = synthetic.Context.LIVE ∧
      KnownOK ev synthetic.Context.LIVE ck.en.known ∧
      nbe.Known.new ev synthetic.Context.LIVE = Result.ok ck.en.known ∧
      ck.en.packed.val = [] ∧ ck.en.extra.val = [] ∧
      ck.en.locals.val = [] ∧ ck.en.s.verdict_known = ck.en.known ∧
      (s.verdict_known = ck.en.known → ck.en.s.native = s.native) ∧
      (s.verdict_known ≠ ck.en.known → ck.en.s.native.contents.entries = []) := by
  unfold check.Checker.new check.Checker.with_safety at h
  obtain ⟨s1, hctx1, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨ht, hev, hctx, hkn, hn, hm, hl, _, hKey, hKeep, hClear, _⟩ := engine_new_fields hen
  unfold nbe.Store.new_local_context at hctx1
  iterate 3 obtain ⟨_, _, hctx1⟩ := bind_eq_ok hctx1
  cases Result.ok_injective hctx1
  exact ⟨ht, hev, hctx, knownOK_live hkn, hkn, hn, hm, hl, hKey, hKeep, hClear⟩

/-- The private checker of a quotient primitive starts with no native verdicts. -/
private theorem checker_new_default_native {t : term.Terms} {ev : env.Environment}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {ck : check.Checker}
    (hs : nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s)
    (h : check.Checker.new t ev synthetic.Context.LIVE s params = Result.ok ck) :
    ck.en.s.native.contents.entries = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, keep, clear⟩ := checker_new_fields h
  by_cases same : s.verdict_known = ck.en.known
  · rw [keep same]
    exact (Layered.Nbe.store_default_spec hs).2.2.1
  · exact clear same

theorem quotient_declare_sound {inp inp' : parse.Input} {d : env.Decl} {kind : Str} {k : String}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (hk : d.kind = .Quot k)
    (hks : ∃ x, StdModel.strOfString k = Result.ok x)
    (hroot : inp.root = false)
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) :
    ∃ (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      inp'.package_verdicts = inp.package_verdicts ∧ ck6.en.s.native.contents.entries = [] ∧
      ((kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env) ∨
       (kind ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kind = toStr "type" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot")) ∨
       (kind = toStr "ctor" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.mk")) ∨
       (kind = toStr "lift" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.lift")) ∨
       (kind = toStr "ind" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.ind"))) ∧
      d.params.val.length = (if kind = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = d.params.val[0]?.map level_ast.Univ.Param ∧
      (kind = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (termCell inp.t.scope) d.ty (quotSigRaw kind quot mk eq u v) ∧
      (kind ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (termCell inp.t.scope) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (termCell inp.t.scope) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      d.unsafe_ = false ∧ d.«partial» = false ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
      rows d.name = none ∧ inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
        inp'.env.name_keys = e3.name_keys ∧
        DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
        EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
        ck6.en.env = e3 ∧ ck6.en.context = synthetic.Context.LIVE ∧
        StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
        NodeOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
        TermArenasExtend inp.t.scope ck6.en.t.scope ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
        ∀ (W : World), WorldMatches W ck6.en →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          TermArenasExtend inp.t.scope inp'.t.scope ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∃ τ u', ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = 0 ∧ Δ0.params = d.params.val ∧
          Δ0.unsafe_ = false ∧ Δ0.partial_ = false ∧
          Derives W Δ0 (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ0 (.whnf τ (.sort u')) := by
  sorry

#print axioms quotient_declare_sound

end Layered.Check
