import Layered.Check.VerifierFrameMethods

/-! Frames of the verifier's loops, by induction on their fixed points. -/

set_option autoImplicit false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check.VF

theorem bits_function_schemas_loop_ind {rows Δ} (hF : HoldsRefusalFrame rows) :
    ∀ (self : native.Verifier) (b : native.Bits) (function : Std.U32) (values : Array Bool 4#usize) (f : native.Fix) (nat : Std.U32) (val : Std.U32) (boolean : Std.U32) (val1 : Std.U32) (pg : Std.U32) (g_ : Std.U32) (pu : Std.U32) (u : Std.U32) (pv : Std.U32) (v : Std.U32) (e : Std.U32) (pa : Std.U32) (a : Std.U32) (pc : Std.U32) (cc : Std.U32) (p : Std.U32) (d : Std.U32) (e1 : Std.U32) (py : Std.U32) (y : Std.U32) (pz : Std.U32) (z : Std.U32) (p1 : Std.U32) (d1 : Std.U32) (lhs : Std.U32) (rhs : Std.U32) (i : Std.Usize) (a1 : Array (Std.U32 × Std.U32) 0#usize) (s : Slice expr_ast.Node) (s1 : Slice scope_backend.Meta) (e2 : env.Environment) (c : synthetic.Context) (s2 : Slice expr_ast.Node) (s3 : Slice scope_backend.Meta) (e3 : env.Environment) (c1 : synthetic.Context) (s4 : Slice expr_ast.Node) (s5 : Slice scope_backend.Meta) (e4 : env.Environment) (c2 : synthetic.Context) (s6 : Slice expr_ast.Node) (s7 : Slice scope_backend.Meta) (e5 : env.Environment) (c3 : synthetic.Context) (s8 : Slice expr_ast.Node) (s9 : Slice scope_backend.Meta) (e6 : env.Environment) (c4 : synthetic.Context) (s10 : Slice expr_ast.Node) (s11 : Slice scope_backend.Meta) (e7 : env.Environment) (c5 : synthetic.Context) (s12 : Slice expr_ast.Node) (s13 : Slice scope_backend.Meta) (e8 : env.Environment) (c6 : synthetic.Context) (s14 : Slice expr_ast.Node) (s15 : Slice scope_backend.Meta) (e9 : env.Environment) (c7 : synthetic.Context) (s16 : Slice expr_ast.Node) (s17 : Slice scope_backend.Meta) (e10 : env.Environment) (c8 : synthetic.Context) (s18 : Slice expr_ast.Node) (s19 : Slice scope_backend.Meta) (e11 : env.Environment) (c9 : synthetic.Context) (s20 : Slice expr_ast.Node) (s21 : Slice scope_backend.Meta) (e12 : env.Environment) (c10 : synthetic.Context) (s22 : Slice expr_ast.Node) (s23 : Slice scope_backend.Meta) (e13 : env.Environment) (c11 : synthetic.Context) (s24 : Slice expr_ast.Node) (s25 : Slice scope_backend.Meta) (e14 : env.Environment) (c12 : synthetic.Context) (s26 : Slice expr_ast.Node) (s27 : Slice scope_backend.Meta) (e15 : env.Environment) (c13 : synthetic.Context) (s28 : Slice expr_ast.Node) (s29 : Slice scope_backend.Meta) (e16 : env.Environment) (c14 : synthetic.Context) (s30 : Slice expr_ast.Node) (s31 : Slice scope_backend.Meta) (e17 : env.Environment) (c15 : synthetic.Context) (s32 : Slice expr_ast.Node) (s33 : Slice scope_backend.Meta) (e18 : env.Environment) (c16 : synthetic.Context) (s34 : Slice expr_ast.Node) (s35 : Slice scope_backend.Meta) (e19 : env.Environment) (c17 : synthetic.Context) (s36 : Slice expr_ast.Node) (s37 : Slice scope_backend.Meta) (e20 : env.Environment) (c18 : synthetic.Context) (s38 : Slice expr_ast.Node) (s39 : Slice scope_backend.Meta) (e21 : env.Environment) (c19 : synthetic.Context) (s40 : Slice expr_ast.Node) (s41 : Slice scope_backend.Meta) (e22 : env.Environment) (c20 : synthetic.Context) (s42 : Slice expr_ast.Node) (s43 : Slice scope_backend.Meta) (e23 : env.Environment) (c21 : synthetic.Context) (res : _root_.Sum (Option Unit × native.Verifier) native.Verifier),
      native.Verifier.bits_function_schemas_loop self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s1 e2 c s2 s3 e3 c1 s4 s5 e4 c2 s6 s7 e5 c3 s8 s9 e6 c4 s10 s11 e7 c5 s12 s13 e8 c6 s14 s15 e9 c7 s16 s17 e10 c8 s18 s19 e11 c9 s20 s21 e12 c10 s22 s23 e13 c11 s24 s25 e14 c12 s26 s27 e15 c13 s28 s29 e16 c14 s30 s31 e17 c15 s32 s33 e18 c16 s34 s35 e19 c17 s36 s37 e20 c18 s38 s39 e21 c19 s40 s41 e22 c20 s42 s43 e23 c21 = Result.ok res → VS rows Δ self → Live self function → Live self boolean →
      LoopPost rows Δ self res := by
  partial_induct native.Verifier.bits_function_schemas_loop
  intro rec ih self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s1 e2 c s2 s3 e3 c1 s4 s5 e4 c2 s6 s7 e5 c3 s8 s9 e6 c4 s10 s11 e7 c5 s12 s13 e8 c6 s14 s15 e9 c7 s16 s17 e10 c8 s18 s19 e11 c9 s20 s21 e12 c10 s22 s23 e13 c11 s24 s25 e14 c12 s26 s27 e15 c13 s28 s29 e16 c14 s30 s31 e17 c15 s32 s33 e18 c16 s34 s35 e19 c17 s36 s37 e20 c18 s38 s39 e21 c19 s40 s41 e22 c20 s42 s43 e23 c21 res h hv h_function h_boolean
  have g0 := Step.refl hv
  try dsimp only at h
  vrun

theorem bits_function_schemas_loop {rows Δ} {self : native.Verifier} {b : native.Bits} {function : Std.U32} {values : Array Bool 4#usize} {f : native.Fix} {nat : Std.U32} {val : Std.U32} {boolean : Std.U32} {val1 : Std.U32} {pg : Std.U32} {g_ : Std.U32} {pu : Std.U32} {u : Std.U32} {pv : Std.U32} {v : Std.U32} {e : Std.U32} {pa : Std.U32} {a : Std.U32} {pc : Std.U32} {cc : Std.U32} {p : Std.U32} {d : Std.U32} {e1 : Std.U32} {py : Std.U32} {y : Std.U32} {pz : Std.U32} {z : Std.U32} {p1 : Std.U32} {d1 : Std.U32} {lhs : Std.U32} {rhs : Std.U32} {i : Std.Usize} {a1 : Array (Std.U32 × Std.U32) 0#usize} {s : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta} {e2 : env.Environment} {c : synthetic.Context} {s2 : Slice expr_ast.Node} {s3 : Slice scope_backend.Meta} {e3 : env.Environment} {c1 : synthetic.Context} {s4 : Slice expr_ast.Node} {s5 : Slice scope_backend.Meta} {e4 : env.Environment} {c2 : synthetic.Context} {s6 : Slice expr_ast.Node} {s7 : Slice scope_backend.Meta} {e5 : env.Environment} {c3 : synthetic.Context} {s8 : Slice expr_ast.Node} {s9 : Slice scope_backend.Meta} {e6 : env.Environment} {c4 : synthetic.Context} {s10 : Slice expr_ast.Node} {s11 : Slice scope_backend.Meta} {e7 : env.Environment} {c5 : synthetic.Context} {s12 : Slice expr_ast.Node} {s13 : Slice scope_backend.Meta} {e8 : env.Environment} {c6 : synthetic.Context} {s14 : Slice expr_ast.Node} {s15 : Slice scope_backend.Meta} {e9 : env.Environment} {c7 : synthetic.Context} {s16 : Slice expr_ast.Node} {s17 : Slice scope_backend.Meta} {e10 : env.Environment} {c8 : synthetic.Context} {s18 : Slice expr_ast.Node} {s19 : Slice scope_backend.Meta} {e11 : env.Environment} {c9 : synthetic.Context} {s20 : Slice expr_ast.Node} {s21 : Slice scope_backend.Meta} {e12 : env.Environment} {c10 : synthetic.Context} {s22 : Slice expr_ast.Node} {s23 : Slice scope_backend.Meta} {e13 : env.Environment} {c11 : synthetic.Context} {s24 : Slice expr_ast.Node} {s25 : Slice scope_backend.Meta} {e14 : env.Environment} {c12 : synthetic.Context} {s26 : Slice expr_ast.Node} {s27 : Slice scope_backend.Meta} {e15 : env.Environment} {c13 : synthetic.Context} {s28 : Slice expr_ast.Node} {s29 : Slice scope_backend.Meta} {e16 : env.Environment} {c14 : synthetic.Context} {s30 : Slice expr_ast.Node} {s31 : Slice scope_backend.Meta} {e17 : env.Environment} {c15 : synthetic.Context} {s32 : Slice expr_ast.Node} {s33 : Slice scope_backend.Meta} {e18 : env.Environment} {c16 : synthetic.Context} {s34 : Slice expr_ast.Node} {s35 : Slice scope_backend.Meta} {e19 : env.Environment} {c17 : synthetic.Context} {s36 : Slice expr_ast.Node} {s37 : Slice scope_backend.Meta} {e20 : env.Environment} {c18 : synthetic.Context} {s38 : Slice expr_ast.Node} {s39 : Slice scope_backend.Meta} {e21 : env.Environment} {c19 : synthetic.Context} {s40 : Slice expr_ast.Node} {s41 : Slice scope_backend.Meta} {e22 : env.Environment} {c20 : synthetic.Context} {s42 : Slice expr_ast.Node} {s43 : Slice scope_backend.Meta} {e23 : env.Environment} {c21 : synthetic.Context} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    (hv : VS rows Δ self) (call : native.Verifier.bits_function_schemas_loop self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s1 e2 c s2 s3 e3 c1 s4 s5 e4 c2 s6 s7 e5 c3 s8 s9 e6 c4 s10 s11 e7 c5 s12 s13 e8 c6 s14 s15 e9 c7 s16 s17 e10 c8 s18 s19 e11 c9 s20 s21 e12 c10 s22 s23 e13 c11 s24 s25 e14 c12 s26 s27 e15 c13 s28 s29 e16 c14 s30 s31 e17 c15 s32 s33 e18 c16 s34 s35 e19 c17 s36 s37 e20 c18 s38 s39 e21 c19 s40 s41 e22 c20 s42 s43 e23 c21 = Result.ok res)
    (hF : HoldsRefusalFrame rows := by assumption) (h_function : Live self function := by vlive) (h_boolean : Live self boolean := by vlive) :
    LoopPost rows Δ self res :=
  bits_function_schemas_loop_ind hF self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s1 e2 c s2 s3 e3 c1 s4 s5 e4 c2 s6 s7 e5 c3 s8 s9 e6 c4 s10 s11 e7 c5 s12 s13 e8 c6 s14 s15 e9 c7 s16 s17 e10 c8 s18 s19 e11 c9 s20 s21 e12 c10 s22 s23 e13 c11 s24 s25 e14 c12 s26 s27 e15 c13 s28 s29 e16 c14 s30 s31 e17 c15 s32 s33 e18 c16 s34 s35 e19 c17 s36 s37 e20 c18 s38 s39 e21 c19 s40 s41 e22 c20 s42 s43 e23 c21 res call hv h_function h_boolean

theorem decides_bool_loop0_loop0_ind {rows Δ} {b : Std.U32} (hF : HoldsRefusalFrame rows) :
    ∀ (self : native.Verifier) (i : Std.I32) (res : _root_.Sum (Option Unit × native.Verifier) native.Verifier),
      native.Verifier.decides_bool_loop0_loop0 self b i = Result.ok res → VS rows Δ self → Live self b →
      LoopPost rows Δ self res := by
  partial_induct native.Verifier.decides_bool_loop0_loop0
  intro rec ih self i res h hv h_b
  have g0 := Step.refl hv
  try dsimp only at h
  vrun

theorem decides_bool_loop0_loop0 {rows Δ} {self : native.Verifier} {b : Std.U32} {i : Std.I32} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    (hv : VS rows Δ self) (call : native.Verifier.decides_bool_loop0_loop0 self b i = Result.ok res)
    (hF : HoldsRefusalFrame rows := by assumption) (h_b : Live self b := by vlive) :
    LoopPost rows Δ self res :=
  decides_bool_loop0_loop0_ind hF self i res call hv h_b

theorem decides_bool_loop0_ind {rows Δ} (hF : HoldsRefusalFrame rows) :
    ∀ (self : native.Verifier) (l : native.Logic) (eq : Std.U32) (dec_eq_bool : Std.U32) (prop : Std.U32) (b : Std.U32) (b1 : Std.U32) (i : Std.I32) (s : Slice expr_ast.Node) (s1 : Slice scope_backend.Meta) (e : env.Environment) (c : synthetic.Context) (res : _root_.Sum (Option Unit × native.Verifier) native.Verifier),
      native.Verifier.decides_bool_loop0 self l eq dec_eq_bool prop b b1 i s s1 e c = Result.ok res → VS rows Δ self → Live self prop → Live self b1 →
      LoopPost rows Δ self res := by
  partial_induct native.Verifier.decides_bool_loop0
  intro rec ih self l eq dec_eq_bool prop b b1 i s s1 e c res h hv h_prop h_b1
  have g0 := Step.refl hv
  try dsimp only at h
  vrun

theorem decides_bool_loop0 {rows Δ} {self : native.Verifier} {l : native.Logic} {eq : Std.U32} {dec_eq_bool : Std.U32} {prop : Std.U32} {b : Std.U32} {b1 : Std.U32} {i : Std.I32} {s : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta} {e : env.Environment} {c : synthetic.Context} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    (hv : VS rows Δ self) (call : native.Verifier.decides_bool_loop0 self l eq dec_eq_bool prop b b1 i s s1 e c = Result.ok res)
    (hF : HoldsRefusalFrame rows := by assumption) (h_prop : Live self prop := by vlive) (h_b1 : Live self b1 := by vlive) :
    LoopPost rows Δ self res :=
  decides_bool_loop0_ind hF self l eq dec_eq_bool prop b b1 i s s1 e c res call hv h_prop h_b1

theorem dite_schemas_loop_ind {rows Δ} {l : native.Logic} {nat : Std.U32} {prop : Std.U32} (hF : HoldsRefusalFrame rows) :
    ∀ (self : native.Verifier) (i : Std.I32) (res : _root_.Sum (Option Unit × native.Verifier) native.Verifier),
      native.Verifier.dite_schemas_loop self l nat prop i = Result.ok res → VS rows Δ self → Live self nat → Live self prop →
      LoopPost rows Δ self res := by
  partial_induct native.Verifier.dite_schemas_loop
  intro rec ih self i res h hv h_nat h_prop
  have g0 := Step.refl hv
  try dsimp only at h
  vrun

theorem dite_schemas_loop {rows Δ} {self : native.Verifier} {l : native.Logic} {nat : Std.U32} {prop : Std.U32} {i : Std.I32} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    (hv : VS rows Δ self) (call : native.Verifier.dite_schemas_loop self l nat prop i = Result.ok res)
    (hF : HoldsRefusalFrame rows := by assumption) (h_nat : Live self nat := by vlive) (h_prop : Live self prop := by vlive) :
    LoopPost rows Δ self res :=
  dite_schemas_loop_ind hF self i res call hv h_nat h_prop

end Layered.Check.VF
