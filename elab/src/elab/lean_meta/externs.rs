//! The externs the meta layer implements, in one table of [`lean_rt::externs::Extern`] rows: Lean's runtime and
//! kernel functions on terms, metavariables and the environment that the engine provides. They are registered from
//! here only, as the host's functions.
use super::{MetaHost, boundary, env};
use crate::core::Core;
use lean_rt::externs::{Extern, Model, e};
use lean_rt::interp::{Own, Rt};

/// The meta layer's externs, by Lean constant.
pub fn table<C: Core>() -> Vec<Extern<MetaHost<C>>> {
    use Model::*;
    use Own::Borrow as B;
    vec![
        e("lean_expr_abstract", "Lean.Expr.abstract", Opaque, boundary::abstract_::<C>, B),
        e("lean_expr_abstract_range", "Lean.Expr.abstractRange", Opaque, boundary::abstract_range::<C>, B),
        e("lean_expr_data", "Lean.Expr.data", Definition, boundary::e_data::<C>, B),
        e("lean_expr_dbg_to_string", "Lean.Expr.dbgToString", Opaque, boundary::dbg_to_string::<C>, B),
        e("lean_expr_equal", "Lean.Expr.equal", Opaque, boundary::equal::<C>, B),
        e("lean_expr_eqv", "Lean.Expr.eqv", Opaque, boundary::eqv::<C>, B),
        e("lean_find_ext_expr", "Lean.Expr.findExtImpl?", Opaque, boundary::find_ext::<C>, B),
        e("lean_find_expr", "Lean.Expr.findImpl?", Opaque, boundary::find::<C>, B),
        e("lean_expr_has_loose_bvar", "Lean.Expr.hasLooseBVar", Opaque, boundary::has_loose_bvar::<C>, B),
        e("lean_expr_instantiate", "Lean.Expr.instantiate", Opaque, boundary::instantiate::<C>, B),
        e("lean_expr_instantiate1", "Lean.Expr.instantiate1", Opaque, boundary::instantiate1::<C>, B),
        e("lean_expr_instantiate_range", "Lean.Expr.instantiateRange", Opaque, boundary::instantiate_range::<C>, B),
        e("lean_expr_instantiate_rev", "Lean.Expr.instantiateRev", Opaque, boundary::instantiate_rev::<C>, B),
        e("lean_expr_instantiate_rev_range", "Lean.Expr.instantiateRevRange", Opaque, boundary::instantiate_rev_range::<C>, B),
        e("lean_expr_lift_loose_bvars", "Lean.Expr.liftLooseBVars", Opaque, boundary::lift_loose::<C>, B),
        e("lean_expr_lower_loose_bvars", "Lean.Expr.lowerLooseBVars", Opaque, boundary::lower_loose::<C>, B),
        e("lean_expr_lt", "Lean.Expr.lt", Opaque, boundary::expr_lt::<C>, B),
        e("lean_expr_mk_app_data", "Lean.Expr.mkAppData", Opaque, boundary::mk_app_data::<C>, B),
        e("lean_expr_mk_data", "Lean.Expr.mkData", Opaque, boundary::mk_data::<C>, B),
        e("lean_expr_quick_lt", "Lean.Expr.quickLt", Opaque, boundary::expr_quick_lt::<C>, B),
        e("lean_replace_expr", "Lean.Expr.replaceImpl", Opaque, boundary::replace::<C>, B),
        e("lean_kernel_check", "Lean.Kernel.check", Opaque, env::kernel_check::<C>, B),
        e("lean_level_eq", "Lean.Level.beq", Opaque, boundary::level_beq::<C>, B),
        e("lean_level_mk_data", "Lean.Level.mkData", Opaque, boundary::level_mk_data::<C>, B),
        e("lean_infer_type", "Lean.Meta.inferType", Opaque, boundary::infer_type::<C>, B),
        e("lean_is_expr_def_eq", "Lean.Meta.isExprDefEqAux", Opaque, boundary::is_def_eq::<C>, B),
        e("lean_is_level_def_eq", "Lean.Meta.isLevelDefEqAux", Opaque, boundary::is_level_def_eq::<C>, B),
        e("lean_synth_pending", "Lean.Meta.synthPending", Opaque, boundary::synth_pending::<C>, B),
        e("lean_whnf", "Lean.Meta.whnf", Opaque, boundary::whnf::<C>, B),
        e("lean_instantiate_expr_mvars", "Lean.instantiateExprMVarsImp", Opaque, boundary::instantiate_mvars::<C>, B),
        e("lean_instantiate_level_mvars", "Lean.instantiateLevelMVarsImp", Opaque, boundary::instantiate_lmvars::<C>, B),
        e("lean_eval_check_meta", "_private.Lean.Environment.0.Lean.Environment.evalCheckMeta", Opaque, env::eval_check_meta::<C>, B),
        e("lean_eval_const", "_private.Lean.Environment.0.Lean.Environment.evalConstCore", Opaque, env::eval_const::<C>, B),
        e("lean_run_mod_init_core", "_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore", Opaque, env::run_mod_init_core::<C>, B),
        e("lean_run_init", "Lean.runInit", Opaque, env::run_init::<C>, B),
    ]
}

/// Register the meta layer's externs as the host's replacements of Lean's.
pub fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    for x in table::<C>() {
        rt.over(x.lean, x.imp, x.own);
    }
}
