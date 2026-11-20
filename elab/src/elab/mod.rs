//! The term elaborator: Lean's `TermElabM` on the engine.
pub mod ac;
pub mod app;
mod app_builder;
pub mod cbv;
pub mod axiom_example;
#[cfg(test)]
mod synth_tests;

mod auto_param;
pub mod binders;
pub mod builtin_term;
mod coinductive;
pub mod command;
pub mod constructions;
mod cases_on_same_ctor;
mod computed_fields;
mod config_eval;
mod core_macros;
mod inductive;
pub mod congr;
pub mod congr_simp;
pub mod conv;
pub mod decl;
pub mod deriving;
mod deriving_stx;
pub mod do_elab;
pub mod dep_rw;
pub mod elim;
pub mod eqn_proofs;
mod match_cond_eq;
pub mod ext;
pub mod ext_attr;
pub mod goal;
pub mod grind_attr;
pub mod hygiene;
pub mod induction;
mod ind_pred_below;
pub mod initialize;
pub mod info_tree;
pub mod injective;
pub mod instances;
pub mod match_elab;
pub mod matcher;
pub mod solve_overlap;
pub mod pattern_vars;
pub mod meta_cases;
pub mod method_specs;
pub mod native_macros;
pub mod norm_cast;
pub mod norm_cast_attr;
pub mod kinds;
pub mod lean_meta;
pub(crate) mod log;
pub mod let_rec;
pub mod mutual_def;
mod mvar_errors;
pub mod notation;
pub mod omega;
pub mod omega_tac;
pub mod predef;
pub mod rcases;
pub mod resolve;
pub mod simp;
pub mod simp_arith;
pub mod simp_args;
pub mod simp_attr;
pub mod simp_lit;
pub mod simp_stats;
pub mod size_of;
pub mod split;
pub mod split_match;
pub mod structinst;
pub mod sym;
pub mod syntax_cmds;
pub mod tactic;
pub mod tactic_basic;
pub mod unsafe_partial;
mod wrap_instance;
mod stx_tmpl;

use crate::core::Core;
use crate::expr::{E, Expr, BI};
use crate::level::Level;
use crate::meta::{Ctx, Ex, MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use kinds::Kinds;
use rustc_hash::FxHashSet;

#[derive(Clone, Debug)]
pub enum OpenDecl {
    Simple(Name, Vec<Name>),
    Explicit(Name, Name),
}

/// The scope a declaration is elaborated in (namespaces, `open`s, `variable`s, `universe`s).
#[derive(Clone, Debug, Default)]
pub struct Scope {
    pub ns: Name,
    pub opens: Vec<OpenDecl>,
    pub univs: Vec<Name>,
    pub includes: Vec<Name>,
    pub omits: Vec<Name>,
    /// `omit [T]`: instance variables among the first `n` whose type is `T` (type, `n`).
    pub omit_types: Vec<(Syntax, usize)>,
    /// Namespaces whose scoped entries are active.
    pub active: Vec<Name>,
    /// Local instances with their priorities, in the order they were added.
    pub local_instances: Vec<(Name, u32)>,
    pub erased_instances: Vec<Name>,
    /// `attribute [-simp]` declarations.
    pub erased_simp: Vec<Name>,
    /// The innermost scope that delimits local simp entries.
    pub simp_depth: usize,
    pub local_red: Vec<(Name, crate::info::Red)>,
    /// The module's `local` native macros (`syntax_cmds::native_macro`), by declaration order.
    pub local_macros: Vec<(u64, std::rc::Rc<syntax_cmds::native_macro::NativeMacro>)>,
    /// Default body exposure from an enclosing `@[expose] section`.
    pub expose: bool,
    /// An enclosing `meta section` (Lean's `Scope.isMeta`).
    pub meta: bool,
    /// An enclosing `noncomputable section` (Lean's `Scope.isNoncomputable`).
    pub noncomputable: bool,
    /// An enclosing `public section` (Lean's `Scope.isPublic`): in a `module` file, its declarations are public.
    pub public: bool,
    /// The `variable` binders as Lean keeps them (`Scope.varDecls`, after `replaceBinderAnnotation`).
    pub var_decls: Vec<Syntax>,
    /// One unique name per identifier of `var_decls` (`Scope.varUIds`).
    pub var_uids: Vec<Name>,
    /// The `variable`s in scope, from `var_decls` and `var_uids`.
    pub vars: Vec<decl::Var>,
    /// The `set_option`s in force, in order, over the project's options (Lean's `Scope.opts`).
    pub options: lean_meta::ScopeOptions,
}

/// The pending synthetic metavariables, oldest first, and their kinds: persistent, so that saving
/// the elaboration state is cheap (Lean's `pendingMVars` and `syntheticMVars`).
/// The local attribute entries of a scope (Lean's local entries of scoped environment extensions).
#[derive(Default)]
pub struct LocalAttrs {
    instances: Vec<(Name, u32)>,
    erased_instances: Vec<Name>,
    erased_simp: Vec<Name>,
    red: Vec<(Name, crate::info::Red)>,
}

impl Scope {
    fn local_attrs_len(&self) -> [usize; 4] {
        [self.local_instances.len(), self.erased_instances.len(), self.erased_simp.len(), self.local_red.len()]
    }
    /// The local attribute entries added since the lengths `local_attrs_len` gave.
    fn local_attrs_since(&self, [a, b, c, d]: [usize; 4]) -> LocalAttrs {
        LocalAttrs {
            instances: self.local_instances[a..].to_vec(),
            erased_instances: self.erased_instances[b..].to_vec(),
            erased_simp: self.erased_simp[c..].to_vec(),
            red: self.local_red[d..].to_vec(),
        }
    }
    fn add_local_attrs(&mut self, l: LocalAttrs) {
        self.local_instances.extend(l.instances);
        self.erased_instances.extend(l.erased_instances);
        self.erased_simp.extend(l.erased_simp);
        self.local_red.extend(l.red);
    }
}

pub type Pending = im::Vector<u32>;
pub type Synth = im::HashMap<u32, SynthKind, std::hash::BuildHasherDefault<rustc_hash::FxHasher>>;

/// How to report a postponed coercion in the final metavariable context.
#[derive(Clone)]
pub enum CoeError {
    Term { function: Option<Expr> },
    FromLean(lean_rt::obj::Obj),
}

impl std::fmt::Debug for CoeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Term { function } => f.debug_tuple("Term").field(function).finish(),
            Self::FromLean(_) => f.write_str("Term.reportStuckSyntheticMVar"),
        }
    }
}

#[derive(Clone, Debug)]
pub enum SynthKind {
    TypeClass { reference: Syntax, note: Option<crate::meta::InstanceNote> },
    Coe { e: Expr, expected: Expr, reference: Syntax, error: CoeError },
    Postponed { stx: Syntax, lctx: Ctx, context: std::rc::Rc<PostponedContext> },
    /// A `by` block (Lean's `tacticCode`), the local context it was written in and the declaration it belongs to
    /// (Lean's `SavedContext`, whose `declName?` `decl_name%` reads); `delay_on_mvars`: it runs only once its goal has
    /// no unassigned metavariables.
    Tactic { stx: Syntax, lctx: Ctx, decl_name: Name, fixed_scope: do_elab::FixedScope, delay_on_mvars: bool },
}

/// The lexical context of a term resumed by synthetic metavariable synthesis.
#[derive(Debug)]
pub struct PostponedContext {
    fixed_scope: do_elab::FixedScope,
    scope: Scope,
    options: crate::meta::Opts,
    decl_name: Name,
    level_names: Vec<Name>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Postpone {
    Yes,
    No,
    Partial,
}

/// `useImplicitLambda`'s outcome, with the elaborated lambda when it applied.
enum ImplicitLambda {
    No,
    Done(Expr),
    Postpone,
}

/// The context an attribute is applied in: whether it is a declaration's own (its name generator, else the
/// command's) and whether elaboration exports, which an attribute Lean applies after compilation runs in again.
#[derive(Clone)]
pub struct AttrCtx {
    pub decl_attrs: bool,
    pub aux_name_base: Name,
    pub aux_name_idx: usize,
    pub aux_name_parents: Vec<usize>,
}

pub struct Elab<C: Core> {
    /// The lifetime of native term and local-context indices, advanced by `reset`.
    reset_generation: u64,
    pub m: C,
    reference: Syntax,
    messages: log::MessageLog,
    module_messages: Vec<String>,
    pub k: Kinds,
    pub scope: Scope,
    /// Command-line options used to import the environment.
    pub project_options: Vec<(String, String)>,
    /// The namespaces this file's `namespace` and `section` commands registered.
    pub file_namespaces: rustc_hash::FxHashSet<Name>,
    /// The namespaces the current command registered that importers do not know yet.
    pub new_namespaces: Vec<Name>,
    /// The elaboration data records the current command made, for importers (`TermElab.lean meta`'s kinds).
    pub new_entries: Vec<crate::record::Record>,
    /// Whether commands come from a file being built (`new_file`), rather than a corpus preamble's replay, whose
    /// effects are already in the snapshot.
    pub in_file: bool,
    /// The subobject fields of the structure being elaborated (`toP`, `P`), in `extends` order.
    pub struct_subobjects: Vec<(Name, Name)>,
    struct_parents: Vec<inductive::StructureParent>,
    /// The default values of the structure being elaborated, by field (`addDefaults`): over the fields' locals
    /// while its constructor is elaborated, then closed over its parameters.
    pub struct_defaults: Vec<(Name, Expr)>,
    /// Inherited default values selected by the structure's resolution order, abstracted as `struct_defaults`.
    pub struct_inherited_defaults: Vec<(Name, Expr)>,
    /// Tactic defaults for all constructor fields after resolving overrides and inheritance.
    struct_resolved_tactics: rustc_hash::FxHashMap<Name, Name>,
    /// The auto-param tactics of the structure being elaborated, by field: their `S.x._autoParam` constants.
    pub struct_auto_params: Vec<(Name, Name)>,
    /// The fields of the structure being elaborated declared `protected`.
    pub struct_protected: Vec<Name>,
    /// Parameter binder info overrides on projections of the structure being elaborated (`elabParamInfoUpdatesForField`),
    /// keyed by field name, each entry `(param_index, new_bi)`.
    pub struct_param_overrides: Vec<(Name, Vec<(usize, BI)>)>,
    /// The fields of the structure being elaborated declared `private`.
    struct_private: Vec<Name>,
    /// The short name of the declaration being elaborated (Lean's `shortDeclName`), for recursive calls.
    pub decl_short: Name,
    /// Lean's `auxDeclToFullName`: the locals standing for definitions being defined, with their full names.
    pub aux_rec_decls: Vec<(u32, Name)>,
    /// Equation generation locally disables tactic hygiene for its binder names.
    suppress_tactic_hygiene: bool,
    /// The index of the command's declaration name generator (`auxDeclNGen` outside declarations, prefix
    /// `_private.M.0`), which carries over from command to command.
    pub command_aux_name_idx: usize,
    /// The enclosing scopes, outermost first.
    pub scopes: Vec<command::OuterScope>,
    /// Changes whenever `scopes` does (a scope pushed or popped, Lean's scopes taken up).
    pub scope_generation: u64,
    /// The effects of the commands since `take_effects`.
    pub effects: command::CommandEffects,
    /// The parser state the current command was parsed in, for the syntax commands and quotations.
    /// The macro scope the command being elaborated runs under (`elabCommand`'s `withFreshMacroScope`), which its
    /// quotations take.
    pub command_scope: u64,
    pub parser_view: Option<syntax_cmds::elab_host::ParserView>,
    /// The file build's parser frontend for the running command: applies parser effects at once and refreshes
    /// `parser_view` (a command Lean code has the engine elaborate changes the parser state as it returns, as
    /// `elabCommand` does).
    pub parser_frontend: Option<Box<dyn FnMut(Vec<command::ParserEffect>) -> Result<(), String>>>,
    /// Lean's `sectionFVars`: the section variables' unique names (`varUIds`) with their locals in the declaration.
    pub section_fvars: Vec<(Name, Expr)>,
    /// Lean's `letRecsToLift`: the `let rec` blocks registered, in registration order.
    pub let_recs_to_lift: Vec<Vec<let_rec::LetRecToLift>>,
    /// Lean's `defHeightOverrideExt`: the heights `getMaxHeight` takes for the structural `_f` helpers, abbreviations.
    pub height_overrides: rustc_hash::FxHashMap<Name, u32>,
    /// The height of the declaration being elaborated once its definition is made, before the command adds it.
    pub target_height: Option<(Name, u32)>,
    pub pending: Pending,
    pub synth: Synth,
    /// Universe names usable in the declaration, in order.
    /// Universe names of the declaration, oldest first (Lean keeps them newest first).
    pub level_names: Vec<Name>,
    /// Parameters made from level metavariables of the final declaration.
    pub extra_level_names: Vec<Name>,
    pub next_param_idx: u32,
    mvar_errors: mvar_errors::MVarErrors,
    pub may_postpone: bool,
    pub(super) err_to_sorry: bool,
    pub(super) tactic_recover: bool,
    /// Elaborate recursor applications using the expected motive (Lean's `heedElabAsElim`).
    pub heed_elab_as_elim: bool,
    /// Global simp lemmas, with the arguments left out, whose left side did not unify with a metavariable-free
    /// term in this declaration: unification at reducible transparency fails again on the same term.
    pub simp_unify_failed: rustc_hash::FxHashSet<(Name, u32, Expr)>,
    /// The version of the reducibility statuses `simp_unify_failed` and `simp_param_deps` hold results for.
    pub simp_red: u64,
    /// Simp's parameter information of metavariable-free functions, by function, number of arguments and
    /// transparency (as Lean's `getFunInfo` cache).
    pub simp_param_deps: rustc_hash::FxHashMap<(Expr, usize, crate::meta::Transparency), std::rc::Rc<Vec<simp::ParamDeps>>>,
    /// Whether the last simp theorem tried failed at unifying its left side.
    pub simp_last_unify_failed: bool,
    /// The simp theorems a constant gives (by constant and direction), with their keys, shared across
    /// declarations under the record of what the declaration that made them looked up (see `Core::shared_end`).
    pub simp_const_thms: rustc_hash::FxHashMap<(Name, bool), (std::rc::Rc<Vec<simp::ConstThm>>, crate::meta::Found)>,
    /// The simp theorems of constants this declaration made that cannot be shared with later ones (they read the
    /// hidden target or an auxiliary declaration of its own).
    pub simp_const_thms_decl: rustc_hash::FxHashMap<(Name, bool), std::rc::Rc<Vec<simp::ConstThm>>>,
    /// Local theorem indexes made of lists of declarations (`add_local_thms`).
    pub simp_local_blocks: rustc_hash::FxHashMap<Vec<(Name, bool, bool, u32)>, simp::LocalBlock>,
    /// The constants Lean has not enabled realizations for (`enableRealizationsForConst`) when it applies an
    /// attribute this elaborator runs as a command of its own after the one that makes it, by the declaration the
    /// attribute applies to: an inductive command's constants while its `sizeOf_spec` theorems get `grind =`.
    pub realizations_off: rustc_hash::FxHashMap<Name, std::rc::Rc<Vec<Name>>>,
    /// Whether the synthesis step runs tactic blocks.
    run_tactics: bool,
    /// Inside a realization under `Elab.async`, where an `addDecl` forks the declaration name generator once more
    /// than in a declaration's own elaboration.
    pub(crate) realizing_async: bool,
    pub trace_simp: bool,
    /// `Rewrite.Config.transparency` of the running rewrite: reducible, default for `erw`.
    pub rw_transparency: crate::meta::Transparency,
    /// `Rewrite.Config.occs` of the running rewrite: all occurrences, or the given ones (`nth_rw`).
    pub rw_occs: tactic::Occs,
    /// omega's rendered head constant names, for this declaration.
    pub omega_heads: rustc_hash::FxHashMap<Name, std::rc::Rc<str>>,
    pub trace_omega: bool,
    pub module: Name,
    /// Errors raised while resuming postponed problems with `postponeOnError` off.
    pub errors: Vec<String>,
    pub trace: bool,
    pub depth: usize,
    /// Nesting of the native combinators that drop a failure's message (`first`'s alternatives before the last,
    /// `try`, `any_goals`, termination-proof probes): an unsolved-goals failure under them skips rendering its goals,
    /// as Lean's lazy message data would.
    pub discarding_errors: u32,
    /// Terms embedded in syntax by `leap.exprStx` nodes.
    pub expr_stx: Vec<Expr>,
    /// The info trees of the command being elaborated.
    pub info: info_tree::State,
    /// How many Lean callers have the native elaborator elaborate a command (`elabCommand`), which read its info
    /// trees: without one, no code reads a declaration's trees once it ends.
    pub info_readers: u32,
    /// The elaborators `elabToSyntax%` nodes stand for (Lean's `fixedTermElabs`).
    fixed_elabs: Vec<do_elab::FixedElab<C>>,
    fixed_elab_base: usize,
    fixed_scope: do_elab::FixedScope,
    /// Inside `withAutoBoundImplicit` with `autoImplicit` on: the implicit locals bound so far.
    pub auto_bound: Option<Vec<Expr>>,
    /// Inside `withAutoBoundImplicit`: the errors of the unknown identifiers this pass elaborated as
    /// `sorry` (Lean's `errToSorry`), which a local bound when the pass restarts may resolve.
    pub auto_bound_sorries: Vec<String>,
    /// The error of the last unknown dotted identifier whose first component may be bound implicitly.
    pub unknown_dotted: Option<String>,
    /// The auxiliary declarations the current declaration's elaboration added, in order.
    pub aux_decls: Vec<decl::AuxDecl>,
    /// The definitions Lean's elaboration compiles, a group per `compileDecl` with whether it is in a `noncomputable
    /// section`, in order, until the command's constants are added.
    pub compile_queue: Vec<(Vec<Name>, bool)>,
    /// The declaration's `afterCompilation` attributes, in source order.
    pub after_compile: Vec<(Name, crate::syntax::Syntax, AttrCtx)>,
    /// The declarations given an inline attribute (the kind as `InlineAttributeKind` numbers them), set before the
    /// command's definitions are compiled: by an attribute application (`true`) or Lean's `setInlineAttribute`.
    pub inline_marks: Vec<(Name, u8, bool)>,
    /// The declarations the command gave `@[extern]` (Lean's `isExtern`).
    pub extern_decls: rustc_hash::FxHashSet<Name>,
    /// The declarations Lean's elaboration gives an implementation (`setImplementedBy`), set before the command's
    /// definitions are compiled.
    pub implemented_by: Vec<(Name, Name)>,
    /// The parser entries Lean's parser extension takes up once the command's definitions are compiled.
    pub after_compile_parsers: Vec<(crate::parse::state::Entry, crate::parse::module::Kind)>,
    /// The module's declarations marked `meta` (Lean's `markMeta`).
    pub marked_meta: rustc_hash::FxHashSet<Name>,
    /// The build's modules whose code a module of the build runs at compile time (a `meta import` reaches them):
    /// compiled as they are declared, the others' compilation postponed.
    pub compiled_at_once: rustc_hash::FxHashSet<Name>,
    /// The entries their matcher, sparse-case and reducibility registrations replaced, restored at `reset`.
    aux_restore: Vec<decl::AuxRestore>,
    /// The matchers and sparse `casesOn`s the module made before the current declaration (Lean's module-local
    /// `matcherExt` and `sparseCasesOnCacheExt`), from the corpus line.
    pub module_matchers: Vec<matcher::ModuleMatcher>,
    /// The equation theorems registered for their definitions by `getEqnsFor?` in the module's environment, each
    /// with its definition (Lean's `eqnsExt` `mapInv`, not exported).
    pub(in crate::elab) eqn_thm_owner: im::HashMap<Name, Name>,
    /// The module's global and scoped (with their namespace) native macros, by declaration order.
    pub(in crate::elab) module_macros: Vec<(u64, Option<Name>, std::rc::Rc<syntax_cmds::native_macro::NativeMacro>)>,
    /// The declaration order of the module's native macros.
    pub(in crate::elab) macro_seq: u64,
    /// The auxiliary lemmas the module made before the current declaration (Lean's module-local `auxLemmasExt`),
    /// from the corpus line, then the current declaration's.
    pub module_aux_lemmas: Vec<AuxLemma>,
    /// The structural and well-founded recursive definitions the file made (Lean's `Structural.eqnInfoExt` and
    /// `WF.eqnInfoExt`), under each function of their clique.
    pub(in crate::elab) rec_eqn_infos: rustc_hash::FxHashMap<Name, std::rc::Rc<predef::fun_ind::RecEqnInfo>>,
    /// The fresh names Lean's `mkAppM` would have drawn in the engine's application builder (`app_builder.rs`).
    pub(in crate::elab) app_builder_fresh: u64,
    /// The fixpoint information of the functions defined by `partial_fixpoint` and its lattice variants
    /// (`PartialFixpoint.eqnInfoExt`).
    pub(in crate::elab) pf_eqn_infos: rustc_hash::FxHashMap<Name, std::rc::Rc<predef::partial_fixpoint::EqnInfo>>,
    /// The argument correspondences of native functional principles.
    pub(in crate::elab) fun_ind_infos: rustc_hash::FxHashMap<Name, predef::fun_ind::FunIndInfo>,
    /// The declaration being elaborated, which auxiliary declarations are named after (Lean's `declName?`).
    pub decl_name: Name,
    /// The declaration auxiliary declarations are named after (Lean's `declName?` and the name generator's prefix,
    /// set by `withDeclName`/`withDeclNameForAuxNaming` while a helper's parts elaborate).
    pub aux_name_base: Name,
    /// The next index of Lean's declaration name generator for `aux_name_base` (`DeclNameGenerator.idx`).
    pub aux_name_idx: usize,
    /// The declaration name generator's branch indices (Lean's `parentIdxs`), outermost first.
    pub aux_name_parents: Vec<usize>,
    /// Whether the attributes applied are the declaration's own, applied in its elaboration (Lean's
    /// `applyAttributesAt` under `withDeclName`): Lean code they run names its auxiliary declarations with the
    /// declaration's name generator.
    pub decl_attrs: bool,
    /// The constants added on a branch of their own (realizations, an asynchronous theorem and its
    /// auxiliaries), whose name prefixes do not become namespaces: the branch's namespace registrations are not kept.
    pub(in crate::elab) branch_decls: rustc_hash::FxHashSet<Name>,
    /// The module's realizations made on an asynchronous proof's branch only: a later declaration's branch lacks them,
    /// and its `realizeConst` realizes them again.
    pub(in crate::elab) async_realized: rustc_hash::FxHashSet<Name>,
    /// Realizations an asynchronous proof made that stay on its branch (not reserved names): the module's
    /// environment does not contain them, so map-declaration extensions export no entry of theirs.
    pub(in crate::elab) branch_only_realized: rustc_hash::FxHashSet<Name>,
    equation_views: predef::EquationViews,
    /// The realizations on the current declaration's branch.
    pub(in crate::elab) branch_realized: rustc_hash::FxHashSet<Name>,
    /// Realization marks changed since the declaration began, for restoring failed branches.
    pub(in crate::elab) realized_undo: Vec<(Name, bool, bool)>,
    /// Elaboration is on an asynchronous proof or realization branch; escaped realizations use global lookup.
    pub async_branch: bool,
    /// An asynchronous theorem proof exports reserved realizations through their original constant info.
    pub async_proof: bool,
    /// Inside an `example`, whose environment changes Lean discards (`withoutModifyingEnv`).
    pub in_example: bool,
    /// Whether the declaration's module is a `module` file (Lean's `env.header.isModule`).
    pub module_file: bool,
    /// The matcher `mk_matcher` closed, added once its info is known.
    pending_matcher: Option<(decl::AuxDecl, Option<crate::info::Red>)>,
    /// Elaborating a `match` pattern (Lean's `inPattern`): holes and `?x` make fresh natural metavariables.
    pub in_pattern: bool,
    /// Lean's `holesAsSyntheticOpaque` (set by `refine'`): `_` outside patterns makes a synthetic opaque metavariable.
    pub holes_as_synthetic_opaque: bool,
    /// Lean's `ignoreTCFailures` (Lean code's `elabPattern`): a failed instance search leaves its metavariable.
    pub ignore_tc_failures: bool,
    /// Set by `elab_patterns` when a pattern's type mismatch can be repaired by matching on an index of its
    /// discriminant's type (Lean's `PatternElabException`): the pattern's position and the path to the index.
    pub(in crate::elab) pattern_refinement: Option<(usize, Vec<usize>)>,
    /// The instances of the run with `@[method_specs]`.
    pub(in crate::elab) method_specs: rustc_hash::FxHashMap<Name, method_specs::MethodSpecsAttr>,
}


impl<C: Core> Elab<C> {
    /// `withNewMCtxDepth`: nested assignments and postponed universe constraints are local
    /// to the computation. Returned terms must have their local metavariables instantiated.
    fn with_new_mctx_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let scope = self.m.enter_depth_scope();
        let r = f(self);
        self.m.exit_depth_scope(scope);
        r
    }

    /// Lean's `env.isExporting`, which the engine's environment view follows (`Meta::exporting`).
    pub fn exporting(&self) -> bool {
        self.m.exporting()
    }
    /// Whether `a` is an attribute instance of the attribute named `n`: its name the first token of the attribute,
    /// an identifier's with its macro scopes erased (as Lean's `getAttrName` reads quotation-made attributes).
    pub(crate) fn attr_named(&self, a: &Syntax, n: &str) -> bool {
        fn first_leaf(s: &Syntax) -> Option<Syntax> {
            if s.is_ident() || s.atom_val().is_some_and(|v| !v.is_empty()) {
                return Some(s.clone());
            }
            s.args().iter().find_map(first_leaf)
        }
        if a.kind() != self.k.attr_instance {
            return false;
        }
        match first_leaf(&a.arg(1)) {
            Some(t) => match t.ident_name() {
                Some(x) => {
                    let names = &self.m.st_ref().names;
                    names.display(names.erase_macro_scopes(x)) == n
                }
                None => t.head_token(&self.m.st_ref().names) == n,
            },
            None => false,
        }
    }
    pub fn set_exporting(&mut self, exporting: bool) {
        self.m.set_exporting(exporting);
    }
    /// `withExporting`'s swap: the flag set to `exporting`, the old one returned.
    pub fn replace_exporting(&mut self, exporting: bool) -> bool {
        let old = self.exporting();
        self.set_exporting(exporting);
        old
    }

    fn with_exporting<T>(&mut self, exporting: bool, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if !self.module_file || self.exporting() == exporting {
            return f(self);
        }
        let saved = self.replace_exporting(exporting);
        let result = f(self);
        self.set_exporting(saved);
        result
    }

    pub fn new(mut m: C) -> Self {
        let k = Kinds::new(&mut m.st().names);
        Self::with_kinds(m, k)
    }

    /// An elaborator on `m` with the syntax kinds `k`, interned in `m`'s name table.
    pub fn with_kinds(m: C, k: Kinds) -> Self {
        Elab {
            reset_generation: 0,
            m,
            reference: Syntax::missing(),
            messages: Default::default(),
            module_messages: Vec::new(),
            k,
            scope: Scope::default(),
            project_options: Vec::new(),
            scopes: Vec::new(),
            scope_generation: 0,
            file_namespaces: rustc_hash::FxHashSet::default(),
            new_namespaces: Vec::new(),
            new_entries: Vec::new(),
            in_file: false,
            struct_subobjects: Vec::new(),
            struct_parents: Vec::new(),
            struct_defaults: Vec::new(),
            struct_inherited_defaults: Vec::new(),
            struct_resolved_tactics: Default::default(),
            struct_auto_params: Vec::new(),
            struct_protected: Vec::new(),
            struct_param_overrides: Vec::new(),
            struct_private: Vec::new(),
            decl_short: Name::ANON,
            aux_rec_decls: Vec::new(),
            suppress_tactic_hygiene: false,
            command_aux_name_idx: 1,
            effects: command::CommandEffects::default(),
            command_scope: 0,
            parser_view: None,
            parser_frontend: None,
            section_fvars: Vec::new(),
            let_recs_to_lift: Vec::new(),
            height_overrides: rustc_hash::FxHashMap::default(),
            target_height: None,
            pending: Pending::new(),
            synth: Synth::default(),
            level_names: Vec::new(),
            extra_level_names: Vec::new(),
            next_param_idx: 1,
            mvar_errors: Default::default(),
            may_postpone: true,
            err_to_sorry: true,
            tactic_recover: true,
            heed_elab_as_elim: true,
            run_tactics: false,
            realizing_async: false,
            trace_simp: std::env::var_os("LEAP_TRACE_SIMP").is_some(),
            rw_transparency: crate::meta::Transparency::Reducible,
            rw_occs: tactic::Occs::All,
            omega_heads: Default::default(),
            trace_omega: std::env::var_os("LEAP_TRACE_OMEGA").is_some(),
            module: Name::ANON,
            errors: Vec::new(),
            trace: std::env::var_os("LEAP_TRACE").is_some(),
            discarding_errors: 0,
            depth: 0,
            expr_stx: Vec::new(),
            info: Default::default(),
            info_readers: 0,
            fixed_elabs: Vec::new(),
            fixed_elab_base: 0,
            fixed_scope: Default::default(),
            auto_bound: None,
            auto_bound_sorries: Vec::new(),
            unknown_dotted: None,
            aux_decls: Vec::new(),
            compile_queue: Vec::new(),
            after_compile: Vec::new(),
            inline_marks: Vec::new(),
            extern_decls: Default::default(),
            implemented_by: Vec::new(),
            after_compile_parsers: Vec::new(),
            marked_meta: Default::default(),
            compiled_at_once: Default::default(),
            aux_restore: Vec::new(),
            module_matchers: Vec::new(),
            eqn_thm_owner: Default::default(),
            module_macros: Vec::new(),
            macro_seq: 0,
            module_aux_lemmas: Vec::new(),
            rec_eqn_infos: Default::default(),
            pf_eqn_infos: Default::default(),
            app_builder_fresh: 0,
            fun_ind_infos: Default::default(),
            decl_name: Name::ANON,
            aux_name_base: Name::ANON,
            aux_name_idx: 1,
            aux_name_parents: Vec::new(),
            decl_attrs: false,
            branch_decls: Default::default(),
            async_realized: Default::default(),
            equation_views: Default::default(),
            branch_only_realized: Default::default(),
            branch_realized: Default::default(),
            realized_undo: Vec::new(),
            async_branch: false,
            async_proof: false,
            in_example: false,
            module_file: false,
            pending_matcher: None,
            in_pattern: false,
            holes_as_synthetic_opaque: false,
            ignore_tc_failures: false,
            method_specs: Default::default(),
            pattern_refinement: None,
            simp_unify_failed: Default::default(),
            simp_red: 0,
            simp_param_deps: Default::default(),
            simp_last_unify_failed: false,
            simp_const_thms: Default::default(),
            simp_const_thms_decl: Default::default(),
            simp_local_blocks: Default::default(),
            realizations_off: Default::default(),
        }
    }

    /// The registrations of the auxiliary declarations registered since the `aux_restore` entry `from`, as they are
    /// now.
    pub(super) fn aux_registrations(&self, from: usize) -> Vec<decl::AuxRestore> {
        let info = self.m.info();
        self.aux_restore[from.min(self.aux_restore.len())..].iter().map(|r| match r {
            decl::AuxRestore::Matcher(n, _) => decl::AuxRestore::Matcher(*n, info.matchers.get(n).cloned()),
            decl::AuxRestore::Sparse(n, _) => decl::AuxRestore::Sparse(*n, info.sparse_cases_on.get(n).cloned()),
            decl::AuxRestore::Red(n, _) => decl::AuxRestore::Red(*n, info.red.get(n).copied()),
        }).collect()
    }

    /// Put back registrations `aux_registrations` gave.
    pub(super) fn restore_aux_registrations(&mut self, made: Vec<decl::AuxRestore>) {
        for r in made {
            self.undo_aux(r);
        }
    }

    /// Undoes an auxiliary declaration's matcher, sparse-case or reducibility registration.
    fn undo_aux(&mut self, r: decl::AuxRestore) {
        match r {
            decl::AuxRestore::Matcher(n, Some(mi)) => drop(self.m.info_mut().matchers.insert(n, mi)),
            decl::AuxRestore::Matcher(n, None) => drop(self.m.info_mut().matchers.remove(&n)),
            decl::AuxRestore::Sparse(n, Some(si)) => drop(self.m.info_mut().sparse_cases_on.insert(n, si)),
            decl::AuxRestore::Sparse(n, None) => drop(self.m.info_mut().sparse_cases_on.remove(&n)),
            decl::AuxRestore::Red(n, Some(r)) => drop(self.m.info_mut().red.insert(n, r)),
            decl::AuxRestore::Red(n, None) => drop(self.m.info_mut().red.remove(&n)),
        }
    }

    pub fn reset(&mut self) {
        let large_scratch = self.in_file && self.m.st_ref().ex.local_len() >= 1 << 20;
        // The info trees recorded so far outlive the declaration's terms as Lean's.
        self.freeze_info_trees();
        for r in std::mem::take(&mut self.aux_restore).into_iter().rev() {
            self.undo_aux(r);
        }
        // A command Lean code has the engine elaborate keeps the engine's terms: the Lean code holds some.
        if lean_meta::in_forwarded_command::<C>() {
            self.m.reset_settings();
        } else {
            self.m.reset();
            self.reset_generation += 1;
            // Discarded declaration terms need no resident pages while compilation or kernel checking runs.
            self.m.st().ex.release_unused_pages();
        }
        // A file's declaration elaborates with its scope's options.
        if self.in_file {
            for (k, v) in self.scope.options.iter() {
                self.m.opts_mut().set(k, v);
            }
        }
        lean_meta::forget_terms::<C>();
        self.branch_decls.clear();
        self.branch_realized.clear();
        self.realized_undo.clear();
        self.pending.clear();
        self.synth.clear();
        self.level_names.clear();
        self.extra_level_names.clear();
        self.next_param_idx = 1;
        self.mvar_errors = Default::default();
        self.may_postpone = true;
        self.errors.clear();
        self.expr_stx.clear();
        self.fixed_elab_base += self.fixed_elabs.len();
        self.fixed_elabs.clear();
        self.fixed_scope = Default::default();
        self.auto_bound = None;
        self.auto_bound_sorries.clear();
        self.unknown_dotted = None;
        self.aux_decls.clear();
        self.aux_rec_decls.clear();
        self.simp_unify_failed.clear();
        self.simp_const_thms_decl.clear();
        self.omega_heads.clear();
        self.simp_param_deps.clear();
        let released_objects = self.in_file && lean_rt::obj::release_unused_small_objects() != 0;
        if large_scratch || released_objects {
            // Large native declarations also free reduction caches and expression indexes. Return their
            // allocator pages while the kernel checks the exported terms in its own process.
            unsafe extern "C" { fn mi_collect(force: bool); }
            unsafe { mi_collect(true); }
        }
    }

    /// Syntax standing for an elaborated term.
    pub fn expr_syntax(&mut self, e: Expr) -> Syntax {
        let i = self.expr_stx.len();
        self.expr_stx.push(e);
        Syntax::node(self.k.expr_stx, vec![Syntax::atom(&i.to_string())])
    }

    pub fn n(&mut self, s: &str) -> Name {
        self.m.n(s)
    }
    pub fn show(&self, e: Expr) -> String {
        crate::pp::pp(&self.m, e, 8)
    }
    pub fn text(&self, s: &Syntax) -> String {
        s.text(&self.m.st_ref().names)
    }

    // Synthetic metavariables.

    pub fn register(&mut self, m: u32, k: SynthKind) {
        self.pending.push_back(m);
        self.synth.insert(m, k);
    }

    pub(super) fn register_instance(&mut self, id: u32, note: Option<crate::meta::InstanceNote>) {
        self.register(id, SynthKind::TypeClass { reference: self.get_ref().clone(), note });
    }

    /// `Term.mkInstMVar`: try synthesis before adding the request to the pending queue.
    pub fn mk_inst_mvar(&mut self, ty: Expr) -> R<Expr> {
        self.mk_inst_mvar_with_note(ty, None)
    }

    pub(super) fn mk_inst_mvar_with_note(&mut self, ty: Expr, note: Option<crate::meta::InstanceNote>) -> R<Expr> {
        let mv = self.m.new_mvar(ty, MKind::Synthetic);
        let id = self.mvar_id(mv);
        if !self.synth_inst_core_with_note(id, note.as_ref())? {
            self.register_instance(id, note);
        }
        Ok(mv)
    }
    pub fn mvar_id(&self, e: Expr) -> u32 {
        match self.m.st_ref().get(e) {
            E::MVar(i) => i,
            _ => panic!("not a metavariable"),
        }
    }

    /// Assign a synthetic opaque metavariable, unless `v` mentions it.
    fn assign_checked(&mut self, id: u32, v: Expr) -> bool {
        if self.m.is_assigned(id) {
            return true;
        }
        let v = self.m.instantiate_mvars(v);
        if self.m.collect_mvars(v).contains(&id) {
            return false;
        }
        self.m.assign(id, v);
        true
    }

    /// `synthesizeInstMVarCore`: true if solved, false to retry later.
    pub fn synth_inst_core(&mut self, id: u32) -> R<bool> {
        self.synth_inst_core_with_note(id, None)
    }

    fn inst_error(&self, kind: crate::meta::InstanceFailure, args: Vec<Expr>, note: Option<&crate::meta::InstanceNote>, mut text: String) -> Ex {
        if let Some(crate::meta::InstanceNote::Text(s)) = note {
            text.push('\n');
            text.push_str(s);
        }
        let msg = crate::meta::Msg::Instance { kind, args, note: note.cloned() };
        Ex::Error(crate::meta::ErrMsg::structured(text, msg, self.m.lctx()))
    }

    fn synth_inst_core_with_note(&mut self, id: u32, note: Option<&crate::meta::InstanceNote>) -> R<bool> {
        use crate::meta::InstanceFailure;
        let ty = self.m.mdecl(id).ty;
        let ty = self.m.instantiate_mvars(ty);
        let r = self.m.synth_instance(ty);
        match r {
            Ok(Some(v)) => {
                let mv = self.m.st().mvar(id);
                if self.m.is_assigned(id) {
                    let old = self.m.instantiate_mvars(mv);
                    if !self.m.is_def_eq(old, v)? {
                        if self.contains_pending_mvar(old) || self.contains_pending_mvar(v) {
                            return Ok(false);
                        }
                        let old_ty = self.m.infer(old)?;
                        let val_ty = self.m.infer(v)?;
                        if !self.m.is_def_eq(old_ty, val_ty)? {
                            return Err(self.inst_error(InstanceFailure::Types, vec![v, old_ty, val_ty], note,
                                format!("synthesized instance {} has type {}, expected {}", self.show(v), self.show(val_ty), self.show(old_ty))));
                        }
                        return Err(self.inst_error(InstanceFailure::Values, vec![old, v], note,
                            format!("synthesized instance {} differs from inferred instance {}", self.show(v), self.show(old))));
                    }
                } else if !self.m.is_def_eq(mv, v)? {
                    return Err(self.inst_error(InstanceFailure::Assignment, vec![v], note, format!("failed to assign synthesized type class instance {}", self.show(v))));
                }
                Ok(true)
            }
            Err(Ex::Stuck) => Ok(false),
            Ok(None) if self.ignore_tc_failures => Ok(false),
            Ok(None) => Err(self.inst_error(InstanceFailure::Missing, vec![ty], note, format!("failed to synthesize {}", self.show(ty)))),
            Err(e) => Err(e),
        }
    }
    /// `containsPendingMVar`: `e` mentions an unassigned metavariable, directly, through a delayed
    /// assignment or through the value of a let-variable.
    fn contains_pending_mvar(&mut self, e: Expr) -> bool {
        let mut seen = FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.m.st().get(e) {
                E::Pi(_, _, d, b) | E::Lam(_, _, d, b) => stack.extend([d, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::App(f, a) => stack.extend([f, a]),
                E::Proj(_, _, b) | E::MData(_, b) => stack.push(b),
                E::FVar(x) => stack.extend(self.m.fdecl(x).val),
                E::MVar(m) => {
                    let i = self.m.instantiate_mvars(e);
                    if i != e {
                        stack.push(i);
                    } else if let Some(p) = self.m.delayed(m).map(|d| d.pending) {
                        stack.push(self.m.st().mvar(p));
                    } else {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }
    fn has_assignable_mvar_in(&mut self, e: Expr) -> bool {
        let ms = self.m.collect_mvars(e);
        ms.iter().any(|&m| self.m.is_assignable(m))
    }

    fn synthesize_step(&mut self, postpone_on_error: bool) -> R<bool> {
        let pending: Vec<u32> = std::mem::take(&mut self.pending).into_iter().collect();
        let n = pending.len();
        let mut remaining = Pending::new();
        for (i, &id) in pending.iter().enumerate() {
            let ok = match self.synthesize_one(id, postpone_on_error) {
                Ok(b) => b,
                Err(e) => {
                    // Put back the unprocessed ones before failing.
                    remaining.push_back(id);
                    remaining.extend(pending[i + 1..].iter().copied());
                    let newer = std::mem::take(&mut self.pending);
                    remaining.append(newer);
                    self.pending = remaining;
                    return Err(e);
                }
            };
            if ok {
                self.synth.remove(&id);
            } else {
                remaining.push_back(id);
            }
        }
        let progress = remaining.len() != n;
        let newer = std::mem::take(&mut self.pending);
        remaining.append(newer);
        self.pending = remaining;
        Ok(progress || self.pending.len() != n)
    }

    fn synthesize_one(&mut self, id: u32, postpone_on_error: bool) -> R<bool> {
        if !self.m.tick() {
            return Err(self.m.limit_error("elaborator"));
        }
        let Some(k) = self.synth.get(&id).cloned() else { return Ok(true) };
        if self.m.is_assigned(id) && !matches!(k, SynthKind::TypeClass { .. }) {
            return Ok(true);
        }
        match k {
            SynthKind::TypeClass { reference, note } => {
                // `synthesizePendingInstMVar`: both synthesis and assignment use the instance's context.
                let saved = self.m.lctx();
                self.m.set_lctx(self.m.mdecl(id).lctx);
                let result = self.with_ref(&reference, |me| me.synth_inst_core_with_note(id, note.as_ref()));
                self.m.set_lctx(saved);
                result
            },
            SynthKind::Coe { e, expected, .. } => {
                let lctx = self.m.mdecl(id).lctx;
                let saved = self.m.lctx();
                self.m.set_lctx(lctx);
                let r = (|| {
                    let et = self.m.infer(e)?;
                    if self.m.with_transparency(T::Default, |m| m.is_def_eq(et, expected))? {
                        return Ok(self.assign_checked(id, e));
                    }
                    match self.coerce(e, expected)? {
                        Some(c) => Ok(self.assign_checked(id, c)),
                        None => Ok(false),
                    }
                })();
                self.m.set_lctx(saved);
                match r {
                    Err(Ex::Stuck) => Ok(false),
                    r => r,
                }
            }
            SynthKind::Tactic { stx, lctx, decl_name, fixed_scope, delay_on_mvars } => {
                if !self.run_tactics {
                    return Ok(false);
                }
                if delay_on_mvars {
                    let ty = self.m.mdecl(id).ty;
                    let ty = self.m.instantiate_mvars(ty);
                    if self.m.st_ref().ex.has_mvar(ty) {
                        return Ok(false);
                    }
                }
                self.run_saved_tactic(id, &stx, lctx, decl_name, fixed_scope)?;
                Ok(true)
            }
            SynthKind::Postponed { stx, lctx, context } => {
                let saved_lctx = self.m.lctx();
                let s = self.save_elab();
                let scope = std::mem::replace(&mut self.scope, context.scope.clone());
                let scope_changed = self.scope.active != scope.active
                    || self.scope.local_instances != scope.local_instances
                    || self.scope.erased_instances != scope.erased_instances;
                if scope_changed {
                    self.m.set_scope(&self.scope.active, &self.scope.local_instances, &self.scope.erased_instances);
                }
                let opts = std::mem::replace(self.m.opts_mut(), context.options);
                let decl_name = std::mem::replace(&mut self.decl_name, context.decl_name);
                let levels = std::mem::replace(&mut self.level_names, context.level_names.clone());
                self.m.set_lctx(lctx);
                let expected = self.m.mdecl(id).ty;
                let expected = self.m.instantiate_mvars(expected);
                // `resumePostponed`: the term's info is the hole's.
                let fixed = std::mem::replace(&mut self.fixed_scope, context.fixed_scope.clone());
                let r = self.with_info_hole(id, |me| {
                    let v = me.elab_term(&stx, Some(expected), false, true)?;
                    let v = me.ensure_has_type(Some(expected), v)?;
                    let v = me.m.instantiate_mvars(v);
                    Ok(me.assign_checked(id, v))
                });
                self.fixed_scope = fixed;
                self.m.set_lctx(saved_lctx);
                self.level_names = levels;
                self.decl_name = decl_name;
                *self.m.opts_mut() = opts;
                self.scope = scope;
                if scope_changed {
                    self.m.set_scope(&self.scope.active, &self.scope.local_instances, &self.scope.erased_instances);
                }
                match r {
                    Ok(b) => Ok(b),
                    Err(Ex::Postpone) => {
                        self.restore_elab(&s);
                        Ok(false)
                    }
                    Err(e @ (Ex::AutoBound(_) | Ex::Abort | Ex::AbortTactic)) => Err(e),
                    Err(e) => {
                        if postpone_on_error {
                            self.restore_elab(&s);
                            Ok(false)
                        } else {
                            Err(e)
                        }
                    }
                }
            }
        }
    }

    /// Lean's `synthesizePending` for the instance arguments of a default instance: instance
    /// search until no progress, then a default instance for one of them, and again.
    fn synthesize_pending_insts(&mut self, mut ms: Vec<u32>) -> R<bool> {
        loop {
            loop {
                let n = ms.len();
                let mut rest = Vec::new();
                for m in ms {
                    let s = self.m.save();
                    if !self.synth_inst_core(m).unwrap_or(false) {
                        self.m.restore(s);
                        rest.push(m);
                    }
                }
                ms = rest;
                if ms.len() == n {
                    break;
                }
            }
            if ms.is_empty() {
                return Ok(true);
            }
            let Some(i) = self.first_using_default(&ms)? else { return Ok(false) };
            ms.remove(i);
        }
    }

    fn run_saved_tactic(&mut self, id: u32, stx: &Syntax, lctx: Ctx, decl_name: Name, fixed_scope: do_elab::FixedScope) -> R<()> {
        let outer_fixed = std::mem::replace(&mut self.fixed_scope, fixed_scope);
        let saved = self.m.lctx();
        self.m.set_lctx(lctx);
        let saved_name = std::mem::replace(&mut self.decl_name, decl_name);
        let r = self.with_info_hole(id, |me| me.with_by_info(id, stx, |me| me.run_tactic(id, &stx.arg(1))));
        self.fixed_scope = outer_fixed;
        self.decl_name = saved_name;
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `runPendingTacticsAt`: execute just the tactic holes required by the expression.
    fn run_pending_tactics_at(&mut self, e: Expr) -> R<()> {
        for id in self.m.collect_mvars(e) {
            if let Some(SynthKind::Tactic { stx, lctx, decl_name, fixed_scope, .. }) = self.synth.get(&id).cloned() {
                if !self.m.is_assigned(id) {
                    self.run_saved_tactic(id, &stx, lctx, decl_name, fixed_scope)?;
                }
                self.synth.remove(&id);
            }
        }
        Ok(())
    }

    /// The first of `ms` a default instance solves (Lean's `synthesizeSomeUsingDefault?`).
    fn first_using_default(&mut self, ms: &[u32]) -> R<Option<usize>> {
        let prios = self.default_prios();
        for (i, &m) in ms.iter().enumerate() {
            for &prio in &prios {
                if self.try_default_instance(m, prio)? {
                    return Ok(Some(i));
                }
            }
        }
        Ok(None)
    }

    /// Default instance priorities, highest first.
    fn default_prios(&self) -> Vec<u32> {
        let mut prios: Vec<u32> = self.m.info().default_instances.values().flatten().map(|&(_, p)| p).collect();
        prios.sort_unstable();
        prios.dedup();
        prios.reverse();
        prios
    }

    pub(super) fn synthesize_using_default_pub(&mut self) -> R<bool> {
        self.synthesize_using_default()
    }
    fn synthesize_using_default(&mut self) -> R<bool> {
        let pending = self.pending.clone();
        for prio in self.default_prios() {
            for &id in &pending {
                if !matches!(self.synth.get(&id), Some(SynthKind::TypeClass { .. })) {
                    continue;
                }
                if self.try_default_instance(id, prio)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn try_default_instance(&mut self, id: u32, prio: u32) -> R<bool> {
        let ty = self.m.mdecl(id).ty;
        let ty = self.m.instantiate_mvars(ty);
        let lctx = self.m.mdecl(id).lctx;
        let saved = self.m.lctx();
        self.m.set_lctx(lctx);
        let r = (|| {
            let Some(c) = self.m.is_class(ty) else { return Ok(false) };
            let Some(defs) = self.m.info().default_instances.get(&c).cloned() else { return Ok(false) };
            // Newest first, as the extension keeps them.
            for (inst, p) in defs.into_iter().rev() {
                if p != prio || self.m.is_hidden(inst) {
                    continue;
                }
                let s = self.m.save();
                let Some(ci) = self.m.find(inst) else { continue };
                let n = ci.lparams.len();
                let us = self.fresh_levels(n);
                let mut cand = self.m.st().cnst(inst, &us);
                let mut ct = self.m.infer(cand)?;
                let mut inst_mvars = Vec::new();
                loop {
                    ct = self.m.whnf(ct);
                    let E::Pi(_, bi, d, b) = self.m.st().get(ct) else { break };
                    let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
                    let mv = self.m.new_mvar(d, kind);
                    if bi == BI::Inst {
                        inst_mvars.push(self.mvar_id(mv));
                    }
                    cand = self.m.st().app(cand, mv);
                    ct = self.m.st().instantiate1(b, mv);
                }
                let mv = self.m.st().mvar(id);
                let old = self.m.cfg_mut().assign_synthetic_opaque;
                self.m.cfg_mut().assign_synthetic_opaque = true;
                let ok = self.m.is_def_eq(mv, cand).unwrap_or(false);
                self.m.cfg_mut().assign_synthetic_opaque = old;
                if ok {
                    inst_mvars.reverse();
                    if self.synthesize_pending_insts(inst_mvars)? {
                        if self.trace {
                            eprintln!("default instance {} for {}", self.m.st().names.display(inst), self.show(ty));
                        }
                        self.synth.remove(&id);
                        self.pending.retain(|&x| x != id);
                        return Ok(true);
                    }
                }
                self.m.restore(s);
            }
            Ok(false)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `withSynthesize`: run `f`, then synthesize the metavariables it registered, without
    /// postponing.
    pub fn with_synthesize<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_synthesize_as(Postpone::No, f)
    }
    /// `withSynthesize (postpone := .yes)`: synthesize what can be, leave the rest pending.
    pub fn with_synthesize_partial<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_synthesize_as(Postpone::Yes, f)
    }
    pub(super) fn with_synthesize_as<T>(&mut self, postpone: Postpone, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_synthesize_stuck_tc(postpone, false, f)
    }
    /// `withSynthesize` whose synthesis is `synthesizeSyntheticMVars (postpone) (ignoreStuckTC)`.
    pub(super) fn with_synthesize_stuck_tc<T>(&mut self, postpone: Postpone, ignore_stuck_tc: bool, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = std::mem::take(&mut self.pending);
        let r = f(self).and_then(|x| self.synthesize_stuck_tc(postpone, ignore_stuck_tc).map(|()| x));
        let new = std::mem::replace(&mut self.pending, saved);
        self.pending.extend(new);
        r
    }
    /// `synthesizeSyntheticMVars (postpone)`.
    pub fn synthesize(&mut self, postpone: Postpone) -> R<()> {
        self.synthesize_stuck_tc(postpone, false)
    }
    /// `reportStuckSyntheticMVars`. Only the first unsuppressed problem throws. A non-instance
    /// precedes instances, then the shortest instance range wins, with ties broken by its start.
    fn report_stuck_synthetic_mvars(&mut self, ignore_stuck_tc: bool) -> R<()> {
        #[derive(PartialEq, Eq, PartialOrd, Ord)]
        enum Priority {
            NonInstance,
            Ranged { bytes: u32, start: u32 },
            Unlocated { index: usize },
        }
        let pending = std::mem::take(&mut self.pending);
        let problems = pending.iter().enumerate().rev().filter_map(|(i, id)| {
            let kind = self.synth.get(id)?;
            let priority = match kind {
                SynthKind::TypeClass { .. } if ignore_stuck_tc => return None,
                SynthKind::TypeClass { reference, .. } => match reference.head_pos().zip(reference.tail_end()) {
                    Some((start, end)) => Priority::Ranged { bytes: end.saturating_sub(start), start },
                    // Lean's merge comparison chooses the right entry when both ranges are missing.
                    None => Priority::Unlocated { index: i },
                },
                _ => Priority::NonInstance,
            };
            Some((*id, priority))
        });
        let Some((id, _)) = problems.min_by(|(_, a), (_, b)| a.cmp(b)) else { return Ok(()) };
        let kind = self.synth[&id].clone();
        if matches!(kind, SynthKind::TypeClass { .. }) && self.has_errors()? { return Ok(()); }
        let decl = self.m.mdecl(id);
        let (ty, ctx) = (decl.ty, decl.lctx);
        let saved = self.m.lctx();
        self.m.set_lctx(ctx);
        let result = match kind {
            SynthKind::TypeClass { reference, note } => self.with_ref(&reference, |me| {
                Err(me.inst_error(crate::meta::InstanceFailure::Stuck, vec![ty], note.as_ref(),
                    format!("typeclass instance problem is stuck: {}", me.show(ty))))
            }),
            SynthKind::Coe { e, expected, reference, error } => self.with_ref(&reference, |me| {
                Err(match error {
                    CoeError::Term { function } => me.coercion_error(expected, e, function)?,
                    CoeError::FromLean(action) => {
                        let roots = vec![me.m.st().mvar(id), expected, e];
                        let msg = crate::meta::Msg::LeanAction { action, roots };
                        Ex::Error(crate::meta::ErrMsg::structured("failed to coerce term".into(), msg, ctx))
                    }
                })
            }),
            SynthKind::Tactic { stx, delay_on_mvars: true, .. } => self.with_ref(&stx, |me| {
                let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::DelayedTactic, args: vec![ty] };
                let text = format!("tactic execution is stuck, goal contains metavariables {}", me.show(ty));
                Err(Ex::Error(crate::meta::ErrMsg::structured(text, msg, ctx)))
            }),
            _ => err("unexpected stuck synthetic metavariable"),
        };
        self.m.set_lctx(saved);
        result
    }

    /// `synthesizeSyntheticMVars (postpone) (ignoreStuckTC)`: stuck instance problems are dropped, not reported, when
    /// `ignore_stuck_tc`.
    pub fn synthesize_stuck_tc(&mut self, postpone: Postpone, ignore_stuck_tc: bool) -> R<()> {
        loop {
            if self.pending.is_empty() {
                break;
            }
            if self.synthesize_step(false)? {
                continue;
            }
            if postpone == Postpone::Yes {
                break;
            }
            let old = self.may_postpone;
            self.may_postpone = false;
            let r = self.synthesize_step(true);
            self.may_postpone = old;
            if r? {
                continue;
            }
            if self.synthesize_using_default()? {
                continue;
            }
            self.may_postpone = false;
            let r = self.synthesize_step(false);
            self.may_postpone = old;
            if r? {
                continue;
            }
            // Tactic blocks run last.
            self.run_tactics = true;
            let r = self.synthesize_step(false);
            self.run_tactics = false;
            if r? {
                continue;
            }
            if postpone == Postpone::No {
                self.report_stuck_synthetic_mvars(ignore_stuck_tc)?;
            }
            break;
        }
        if postpone == Postpone::No {
            let stuck = self.m.postponed_levels();
            if !self.m.process_postponed(false) {
                // Lean's `mkLevelStuckErrorMessage` for the constraints left.
                let shown: Vec<String> = stuck.iter().map(|&(l, r)| {
                    let (l, r) = (self.m.st().sort(l), self.m.st().sort(r));
                    format!("{} =?= {}", self.show(l), self.show(r))
                }).collect();
                return err(format!("stuck at solving universe constraint\n  {}", shown.join("\n  ")));
            }
        }
        Ok(())
    }

    /// `synthesizeSyntheticMVarsUsingDefault`: synthesize with postponement, then apply default instances while
    /// they make progress.
    pub fn synthesize_with_defaults(&mut self) -> R<()> {
        self.synthesize(Postpone::Yes)?;
        while self.synthesize_using_default()? {
            self.synthesize(Postpone::Yes)?;
        }
        Ok(())
    }

    // Elaboration entry points.

    /// Postpone if `e` (instantiated) is a metavariable.
    pub fn try_postpone_if_mvar(&mut self, e: Expr) -> R<()> {
        if self.may_postpone {
            let e = self.m.instantiate_mvars(e);
            if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(e)), E::MVar(_)) {
                return Err(Ex::Postpone);
            }
        }
        Ok(())
    }
    pub fn try_postpone_if_none_or_mvar(&mut self, e: Option<Expr>) -> R<()> {
        match e {
            None => {
                if self.may_postpone {
                    return Err(Ex::Postpone);
                }
                Ok(())
            }
            Some(e) => self.try_postpone_if_mvar(e),
        }
    }
    pub fn try_postpone(&mut self) -> R<()> {
        if self.may_postpone { Err(Ex::Postpone) } else { Ok(()) }
    }

    pub fn elab(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.elab_term(stx, expected, true, true)
    }
    pub fn elab_ensuring(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let e = self.elab_term(stx, expected, true, true)?;
        self.ensure_has_type(expected, e)
    }
    pub fn elab_type(&mut self, stx: &Syntax) -> R<Expr> {
        let u = self.m.new_lmvar();
        let s = self.m.st().sort(u);
        let e = self.elab_term(stx, Some(s), true, true)?;
        self.ensure_type(e)
    }
    /// `ensureType`: `e` itself if it is a type, else coerced to a sort.
    pub fn ensure_type(&mut self, e: Expr) -> R<Expr> {
        let t = self.m.infer(e)?;
        let t = self.m.whnf(t);
        match self.m.st().get(t) {
            E::Sort(_) => Ok(e),
            E::MVar(_) => {
                let u = self.m.new_lmvar();
                let s = self.m.st().sort(u);
                if self.m.is_def_eq(t, s)? {
                    return Ok(e);
                }
                err("type expected")
            }
            _ => match self.coerce_to_sort(e)? {
                Some(c) => Ok(c),
                None => err(format!("type expected: {}", self.show(e))),
            },
        }
    }

    /// `elabTerm`, with postponement and implicit lambdas.
    pub fn elab_term(&mut self, stx: &Syntax, expected: Option<Expr>, catch_postpone: bool, implicit_lambda: bool) -> R<Expr> {
        self.with_ref(stx, |me| me.elab_term_at(stx, expected, catch_postpone, implicit_lambda))
    }

    fn elab_term_at(&mut self, stx: &Syntax, expected: Option<Expr>, catch_postpone: bool, implicit_lambda: bool) -> R<Expr> {
        self.elab_term_scopes(stx);
        // `elabTermAux`'s `expandMacroImpl?`, before implicit lambdas and elaborators: the expansion elaborated in turn.
        if let Some(x) = self.term_macro_expansion(stx)? {
            let el = info_tree::Elaborator::Anonymous;
            if self.in_pattern {
                return self.elab_term(&x, expected, catch_postpone, implicit_lambda);
            }
            return self.with_info_context(
                |me| me.with_macro_expansion_info(stx, &x, |me| me.elab_term(&x, expected, catch_postpone, implicit_lambda)),
                |me, &e| me.mk_term_info(el, stx, e, expected, None, false),
                |me| me.mk_partial_term_info(el, stx, expected, None),
            );
        }
        self.elab_term_scoped(stx, expected, catch_postpone, implicit_lambda)
    }

    /// The expansion of the term `stx` by the latest macro of its kind that applies when the module or a dependency
    /// declares one for it (Lean's own macros of a kind are the native elaborator's fallback); `None` for `by` and
    /// `do` blocks and the kinds the native elaborator takes as written (parentheses, type ascriptions, tuples).
    fn term_macro_expansion(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let k = stx.kind();
        let kk = &self.k;
        if !matches!(&*stx.0, crate::syntax::Node::Node(..))
            || [kk.by_tactic, kk.by_tactic_, kk.term_do, kk.paren, kk.type_ascription, kk.tuple].contains(&k)
        {
            return Ok(None);
        }
        match self.lean_meta_expand_dependency_macro(stx) {
            Some(Ok(x)) => Ok(Some(x)),
            Some(Err(m)) => err(m),
            None if k == self.k.explicit => Ok(self.explicit_fun_macro(stx)),
            None => Ok(None),
        }
    }

    /// `elab_term` after `elabTermAux`'s scopes: also the body of an implicit lambda (`elabImplicitLambdaAux`).
    fn elab_term_scoped(&mut self, stx: &Syntax, expected: Option<Expr>, catch_postpone: bool, implicit_lambda: bool) -> R<Expr> {
        if !self.m.tick() {
            return Err(self.m.limit_error("elaborator"));
        }
        // Lean disables implicit lambdas throughout elabPatterns, including constructor fields.
        if implicit_lambda && !self.in_pattern && let Some(et) = expected {
            match self.try_implicit_lambda(stx, et)? {
                ImplicitLambda::Done(r) => return Ok(r),
                // A local variable whose type is still a metavariable: wait for its type.
                ImplicitLambda::Postpone if self.may_postpone => {
                    return if catch_postpone { self.postpone_elab(stx, expected) } else { Err(Ex::Postpone) };
                }
                _ => {}
            }
        }
        // Postponing restores the whole elaborator state, pending problems included.
        let s = (catch_postpone && self.may_postpone).then(|| self.save_elab());
        if self.trace {
            let et = expected.map(|t| self.m.instantiate_mvars(t));
            eprintln!(
                "{:w$}elab {} : {}",
                "",
                self.text(stx).chars().take(120).collect::<String>(),
                et.map(|t| self.show(t)).unwrap_or("?".into()),
                w = self.depth * 2
            );
        }
        self.depth += 1;
        // `elabUsingElabFnsAux`: a postponed term is the info node's result, its hole.
        // `Syntax.getKind`: an identifier's is `ident`.
        let kind = if stx.is_ident() { self.m.st().names.of("ident") } else { stx.kind() };
        let r = self.with_term_info_context(info_tree::Elaborator::TermKind(kind), stx, expected, |me| {
            match (me.elab_dispatch(stx, expected), &s) {
                (Err(Ex::Postpone), Some(s)) if me.may_postpone => {
                    me.restore_elab(s);
                    me.postpone_elab(stx, expected)
                }
                (r, _) => r,
            }
        });
        self.depth -= 1;
        if self.trace {
            match &r {
                Ok(e) => {
                    let e = self.m.instantiate_mvars(*e);
                    eprintln!("{:w$}=> {}", "", self.show(e).chars().take(200).collect::<String>(), w = self.depth * 2)
                }
                Err(x) => eprintln!("{:w$}!! {:?}", "", x, w = self.depth * 2),
            }
        }
        match r {
            // `exceptionToSorry` on an unknown dotted identifier while binding names implicitly: the pass
            // goes on, as a later name may be bound and the pass restarted.
            Err(Ex::Error(msg)) if self.err_to_sorry && self.auto_bound.is_some() && self.unknown_dotted.as_ref() == Some(&*msg) => {
                self.unknown_dotted = None;
                self.auto_bound_sorries.push(msg.into_text());
                let ty = match expected {
                    Some(t) => t,
                    None => self.m.new_type_mvar(),
                };
                let u = self.m.get_level(ty)?;
                let bt = self.m.k().bool_true;
                let tt = self.m.st().cnst(bt, &[]);
                Ok(self.mk_const_app("sorryAx", &[u], &[ty, tt]))
            }
            r => r,
        }
    }

    fn postpone_elab(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let ty = match expected {
            Some(t) => t,
            None => self.m.new_type_mvar(),
        };
        let mv = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let id = self.mvar_id(mv);
        self.register(id, self.postponed_term(stx.clone(), self.m.lctx()));
        Ok(mv)
    }

    fn postponed_term(&self, stx: Syntax, lctx: Ctx) -> SynthKind {
        self.postponed_with_fixed(stx, lctx, self.fixed_scope.clone())
    }

    fn postponed_with_fixed(&self, stx: Syntax, lctx: Ctx, fixed_scope: do_elab::FixedScope) -> SynthKind {
        let context = std::rc::Rc::new(PostponedContext {
            fixed_scope,
            scope: self.scope.clone(),
            options: *self.m.opts(),
            decl_name: self.decl_name,
            level_names: self.level_names.clone(),
        });
        SynthKind::Postponed { stx, lctx, context }
    }

    /// Lean's `annotation?`: the term that `e` annotates with `kind` alone.
    pub(crate) fn annotation(&self, kind: Name, e: Expr) -> Option<Expr> {
        let st = self.m.st_ref();
        let E::MData(kv, x) = st.get(e) else { return None };
        match st.kv_entries(kv) {
            [(k, crate::expr::KVal::Bool(true))] if *k == kind => Some(x),
            _ => None,
        }
    }

    /// Lean's `cleanupAnnotations`: `e` without metadata and type annotations at the root.
    pub(crate) fn cleanup_annotations(&mut self, mut e: Expr) -> Expr {
        loop {
            let mut e2 = e;
            while let E::MData(_, x) = self.m.st_ref().get(e2) {
                e2 = x;
            }
            let e2 = self.m.consume_type_annotations(e2);
            if e2 == e {
                return e;
            }
            e = e2;
        }
    }

    /// Lean's `Expr.isTrue`.
    pub(crate) fn is_true(&mut self, e: Expr) -> bool {
        let e = self.cleanup_annotations(e);
        self.m.st_ref().is_const_of(e, self.m.k().true_)
    }

    /// Lean's `Expr.isFalse`.
    pub(crate) fn is_false(&mut self, e: Expr) -> bool {
        let e = self.cleanup_annotations(e);
        self.m.st_ref().is_const_of(e, self.m.k().false_)
    }

    /// Lean's `mkAnnotation`.
    pub(crate) fn mk_annotation(&mut self, kind: Name, e: Expr) -> Expr {
        let kv = self.m.st().kv(&[(kind, crate::expr::KVal::Bool(true))]);
        self.m.st().mdata(kv, e)
    }

    fn blocks_implicit_lambda(&self, stx: &Syntax) -> bool {
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.explicit || k == kk.no_implicit_lambda || k == kk.type_ascription && false || k == kk.hole || k == kk.synthetic_hole {
            return true;
        }
        // `isTacticBlock` and `isExplicitApp`.
        if k == kk.by_tactic || k == kk.app && stx.arg(0).kind() == kk.explicit {
            return true;
        }
        if k == kk.fun_ {
            // `fun {x} => ...` with an implicit first binder.
            let b = stx.arg(1);
            if b.kind() == kk.basic_fun {
                let bs = b.arg(0);
                if let Some(first) = bs.args().first()
                    && (first.kind() == kk.implicit_binder || first.kind() == kk.inst_binder || first.kind() == kk.strict_implicit_binder)
                {
                    return true;
                }
            }
        }
        if k == kk.paren || k == kk.hygienic_paren {
            return self.blocks_implicit_lambda(&stx.arg(1));
        }
        false
    }

    fn try_implicit_lambda(&mut self, stx: &Syntax, expected: Expr) -> R<ImplicitLambda> {
        if self.blocks_implicit_lambda(stx) || self.annotation(self.m.k().no_implicit_lambda, expected).is_some() {
            return Ok(ImplicitLambda::No);
        }
        let et = self.m.instantiate_mvars(expected);
        let et = self.m.whnf_forall(et);
        let E::Pi(_, bi, _, _) = self.m.st().get(et) else { return Ok(ImplicitLambda::No) };
        if bi != BI::Implicit && bi != BI::Inst {
            return Ok(ImplicitLambda::No);
        }
        if let Some(n) = stx.ident_name()
            && let Some((x, projs)) = self.resolve_local(n)
            && projs.is_empty()
        {
            let t = self.m.infer(x)?;
            let t = self.m.instantiate_mvars(t);
            let t = self.m.whnf_r(t);
            if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(t)), E::MVar(_)) {
                return Ok(ImplicitLambda::Postpone);
            }
        }
        let saved = self.m.lctx();
        let r = (|| {
            let mut t = et;
            let mut xs = Vec::new();
            loop {
                let E::Pi(x, bi, d, b) = self.m.st().get(t) else { break };
                if bi == BI::Default {
                    break;
                }
                // `withFreshMacroScope <| addMacroScope n`.
                let k = self.fresh_macro_scope();
                let x = self.add_scope(x, k);
                let h = self.m.push_local(x, d, None, bi, false);
                xs.push(h);
                let b = self.m.st().instantiate1(b, h);
                t = self.m.whnf_forall(b);
            }
            let body = self.elab_term_scoped(stx, Some(t), true, true)?;
            let body = self.ensure_has_type(Some(t), body)?;
            // Pending problems in the body are solved in its context.
            self.synthesize(Postpone::Yes)?;
            self.m.mk_lambda(&xs, body)
        })();
        self.m.set_lctx(saved);
        r.map(ImplicitLambda::Done)
    }

    // Types and coercions.

    pub fn ensure_has_type(&mut self, expected: Option<Expr>, e: Expr) -> R<Expr> {
        self.ensure_has_type_of(expected, e, None)
    }

    /// Lean's `ensureHasType expectedType e none f?`: with `f?` the function `e` is an argument of, a mismatch is
    /// `throwAppTypeMismatch`'s.
    pub fn ensure_has_type_of(&mut self, expected: Option<Expr>, e: Expr, f: Option<Expr>) -> R<Expr> {
        let Some(expected) = expected else { return Ok(e) };
        let et = self.m.infer(e)?;
        if self.m.is_def_eq(et, expected)? {
            return Ok(e);
        }
        if self.trace {
            let a = self.m.instantiate_mvars(et);
            let b = self.m.instantiate_mvars(expected);
            eprintln!("{:w$}ensure_has_type: {} =?= {} failed", "", self.show(a), self.show(b), w = self.depth * 2);
        }
        self.mk_coe(expected, e, f)
    }

    fn mk_coe(&mut self, expected: Expr, e: Expr, f: Option<Expr>) -> R<Expr> {
        match self.coerce(e, expected) {
            Ok(Some(c)) => Ok(c),
            Ok(None) => Err(self.coercion_error(expected, e, f)?),
            Err(Ex::Stuck) => {
                // Delay the coercion until the types are known.
                let mv = self.m.new_mvar(expected, MKind::SyntheticOpaque);
                let id = self.mvar_id(mv);
                self.register(id, SynthKind::Coe { e, expected, reference: self.get_ref().clone(), error: CoeError::Term { function: f } });
                Ok(mv)
            }
            Err(x) => Err(x),
        }
    }

    fn coercion_error(&mut self, expected: Expr, e: Expr, function: Option<Expr>) -> R<Ex> {
        use crate::meta::{ErrMsg, LeanThrow, Msg};
        let ty = self.m.infer(e)?;
        let ty = self.m.instantiate_mvars(ty);
        let expected = self.m.instantiate_mvars(expected);
        let e = self.m.instantiate_mvars(e);
        let text = format!("type mismatch: {} : {} expected {}", self.show(e), self.show(ty), self.show(expected));
        let (lean, args) = match function {
            Some(f) => (LeanThrow::AppTypeMismatch, vec![self.m.instantiate_mvars(f), e]),
            None => (LeanThrow::TermTypeMismatch, vec![expected, e]),
        };
        Ok(Ex::Error(ErrMsg::structured(text, Msg::Throw { lean, args }, self.m.lctx())))
    }

    /// `coerce?`: `Ok(None)` if no coercion exists, `Err(Stuck)` if it cannot be decided yet.
    pub fn coerce(&mut self, e: Expr, expected: Expr) -> R<Option<Expr>> {
        if let Some(r) = self.coerce_monad_lift(e, expected)? {
            return Ok(Some(r));
        }
        let ex = self.m.whnf_r(expected);
        if matches!(self.m.st().get(ex), E::Pi(..))
            && let Some(f) = self.coerce_to_function(e)?
        {
            let ft = self.m.infer(f)?;
            if self.m.is_def_eq(ft, expected)? {
                return Ok(Some(f));
            }
        }
        self.coerce_simple(e, expected)
    }

    /// Lean's `isTypeApp?`: `m α` of `t` at reducible transparency.
    fn type_app(&mut self, t: Expr) -> Option<(Expr, Expr)> {
        let w = self.m.with_transparency(crate::meta::Transparency::Reducible, |m| m.whnf(t));
        match self.m.st_ref().get(w) {
            E::App(m, a) => Some((self.m.instantiate_mvars(m), self.m.instantiate_mvars(a))),
            _ => None,
        }
    }

    /// The universes `u, v` of a type constructor `m : Type u → Type v`.
    fn type_ctor_levels(&mut self, m: Expr) -> R<Option<(Level, Level)>> {
        let t = self.m.infer(m)?;
        let t = self.m.whnf(t);
        let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { return Ok(None) };
        let (E::Sort(a), E::Sort(c)) = (self.m.st_ref().get(d), self.m.st_ref().get(b)) else { return Ok(None) };
        Ok(self.m.dec_level(a).zip(self.m.dec_level(c)))
    }

    /// Lean's `isMonad?`: a `Monad m` instance.
    fn monad_inst(&mut self, m: Expr) -> R<Option<Expr>> {
        let Some((u, v)) = self.type_ctor_levels(m)? else { return Ok(None) };
        let monad = self.n("Monad");
        let c = self.m.st().cnst(monad, &[u, v]);
        let ty = self.m.st().app(c, m);
        self.m.synth_instance(ty).or(Ok(None))
    }

    /// Lean's `coerceMonadLift?`: `e : m α` at expected type `n β`, by `coeM` when `m` and `n`
    /// unify, else by `liftM` through `MonadLiftT m n` (`autoLift`), or by `liftCoeM` when `α` also needs a coercion.
    fn coerce_monad_lift(&mut self, e: Expr, expected: Expr) -> R<Option<Expr>> {
        let expected = self.m.instantiate_mvars(expected);
        let et = self.m.infer(e)?;
        let et = self.m.instantiate_mvars(et);
        let Some((n, beta)) = self.type_app(expected) else { return Ok(None) };
        let Some((m, alpha)) = self.type_app(et) else { return Ok(None) };
        let saved = self.save_elab();
        if self.m.is_def_eq(m, n)? {
            let Some(monad) = self.monad_inst(n)? else {
                self.restore_elab(&saved);
                return Ok(None);
            };
            // `Lean.Internal.coeM` with its `∀ a, CoeT α a β` instance synthesized.
            let r = (|| -> R<Option<Expr>> {
                let Some((u, v)) = self.type_ctor_levels(n)? else { return Ok(None) };
                let x = self.n("a");
                let coe_t = self.m.k().coe_t;
                let su = self.m.st().lv.succ(u);
                let ct = self.m.st().cnst(coe_t, &[su, su]);
                let saved_lctx = self.m.lctx();
                let a = self.m.push_local(x, alpha, None, BI::Default, false);
                let body = self.m.st().apps(ct, &[alpha, a, beta]);
                let pi = self.m.mk_forall(&[a], body);
                self.m.set_lctx(saved_lctx);
                let Some(inst) = self.m.synth_instance(pi?)? else { return Ok(None) };
                let coe_m = self.n("Lean.Internal.coeM");
                let f = self.m.st().cnst(coe_m, &[u, v]);
                let r = self.m.st().apps(f, &[m, alpha, beta, inst, monad, e]);
                Ok(Some(self.expand_coe(r)))
            })();
            return match r {
                Ok(Some(r)) => Ok(Some(r)),
                _ => {
                    self.restore_elab(&saved);
                    Ok(None)
                }
            };
        }
        self.restore_elab(&saved);
        // `liftM` through `MonadLiftT m n`, the domains of `m` and `n` at one universe.
        let (Some((u, v)), Some((u2, w))) = (self.type_ctor_levels(m)?, self.type_ctor_levels(n)?) else { return Ok(None) };
        let (su, su2) = (self.m.st().sort(u), self.m.st().sort(u2));
        if !self.m.is_def_eq(su, su2)? {
            return Ok(None);
        }
        let lift_t = self.n("MonadLiftT");
        let c = self.m.st().cnst(lift_t, &[u, v, w]);
        let ty = self.m.st().apps(c, &[m, n]);
        let Ok(Some(inst)) = self.m.synth_instance(ty) else { return Ok(None) };
        let lift_m = self.n("liftM");
        let f = self.m.st().cnst(lift_m, &[u, v, w]);
        let r = self.m.st().apps(f, &[m, n, inst, alpha, e]);
        let rt = self.m.infer(r)?;
        if self.m.is_def_eq(expected, rt)? {
            return Ok(Some(r));
        }
        // `liftCoeM` with `∀ a, CoeT α a β`; any failure is no coercion (Lean's `catch _ => return none`).
        let r = (|| -> R<Option<Expr>> {
            let Some(monad) = self.monad_inst(n)? else { return Ok(None) };
            let (ua, ub) = (self.m.get_level(alpha)?, self.m.get_level(beta)?);
            let coe_t = self.m.k().coe_t;
            let ct = self.m.st().cnst(coe_t, &[ua, ub]);
            let saved_lctx = self.m.lctx();
            let x = self.n("a");
            let a = self.m.push_local(x, alpha, None, BI::Default, false);
            let body = self.m.st().apps(ct, &[alpha, a, beta]);
            let pi = self.m.mk_forall(&[a], body);
            self.m.set_lctx(saved_lctx);
            let Some(coe) = self.m.synth_instance(pi?)? else { return Ok(None) };
            let lift_coe_m = self.n("Lean.Internal.liftCoeM");
            let f = self.m.st().cnst(lift_coe_m, &[u, v, w]);
            let r = self.m.st().apps(f, &[m, n, alpha, beta, inst, coe, monad, e]);
            let r = self.expand_coe(r);
            let rt = self.m.infer(r)?;
            Ok(self.m.is_def_eq(expected, rt)?.then_some(r))
        })();
        Ok(r.unwrap_or(None))
    }

    fn coerce_simple(&mut self, e: Expr, expected: Expr) -> R<Option<Expr>> {
        let coe_t = self.m.k().coe_t;
        if self.m.find(coe_t).is_none() {
            return Ok(None);
        }
        let et = self.m.infer(e)?;
        let u = self.m.get_level(et)?;
        let v = self.m.get_level(expected)?;
        let c = self.m.st().cnst(coe_t, &[u, v]);
        let ty = self.m.st().apps(c, &[et, e, expected]);
        match self.m.synth_instance(ty)? {
            Some(inst) => {
                let f = self.n("CoeT.coe");
                let f = self.m.st().cnst(f, &[u, v]);
                let r = self.m.st().apps(f, &[et, e, expected, inst]);
                let r = self.expand_coe(r);
                let rt = self.m.infer(r)?;
                if !self.m.is_def_eq(rt, expected)? {
                    return err("coerced expression has wrong type");
                }
                Ok(Some(r))
            }
            // `trySynthInstance`'s `.none`: the search found none. A search stuck on a metavariable (`.undef`) is the
            // `Stuck` error, which delays the coercion.
            None => Ok(None),
        }
    }

    pub fn coerce_to_function(&mut self, e: Expr) -> R<Option<Expr>> {
        let cf = self.m.k().coe_fun;
        if self.m.find(cf).is_none() {
            return Ok(None);
        }
        let a = self.m.infer(e)?;
        let u = self.m.get_level(a)?;
        let v = self.m.new_lmvar();
        let sv = self.m.st().sort(v);
        let arrow = self.m.st().pi(Name::ANON, BI::Default, a, sv);
        let g = self.m.new_mvar(arrow, MKind::Natural);
        let c = self.m.st().cnst(cf, &[u, v]);
        let ty = self.m.st().apps(c, &[a, g]);
        let inst = match self.m.synth_instance(ty) {
            Ok(Some(i)) => i,
            Ok(None) | Err(Ex::Stuck) => return Ok(None),
            Err(x) => return Err(x),
        };
        let f = self.n("CoeFun.coe");
        let f = self.m.st().cnst(f, &[u, v]);
        let r = self.m.st().apps(f, &[a, g, inst, e]);
        let r = self.expand_coe(r);
        Ok(Some(r))
    }

    pub fn coerce_to_sort(&mut self, e: Expr) -> R<Option<Expr>> {
        let cs = self.m.k().coe_sort;
        if self.m.find(cs).is_none() {
            return Ok(None);
        }
        let a = self.m.infer(e)?;
        let u = self.m.get_level(a)?;
        let v = self.m.new_lmvar();
        let sv = self.m.st().sort(v);
        let b = self.m.new_mvar(sv, MKind::Natural);
        let c = self.m.st().cnst(cs, &[u, v]);
        let ty = self.m.st().apps(c, &[a, b]);
        let inst = match self.m.synth_instance(ty) {
            Ok(Some(i)) => i,
            Ok(None) | Err(Ex::Stuck) => return Ok(None),
            Err(x) => return Err(x),
        };
        let f = self.n("CoeSort.coe");
        let f = self.m.st().cnst(f, &[u, v]);
        let r = self.m.st().apps(f, &[a, b, inst, e]);
        Ok(Some(self.expand_coe(r)))
    }

    /// `expandCoe`: unfold `@[coe_decl]` definitions (at instances transparency).
    pub fn expand_coe(&mut self, e: Expr) -> Expr {
        let e = self.m.instantiate_mvars(e);
        self.m.with_transparency(T::Instances, |m| expand_coe_go(m, e, 0))
    }

    // Universe levels.

    pub fn elab_level(&mut self, stx: &Syntax) -> R<Level> {
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.level_num {
            let v: u64 = stx.arg(0).atom_val().unwrap_or("0").parse().unwrap_or(0);
            return Ok(self.m.st().lv.of_nat(v));
        }
        if k == kk.num {
            let v: u64 = stx.arg(0).atom_val().unwrap_or("0").parse().unwrap_or(0);
            return Ok(self.m.st().lv.of_nat(v));
        }
        if k == kk.level_hole {
            return Ok(self.m.new_lmvar());
        }
        if k == kk.level_paren {
            return self.elab_level(&stx.arg(1));
        }
        if k == kk.level_add_lit {
            let l = self.elab_level(&stx.arg(0))?;
            let n = stx.arg(2);
            let v: u64 = n.arg(0).atom_val().or(n.atom_val()).unwrap_or("0").parse().unwrap_or(0);
            return Ok(self.m.st().lv.add_offset(l, v));
        }
        if k == kk.level_max || k == kk.level_imax {
            // Right to left, as Lean's `foldrM` from the last argument: auto-bound universes are bound in that order.
            let args = stx.arg(1).args().to_vec();
            let (last, rest) = args.split_last().ok_or(Ex::Error("max".into()))?;
            let mut r = self.elab_level(last)?;
            for a in rest.iter().rev() {
                let l = self.elab_level(a)?;
                r = if k == self.k.level_max { self.m.st().lv.max(l, r) } else { self.m.st().lv.imax(l, r) };
            }
            return Ok(r);
        }
        if let Some(n) = stx.ident_name() {
            if !self.level_names.contains(&n) {
                if self.auto_bound.is_none() || !self.auto_bound_level_ok(n) {
                    return err(format!("unknown universe level {}", self.m.st().names.display(n)));
                }
                self.level_names.push(n);
            }
            return Ok(self.m.st().lv.param(n));
        }
        if stx.kind() == self.k.level_ident {
            return self.elab_level(&stx.arg(0));
        }
        err(format!("unsupported level syntax {}", self.m.st().names.display(k)))
    }

    /// A fresh universe parameter `u_i`, the first unused (`mkFreshLevelParam`), the newest of `level_names`.
    pub fn fresh_level_param(&mut self) -> Level {
        let mut i = 1;
        loop {
            let n = self.m.st().names.of(&format!("u_{i}"));
            if !self.level_names.contains(&n) {
                self.level_names.push(n);
                return self.m.st().lv.param(n);
            }
            i += 1;
        }
    }

    /// Lean's `levelMVarToParam` (`LevelMVarToParam.main`): `e` with the subterms that have metavariables rebuilt, an
    /// assigned metavariable followed (its value applied to the arguments, head-beta-reduced), each unassigned
    /// universe metavariable a fresh parameter `u_i` not among the level names, and every `max`/`imax` of a level it
    /// visits rebuilt by `mkLevelMax'`/`mkLevelIMax'` (`updateMax!`); then instantiated. The new parameters join the
    /// level names when `record`, the extra ones otherwise.
    pub fn level_mvar_to_param(&mut self, e: Expr, record: bool) -> Expr {
        let mut taken: Vec<Name> = Vec::new();
        let mut cache = rustc_hash::FxHashMap::default();
        let r = self.l2p_main(e, &mut taken, &mut cache);
        if record {
            self.level_names.extend(taken);
        } else {
            self.extra_level_names.extend(taken);
        }
        self.m.instantiate_mvars(r)
    }

    fn l2p_main(&mut self, e: Expr, taken: &mut Vec<Name>, cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if !self.m.st().ex.has_any_mvar(e) {
            return e;
        }
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st().get(e) {
            E::Proj(n, i, x) => {
                let x = self.l2p_main(x, taken, cache);
                self.m.st().mk(E::Proj(n, i, x))
            }
            E::Pi(n, bi, t, b) => {
                let (t, b) = (self.l2p_main(t, taken, cache), self.l2p_main(b, taken, cache));
                self.m.st().pi(n, bi, t, b)
            }
            E::Lam(n, bi, t, b) => {
                let (t, b) = (self.l2p_main(t, taken, cache), self.l2p_main(b, taken, cache));
                self.m.st().lam(n, bi, t, b)
            }
            E::Let(n, t, v, b, nd) => {
                let (t, v, b) = (self.l2p_main(t, taken, cache), self.l2p_main(v, taken, cache), self.l2p_main(b, taken, cache));
                self.m.st().mk(E::Let(n, t, v, b, nd))
            }
            E::App(..) | E::MVar(_) => {
                let (f, args) = self.m.st().app_args(e);
                let args = args.to_vec();
                self.l2p_app(f, &args, taken, cache)
            }
            E::MData(k, x) => {
                let x = self.l2p_main(x, taken, cache);
                self.m.st().mk(E::MData(k, x))
            }
            E::Const(n, us) => {
                let us: Vec<Level> = self.m.st().lv.list_get(us).to_vec();
                let us: Vec<Level> = us.into_iter().map(|u| self.l2p_level(u, taken)).collect();
                self.m.st().cnst(n, &us)
            }
            E::Sort(u) => {
                let u = self.l2p_level(u, taken);
                self.m.st().sort(u)
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }

    /// `visitApp`: an assigned metavariable at the head followed, its application head-beta-reduced.
    fn l2p_app(&mut self, f: Expr, args: &[Expr], taken: &mut Vec<Name>, cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let E::MVar(m) = self.m.st().get(f) {
            if let Some(v) = self.m.assignment(m) {
                let r = self.l2p_app(v, args, taken, cache);
                return self.m.st().head_beta(r);
            }
            let args: Vec<Expr> = args.iter().map(|&a| self.l2p_main(a, taken, cache)).collect();
            return self.m.st().apps(f, &args);
        }
        let f = self.l2p_main(f, taken, cache);
        let args: Vec<Expr> = args.iter().map(|&a| self.l2p_main(a, taken, cache)).collect();
        self.m.st().apps(f, &args)
    }

    /// `visitLevel`.
    fn l2p_level(&mut self, u: Level, taken: &mut Vec<Name>) -> Level {
        use crate::level::LNode;
        match self.m.st().lv.get(u) {
            LNode::Succ(v) => {
                let v = self.l2p_level(v, taken);
                self.m.st().lv.succ(v)
            }
            LNode::Max(a, b) => {
                let (a, b) = (self.l2p_level(a, taken), self.l2p_level(b, taken));
                self.m.st().lv.max(a, b)
            }
            LNode::IMax(a, b) => {
                let (a, b) = (self.l2p_level(a, taken), self.l2p_level(b, taken));
                self.m.st().lv.imax(a, b)
            }
            LNode::MVar(m) => {
                if let Some(v) = self.m.lassignment(m) {
                    return self.l2p_level(v, taken);
                }
                if !self.m.is_lassignable(m) {
                    return u;
                }
                let mut i = 1;
                let n = loop {
                    let n = self.m.st().names.of(&format!("u_{i}"));
                    if !self.level_names.contains(&n) && !taken.contains(&n) {
                        break n;
                    }
                    i += 1;
                };
                taken.push(n);
                let p = self.m.st().lv.param(n);
                self.m.lassign_set(m, p);
                p
            }
            _ => u,
        }
    }

    fn collect_level_mvars(&mut self, e: Expr, out: &mut Vec<u32>, seen: &mut rustc_hash::FxHashSet<Expr>) {
        if !self.m.st().ex.has_lmvar(e) || !seen.insert(e) {
            return;
        }
        let lv = |me: &mut Self, l: Level, out: &mut Vec<u32>| {
            let l = me.m.instantiate_level(l);
            me.level_mvars_of(l, out);
        };
        match self.m.st().get(e) {
            E::Sort(l) => lv(self, l, out),
            E::Const(_, us) => {
                let us: Vec<Level> = self.m.st().lv.list_get(us).to_vec();
                for l in us {
                    lv(self, l, out);
                }
            }
            E::App(f, a) => {
                self.collect_level_mvars(f, out, seen);
                self.collect_level_mvars(a, out, seen);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                self.collect_level_mvars(t, out, seen);
                self.collect_level_mvars(b, out, seen);
            }
            E::Let(_, t, v, b, _) => {
                self.collect_level_mvars(t, out, seen);
                self.collect_level_mvars(v, out, seen);
                self.collect_level_mvars(b, out, seen);
            }
            E::Proj(_, _, x) | E::MData(_, x) => self.collect_level_mvars(x, out, seen),
            _ => {}
        }
    }
    fn level_mvars_of(&self, l: Level, out: &mut Vec<u32>) {
        use crate::level::LNode;
        match self.m.st_ref().lv.get(l) {
            LNode::MVar(m) => {
                if !out.contains(&m) {
                    out.push(m)
                }
            }
            LNode::Succ(a) => self.level_mvars_of(a, out),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                self.level_mvars_of(a, out);
                self.level_mvars_of(b, out);
            }
            _ => {}
        }
    }
}

fn expand_coe_go<C: Core>(m: &mut C, e: Expr, depth: u32) -> Expr {
    if depth > 64 {
        return e;
    }
    let f = m.st().app_fn(e);
    if let E::Const(c, _) = m.st().get(f)
        && m.info().coe_decls.contains(&c)
        && let Some(e2) = m.unfold_definition(e)
    {
        let e2 = m.st().head_beta(e2);
        return expand_coe_go(m, e2, depth + 1);
    }
    // `Meta.transform`: an application is rebuilt as it is (`mkAppN`); binders are rebuilt by `mkLambdaFVars`,
    // `mkForallFVars` and `mkLetFVars`, which head-beta-reduce the binder types.
    match m.st().get(e) {
        E::App(..) => {
            let (f, args) = m.st().app_args(e);
            let f2 = expand_coe_go(m, f, depth + 1);
            let args2: Vec<Expr> = args.iter().map(|&a| expand_coe_go(m, a, depth + 1)).collect();
            m.st().apps(f2, &args2)
        }
        E::Lam(x, bi, t, b) => {
            let t2 = expand_coe_go(m, t, depth + 1);
            let t2 = m.st().head_beta(t2);
            let b2 = expand_coe_go(m, b, depth + 1);
            m.st().lam(x, bi, t2, b2)
        }
        E::Pi(x, bi, t, b) => {
            let t2 = expand_coe_go(m, t, depth + 1);
            let t2 = m.st().head_beta(t2);
            let b2 = expand_coe_go(m, b, depth + 1);
            m.st().pi(x, bi, t2, b2)
        }
        E::Let(x, t, v, b, nd) => {
            let t2 = expand_coe_go(m, t, depth + 1);
            let t2 = m.st().head_beta(t2);
            let v2 = expand_coe_go(m, v, depth + 1);
            let b2 = expand_coe_go(m, b, depth + 1);
            m.st().mk(E::Let(x, t2, v2, b2, nd))
        }
        E::MData(kv, x) => {
            let x2 = expand_coe_go(m, x, depth + 1);
            m.st().mdata(kv, x2)
        }
        E::Proj(s, i, x) => {
            let x2 = expand_coe_go(m, x, depth + 1);
            m.st().mk(E::Proj(s, i, x2))
        }
        _ => e,
    }
}

/// An entry of Lean's `auxLemmasExt`: the lemma and its key's flags besides the statement, whether it was made outside
/// the exporting context and whether it was to be tagged `@[defeq]`.
#[derive(Clone, Copy)]
pub struct AuxLemma {
    pub name: Name,
    pub private: bool,
    pub defeq: bool,
}
