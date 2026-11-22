//! The lexical part of a term reader across postponement and native/interpreted calls.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env::State, frame, options, syntax};
use crate::core::Core;
use crate::elab::{OpenDecl, SavedTermContext};
use crate::name::Name;
use crate::syntax::Syntax;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use std::rc::Rc;

/// Interpreted fixed elaborators carry Lean closures. Native expansions extend the caller's macro stack.
#[derive(Clone, Default)]
pub(in crate::elab) struct TermReader {
    macros: Option<Rc<State>>,
    pub(in crate::elab) fixed: crate::elab::do_elab::FixedScope,
    pub(in crate::elab) expansions: im::Vector<(Syntax, Syntax)>,
}

impl std::fmt::Debug for TermReader {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TermReader").field("expansions", &self.expansions.len()).finish_non_exhaustive()
    }
}

impl TermReader {
    fn from_lean(macros: O, fixed: O) -> Self {
        let macros = (!is_scalar(macros)).then(|| Rc::new(State::retain(macros)));
        let fixed = crate::elab::do_elab::FixedScope::from_lean(unsafe { Ref::from_raw(fixed) });
        Self { macros, fixed, expansions: Default::default() }
    }
}

fn decl_name<C: Core>(host: &mut MetaHost<C>, name: O) -> Name {
    if is_scalar(name) { Name::ANON } else { syntax::native_name(host, unsafe { ctor_get(name, 0) }) }
}

fn open_decls<C: Core>(host: &mut MetaHost<C>, mut list: O) -> Vec<OpenDecl> {
    let mut result = Vec::new();
    while !is_scalar(list) {
        unsafe {
            let d = ctor_get(list, 0);
            let name = syntax::native_name(host, ctor_get(d, 0));
            let arg = ctor_get(d, 1);
            result.push(if tag(d) == 0 {
                let mut hidden = Vec::new();
                let mut tail = arg;
                while !is_scalar(tail) {
                    hidden.push(syntax::native_name(host, ctor_get(tail, 0)));
                    tail = ctor_get(tail, 1);
                }
                OpenDecl::Simple(name, hidden)
            } else {
                OpenDecl::Explicit(name, syntax::native_name(host, arg))
            });
            list = ctor_get(list, 1);
        }
    }
    result.reverse();
    result
}

/// Take the fields from the synthetic metavariable's own `Term.SavedContext`.
pub(super) fn saved<C: Core>(rt: &mut Rt<MetaHost<C>>, ctx: O) -> R<Rc<SavedTermContext>> {
    unsafe {
        let opts = ctor_get(ctx, 1);
        inc(opts);
        let mut result = options::with_native(rt, opts, |rt| rt.elab().save_term_context())?;
        result.decl_name = decl_name(&mut rt.host, ctor_get(ctx, 0));
        result.opens = Rc::new(open_decls(&mut rt.host, ctor_get(ctx, 2)));
        result.reader = TermReader::from_lean(ctor_get(ctx, 3), ctor_get(ctx, 5));
        result.level_names = frame::decode_levels(rt, ctor_get(ctx, 4));
        result.err_to_sorry = *ctor_scalar(ctx, ctor_num_objs(ctx), 0) != 0;
        Ok(Rc::new(result))
    }
}

/// Install an interpreted caller's term reader around native `elabTerm`.
pub(super) fn with_caller<C: Core, T>(rt: &mut Rt<MetaHost<C>>, term: O, core: O, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> R<T> {
    let fields = super::fun(rt, "Leap.termReaderFields");
    let fields = State(rt.call_borrowing(fields, &[term as u64, core as u64])? as O);
    let (name, opens, reader, flags) = unsafe {
        let pair = ctor_get(fields.0, 1);
        let rest = ctor_get(pair, 1);
        let fixed_and_flags = ctor_get(rest, 1);
        (decl_name(&mut rt.host, ctor_get(fields.0, 0)), open_decls(&mut rt.host, ctor_get(pair, 0)),
            TermReader::from_lean(ctor_get(rest, 0), ctor_get(fixed_and_flags, 0)), unbx(ctor_get(fixed_and_flags, 1)))
    };
    let check = super::fun(rt, "Leap.termChecksDeprecation");
    let check = rt.call_borrowing(check, &[term as u64])? != 0;
    let e = rt.elab();
    let check = std::mem::replace(&mut e.check_deprecated, check);
    let name = std::mem::replace(&mut e.decl_name, name);
    let opens = std::mem::replace(&mut e.scope.opens, Rc::new(opens));
    let reader = std::mem::replace(&mut e.term_reader, reader);
    let save_rec_app_syntax = std::mem::replace(&mut e.save_rec_app_syntax, flags & 1 != 0);
    let noncomputable = std::mem::replace(&mut e.scope.noncomputable, flags & 2 != 0);
    let result = f(rt);
    let e = rt.elab();
    e.save_rec_app_syntax = save_rec_app_syntax;
    e.scope.noncomputable = noncomputable;
    e.term_reader = reader;
    e.scope.opens = opens;
    e.decl_name = name;
    e.check_deprecated = check;
    Ok(result)
}

/// The macro stack of a new interpreted frame, owned by the caller.
pub(super) fn macro_stack<C: Core>(rt: &mut Rt<MetaHost<C>>) -> O {
    let reader = rt.elab().term_reader.clone();
    let mut stack = reader.macros.as_ref().map_or(bx(0), |base| { inc(base.0); base.0 });
    for (before, after) in reader.expansions.iter() {
        let entry = syntax::mk(0, &[syntax::to_lean(&mut rt.host, before), syntax::to_lean(&mut rt.host, after)]);
        stack = syntax::mk(1, &[entry, stack]);
    }
    stack
}
