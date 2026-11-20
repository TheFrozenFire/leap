//! The lexical part of a term reader across postponement and native/interpreted calls.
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
    inherited: Option<Rc<InheritedReader>>,
    pub(in crate::elab) expansions: im::Vector<(Syntax, Syntax)>,
}

struct InheritedReader {
    macros: State,
    fixed: State,
}

impl std::fmt::Debug for TermReader {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TermReader").field("expansions", &self.expansions.len()).finish_non_exhaustive()
    }
}

impl TermReader {
    fn from_lean(macros: O, fixed: O) -> Self {
        let inherited = (!is_scalar(macros) || unsafe { array_size(fixed) } != 0)
            .then(|| Rc::new(InheritedReader { macros: State::retain(macros), fixed: State::retain(fixed) }));
        Self { inherited, expansions: Default::default() }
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
        let mut result = options::with_native(rt, opts, |rt| rt.host.elab().save_term_context())?;
        result.decl_name = decl_name(&mut rt.host, ctor_get(ctx, 0));
        result.opens = open_decls(&mut rt.host, ctor_get(ctx, 2));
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
    let (name, opens, reader) = unsafe {
        let pair = ctor_get(fields.0, 1);
        let rest = ctor_get(pair, 1);
        (decl_name(&mut rt.host, ctor_get(fields.0, 0)), open_decls(&mut rt.host, ctor_get(pair, 0)),
            TermReader::from_lean(ctor_get(rest, 0), ctor_get(rest, 1)))
    };
    let e = rt.host.elab();
    let name = std::mem::replace(&mut e.decl_name, name);
    let opens = std::mem::replace(&mut e.scope.opens, opens);
    let reader = std::mem::replace(&mut e.term_reader, reader);
    let result = f(rt);
    let e = rt.host.elab();
    e.term_reader = reader;
    e.scope.opens = opens;
    e.decl_name = name;
    Ok(result)
}

/// The macro stack and fixed elaborators of a new interpreted frame, each owned by the caller.
pub(super) fn frame<C: Core>(rt: &mut Rt<MetaHost<C>>) -> [O; 2] {
    let reader = rt.host.elab().term_reader.clone();
    let (mut stack, fixed) = match &reader.inherited {
        Some(base) => {
            inc(base.macros.0);
            inc(base.fixed.0);
            (base.macros.0, base.fixed.0)
        }
        None => (bx(0), lean_rt::prims::array::mk_array(&[])),
    };
    for (before, after) in reader.expansions.iter() {
        let entry = syntax::mk(0, &[syntax::to_lean(&mut rt.host, before), syntax::to_lean(&mut rt.host, after)]);
        stack = syntax::mk(1, &[entry, stack]);
    }
    [stack, fixed]
}
