//! Command scopes between the native elaborator and Lean code. A command Lean code runs sees the scopes of the code that
//! runs it and leaves its changes there (`Command.State.scopes`, innermost first): the native scope stack goes to
//! Lean's list in a command's frame, and Lean's list replaces the native stack when a command Lean code runs starts and
//! when a Lean command returns. The fields Lean's scopes do not hold (active namespaces, local instances and attribute
//! entries, local macros) stay the native scope's of the same depth, or are the enclosing scope's for a new one.
use crate::elab::lean_meta::lend::Lend as _;
use super::{syntax, MetaHost};
use crate::core::Core;
use crate::elab::{Elab, OpenDecl, Scope, command::OuterScope};
use crate::name::Name;
use lean_rt::{interp::{R, Rt}, obj::*};

type H<C> = MetaHost<C>;

fn cons(x: O, l: O) -> O {
    unsafe {
        let c = alloc_ctor(1, 2, 0);
        ctor_set(c, 0, x);
        ctor_set(c, 1, l);
        c
    }
}

fn name_list<C: Core>(h: &mut H<C>, ns: &[Name]) -> O {
    ns.iter().rev().fold(bx(0), |l, &n| cons(syntax::lean_name(h, n), l))
}

/// Lean's `openDecls` (newest first) of the native `opens` (oldest first).
pub(super) fn open_decls<C: Core>(h: &mut H<C>, opens: &[OpenDecl]) -> O {
    let mut l = bx(0);
    for o in opens {
        let d = unsafe {
            match o {
                OpenDecl::Simple(ns, exs) => {
                    let ex = name_list(h, exs);
                    let d = alloc_ctor(0, 2, 0);
                    ctor_set(d, 0, syntax::lean_name(h, *ns));
                    ctor_set(d, 1, ex);
                    d
                }
                OpenDecl::Explicit(id, decl) => {
                    let d = alloc_ctor(1, 2, 0);
                    ctor_set(d, 0, syntax::lean_name(h, *id));
                    ctor_set(d, 1, syntax::lean_name(h, *decl));
                    d
                }
            }
        };
        l = cons(d, l);
    }
    l
}

/// The names of the Lean `List Name` `l` (borrowed).
pub(super) fn names_of<C: Core>(h: &mut H<C>, mut l: O) -> Vec<Name> {
    let mut out = Vec::new();
    while !is_scalar(l) {
        out.push(syntax::native_name(h, unsafe { ctor_get(l, 0) }));
        l = unsafe { ctor_get(l, 1) };
    }
    out
}

/// The header a scope was opened with as Lean has it: the component (`namespace A.B` opens `A`, then `B`).
fn header_string<C: Core>(h: &mut H<C>, header: Name) -> String {
    h.elab_held().m.st_ref().names.last_str(header).unwrap_or("").to_string()
}

/// Lean's `Scope` of the native `scope`, opened with `header`.
fn to_lean<C: Core>(rt: &mut Rt<H<C>>, header: Name, scope: &Scope) -> R<O> {
    let f = rt.find_str("Leap.mkScope").expect("Leap.mkScope");
    let h = header_string(&mut rt.host, header);
    let opts = super::options::of_scope(rt, &scope.options)?;
    let ns = syntax::lean_name(&mut rt.host, scope.ns);
    let opens = open_decls(&mut rt.host, &scope.opens);
    let levels = super::frame::encode_levels(rt, &scope.univs);
    let decls: Vec<O> = scope.var_decls.iter().map(|d| syntax::to_lean(&mut rt.host, d)).collect();
    let uids: Vec<O> = scope.var_uids.iter().map(|&u| syntax::lean_name(&mut rt.host, u)).collect();
    let included = name_list(&mut rt.host, &scope.includes);
    let omitted = name_list(&mut rt.host, &scope.omits);
    let args = [mk_string(&h), opts, ns, opens, levels, lean_rt::prims::array::mk_array(&decls), lean_rt::prims::array::mk_array(&uids),
        included, omitted];
    let mut args: Vec<u64> = args.iter().map(|&o| o as u64).collect();
    args.extend([scope.noncomputable, scope.public, scope.meta, scope.expose].map(|b| b as u64));
    Ok(rt.call(f, &args)? as O)
}

/// The header of the native current scope.
fn current_header<C: Core>(rt: &mut Rt<H<C>>) -> Name {
    rt.elab().scopes.last().map_or(Name::ANON, |o| o.header)
}

/// The current native scope's header as Lean has it.
pub(super) fn current_header_string<C: Core>(rt: &mut Rt<H<C>>) -> String {
    let h = current_header(rt);
    header_string(&mut rt.host, h)
}

/// The scopes around the native current one, innermost first: the tail of Lean's `scopes`. Made once per scope stack.
pub(super) fn outer<C: Core>(rt: &mut Rt<H<C>>) -> R<O> {
    let generation = rt.elab().scope_generation;
    if let Some((g, l)) = rt.host.outer_scopes && g == generation {
        inc(l);
        return Ok(l);
    }
    let stack: Vec<(Name, Scope)> = {
        let e = rt.elab();
        (0..e.scopes.len()).map(|d| (if d == 0 { Name::ANON } else { e.scopes[d - 1].header }, e.scopes[d].saved.clone())).collect()
    };
    let mut l = bx(0);
    for (header, scope) in &stack {
        let s = to_lean(rt, *header, scope)?;
        l = cons(s, l);
    }
    inc(l);
    if let Some((_, old)) = rt.host.outer_scopes.replace((generation, l)) {
        dec(old);
    }
    Ok(l)
}

/// Lean's `scopes` of the native stack, innermost first.
pub(super) fn all<C: Core>(rt: &mut Rt<H<C>>) -> R<O> {
    let header = current_header(rt);
    let scope = rt.elab().scope.clone();
    let current = to_lean(rt, header, &scope)?;
    let rest = outer(rt)?;
    Ok(cons(current, rest))
}

/// The components of the tuple `o` of `n` (`a × b × …`).
fn tuple(mut o: O, n: usize) -> Vec<O> {
    let mut out = Vec::with_capacity(n);
    for _ in 1..n {
        out.push(unsafe { ctor_get(o, 0) });
        o = unsafe { ctor_get(o, 1) };
    }
    out.push(o);
    out
}

/// The native scope stack at a command frame's entry. A forwarded command may replace it
/// temporarily, for example when a Verso code block uses its own `Command.State`.
#[derive(Default)]
pub(super) struct CommandFrame {
    original: Option<(Scope, Vec<OuterScope>)>,
}

impl CommandFrame {
    /// The stack at the frame's entry, with the local entries the stack holds now at each depth: they are the
    /// environment's (`crate::elab::local_entries`), and leave with the layers Lean code drops.
    pub(super) fn restore<C: Core>(self, elab: &mut Elab<C>) {
        if let Some((mut current, mut outer)) = self.original {
            let now: Vec<&Scope> = elab.scopes.iter().map(|o| &o.saved).chain(std::iter::once(&elab.scope)).collect();
            for (d, scope) in outer.iter_mut().map(|o| &mut o.saved).chain(std::iter::once(&mut current)).enumerate() {
                if let Some(now) = now.get(d) {
                    scope.take_local_entries(now);
                }
            }
            elab.scope = current;
            elab.scopes = outer;
            elab.scope_generation += 1;
        }
    }
}

/// The native stack of Lean's `scopes` (`list`, borrowed, innermost first).
pub(super) fn set_native<C: Core>(rt: &mut Rt<H<C>>, list: O) -> R<crate::meta::R<()>> {
    let f = rt.find_str("Leap.scopeParts").expect("Leap.scopeParts");
    let base = super::env::State(super::options::of_scope(rt, &Default::default())?);
    let mut lean = Vec::new();
    let mut l = list;
    while !is_scalar(l) {
        lean.push(unsafe { ctor_get(l, 0) });
        l = unsafe { ctor_get(l, 1) };
    }
    lean.reverse();
    let old: Vec<Scope> = {
        let e = rt.elab();
        e.scopes.iter().map(|o| o.saved.clone()).chain(std::iter::once(e.scope.clone())).collect()
    };
    let mut stack: Vec<(Name, Scope)> = Vec::new();
    for (d, &s) in lean.iter().enumerate() {
        let out = rt.call_borrowing(f, &[base.0 as u64, s as u64, bx(0) as u64])? as O;
        let t = super::env::State(super::env::est_value(rt, out, "command scope")?);
        let p = tuple(t.0, 13);
        let h = &mut rt.host;
        let header = unsafe { str_ref(p[0]) }.to_string();
        let header = if header.is_empty() { Name::ANON } else { h.elab_held().m.st().names.str(Name::ANON, &header) };
        let mut scope = match old.get(d) {
            Some(s) => s.clone(),
            None => {
                let mut s = stack.last().map(|x| x.1.clone()).unwrap_or_default();
                s.simp_depth = d;
                s
            }
        };
        let opts = unsafe { ctor_get(p[1], 0) };
        let changes = unsafe { ctor_get(p[1], 1) };
        let entries = (0..unsafe { array_size(changes) }).map(|i| unsafe {
            let kv = array_get(changes, i);
            (str_ref(ctor_get(kv, 0)).to_string(), str_ref(ctor_get(kv, 1)).to_string())
        }).collect();
        scope.options = super::ScopeOptions::forwarded(opts, entries);
        scope.ns = syntax::native_name(h, p[2]);
        let mut opens = Vec::new();
        let mut o = p[3];
        while !is_scalar(o) {
            let d = unsafe { ctor_get(o, 0) };
            opens.push(unsafe {
                if tag(d) == 0 {
                    OpenDecl::Simple(syntax::native_name(h, ctor_get(d, 0)), names_of(h, ctor_get(d, 1)))
                } else {
                    OpenDecl::Explicit(syntax::native_name(h, ctor_get(d, 0)), syntax::native_name(h, ctor_get(d, 1)))
                }
            });
            o = unsafe { ctor_get(o, 1) };
        }
        opens.reverse();
        scope.opens = std::rc::Rc::new(opens);
        let mut univs = names_of(h, p[4]);
        univs.reverse();
        scope.univs = univs;
        scope.var_decls = (0..unsafe { array_size(p[5]) }).map(|i| syntax::of_lean(h, unsafe { array_get(p[5], i) })).collect();
        scope.var_uids = (0..unsafe { array_size(p[6]) }).map(|i| syntax::native_name(h, unsafe { array_get(p[6], i) })).collect();
        scope.includes = names_of(h, p[7]);
        scope.omits = names_of(h, p[8]);
        scope.noncomputable = unbx(p[9]) != 0;
        scope.public = unbx(p[10]) != 0;
        scope.meta = unbx(p[11]) != 0;
        scope.expose = unbx(p[12]) != 0;
        let (decls, uids) = (scope.var_decls.clone(), scope.var_uids.clone());
        scope.vars = match h.elab_held().vars_of_decls(&decls, &uids) {
            Ok(v) => v,
            Err(e) => return Ok(Err(e)),
        };
        stack.push((header, scope));
    }
    let e = rt.elab();
    let mut stack = stack.into_iter();
    let (_, mut current) = stack.next().expect("a scope");
    let mut outer = Vec::new();
    for (header, scope) in stack {
        outer.push(OuterScope { header, saved: std::mem::replace(&mut current, scope) });
    }
    e.follow_lean_scopes(&outer, &current);
    let previous = (std::mem::replace(&mut e.scope, current), std::mem::replace(&mut e.scopes, outer));
    e.scope_generation += 1;
    if let Some(frame) = &mut rt.host.scope_frame {
        frame.original.get_or_insert(previous);
    }
    Ok(Ok(()))
}
