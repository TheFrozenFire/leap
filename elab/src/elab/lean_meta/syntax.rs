//! Syntax and names between the elaborator and Lean objects.
//!
//! Lean's `Syntax`: `missing` (the scalar 0), `node info kind args` (1), `atom info val` (2) and
//! `ident info rawVal val preresolved` (3), each with its `SourceInfo`.
use super::MetaHost;
use crate::core::Core;
use crate::name::{Name, Part};
use crate::syntax::{Info, Node, Pre, Syntax as Stx};
use lean_rt::name::{mk_name_num, mk_name_str};
use lean_rt::obj::*;
use std::rc::Rc;

const NO_INFO: usize = 2;

/// The Lean name of a native name (persistent, cached).
pub fn lean_name<C: Core>(h: &mut MetaHost<C>, n: Name) -> O {
    if n.is_anon() {
        return bx(0);
    }
    if let Some(&o) = h.names.get(&n.0) {
        return o;
    }
    let names = &h.elab().m.st_ref().names;
    let (pre, part) = (names.prefix(n), names.part(n));
    let part = match part {
        Part::Str(s) => Ok(names.sym_str(s).to_string()),
        Part::Num(k) => Err(k),
    };
    let p = lean_name(h, pre);
    let o = match part {
        Ok(s) => mk_name_str(p, &s),
        Err(k) => mk_name_num(p, k as usize),
    };
    mark_persistent(o);
    h.names.insert(n.0, o);
    o
}

/// The native name of a Lean name.
pub fn native_name<C: Core>(h: &mut MetaHost<C>, o: O) -> Name {
    if is_scalar(o) {
        return Name::ANON;
    }
    // A persistent object is never freed, so its address names it for the run.
    let persistent = unsafe { (*o).rc == 0 };
    if persistent && let Some(&n) = h.native_names.get(&(o as usize)) {
        return n;
    }
    let n = unsafe {
        let pre = native_name(h, ctor_get(o, 0));
        let c = ctor_get(o, 1);
        let names = &mut h.elab().m.st().names;
        if tag(o) == 1 { names.str(pre, str_ref(c)) } else { names.num(pre, unbx(c) as u64) }
    };
    if persistent {
        h.native_names.insert(o as usize, n);
    }
    n
}

fn mk(tag: u8, fields: &[O]) -> O {
    unsafe {
        let o = alloc_ctor(tag, fields.len(), 0);
        for (i, f) in fields.iter().enumerate() {
            ctor_set(o, i, *f);
        }
        o
    }
}

fn list(xs: Vec<O>) -> O {
    let mut l = bx(0);
    for x in xs.into_iter().rev() {
        l = mk(1, &[x, l]);
    }
    l
}

/// Lean's `SourceInfo` of `i`, spanning the current module's text: `original` (with the leading and trailing
/// whitespace as `Substring.Raw`s), `synthetic` or `none`.
fn info_to_lean<C: Core>(h: &mut MetaHost<C>, i: Info) -> O {
    match i {
        Info::None => bx(NO_INFO),
        Info::Orig { lead, pos, trail, end } => {
            let src = h.source;
            let sub = |a: u32, b: u32| mk(0, &[src, bx(a as usize), bx(b as usize)]);
            mk(0, &[sub(lead, pos), bx(pos as usize), sub(end, trail), bx(end as usize)])
        }
        Info::Synth { pos, end, canonical } => unsafe {
            let o = alloc_ctor(1, 2, 1);
            ctor_set(o, 0, bx(pos as usize));
            ctor_set(o, 1, bx(end as usize));
            *ctor_scalar(o, 2, 0) = canonical as u8;
            o
        },
    }
}

/// The source information of a Lean `SourceInfo` (borrowed).
fn info_of_lean(o: O) -> Info {
    if is_scalar(o) {
        return Info::None;
    }
    let at = |p: O| unbx(p) as u32;
    unsafe {
        if tag(o) == 0 {
            let (leading, trailing) = (ctor_get(o, 0), ctor_get(o, 2));
            Info::Orig { lead: at(ctor_get(leading, 1)), pos: at(ctor_get(o, 1)), trail: at(ctor_get(trailing, 2)), end: at(ctor_get(o, 3)) }
        } else {
            Info::Synth { pos: at(ctor_get(o, 0)), end: at(ctor_get(o, 1)), canonical: *ctor_scalar(o, 2, 0) != 0 }
        }
    }
}

/// A native syntax tree as a Lean `Syntax` (owned).
pub fn to_lean<C: Core>(h: &mut MetaHost<C>, s: &Stx) -> O {
    match &*s.0 {
        Node::Missing => bx(0),
        Node::Atom(a) => mk(2, &[info_to_lean(h, s.1), mk_string(a)]),
        Node::Ident(n, pre) => {
            let val = lean_name(h, *n);
            let raw_s = h.elab().m.st_ref().names.display(*n);
            let len = raw_s.len();
            let raw = mk(0, &[mk_string(&raw_s), bx(0), bx(len)]);
            let pres = pre
                .iter()
                .map(|p| match p {
                    Pre::Namespace(ns) => mk(0, &[lean_name(h, *ns)]),
                    Pre::Decl(d, fields) => {
                        let fs = list(fields.iter().map(|f| mk_string(f)).collect());
                        mk(1, &[lean_name(h, *d), fs])
                    }
                })
                .collect();
            mk(3, &[info_to_lean(h, s.1), raw, val, list(pres)])
        }
        Node::Node(k, args) => {
            let kind = lean_name(h, *k);
            let a: Vec<O> = args.iter().map(|x| to_lean(h, x)).collect();
            let info = info_to_lean(h, s.1);
            mk(1, &[info, kind, lean_rt::prims::array::mk_array(&a)])
        }
    }
}

/// A Lean `Syntax` (borrowed) as a native syntax tree.
pub fn of_lean<C: Core>(h: &mut MetaHost<C>, o: O) -> Stx {
    if is_scalar(o) {
        return Stx::missing();
    }
    unsafe {
        match tag(o) {
            1 => {
                let k = native_name(h, ctor_get(o, 1));
                let args = ctor_get(o, 2);
                let v = (0..array_size(args)).map(|i| of_lean(h, array_get(args, i))).collect();
                Stx::with_info(Node::Node(k, v), info_of_lean(ctor_get(o, 0)))
            }
            2 => Stx::with_info(Node::Atom(str_ref(ctor_get(o, 1)).into()), info_of_lean(ctor_get(o, 0))),
            3 => {
                let n = native_name(h, ctor_get(o, 2));
                let mut pre = Vec::new();
                let mut l = ctor_get(o, 3);
                while !is_scalar(l) {
                    let p = ctor_get(l, 0);
                    if tag(p) == 0 {
                        pre.push(Pre::Namespace(native_name(h, ctor_get(p, 0))));
                    } else {
                        let d = native_name(h, ctor_get(p, 0));
                        let mut fs: Vec<Rc<str>> = Vec::new();
                        let mut fl = ctor_get(p, 1);
                        while !is_scalar(fl) {
                            fs.push(str_ref(ctor_get(fl, 0)).into());
                            fl = ctor_get(fl, 1);
                        }
                        pre.push(Pre::Decl(d, fs));
                    }
                    l = ctor_get(l, 1);
                }
                Stx::with_info(Node::Ident(n, pre), info_of_lean(ctor_get(o, 0)))
            }
            _ => Stx::missing(),
        }
    }
}
