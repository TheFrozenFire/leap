//! Snapshot of the environment: names, their interning tables, and the declarations.
use super::{Decl, Environment, Hints, Identity, Kind, NameKey, Rule};
use crate::snapshot::{Rd, Snap, W};

impl Snap for NameKey {
    fn put(&self, w: &mut W) {
        match self {
            NameKey::Root => 0u8.put(w),
            NameKey::Str(p, s) => {
                (1u8, *p).put(w);
                s.put(w);
            }
            NameKey::Num(p, n) => {
                (2u8, *p).put(w);
                n.put(w);
            }
        }
    }
    fn get(r: &mut Rd) -> Self {
        match u8::get(r) {
            0 => NameKey::Root,
            1 => {
                let p = u32::get(r);
                NameKey::Str(p, Snap::get(r))
            }
            _ => {
                let p = u32::get(r);
                NameKey::Num(p, Snap::get(r))
            }
        }
    }
}

impl Snap for Rule {
    fn put(&self, w: &mut W) {
        (self.ctor, self.nfields, self.rhs).put(w);
    }
    fn get(r: &mut Rd) -> Self {
        let (ctor, nfields, rhs) = Snap::get(r);
        Rule { ctor, nfields, rhs }
    }
}

impl Snap for Hints {
    fn put(&self, w: &mut W) {
        match self {
            Hints::Opaque => (0u8, 0u32).put(w),
            Hints::Abbrev => (1u8, 0u32).put(w),
            Hints::Regular(h) => (2u8, *h).put(w),
        }
    }
    fn get(r: &mut Rd) -> Self {
        match <(u8, u32)>::get(r) {
            (0, _) => Hints::Opaque,
            (1, _) => Hints::Abbrev,
            (_, h) => Hints::Regular(h),
        }
    }
}

impl Snap for Kind {
    fn put(&self, w: &mut W) {
        match self {
            Kind::Axiom => 0u8.put(w),
            Kind::Definition { value, hints } => {
                (1u8, *value).put(w);
                hints.put(w);
            }
            Kind::Opaque => 2u8.put(w),
            Kind::Inductive { params, indices, ctors, recursive, reflexive, nested, all } => {
                (3u8, *params, *indices).put(w);
                ctors.put(w);
                recursive.put(w);
                reflexive.put(w);
                nested.put(w);
                all.put(w);
            }
            Kind::Constructor { induct, params, fields } => {
                (4u8, *induct).put(w);
                (*params, *fields).put(w);
            }
            Kind::Recursor { params, indices, motives, minors, rules, k, induct } => {
                (5u8, *params, *indices).put(w);
                (*motives, *minors).put(w);
                rules.put(w);
                (*k, *induct).put(w);
            }
            Kind::Quot(s) => {
                6u8.put(w);
                s.put(w);
            }
        }
    }
    fn get(r: &mut Rd) -> Self {
        match u8::get(r) {
            0 => Kind::Axiom,
            1 => {
                let value = u32::get(r);
                Kind::Definition { value, hints: Snap::get(r) }
            }
            2 => Kind::Opaque,
            3 => {
                let (params, indices) = Snap::get(r);
                let ctors = Snap::get(r);
                let recursive = Snap::get(r);
                let reflexive = Snap::get(r);
                let nested = Snap::get(r);
                Kind::Inductive { params, indices, ctors, recursive, reflexive, nested, all: Snap::get(r) }
            }
            4 => {
                let induct = u32::get(r);
                let (params, fields) = Snap::get(r);
                Kind::Constructor { induct, params, fields }
            }
            5 => {
                let (params, indices) = Snap::get(r);
                let (motives, minors) = Snap::get(r);
                let rules = Snap::get(r);
                let (k, induct) = Snap::get(r);
                Kind::Recursor { params, indices, motives, minors, rules, k, induct }
            }
            _ => Kind::Quot(Snap::get(r)),
        }
    }
}

impl Snap for Identity {
    fn put(&self, w: &mut W) {
        match self {
            Identity::Body { value, theorem } => {
                0u8.put(w);
                (*value, *theorem).put(w);
            }
            Identity::Inductive { params, indices, ctors, all, nested, recursive, reflexive, unsafe_ } => {
                1u8.put(w);
                (*params, *indices).put(w);
                ctors.put(w);
                all.put(w);
                (*nested, *recursive, *reflexive).put(w);
                unsafe_.put(w);
            }
            Identity::Constructor { induct, params, fields, unsafe_ } => {
                2u8.put(w);
                (*induct, *params, *fields).put(w);
                unsafe_.put(w);
            }
        }
    }
    fn get(r: &mut Rd) -> Self {
        match u8::get(r) {
            0 => {
                let (value, theorem) = Snap::get(r);
                Identity::Body { value, theorem }
            }
            1 => {
                let (params, indices) = Snap::get(r);
                let ctors = Snap::get(r);
                let all = Snap::get(r);
                let (nested, recursive, reflexive) = Snap::get(r);
                let unsafe_ = Snap::get(r);
                Identity::Inductive { params, indices, ctors, all, nested, recursive, reflexive, unsafe_ }
            }
            2 => {
                let (induct, params, fields) = Snap::get(r);
                let unsafe_ = Snap::get(r);
                Identity::Constructor { induct, params, fields, unsafe_ }
            }
            _ => panic!("invalid declaration identity"),
        }
    }
}

impl Snap for Decl {
    fn put(&self, w: &mut W) {
        self.name.put(w);
        self.params.put(w);
        self.ty.put(w);
        self.kind.put(w);
        (self.unsafe_, self.partial).put(w);
        self.identity.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        let name = Snap::get(r);
        let params = Snap::get(r);
        let ty = Snap::get(r);
        let kind = Snap::get(r);
        let (unsafe_, partial) = Snap::get(r);
        let identity = Snap::get(r);
        Decl { name, params, ty, kind, unsafe_, partial, identity }
    }
}

impl Snap for Environment {
    fn put(&self, w: &mut W) {
        self.decls.put(w);
        self.names.put(w);
        self.name_map.put(w);
        self.name_keys.put(w);
        self.name_intern.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        Environment {
            decls: Snap::get(r),
            names: Snap::get(r),
            name_map: Snap::get(r),
            name_keys: Snap::get(r),
            name_intern: Snap::get(r),
        }
    }
}
