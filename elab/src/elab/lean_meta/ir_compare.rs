//! Module IR equality. One bijection relates the declared functions and every call to them.
use lean_rt::{name::NameKey, obj::*};
use rustc_hash::{FxHashMap, FxHashSet};

mod name_constants;
use name_constants::Constants;

/// Symbol references occupy specific fields of Lean.Compiler.IR.Basic.
#[derive(Clone, Copy)]
enum Role {
    Data, Decl, Body, Expr, Alts, Alt, DeclInfo, SymbolOption, Symbol, InitEntry,
    CtorInfo, Params, Param, Types, Type, Literal,
}

impl Role {
    fn field(self, tag: u8, index: usize, arity: usize) -> Self {
        match (self, tag, index) {
            (Self::Decl, _, 0) => Self::Symbol,
            (Self::Decl, _, 1) => Self::Params,
            (Self::Decl, _, 2) => Self::Type,
            (Self::Decl, 0, 3) => Self::Body,
            (Self::Decl, 0, 4) => Self::DeclInfo,
            (Self::DeclInfo, _, 0) => Self::SymbolOption,
            (Self::SymbolOption, 1, 0) => Self::Symbol,
            (Self::Body, 0, 1) | (Self::Body, 5, 4) | (Self::Body, 9, 2) => Self::Type,
            (Self::Body, 0, 2) => Self::Expr,
            (Self::Body, 1, 1) => Self::Params,
            (Self::Body, 1, 2) => Self::Body,
            (Self::Body, 9, 0) => Self::Symbol,
            (Self::Body, 9, 3) => Self::Alts,
            (Self::Body, 0..=8, i) if i + 1 == arity => Self::Body,
            (Self::Expr, 0, 0) | (Self::Expr, 2, 1) | (Self::Alt, 0, 0) => Self::CtorInfo,
            (Self::Expr, 6 | 7, 0) => Self::Symbol,
            (Self::Expr, 9, 0) | (Self::Param, 0, 1) => Self::Type,
            (Self::Expr, 11, 0) => Self::Literal,
            (Self::Type, 10, 0) => Self::SymbolOption,
            (Self::Type, 11, 0) | (Self::CtorInfo, 0, 0) => Self::Symbol,
            (Self::Type, 10 | 11, 1) => Self::Types,
            (Self::Alt, 0, 1) | (Self::Alt, 1, 0) => Self::Body,
            (Self::InitEntry, _, 0 | 1) => Self::Symbol,
            _ => Self::Data,
        }
    }

    fn item(self) -> Self {
        match self {
            Self::Alts => Self::Alt,
            Self::Params => Self::Param,
            Self::Types => Self::Type,
            _ => Self::Data,
        }
    }
}

/// Compare the code including scalar fields, which carry borrow and reference-count flags.
/// Only successful comparisons of plain data are memoized.
fn objects(
    a: O, b: O, role: Role, name_literal: bool, equal_data: &mut FxHashSet<(usize, usize)>,
    symbol: &mut impl FnMut(NameKey, NameKey) -> bool,
) -> bool {
    if matches!(role, Role::Symbol) {
        return symbol(NameKey(a), NameKey(b));
    }
    let data = matches!(role, Role::Data);
    let key = (a as usize, b as usize);
    if a == b && (data || is_scalar(a)) || data && equal_data.contains(&key) {
        return true;
    }
    if is_scalar(a) || is_scalar(b) {
        return false;
    }
    let equal = unsafe {
        let t = tag(a);
        if t != tag(b) { return false; }
        if t <= MAX_CTOR_TAG {
            let n = ctor_num_objs(a);
            if n != ctor_num_objs(b) { return false; }
            // Ignore allocator padding outside the smaller allocation.
            let bytes = ((*a).cs_sz as usize).min((*b).cs_sz as usize) - 8 - 8 * n;
            let scalars = |o| std::slice::from_raw_parts(ctor_scalar(o, n, 0) as *const u8, bytes);
            scalars(a) == scalars(b) && (name_literal && matches!(role, Role::Literal)
                || (0..n).all(|i| {
                    objects(ctor_get(a, i), ctor_get(b, i), role.field(t, i, n), name_literal, equal_data, symbol)
                }))
        } else {
            match t {
                ARRAY => {
                    let item = role.item();
                    array_size(a) == array_size(b) && (0..array_size(a)).all(|i| {
                        objects(array_get(a, i), array_get(b, i), item, name_literal, equal_data, symbol)
                    })
                }
                STRING => str_bytes(a) == str_bytes(b),
                SCALAR_ARRAY => {
                    let bytes = |o: O| std::slice::from_raw_parts(sarray_data(o) as *const u8, array_size(o) * (*o).other as usize);
                    (*a).other == (*b).other && bytes(a) == bytes(b)
                }
                MPZ => mpz_value(a) == mpz_value(b),
                _ => false,
            }
        }
    };
    if equal && data { equal_data.insert(key); }
    equal
}

pub(super) fn same(a: O, b: O) -> bool {
    objects(a, b, Role::Data, false, &mut FxHashSet::default(), &mut |_, _| unreachable!())
}

/// ReduceArity uses `Name.append`, which inserts `_redArg` before macro scopes.
/// Recover the declaration name with its full scope suffix intact.
fn without_red_arg(name: NameKey) -> Option<Obj> {
    let mut prefix = name.0;
    let mut scopes = smallvec::SmallVec::<[O; 12]>::new();
    unsafe {
        while !is_scalar(prefix) && tag(prefix) == 2 {
            scopes.push(prefix);
            prefix = ctor_get(prefix, 0);
        }
        if !scopes.is_empty() {
            if is_scalar(prefix) || str_bytes(ctor_get(prefix, 1)) != b"_hyg" {
                return None;
            }
            loop {
                if is_scalar(prefix) { return None; }
                scopes.push(prefix);
                let marker = tag(prefix) == 1 && str_bytes(ctor_get(prefix, 1)) == b"_@";
                prefix = ctor_get(prefix, 0);
                if marker { break; }
            }
        }
        if is_scalar(prefix) || tag(prefix) != 1 || str_bytes(ctor_get(prefix, 1)) != b"_redArg" {
            return None;
        }
        let mut base = ctor_get(prefix, 0);
        inc(base);
        for node in scopes.into_iter().rev() {
            let component = ctor_get(node, 1);
            inc(component);
            base = lean_rt::name::name_node(base, component, tag(node));
        }
        Some(Obj::from_raw(base))
    }
}

/// An imported declaration's known renaming applies through the same enclosing name
/// components, including the outer `_boxed` added by `Name.mkStr`.
pub(super) fn same_import(mut ours: NameKey, mut stock: NameKey, map: &FxHashMap<NameKey, NameKey>) -> bool {
    if map.is_empty() { return ours == stock; }
    loop {
        if let Some(&expected) = map.get(&stock) {
            return expected == ours;
        }
        if is_scalar(ours.0) || is_scalar(stock.0) {
            return ours == stock;
        }
        unsafe {
            if (tag(stock.0) == 2 || tag(ours.0) == 2)
                && let Some(base) = without_red_arg(stock)
                && let Some(&expected) = map.get(&NameKey(base.borrow().raw()))
            {
                return without_red_arg(ours).is_some_and(|name| NameKey(name.borrow().raw()) == expected);
            }
            if tag(ours.0) != tag(stock.0) || !same(ctor_get(ours.0, 1), ctor_get(stock.0, 1)) {
                return false;
            }
            ours = NameKey(ctor_get(ours.0, 0));
            stock = NameKey(ctor_get(stock.0, 0));
        }
    }
}

pub(super) fn same_init(a: O, b: O, mut symbol: impl FnMut(NameKey, NameKey) -> bool) -> bool {
    objects(a, b, Role::InitEntry, false, &mut FxHashSet::default(), &mut symbol)
}

pub(super) fn decl_name(d: O) -> NameKey {
    NameKey(unsafe { ctor_get(d, 0) })
}

fn lifted_name(mut name: NameKey) -> Option<NameKey> {
    while !is_scalar(name.0) && unsafe { tag(name.0) } == 1 {
        let suffix = unsafe { str_ref(ctor_get(name.0, 1)) };
        if matches!(suffix, "_boxed" | "_redArg") {
            name = NameKey(unsafe { ctor_get(name.0, 0) });
            continue;
        }
        let index = suffix.strip_prefix("_lam_").or_else(|| suffix.strip_prefix("_elam_"))?;
        return (!index.is_empty() && index.bytes().all(|c| c.is_ascii_digit())).then_some(name);
    }
    None
}

/// Compiler-generated closures whose calls are confined to this module. A public
/// signature, a Lean declaration, or linker/initializer metadata fixes the ABI of
/// the corresponding function and its wrappers.
pub(super) fn closure_candidates(decls: &[O], protected: impl IntoIterator<Item = NameKey>) -> Obj {
    let protected: FxHashSet<_> = protected.into_iter().filter_map(lifted_name).collect();
    let eligible: Vec<_> = decls.iter().copied()
        .filter(|&d| unsafe { tag(d) } == 0)
        .map(decl_name)
        .filter(|&name| lifted_name(name).is_some_and(|base| !protected.contains(&base)))
        .map(|name| {
            inc(name.0);
            unsafe { Obj::from_raw(name.0) }
        }).collect();
    Obj::array(eligible.into_iter())
}

/// The functions in one image. Functions without a generated name retain that name.
pub(super) struct Symbols {
    pub decls: Vec<O>,
    aux: Vec<bool>,
    index: FxHashMap<NameKey, usize>,
}

impl Symbols {
    pub fn new(decls: Vec<O>, mut is_aux: impl FnMut(NameKey) -> bool) -> Self {
        let index = decls.iter().enumerate().map(|(i, &d)| (decl_name(d), i)).collect();
        let aux = decls.iter().map(|&d| is_aux(decl_name(d))).collect();
        Self { decls, aux, index }
    }

    pub fn find(&self, n: NameKey) -> Option<usize> { self.index.get(&n).copied() }
}

#[derive(Clone, Copy)]
pub(super) enum Side { Ours, Stock }

/// A fingerprint of canonical code without symbol names, used to reject impossible candidates.
/// Only a decoded Name that refers to a local auxiliary can vary with the symbol pairing.
fn shape(d: O, name_literal: bool) -> u64 {
    use std::hash::{Hash, Hasher};
    fn visit(o: O, role: Role, name_literal: bool, hash: &mut impl Hasher) {
        if matches!(role, Role::Symbol) { return; }
        is_scalar(o).hash(hash);
        if is_scalar(o) {
            unbx(o).hash(hash);
            return;
        }
        unsafe {
            let t = tag(o);
            t.hash(hash);
            if t <= MAX_CTOR_TAG {
                let n = ctor_num_objs(o);
                n.hash(hash);
                if !name_literal || !matches!(role, Role::Literal) {
                    for i in 0..n { visit(ctor_get(o, i), role.field(t, i, n), name_literal, hash); }
                }
            } else if t == ARRAY {
                let item = role.item();
                let n = array_size(o);
                n.hash(hash);
                for i in 0..n { visit(array_get(o, i), item, name_literal, hash); }
            } else if t == STRING {
                str_bytes(o).hash(hash);
            }
        }
    }
    let mut hash = rustc_hash::FxHasher::default();
    name_literal.hash(&mut hash);
    visit(d, Role::Decl, name_literal, &mut hash);
    hash.finish()
}

struct Match<'a, Code, Global> {
    ours: &'a Symbols,
    stock: &'a Symbols,
    ours_constants: Constants<'a>,
    stock_constants: Constants<'a>,
    forward: Vec<Option<usize>>,
    reverse: Vec<Option<usize>>,
    pairs: Vec<(usize, usize)>,
    names_in_code: Vec<(usize, usize, usize)>,
    code: Code,
    global: Global,
}

impl<Code, Global> Match<'_, Code, Global>
where
    Code: FnMut(Side, usize) -> O,
    Global: Fn(NameKey, NameKey) -> bool,
{
    fn name(&self, ours: NameKey, stock: NameKey) -> bool {
        match (self.ours.find(ours), self.stock.find(stock)) {
            (Some(a), Some(b)) => self.forward[a] == Some(b),
            (None, None) => (self.global)(ours, stock),
            _ => false,
        }
    }

    fn extend(&mut self, a: usize, b: usize) -> bool {
        let mut pending = vec![(a, b)];
        while let Some((a, b)) = pending.pop() {
            if let Some(used) = self.forward[a] {
                if used == b { continue; }
                return false;
            }
            if self.reverse[b].is_some() {
                return false;
            }
            if !(self.ours.aux[a] && self.stock.aux[b])
                && decl_name(self.ours.decls[a]) != decl_name(self.stock.decls[b])
            {
                return false;
            }
            let x = (self.code)(Side::Ours, a);
            let y = (self.code)(Side::Stock, b);
            self.forward[a] = Some(b);
            self.reverse[b] = Some(a);
            self.pairs.push((a, b));
            let mut equal = |name_literal| {
                objects(x, y, Role::Decl, name_literal, &mut FxHashSet::default(), &mut |x, y| {
                    match (self.ours.find(x), self.stock.find(y)) {
                        (Some(a), Some(b)) => { pending.push((a, b)); true }
                        (None, None) => (self.global)(x, y),
                        _ => false,
                    }
                })
            };
            let ours_name = self.ours_constants.name(a);
            let stock_name = self.stock_constants.name(b);
            let target = |name: Option<&name_constants::NameValue>| name.and_then(|n| n.declaration);
            match (target(ours_name), target(stock_name)) {
                (Some(x), Some(y)) => {
                    if !equal(true) { return false; }
                    // The Name can check a symbol pairing but cannot itself introduce one.
                    self.names_in_code.push((self.pairs.len(), x, y));
                }
                (None, None) => {
                    if let (Some(x), Some(y)) = (ours_name, stock_name) {
                        if !lean_rt::name::name_eq(x.value.borrow(), y.value.borrow()) { return false; }
                    }
                    if !equal(false) { return false; }
                }
                _ => return false,
            }
        }
        self.names_in_code.iter().all(|&(_, a, b)| {
            self.forward[a].is_none_or(|i| i == b) && self.reverse[b].is_none_or(|i| i == a)
        })
    }

    fn restore(&mut self, checkpoint: usize) {
        self.names_in_code.truncate(self.names_in_code.partition_point(|&(len, _, _)| len <= checkpoint));
        for (a, b) in self.pairs.drain(checkpoint..) {
            self.forward[a] = None;
            self.reverse[b] = None;
        }
    }

    /// Retain the originally named declaration when possible, then try other compatible
    /// auxiliaries. Undo that choice if later code or metadata requires a different pairing.
    fn remaining(
        &mut self, from: usize, shapes: &[u64], candidates: &FxHashMap<u64, Vec<usize>>,
        finish: &mut impl FnMut(&dyn Fn(NameKey, NameKey) -> bool) -> bool,
    ) -> bool {
        let Some(a) = (from..self.ours.decls.len()).find(|&i| self.forward[i].is_none()) else {
            return finish(&|a, b| self.name(a, b));
        };
        let checkpoint = self.pairs.len();
        let group = &candidates[&shapes[a]];
        let same = self.stock.find(decl_name(self.ours.decls[a])).filter(|b| group.contains(b));
        for b in same.into_iter().chain(group.iter().copied().filter(|&b| Some(b) != same)) {
            if self.reverse[b].is_none() && self.extend(a, b) && self.remaining(a + 1, shapes, candidates, finish) {
                return true;
            }
            self.restore(checkpoint);
        }
        false
    }
}

/// The public API and initializer roots fix their descendants before we match disconnected helpers.
pub(super) fn bijection(
    ours: &Symbols, stock: &Symbols,
    code: impl FnMut(Side, usize) -> O,
    global: impl Fn(NameKey, NameKey) -> bool,
    roots: &[(NameKey, NameKey)],
    mut finish: impl FnMut(&dyn Fn(NameKey, NameKey) -> bool) -> bool,
) -> Option<Vec<(NameKey, NameKey)>> {
    if ours.decls.len() != stock.decls.len() { return None; }
    let mut m = Match {
        ours, stock, forward: vec![None; ours.decls.len()], reverse: vec![None; stock.decls.len()],
        ours_constants: Constants::new(ours),
        stock_constants: Constants::new(stock),
        pairs: Vec::new(), names_in_code: Vec::new(), global, code,
    };
    for (a, b) in roots.iter().copied().chain(ours.decls.iter().zip(&ours.aux).filter_map(|(&d, &aux)| {
        (!aux).then(|| { let name = decl_name(d); (name, name) })
    })) {
        match (ours.find(a), stock.find(b)) {
            (Some(a), Some(b)) if m.extend(a, b) => {}
            (None, None) if (m.global)(a, b) => {}
            _ => return None,
        }
    }
    let mut stock_by_shape: FxHashMap<u64, Vec<usize>> = FxHashMap::default();
    for i in (0..stock.decls.len()).filter(|&i| m.reverse[i].is_none()) {
        let paired_name = m.stock_constants.name(i).and_then(|name| name.declaration).is_some();
        stock_by_shape.entry(shape((m.code)(Side::Stock, i), paired_name)).or_default().push(i);
    }
    let mut counts = FxHashMap::default();
    let mut shapes = vec![0; ours.decls.len()];
    for i in 0..ours.decls.len() {
        if m.forward[i].is_some() { continue; }
        let paired_name = m.ours_constants.name(i).and_then(|name| name.declaration).is_some();
        let hash = shape((m.code)(Side::Ours, i), paired_name);
        let group = stock_by_shape.get(&hash)?;
        let count = counts.entry(hash).or_insert(0);
        *count += 1;
        if *count > group.len() { return None; }
        shapes[i] = hash;
    }
    if !m.remaining(0, &shapes, &stock_by_shape, &mut finish) { return None; }
    Some(m.pairs.into_iter().filter_map(|(a, b)| {
        let a = decl_name(ours.decls[a]);
        let b = decl_name(stock.decls[b]);
        (a != b).then_some((a, b))
    }).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::name::name_string;

    fn name(n: &str) -> Obj {
        unsafe { Obj::from_raw(lean_rt::images::mk_name(n)) }
    }

    fn decl(name: Obj, value: Obj) -> Obj {
        let variable = Obj::scalar(0);
        let ty = Obj::scalar(4);
        let ret = Obj::ctor(10, [Obj::ctor(0, [variable.clone()], 0)], 0);
        let body = Obj::ctor(0, [variable, ty.clone(), value, ret], 0);
        Obj::ctor(0, [name, Obj::array(std::iter::empty()), ty, body, Obj::ctor(0, [Obj::scalar(0)], 0)], 0)
    }

    fn constant(n: Obj, value: usize) -> Obj {
        decl(n, Obj::ctor(11, [Obj::ctor(0, [Obj::scalar(value)], 0)], 0))
    }

    #[test]
    fn a_public_signature_keeps_the_lifted_function_and_its_boxed_wrapper_fixed() {
        let decls = ["make._lam_0", "make._lam_0._boxed", "make._lam_1", "made_by_user"]
            .map(|n| constant(name(n), 0));
        let raw = decls.each_ref().map(|d| d.borrow().raw());
        let allowed = closure_candidates(&raw, [decl_name(raw[1])]);
        let allowed = allowed.borrow().raw();
        assert_eq!(unsafe { array_size(allowed) }, 1);
        assert!(NameKey(unsafe { array_get(allowed, 0) }) == decl_name(raw[2]));
    }

    fn call(n: &str, target: Obj) -> Obj {
        decl(name(n), Obj::ctor(6, [target, Obj::array(std::iter::empty())], 0))
    }

    fn name_constant(n: &str, prefix: &str, suffix: usize, rc: Option<usize>) -> Obj {
        let var = |i| Obj::ctor(0, [Obj::scalar(i)], 0);
        let app = |f, args: [Obj; 2]| Obj::ctor(6, [name(f), Obj::array(args.into_iter())], 0);
        let store = |i, ty, expr, body| Obj::ctor(0, [Obj::scalar(i), Obj::scalar(ty), expr, body], 0);
        let lit = |kind, value| Obj::ctor(11, [Obj::ctor(kind, [value], 0)], 0);
        let mut body = store(3, 8, app("Lean.Name.num._override", [var(1), var(2)]), Obj::ctor(10, [var(3)], 0));
        if let Some(count) = rc {
            body = Obj::ctor(6, [Obj::scalar(1), Obj::scalar(count), body], 2);
        }
        body = store(2, 12, lit(0, Obj::scalar(suffix)), body);
        body = store(1, 8, app("Lean.Name.str._override", [var(4), var(0)]), body);
        let anonymous = Obj::ctor(0, [name("Lean.Name.anonymous._impl"), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0)], 0);
        body = store(4, 12, Obj::ctor(0, [anonymous, Obj::array(std::iter::empty())], 0), body);
        body = store(0, 7, lit(1, Obj::string(prefix)), body);
        Obj::ctor(0, [name(n), Obj::array(std::iter::empty()), Obj::scalar(8), body, Obj::ctor(0, [Obj::scalar(0)], 0)], 0)
    }

    fn numeric_name(prefix: &str, suffix: usize) -> Obj {
        unsafe { Obj::from_raw(lean_rt::name::mk_name_num(lean_rt::name::mk_name_str(bx(0), prefix), suffix)) }
    }

    fn compare(a: &[Obj], b: &[Obj]) -> Option<Vec<(String, String)>> {
        let symbols = |ds: &[Obj]| Symbols::new(ds.iter().map(|d| d.borrow().raw()).collect(), |n| {
            let name = name_string(n.0);
            name.contains("._closed_") || name.starts_with("_aux_")
        });
        let (a, b) = (symbols(a), symbols(b));
        bijection(&a, &b, |side, i| match side { Side::Ours => a.decls[i], Side::Stock => b.decls[i] }, |a, b| a == b, &[], |_| true)
            .map(|pairs| pairs.into_iter().map(|(a, b)| (name_string(a.0), name_string(b.0))).collect())
    }

    #[test]
    fn ir_auxiliary_rename() {
        let old = name("f._closed_1");
        let new = name("f._closed_3");
        let stock = [call("f", old.clone()), constant(old, 4)];
        let ours = [constant(new.clone(), 4), call("f", new)];
        assert_eq!(compare(&ours, &stock), Some(vec![("f._closed_3".into(), "f._closed_1".into())]));
        assert_eq!(compare(&stock, &ours), Some(vec![("f._closed_1".into(), "f._closed_3".into())]));
        let imported = [name("g.match_1"), name("g.match_2"), name("g.match_1._redArg"), name("g.match_2._redArg")];
        let [old, new, old_wrapper, new_wrapper] = imported.each_ref().map(|n| NameKey(n.borrow().raw()));
        let aliases = FxHashMap::from_iter([(old, new)]);
        assert!(same_import(new_wrapper, old_wrapper, &aliases));
        assert!(!same_import(old_wrapper, old_wrapper, &aliases));
    }

    #[test]
    fn ir_auxiliary_body_change() {
        let old = name("f._closed_1");
        let new = name("f._closed_3");
        let stock = [call("f", old.clone()), constant(old, 4)];
        let ours = [call("f", new.clone()), constant(new, 5)];
        assert!(compare(&ours, &stock).is_none());
    }

    #[test]
    fn ir_imported_reduced_arity_with_macro_scopes() {
        use lean_rt::name::{mk_name_num, mk_name_str};
        let scoped = |base, context, scope, boxed| {
            let scope_tail = mk_name_num(mk_name_num(lean_rt::images::mk_name(base), context), 4);
            let scope_tail = mk_name_str(mk_name_str(scope_tail, "B"), "_hyg");
            let symbol = mk_name_num(scope_tail, scope);
            unsafe { Obj::from_raw(if boxed { mk_name_str(symbol, "_boxed") } else { symbol }) }
        };
        let key = |n: &Obj| NameKey(n.borrow().raw());
        let old = scoped("f._@.A", 20, 1, false);
        let new = scoped("f._@.A", 32, 2, false);
        let aliases = FxHashMap::from_iter([(key(&old), key(&new))]);
        for boxed in [false, true] {
            let old_wrapper = scoped("f._redArg._@.A", 20, 1, boxed);
            let new_wrapper = scoped("f._redArg._@.A", 32, 2, boxed);
            let equal = |other: &Obj| same_import(key(other), key(&old_wrapper), &aliases);
            assert!(equal(&new_wrapper));
            assert!(!equal(&old_wrapper));
            assert!(!equal(&scoped("f._redArg._@.A", 32, 1, boxed)));
            assert!(!equal(&scoped("f._redArg._@.A", 32, 2, !boxed)));
            assert!(!equal(&scoped("f._other._@.A", 32, 2, boxed)));
            assert!(!equal(&scoped("f._redArg._@.Other", 32, 2, boxed)));
        }
    }

    #[test]
    fn ir_renamed_inductive_constructor() {
        let make = |ctor: &str, index: usize| {
            let info = Obj::ctor(0, [name(ctor), Obj::scalar(index), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0)], 0);
            decl(name("f"), Obj::ctor(0, [info, Obj::array(std::iter::empty())], 0))
        };
        let old_ctor = "Packet._hyg.1.mk";
        let new_ctor = "Packet._hyg.2.mk";
        let stock = make(old_ctor, 0);
        let ours = make(new_ctor, 0);
        let changed_tag = make(new_ctor, 1);
        let wrong_ctor = make("Packet._hyg.2.other", 0);
        let old_packet = name("Packet._hyg.1");
        let new_packet = name("Packet._hyg.2");
        let aliases = FxHashMap::from_iter([(NameKey(old_packet.borrow().raw()), NameKey(new_packet.borrow().raw()))]);
        let equal = |other: &Obj| {
            objects(other.borrow().raw(), stock.borrow().raw(), Role::Decl, false, &mut FxHashSet::default(), &mut |a, b| same_import(a, b, &aliases))
        };
        assert!(equal(&ours));
        assert!(!equal(&changed_tag));
        assert!(!equal(&wrong_ctor));
    }

    #[test]
    fn ir_two_stock_symbols_cannot_share_a_target() {
        let a = name("f._closed_1");
        let b = name("f._closed_2");
        let stock = [call("f", a.clone()), call("g", b.clone()), constant(a, 4), constant(b, 4)];
        let a = name("f._closed_3");
        let b = name("f._closed_4");
        let ours = [call("f", a.clone()), call("g", a.clone()), constant(a, 4), constant(b, 4)];
        assert!(compare(&ours, &stock).is_none());
    }

    #[test]
    fn ir_constructed_name_uses_the_existing_pair() {
        let old = numeric_name("_aux_stock", 9);
        let new = numeric_name("_aux_ours", 5);
        let stock = [call("invoke", old.clone()), constant(old, 4), name_constant("readName", "_aux_stock", 9, Some(1))];
        let ours = [call("invoke", new.clone()), constant(new, 4), name_constant("readName", "_aux_ours", 5, Some(1))];
        assert_eq!(compare(&ours, &stock), Some(vec![("_aux_ours.5".into(), "_aux_stock.9".into())]));
        assert_eq!(compare(&stock, &ours), Some(vec![("_aux_stock.9".into(), "_aux_ours.5".into())]));

        // A name for a different paired symbol cannot change that pairing.
        let mut stock = Vec::from(stock);
        let mut ours = Vec::from(ours);
        stock.push(constant(numeric_name("_aux_other", 1), 7));
        ours.push(constant(numeric_name("_aux_other", 2), 7));
        ours[2] = name_constant("readName", "_aux_other", 2, Some(1));
        assert!(compare(&ours, &stock).is_none());

        ours[2] = name_constant("readName", "_aux_ours", 5, Some(2));
        assert!(compare(&ours, &stock).is_none());
    }

    #[test]
    fn ir_unchanged_name_cannot_refer_to_a_renamed_symbol() {
        let a = numeric_name("_aux_name", 1);
        let b = numeric_name("_aux_name", 2);
        let get_name = name_constant("readName", "_aux_name", 1, None);
        let stock = [call("invoke", a.clone()), constant(a.clone(), 4), constant(b.clone(), 7), get_name.clone()];
        let ours = [call("invoke", b.clone()), constant(a, 7), constant(b, 4), get_name];
        assert!(compare(&ours, &stock).is_none());
    }

    #[test]
    fn ir_constructed_name_in_disconnected_helper() {
        let old = numeric_name("_aux_stock", 9);
        let new = numeric_name("_aux_ours", 5);
        let stock = [call("invoke", old.clone()), constant(old, 4), name_constant("f._closed_1", "_aux_stock", 9, None)];
        let ours = [call("invoke", new.clone()), constant(new, 4), name_constant("f._closed_3", "_aux_ours", 5, None)];
        assert_eq!(compare(&ours, &stock), Some(vec![
            ("_aux_ours.5".into(), "_aux_stock.9".into()),
            ("f._closed_3".into(), "f._closed_1".into()),
        ]));
    }

    #[test]
    fn ir_unpaired_names_do_not_create_candidate_permutations() {
        let mut ours: Vec<_> = (0..5).map(|i| name_constant(&format!("f._closed_{i}"), "same", 0, None)).collect();
        let mut stock = ours.clone();
        ours.push(name_constant("f._closed_5", "ours", 0, None));
        stock.push(name_constant("f._closed_5", "stock", 0, None));

        let symbols = |ds: &[Obj]| Symbols::new(ds.iter().map(|d| d.borrow().raw()).collect(), |_| true);
        let (ours, stock) = (symbols(&ours), symbols(&stock));
        let mut reads = 0;
        let pairs = bijection(&ours, &stock, |side, i| {
            reads += 1;
            match side {
                Side::Ours => ours.decls[i],
                Side::Stock => stock.decls[i],
            }
        }, |a, b| a == b, &[], |_| true);

        assert!(pairs.is_none());
        assert_eq!(reads, ours.decls.len() + stock.decls.len());
    }

    #[test]
    fn ir_keeps_unpaired_names_and_other_literals_exact() {
        let old = [name_constant("readName", "_aux_stock", 9, None)];
        let new = [name_constant("readName", "_aux_ours", 5, None)];
        assert!(compare(&new, &old).is_none());

        // The printed forms match, but the dotted string is a single component.
        let old = [old[0].clone(), constant(name("_aux_stock.9"), 1)];
        let new = [new[0].clone(), constant(name("_aux_ours.5"), 1)];
        assert!(compare(&new, &old).is_none());

        let str_constant = |text| decl(name("readString"), Obj::ctor(11, [Obj::ctor(1, [Obj::string(text)], 0)], 0));
        assert!(compare(&[str_constant("_aux_ours.5")], &[str_constant("_aux_stock.9")]).is_none());
    }
}
