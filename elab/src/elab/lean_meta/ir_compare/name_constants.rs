//! Decode the IR that Lean emits for a closed Name literal.
use super::Symbols;
use lean_rt::{ir::Ty, name::NameKey, obj::*};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy)]
enum NameConstructor {
    Str,
    Num,
    MkStr(usize),
}

fn string_component(n: O) -> Option<(O, O)> {
    unsafe { (!is_scalar(n) && tag(n) == 1).then(|| (ctor_get(n, 0), ctor_get(n, 1))) }
}

fn name_namespace(n: O) -> bool {
    let Some((lean, name)) = string_component(n) else { return false; };
    let Some((root, namespace)) = string_component(lean) else { return false; };
    unsafe { root == bx(0) && str_bytes(namespace) == b"Lean" && str_bytes(name) == b"Name" }
}

fn name_constructor(n: O) -> Option<NameConstructor> {
    use NameConstructor::*;
    let (prefix, last) = string_component(n)?;
    let (prefix, last, overridden) = unsafe {
        if str_ref(last) == "_override" {
            let (prefix, last) = string_component(prefix)?;
            (prefix, last, true)
        } else {
            (prefix, last, false)
        }
    };
    if !name_namespace(prefix) { return None; }
    unsafe {
        match (str_ref(last), overridden) {
            ("str", true) | ("mkStr", false) => Some(Str),
            ("num", true) | ("mkNum", false) => Some(Num),
            ("mkStr1", false) => Some(MkStr(1)),
            ("mkStr2", false) => Some(MkStr(2)),
            ("mkStr3", false) => Some(MkStr(3)),
            ("mkStr4", false) => Some(MkStr(4)),
            ("mkStr5", false) => Some(MkStr(5)),
            ("mkStr6", false) => Some(MkStr(6)),
            ("mkStr7", false) => Some(MkStr(7)),
            ("mkStr8", false) => Some(MkStr(8)),
            _ => None,
        }
    }
}

fn anonymous_constructor(n: O) -> bool {
    let Some((prefix, last)) = string_component(n) else { return false; };
    // The lowered implementation of Name carries its computed hash in non-scalar constructors.
    let ctor = if unsafe { str_bytes(last) } == b"_impl" { prefix } else { n };
    string_component(ctor).is_some_and(|(prefix, last)| {
        name_namespace(prefix) && unsafe { str_bytes(last) == b"anonymous" }
    })
}

/// The straight-line fragment that constructs closed values. Indices are IR's unboxed VarIds.
fn closed_body(decl: O, mut binding: impl FnMut(O, O, O) -> Option<()>) -> Option<O> {
    unsafe {
        if tag(decl) != 0 || array_size(ctor_get(decl, 1)) != 0 { return None; }
        let mut body = ctor_get(decl, 3);
        while !is_scalar(body) {
            body = match tag(body) {
                0 => {
                    binding(ctor_get(body, 0), ctor_get(body, 1), ctor_get(body, 2))?;
                    ctor_get(body, 3)
                }
                6 | 7 => ctor_get(body, 2),
                10 => {
                    let arg = ctor_get(body, 0);
                    return (!is_scalar(arg)).then(|| ctor_get(arg, 0));
                }
                _ => return None,
            };
        }
        None
    }
}

#[derive(Clone)]
enum Constant {
    Name(Obj),
    Str(Obj),
    Nat(Obj),
}

pub(super) struct NameValue {
    pub value: Obj,
    pub declaration: Option<usize>,
}

pub(super) struct Constants<'a> {
    symbols: &'a Symbols,
    cache: FxHashMap<usize, Option<Constant>>,
    names: Vec<Option<Option<NameValue>>>,
}

impl<'a> Constants<'a> {
    pub(super) fn new(symbols: &'a Symbols) -> Self {
        Self {
            symbols,
            cache: FxHashMap::default(),
            names: (0..symbols.decls.len()).map(|_| None).collect(),
        }
    }

    fn lookup(&mut self, i: usize) -> Option<Constant> {
        if let Some(value) = self.cache.get(&i) { return value.clone(); }
        self.cache.insert(i, None);
        let value = self.decode(self.symbols.decls[i]);
        self.cache.insert(i, value.clone());
        value
    }

    /// Read a closed value without executing any IR. Each binding must feed the return value
    /// through literals, local zero-argument constants or the known Name constructors.
    fn decode(&mut self, decl: O) -> Option<Constant> {
        use Constant::*;
        let mut values = FxHashMap::<O, (Constant, bool)>::default();
        let result = closed_body(decl, |var, ty, expr| unsafe {
            let value = match tag(expr) {
                0 => {
                    let info = ctor_get(expr, 0);
                    if !anonymous_constructor(ctor_get(info, 0)) || array_size(ctor_get(expr, 1)) != 0
                        || (1..5).any(|i| ctor_get(info, i) != bx(0))
                    {
                        return None;
                    }
                    Name(Obj::scalar(0))
                }
                6 => {
                    let symbol = ctor_get(expr, 0);
                    let args = ctor_get(expr, 1);
                    let len = array_size(args);
                    let mut arg = |i| {
                        let a = array_get(args, i);
                        if is_scalar(a) { return None; }
                        let (value, used) = values.get_mut(&ctor_get(a, 0))?;
                        *used = true;
                        Some(value.clone())
                    };
                    let node = |parent: Obj, component: Obj, kind| {
                        Obj::from_raw(lean_rt::name::name_node(parent.into_raw(), component.into_raw(), kind))
                    };
                    match name_constructor(symbol) {
                        Some(NameConstructor::Str) if len == 2 => {
                            let (Name(p), Str(s)) = (arg(0)?, arg(1)?) else { return None; };
                            Name(node(p, s, 1))
                        }
                        Some(NameConstructor::Num) if len == 2 => {
                            let (Name(p), Nat(n)) = (arg(0)?, arg(1)?) else { return None; };
                            Name(node(p, n, 2))
                        }
                        Some(NameConstructor::MkStr(arity)) if len == arity => {
                            let mut p = Obj::scalar(0);
                            for i in 0..arity {
                                let Str(s) = arg(i)? else { return None; };
                                p = node(p, s, 1);
                            }
                            Name(p)
                        }
                        None if len == 0 => self.lookup(self.symbols.find(NameKey(symbol))?)?,
                        _ => return None,
                    }
                }
                11 => {
                    let lit = ctor_get(expr, 0);
                    let payload = ctor_get(lit, 0);
                    let keep = || Ref::from_raw(payload).to_owned();
                    if !is_scalar(ty) { return None; }
                    match (tag(lit), lean_rt::ir::decode_ty(Ref::from_raw(ty).cast())) {
                        (0, Ty::Object | Ty::TObject | Ty::Tagged) => Nat(keep()),
                        (1, Ty::Object | Ty::TObject) => Str(keep()),
                        _ => return None,
                    }
                }
                _ => return None,
            };
            values.insert(var, (value, false));
            Some(())
        })?;
        let (result, _) = values.remove(&result)?;
        values.values().all(|(_, used)| *used).then_some(result)
    }

    pub(super) fn name(&mut self, i: usize) -> Option<&NameValue> {
        if self.names[i].is_none() {
            self.names[i] = Some(self.decode_name(i));
        }
        self.names[i].as_ref().and_then(Option::as_ref)
    }

    fn decode_name(&mut self, i: usize) -> Option<NameValue> {
        if !may_construct_name(self.symbols.decls[i]) { return None; }
        let Constant::Name(value) = self.lookup(i)? else { return None; };
        let declaration = self.symbols.find(NameKey(value.borrow().raw())).filter(|&i| self.symbols.aux[i]);
        Some(NameValue { value, declaration })
    }
}

/// A name builder's literal components may vary with its paired declaration.
fn may_construct_name(d: O) -> bool {
    let mut constructs_name = false;
    let closed = closed_body(d, |_, _, e| {
        constructs_name |= unsafe { tag(e) == 6 && name_constructor(ctor_get(e, 0)).is_some() };
        Some(())
    }).is_some();
    closed && constructs_name
}
