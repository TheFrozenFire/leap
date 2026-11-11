//! Dependency parser tables and their compiled graph. Thunks are numbered so their sharing and cycles survive
//! serialization; expressions refer only to the dependency snapshot's persistent segment.
use super::eval::{Head, Th, Thunk, V};
use super::parsers::Parsers;
use super::stx::Stx;
use crate::expr::Expr;
use crate::name::{Name, Names, Part};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::path::Path;
use std::rc::Rc;

#[derive(Serialize, Deserialize)]
enum Value {
    Nat(u64), Str(Rc<str>), Name(Name), P(u32), Fn(u32), PInfo(u32), Stx(Stx),
    Clo(Vec<u32>, u32), App(Head, Vec<u32>), Erased,
}

#[derive(Serialize, Deserialize)]
enum Suspended {
    Val(Value), Lazy(Vec<u32>, u32), Busy,
}

#[derive(Serialize, Deserialize)]
enum Component { Str(String), Num(u64) }

#[derive(Serialize, Deserialize)]
struct Saved {
    names: Vec<(Name, Component)>,
    parsers: Parsers,
    closures: Vec<Value>,
    aliases: FxHashMap<Name, Value>,
    thunks: Vec<Suspended>,
}

#[derive(Serialize, Deserialize)]
struct Plan {
    names: Vec<(Name, Component)>,
    builtin: String,
    modules: FxHashMap<String, super::state::Module>,
    prefixes: Vec<Vec<String>>,
}

/// Restore the parser export's interned names before restoring tables that refer to them.
pub fn load_plan(path: &Path, names: &mut Names) -> Option<(super::state::Export, Vec<Vec<String>>)> {
    let bytes = match std::fs::read(path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
        Err(e) => panic!("{}: {e}", path.display()),
    };
    let plan: Plan = bincode::deserialize(&bytes).expect("parser import plan");
    restore_names(names, plan.names);
    let export = super::state::Export { builtin: serde_json::from_str(&plan.builtin).expect("builtin parsers"), modules: plan.modules };
    Some((export, plan.prefixes))
}

pub fn save_plan(path: &Path, names: &Names, first_name: usize, export: super::state::Export, prefixes: Vec<Vec<String>>) -> (super::state::Export, Vec<Vec<String>>) {
    let plan = Plan { names: save_names(names, first_name), builtin: export.builtin.to_string(), modules: export.modules, prefixes };
    crate::env::replace(path, &bincode::serialize(&plan).expect("serialize parser import plan")).expect("save parser import plan");
    (super::state::Export { builtin: export.builtin, modules: plan.modules }, plan.prefixes)
}

fn save_names(names: &Names, first_name: usize) -> Vec<(Name, Component)> {
    (first_name..names.len()).map(|i| {
        let n = Name(i as u32);
        (names.prefix(n), match names.part(n) {
            Part::Str(s) => Component::Str(names.sym_str(s).to_string()), Part::Num(k) => Component::Num(k),
        })
    }).collect()
}

fn restore_names(names: &mut Names, saved: Vec<(Name, Component)>) {
    let first = names.len();
    for (i, (prefix, part)) in saved.into_iter().enumerate() {
        let n = match part { Component::Str(s) => names.str(prefix, &s), Component::Num(k) => names.num(prefix, k) };
        assert_eq!(n.0 as usize, first + i, "parser cache name table");
    }
}

#[derive(Default)]
struct Encoder {
    ids: FxHashMap<usize, u32>,
    pending: Vec<Th>,
}

impl Encoder {
    fn env(&mut self, env: &[Th]) -> Vec<u32> {
        env.iter().map(|t| {
            let next = self.pending.len() as u32;
            *self.ids.entry(Rc::as_ptr(t) as usize).or_insert_with(|| {
                self.pending.push(t.clone());
                next
            })
        }).collect()
    }
    fn value(&mut self, v: &V) -> Value {
        match v {
            V::Nat(n) => Value::Nat(*n), V::Str(s) => Value::Str(s.clone()), V::Name(n) => Value::Name(*n),
            V::P(p) => Value::P(*p), V::Fn(p) => Value::Fn(*p), V::PInfo(p) => Value::PInfo(*p),
            V::Stx(s) => Value::Stx(s.clone()), V::Erased => Value::Erased,
            V::Clo(env, e) => Value::Clo(self.env(env), e.0), V::App(h, env) => Value::App(*h, self.env(env)),
        }
    }
    fn finish(&mut self) -> Vec<Suspended> {
        let mut out = Vec::new();
        while out.len() < self.pending.len() {
            let t = self.pending[out.len()].clone();
            out.push(match &*t.borrow() {
                Thunk::Val(v) => Suspended::Val(self.value(v)),
                Thunk::Lazy(env, e) => Suspended::Lazy(self.env(env), e.0),
                Thunk::Busy => Suspended::Busy,
            });
        }
        out
    }
}

fn value(v: Value, thunks: &[Th]) -> V {
    let env = |ids: Vec<u32>| Rc::new(ids.into_iter().map(|i| thunks[i as usize].clone()).collect());
    match v {
        Value::Nat(n) => V::Nat(n), Value::Str(s) => V::Str(s), Value::Name(n) => V::Name(n),
        Value::P(p) => V::P(p), Value::Fn(p) => V::Fn(p), Value::PInfo(p) => V::PInfo(p),
        Value::Stx(s) => V::Stx(s), Value::Erased => V::Erased,
        Value::Clo(ids, e) => V::Clo(env(ids), Expr(e)), Value::App(h, ids) => V::App(h, env(ids)),
    }
}

/// Write a dependency-only parser environment before any source module is elaborated. The destination is
/// tied to the dependency snapshot and parser export by the build driver.
pub fn save(path: &Path, names: &Names, first_name: usize, mut ps: Parsers) -> Parsers {
    let mut encoder = Encoder::default();
    let closures = ps.g.closures.iter().map(|v| encoder.value(v)).collect();
    let aliases = ps.aliases.iter().map(|(&n, v)| (n, encoder.value(v))).collect();
    let thunks = encoder.finish();
    let names = save_names(names, first_name);
    // The archive borrows the live parser state through serialization, without making a second graph.
    let saved = Saved { names, parsers: ps, closures, aliases, thunks };
    let bytes = bincode::serialize(&saved).expect("serialize dependency parsers");
    crate::env::replace(path, &bytes).expect("save dependency parsers");
    ps = saved.parsers;
    ps
}

pub fn load(path: &Path, names: &mut Names) -> Option<Parsers> {
    let bytes = match std::fs::read(path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
        Err(e) => panic!("{}: {e}", path.display()),
    };
    let saved: Saved = bincode::deserialize(&bytes).expect("dependency parsers");
    restore_names(names, saved.names);
    let thunks: Vec<Th> = saved.thunks.iter().map(|_| Rc::new(RefCell::new(Thunk::Busy))).collect();
    for (t, saved) in thunks.iter().zip(saved.thunks) {
        *t.borrow_mut() = match saved {
            Suspended::Val(v) => Thunk::Val(value(v, &thunks)),
            Suspended::Lazy(ids, e) => Thunk::Lazy(Rc::new(ids.into_iter().map(|i| thunks[i as usize].clone()).collect()), Expr(e)),
            Suspended::Busy => Thunk::Busy,
        };
    }
    let mut ps = saved.parsers;
    ps.g.closures = saved.closures.into_iter().map(|v| value(v, &thunks)).collect();
    ps.aliases = saved.aliases.into_iter().map(|(n, v)| (n, value(v, &thunks))).collect();
    Some(ps)
}

/// Runtime parser handles belong to this process; their declarations and graph arguments are persistent.
pub fn bind(ps: &mut Parsers) {
    let mut apps: Vec<_> = ps.g.lean_apps.iter().collect();
    apps.sort_by_key(|(_, p)| **p);
    for ((decl, args), &p) in apps {
        let (h, _, _) = ps.g.lean.as_ref().expect("Lean parser runtime").eval(*decl, args).expect("restore Lean parser");
        let super::engine::P::Lean(old, _, _) = &mut ps.g.nodes[p as usize] else { panic!("cached Lean parser node") };
        *old = h;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn import_plan_restores_names_entries_and_visibility() {
        let path = std::env::temp_dir().join(format!("leap-parser-plan-{}", std::process::id()));
        let mut names = Names::new();
        names.of("Snapshot.existing");
        let first = names.len();
        let source = concat!(
            "{\"builtin\":{\"tokens\":[\"sample\"]}}\n",
            "{\"module\":[\"Dep\"],\"imports\":[],\"entries\":[{\"parser\":[\"Dep\",7,\"syntax\"],\"cat\":[\"term\"],\"prio\":42,\"scoped\":[\"Dep\"]}]}\n",
            "{\"module\":[\"Project\"],\"imports\":[{\"module\":[\"Dep\"],\"exported\":true}],\"entries\":[]}\n",
        );
        let original = super::super::state::Export::from_jsonl(source, &mut names);
        let prefixes = vec![vec!["Dep".into()]];
        let (original, _) = save_plan(&path, &names, first, original, prefixes.clone());
        let mut restored_names = Names::new();
        restored_names.of("Snapshot.existing");
        let (restored, restored_prefixes) = load_plan(&path, &mut restored_names).unwrap();
        assert_eq!(restored_names.len(), names.len());
        for i in 0..names.len() {
            assert_eq!(restored_names.display(Name(i as u32)), names.display(Name(i as u32)));
        }
        assert_eq!(restored.builtin, original.builtin);
        assert_eq!(restored_prefixes, prefixes);
        let imports = vec!["Project".into()];
        assert_eq!(restored.visible(&imports), original.visible(&imports));
        for (module, entries) in original.modules {
            assert_eq!(bincode::serialize(&restored.modules[&module]).unwrap(), bincode::serialize(&entries).unwrap());
        }
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn thunk_archive_preserves_shared_environments_and_lazy_expressions() {
        let shared = Rc::new(RefCell::new(Thunk::Val(V::Nat(7))));
        let lazy = Rc::new(RefCell::new(Thunk::Lazy(Rc::new(vec![shared.clone()]), Expr(123))));
        let original = V::Clo(Rc::new(vec![shared.clone(), lazy.clone(), shared]), Expr(456));
        let mut encoder = Encoder::default();
        let root = encoder.value(&original);
        let saved = encoder.finish();
        assert_eq!(saved.len(), 2);
        let bytes = bincode::serialize(&(root, saved)).unwrap();
        let (root, saved): (Value, Vec<Suspended>) = bincode::deserialize(&bytes).unwrap();
        let thunks: Vec<Th> = saved.iter().map(|_| Rc::new(RefCell::new(Thunk::Busy))).collect();
        for (t, saved) in thunks.iter().zip(saved) {
            *t.borrow_mut() = match saved {
                Suspended::Val(v) => Thunk::Val(value(v, &thunks)),
                Suspended::Lazy(ids, e) => Thunk::Lazy(Rc::new(ids.into_iter().map(|i| thunks[i as usize].clone()).collect()), Expr(e)),
                Suspended::Busy => unreachable!(),
            };
        }
        let V::Clo(env, e) = value(root, &thunks) else { panic!("closure") };
        assert_eq!(e.0, 456);
        assert!(Rc::ptr_eq(&env[0], &env[2]));
        let Thunk::Lazy(captured, e) = &*env[1].borrow() else { panic!("lazy expression") };
        assert_eq!(e.0, 123);
        assert!(Rc::ptr_eq(&env[0], &captured[0]));
    }
}
