use crate::{
    check::{Checker, Result},
    env::*,
    term::*,
};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
use std::io::BufRead;

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
enum Index {
    Small(u64),
    Big(Box<BigUint>),
}

/// Exporters normally number records consecutively from zero. Store that
/// prefix directly; arbitrary sparse and unbounded indices keep their exact
/// original keys in the fallback map. No input index controls an allocation.
#[derive(Default)]
struct IndexMap {
    dense: Vec<u32>,
    sparse: FxHashMap<Index, u32>,
}
impl IndexMap {
    fn get(&self, index: &Index) -> Option<&u32> {
        if let Index::Small(n) = index
            && let Ok(n) = usize::try_from(*n)
            && let Some(value) = self.dense.get(n)
        {
            return Some(value);
        }
        self.sparse.get(index)
    }
    fn contains_key(&self, index: &Index) -> bool {
        self.get(index).is_some()
    }
    fn insert(&mut self, index: Index, value: u32) {
        if let Index::Small(n) = &index
            && let Ok(n) = usize::try_from(*n)
        {
            if n < self.dense.len() {
                self.dense[n] = value;
                return;
            }
            if n == self.dense.len() {
                self.sparse.remove(&index);
                self.dense.push(value);
                return;
            }
        }
        self.sparse.insert(index, value);
    }
}
impl FromIterator<(Index, u32)> for IndexMap {
    fn from_iter<T: IntoIterator<Item = (Index, u32)>>(values: T) -> Self {
        let mut result = Self::default();
        for (index, value) in values {
            result.insert(index, value);
        }
        result
    }
}
fn natural(v: &Value) -> Result<BigUint> {
    if let Some(n) = v.as_u64() {
        return Ok(n.into());
    }
    let Some(n) = v.as_number() else {
        return Err("expected natural number".into());
    };
    let text = n.to_string();
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err("expected natural number".into());
    }
    text.parse().map_err(|_| "invalid natural number".into())
}
fn index(v: &Value) -> Result<Index> {
    if let Some(n) = v.as_u64() {
        Ok(Index::Small(n))
    } else {
        Ok(Index::Big(Box::new(natural(v)?)))
    }
}

pub struct Input {
    pub t: Terms,
    pub env: Environment,
    names: IndexMap,
    levels: IndexMap,
    exprs: IndexMap,
    pub count: usize,
    threads: usize,
    jobs: Vec<Job>,
    pending: Vec<std::thread::JoinHandle<Result<()>>>,
    dependencies: Vec<bool>,
}
pub fn number(v: &Value) -> Result<u64> {
    v.as_u64()
        .ok_or_else(|| "expected nonnegative integer".into())
}
pub fn field<'a>(v: &'a Value, k: &str) -> Result<&'a Value> {
    v.get(k).ok_or_else(|| format!("missing field {k}").into())
}
pub fn uint(v: &Value, k: &str) -> Result<usize> {
    usize::try_from(number(field(v, k)?)?).map_err(|_| "integer too large".into())
}
pub fn flag(v: &Value, k: &str) -> Result<bool> {
    field(v, k)?
        .as_bool()
        .ok_or_else(|| format!("expected boolean {k}").into())
}
pub fn array(v: &Value) -> Result<&Vec<Value>> {
    v.as_array().ok_or_else(|| "expected array".into())
}
pub fn string(v: &Value) -> Result<&str> {
    v.as_str().ok_or_else(|| "expected string".into())
}
impl Drop for Input {
    fn drop(&mut self) {
        let _ = self.finish();
    }
}
impl Input {
    pub fn new(threads: usize) -> Self {
        Self {
            t: Terms::new(),
            env: Environment::new(),
            names: IndexMap::from_iter([(Index::Small(0), 0)]),
            levels: IndexMap::from_iter([(Index::Small(0), 0)]),
            exprs: IndexMap::default(),
            count: 0,
            threads,
            jobs: Vec::new(),
            pending: Vec::new(),
            dependencies: Vec::new(),
        }
    }
    pub fn name(&self, v: &Value) -> Result<Name> {
        self.names
            .get(&index(v)?)
            .copied()
            .ok_or_else(|| "unknown name index".into())
    }
    pub fn expr(&self, v: &Value) -> Result<Expr> {
        self.exprs
            .get(&index(v)?)
            .copied()
            .ok_or_else(|| "unknown expression index".into())
    }
    fn level(&self, v: &Value) -> Result<Level> {
        self.levels
            .get(&index(v)?)
            .copied()
            .ok_or_else(|| "unknown universe index".into())
    }
    pub fn names(&self, v: &Value) -> Result<Vec<Name>> {
        array(v)?.iter().map(|v| self.name(v)).collect()
    }
    pub fn base_decl(&self, v: &Value, kind: Kind) -> Result<Decl> {
        let ps = self.names(field(v, "levelParams")?)?;
        let mut seen = FxHashSet::default();
        if ps.iter().any(|n| !seen.insert(*n)) {
            return Err("duplicate universe parameters".into());
        }
        Ok(Decl {
            name: self.name(field(v, "name")?)?,
            params: ps,
            ty: self.expr(field(v, "type")?)?,
            kind,
            unsafe_: v
                .get("isUnsafe")
                .map(|v| v.as_bool().ok_or("invalid isUnsafe"))
                .transpose()?
                .unwrap_or(false),
            partial: false,
        })
    }
    pub fn read(&mut self, r: impl BufRead) -> Result<()> {
        let mut line = String::new();
        let mut r = r;
        let mut line_no = 0;
        loop {
            line.clear();
            if r.read_line(&mut line).map_err(|e| e.to_string())? == 0 {
                break;
            }
            line_no += 1;
            let result = (|| {
                crate::json_guard::check(&line)?;
                let v: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
                if line_no == 1 {
                    if v.as_object().is_none_or(|object| object.len() != 1) {
                        return Err("initial record must contain only metadata".into());
                    }
                    let version = string(field(field(field(&v, "meta")?, "format")?, "version")?)?;
                    if !version.strip_prefix("3.1.").is_some_and(|patch| {
                        !patch.is_empty() && patch.bytes().all(|b| b.is_ascii_digit())
                    }) {
                        return Err("unsupported export format".into());
                    }
                    Ok(())
                } else {
                    let cp = self.t.checkpoint();
                    let decl =
                        v.get("ie").is_none() && v.get("il").is_none() && v.get("in").is_none();
                    let r = self.record(&v);
                    if decl && r.is_ok() {
                        self.t.rewind(cp);
                    }
                    r
                }
            })();
            if let Err(e) = result {
                return Err(e.context(&format!("line {line_no}")));
            }
        }
        if line_no == 0 {
            return Err("missing metadata".into());
        }
        if std::env::var_os("KERNEL_INDEX_STATS").is_some() {
            eprintln!(
                "export index counts (dense / sparse): names {} / {}, levels {} / {}, expressions {} / {}",
                self.names.dense.len(),
                self.names.sparse.len(),
                self.levels.dense.len(),
                self.levels.sparse.len(),
                self.exprs.dense.len(),
                self.exprs.sparse.len()
            );
            eprintln!(
                "interned objects: nodes {}, levels {}, names {}, declarations {}; node bytes {}",
                self.t.nodes.len(),
                self.t.levels.len(),
                self.env.names.len(),
                self.env.decls.len(),
                std::mem::size_of::<Node>()
            );
            eprintln!(
                "arena capacities (base / private): nodes {:?}, loose {:?}, free {:?}, polymorphic {:?}; expression interner (base len/cap, private len/cap) {:?}",
                self.t.nodes.allocation_counts(),
                self.t.loose.allocation_counts(),
                self.t.free.allocation_counts(),
                self.t.polymorphic.allocation_counts(),
                self.t.hints.allocation_counts()
            );
        }
        self.flush()
    }
    pub fn record(&mut self, v: &Value) -> Result<()> {
        let object = v.as_object().ok_or("export record must be an object")?;
        let indexed =
            object.contains_key("in") || object.contains_key("il") || object.contains_key("ie");
        if object.len() != if indexed { 2 } else { 1 } {
            return Err("record must contain exactly one constructor and its index".into());
        }
        if let Some(id) = v.get("in") {
            let id = index(id)?;
            if self.names.contains_key(&id) {
                return Err("duplicate name index".into());
            }
            let n = if let Some(s) = v.get("str") {
                let p = self.name(field(s, "pre")?)?;
                let part = string(field(s, "str")?)?;
                self.env.str_name(p, part)
            } else if let Some(s) = v.get("num") {
                let p = self.name(field(s, "pre")?)?;
                let i = natural(field(s, "i")?)?;
                self.env.num_name(p, i)
            } else {
                return Err("unknown name constructor".into());
            };
            self.names.insert(id, n);
            return Ok(());
        }
        if let Some(id) = v.get("il") {
            let id = index(id)?;
            if self.levels.contains_key(&id) {
                return Err("duplicate universe index".into());
            }
            let l = if let Some(a) = v.get("succ") {
                let a = self.level(a)?;
                self.t.succ(a)
            } else if let Some(a) = v.get("param") {
                let a = self.name(a)?;
                self.t.level(Univ::Param(a))
            } else if let Some(a) = v.get("max") {
                let a = array(a)?;
                if a.len() != 2 {
                    return Err("invalid max".into());
                }
                let x = self.level(&a[0])?;
                let y = self.level(&a[1])?;
                self.t.max(x, y)
            } else if let Some(a) = v.get("imax") {
                let a = array(a)?;
                if a.len() != 2 {
                    return Err("invalid imax".into());
                }
                let x = self.level(&a[0])?;
                let y = self.level(&a[1])?;
                self.t.imax(x, y)
            } else {
                return Err("unknown universe constructor".into());
            };
            self.levels.insert(id, l);
            return Ok(());
        }
        if let Some(id) = v.get("ie") {
            let id = index(id)?;
            if self.exprs.contains_key(&id) {
                return Err("duplicate expression index".into());
            }
            let n = if let Some(a) = v.get("bvar") {
                Node::Bound(u32::try_from(number(a)?).map_err(|_| "bound variable too large")?)
            } else if let Some(a) = v.get("sort") {
                Node::Sort(self.level(a)?)
            } else if let Some(a) = v.get("const") {
                let n = self.name(field(a, "name")?)?;
                let us = array(field(a, "us")?)?
                    .iter()
                    .map(|v| self.level(v))
                    .collect::<Result<Vec<_>>>()?;
                Node::Const(n, us.into())
            } else if let Some(a) = v.get("app") {
                Node::App(self.expr(field(a, "fn")?)?, self.expr(field(a, "arg")?)?)
            } else if let Some(a) = v.get("lam") {
                self.binder(a, true)?
            } else if let Some(a) = v.get("forallE") {
                self.binder(a, false)?
            } else if let Some(a) = v.get("letE") {
                self.name(field(a, "name")?)?;
                flag(a, "nondep")?;
                Node::Let(
                    self.expr(field(a, "type")?)?,
                    self.expr(field(a, "value")?)?,
                    self.expr(field(a, "body")?)?,
                )
            } else if let Some(a) = v.get("proj") {
                Node::Proj(
                    self.name(field(a, "typeName")?)?,
                    u32::try_from(uint(a, "idx")?)
                        .map_err(|_| "projection index exceeds 32 bits")?,
                    self.expr(field(a, "struct")?)?,
                )
            } else if let Some(a) = v.get("natVal") {
                let s = string(a)?;
                if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
                    return Err("invalid Nat literal".into());
                }
                Node::Nat(std::sync::Arc::new(
                    s.parse::<BigUint>().map_err(|e| e.to_string())?,
                ))
            } else if let Some(a) = v.get("strVal") {
                Node::Str(std::sync::Arc::new(string(a)?.to_owned()))
            } else if let Some(a) = v.get("mdata") {
                let e = self.expr(field(a, "expr")?)?;
                self.exprs.insert(id, e);
                return Ok(());
            } else {
                return Err("unknown expression constructor".into());
            };
            let e = self.t.import_node(n);
            self.exprs.insert(id, e);
            return Ok(());
        }
        if let Some(v) = v.get("inductive") {
            crate::inductive::add(self, v)?;
            self.count += 1;
            return Ok(());
        }
        if let Some(v) = v.get("quot") {
            crate::quotient::add(self, v)?;
            self.count += 1;
            return Ok(());
        }
        for key in ["axiom", "def", "opaque", "thm"] {
            if let Some(v) = v.get(key) {
                let kind = if key == "def" {
                    let value = self.expr(field(v, "value")?)?;
                    let h = field(v, "hints")?;
                    let hints = if h == "abbrev" {
                        Hints::Abbrev
                    } else if h == "opaque" {
                        Hints::Opaque
                    } else {
                        Hints::Regular(
                            u32::try_from(uint(h, "regular")?)
                                .map_err(|_| "definition height too big")?,
                        )
                    };
                    Kind::Definition { value, hints }
                } else if key == "axiom" {
                    Kind::Axiom
                } else {
                    Kind::Opaque
                };
                if matches!(key, "axiom" | "opaque") {
                    flag(v, "isUnsafe")?;
                }
                if key != "axiom" {
                    self.names(field(v, "all")?)?;
                }
                let mut d = self.base_decl(v, kind)?;
                if key == "def" {
                    match string(field(v, "safety")?)? {
                        "safe" => {}
                        "unsafe" => d.unsafe_ = true,
                        "partial" => d.partial = true,
                        _ => return Err("unknown definition safety".into()),
                    }
                }
                if self.env.decls.contains_key(&d.name) {
                    return Err(format!(
                        "duplicate declaration {}",
                        self.env.names[d.name as usize]
                    )
                    .into());
                }
                if d.unsafe_ || d.partial {
                    return Err("unsafe or partial declaration".into());
                }
                let value = if key == "axiom" {
                    None
                } else {
                    Some(self.expr(field(v, "value")?)?)
                };
                self.check_dependencies(d.ty)?;
                if let Some(value) = value {
                    self.check_dependencies(value)?;
                }
                self.jobs.push(Job {
                    decl: d.clone(),
                    value,
                    theorem: key == "thm",
                });
                self.env.insert(d)?;
                if self.jobs.len() >= 16384 {
                    self.submit()?;
                }
                self.count += 1;
                return Ok(());
            }
        }
        Err("unknown record".into())
    }
    fn check_dependencies(&mut self, e: Expr) -> Result<()> {
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if self.dependencies.get(e as usize).copied().unwrap_or(false) {
                continue;
            }
            match self.t.nodes[e as usize] {
                Node::Nat(_) => self.literal_dependencies(&["Nat", "Nat.zero", "Nat.succ"])?,
                Node::Str(_) => self.literal_dependencies(&[
                    "String",
                    "String.ofList",
                    "Char",
                    "Char.ofNat",
                    "List.nil",
                    "List.cons",
                ])?,
                Node::Const(n, _) => {
                    self.env.get(n)?;
                }
                Node::Pi(a, b) | Node::Lam(a, b) | Node::App(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                Node::Let(a, b, c) => {
                    todo.push(a);
                    todo.push(b);
                    todo.push(c);
                }
                Node::Proj(n, _, a) => {
                    self.env.get(n)?;
                    todo.push(a);
                }
                _ => {}
            }
            if self.dependencies.len() <= e as usize {
                self.dependencies.resize(e as usize + 1, false);
            }
            self.dependencies[e as usize] = true;
        }
        Ok(())
    }
    fn literal_dependencies(&self, names: &[&str]) -> Result<()> {
        for name in names {
            let n = self
                .env
                .name_map
                .get(*name)
                .ok_or_else(|| format!("missing literal support: {name}"))?;
            self.env.get(*n)?;
        }
        Ok(())
    }
    fn finish(&mut self) -> Result<()> {
        let mut result = crate::verified_driver::Results::default();
        for handle in std::mem::take(&mut self.pending) {
            let r = handle.join().unwrap_or_else(|_| Err("worker panic".into()));
            result.add(r);
        }
        crate::verified_driver::Results::finish(result)
    }
    fn flush(&mut self) -> Result<()> {
        self.submit()?;
        self.finish()
    }
    fn submit(&mut self) -> Result<()> {
        self.finish()?;
        if self.jobs.is_empty() {
            return Ok(());
        }
        self.t.freeze();
        let jobs = std::sync::Arc::new(std::mem::take(&mut self.jobs));
        let env = std::sync::Arc::new(self.env.snapshot_for_checking());
        let workers = crate::verified_driver::workers(self.threads.min(8), jobs.len());
        let next = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        for _ in 0..workers {
            let mut terms = self.t.fork();
            let env = env.clone();
            let jobs = jobs.clone();
            let next = next.clone();
            let handle = std::thread::Builder::new()
                .stack_size(256 * 1024 * 1024)
                .spawn(move || -> Result<()> {
                    loop {
                        let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(job) = jobs.get(idx) else { break };
                        let cp = terms.checkpoint();
                        if std::env::var_os("KERNEL_PROGRESS").is_some() {
                            eprintln!("checking {}", env.names[job.decl.name as usize]);
                        }
                        check_job(&mut terms, &env, job)
                            .map_err(|e| e.context(&env.names[job.decl.name as usize]))?;
                        terms.rewind(cp);
                    }
                    Ok(())
                })
                .map_err(|e| e.to_string())?;
            self.pending.push(handle);
        }
        Ok(())
    }
    fn binder(&self, a: &Value, lam: bool) -> Result<Node> {
        self.name(field(a, "name")?)?;
        if !matches!(
            string(field(a, "binderInfo")?)?,
            "default" | "implicit" | "strictImplicit" | "instImplicit"
        ) {
            return Err("unknown binder info".into());
        }
        let d = self.expr(field(a, "type")?)?;
        let b = self.expr(field(a, "body")?)?;
        Ok(if lam { Node::Lam(d, b) } else { Node::Pi(d, b) })
    }
}

struct Job {
    decl: Decl,
    value: Option<Expr>,
    theorem: bool,
}
fn check_job(t: &mut Terms, env: &Environment, job: &Job) -> Result<()> {
    let d = &job.decl;
    crate::builtins::validate(t, env, d)?;
    let mut ck = Checker::new(t, env, d.params.clone());
    let tt = ck.infer(d.ty, true)?;
    let tl = ck.sort(tt)?;
    if job.theorem && !ck.t.level_eq(tl, 0) {
        return Err("theorem type is not a proposition".into());
    }
    if let Some(value) = job.value
        && !ck.check_type(value, d.ty)?
    {
        let vt = ck.infer(value, true)?;
        return Err(format!(
            "value has type {}, expected {}",
            ck.show(vt, 8),
            ck.show(d.ty, 8)
        )
        .into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn export_indices_match_an_exact_map_under_sparse_and_dense_updates() {
        let mut table = IndexMap::default();
        let mut reference = FxHashMap::default();
        let mut keys = (0..300).map(Index::Small).collect::<Vec<_>>();
        keys.push(Index::Small(u64::MAX));
        keys.push(Index::Big(Box::new(BigUint::from(1u32) << 100usize)));
        let mut state = 0x9e3779b97f4a7c15u64;
        for step in 0..3000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let key = keys[if step < 300 {
                step
            } else {
                state as usize % keys.len()
            }]
            .clone();
            let value = if step % 7 == 0 {
                u32::MAX
            } else {
                state as u32
            };
            reference.insert(key.clone(), value);
            table.insert(key, value);
            for key in &keys {
                assert_eq!(table.get(key), reference.get(key));
                assert_eq!(table.contains_key(key), reference.contains_key(key));
            }
        }
    }

    #[test]
    fn json_records_preserve_all_written_keys() {
        let metadata = "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n";
        let bad = [
            include_str!("../verification/driver-cases/duplicate-record.ndjson").to_owned(),
            include_str!("../verification/driver-cases/duplicate-escaped-record.ndjson").to_owned(),
            "{\"meta\":{\"format\":{\"version\":\"3.1.bad\",\"version\":\"3.1.0\"}}}\n".to_owned(),
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"😀\":0,\"\\ud83d\\ude00\":1}}\n"
                .to_owned(),
            format!(
                "{metadata}{{\"in\":{{\"$serde_json::private::Number\":\"1\"}},\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n"
            ),
        ];
        for source in bad {
            assert!(Input::new(16).read(source.as_bytes()).is_err());
        }
        for source in [
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"left\":{\"shared\":0},\"right\":{\"shared\":1}}}\n".to_owned(),
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"text\":\"{\\\"x\\\":1,\\\"x\\\":2}\"}}\n".to_owned(),
            format!("{metadata}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"$serde_json::private::Number\"}}}}\n"),
        ] {assert!(Input::new(16).read(source.as_bytes()).is_ok());}
    }

    #[test]
    fn let_annotations_are_checked_even_when_unused() {
        for (source, valid) in [
            (
                include_str!("../verification/typing-cases/bad-let-annotation.ndjson"),
                false,
            ),
            (
                include_str!("../verification/typing-cases/good-let-annotation.ndjson"),
                true,
            ),
        ] {
            for threads in [1, 16] {
                assert_eq!(Input::new(threads).read(source.as_bytes()).is_ok(), valid);
            }
        }
    }

    #[test]
    fn counterexamples_have_no_accepted_set_theoretic_model() {
        for threads in [1, 2, 16, 256] {
            for source in [
                include_str!("../verification/counterexamples/arithmetic-false.ndjson"),
                include_str!("../verification/counterexamples/universe-membership.ndjson"),
                include_str!("../verification/counterexamples/nat-false.ndjson"),
                include_str!("../verification/counterexamples/false-constructor.ndjson"),
                include_str!("../verification/counterexamples/string-false.ndjson"),
                include_str!("../verification/counterexamples/string-wrong-constructor.ndjson"),
            ] {
                assert!(Input::new(threads).read(source.as_bytes()).is_err());
            }
        }
    }

    #[test]
    fn excluded_axioms_are_still_accepted() {
        for source in [
            include_str!("../verification/counterexamples/axiom-false.ndjson"),
            include_str!("../verification/counterexamples/sorry-axiom.ndjson"),
        ] {
            for threads in [1, 2, 16] {
                Input::new(threads).read(source.as_bytes()).unwrap();
            }
        }
    }

    #[test]
    fn custom_nat_definition_uses_its_supplied_computation_rules() {
        let source = include_str!("../verification/counterexamples/arithmetic-ordinary.ndjson");
        for threads in [1, 2, 16] {
            Input::new(threads).read(source.as_bytes()).unwrap();
        }
    }
    #[test]
    fn literal_constructor_typing_accepts_valid_custom_string_definitions() {
        let source = include_str!("../verification/counterexamples/string-ordinary.ndjson");
        for threads in [1, 2, 16] {
            Input::new(threads).read(source.as_bytes()).unwrap();
        }
    }
    #[test]
    fn long_string_constructor_inference_uses_checked_tail_results() {
        let source = include_str!("../verification/counterexamples/string-ordinary.ndjson");
        let mut generated = String::new();
        for line in source.lines() {
            let mut record: Value = serde_json::from_str(line).unwrap();
            if let Some(value) = record.get_mut("strVal") {
                *value = Value::String("a".repeat(20_000));
            }
            generated.push_str(&serde_json::to_string(&record).unwrap());
            generated.push('\n');
        }
        Input::new(2).read(generated.as_bytes()).unwrap();
    }
    #[test]
    fn indices_and_numeric_name_components_are_unbounded_naturals() {
        let source = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":184467440737095516160,"str":{"pre":0,"str":"test"}}
{"in":2,"num":{"pre":184467440737095516160,"i":340282366920938463463374607431768211456}}
{"ie":184467440737095516161,"sort":0}
{"il":1,"succ":0}
{"ie":1,"sort":1}
{"def":{"name":2,"levelParams":[],"type":1,"value":184467440737095516161,"hints":"abbrev","safety":"safe","all":[2]}}
"#;
        let mut input = Input::new(1);
        input.read(source.as_bytes()).unwrap();
        assert_eq!(input.count, 1);
    }

    #[test]
    fn batches_do_not_allow_forward_references() {
        let text = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"future"}}
{"in":2,"str":{"pre":0,"str":"bad"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"def":{"name":2,"levelParams":[],"type":0,"value":1,"hints":"abbrev","safety":"safe","all":[2]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
"#;
        let mut input = Input::new(2);
        assert!(
            input
                .read(text.as_bytes())
                .unwrap_err()
                .to_string()
                .contains("unknown constant")
        );
    }
}
