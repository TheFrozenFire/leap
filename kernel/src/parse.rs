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
    names: FxHashMap<Index, Name>,
    levels: FxHashMap<Index, Level>,
    exprs: FxHashMap<Index, Expr>,
    pub count: usize,
    threads: usize,
    jobs: Vec<Job>,
    dependencies: FxHashSet<Expr>,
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
impl Input {
    pub fn new(threads: usize) -> Self {
        Self {
            t: Terms::new(),
            env: Environment::new(),
            names: FxHashMap::from_iter([(Index::Small(0), 0)]),
            levels: FxHashMap::from_iter([(Index::Small(0), 0)]),
            exprs: FxHashMap::default(),
            count: 0,
            threads,
            jobs: Vec::new(),
            dependencies: FxHashSet::default(),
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
                let v: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
                if line_no == 1 {
                    let version = string(field(field(field(&v, "meta")?, "format")?, "version")?)?;
                    if !version.starts_with("3.1.") {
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
                Node::Nat(s.parse::<BigUint>().map_err(|e| e.to_string())?)
            } else if let Some(a) = v.get("strVal") {
                Node::Str(string(a)?.into())
            } else if let Some(a) = v.get("mdata") {
                let e = self.expr(field(a, "expr")?)?;
                self.exprs.insert(id, e);
                return Ok(());
            } else {
                return Err("unknown expression constructor".into());
            };
            let e = self.t.node(n);
            self.exprs.insert(id, e);
            return Ok(());
        }
        if let Some(v) = v.get("inductive") {
            self.flush()?;
            crate::inductive::add(self, v)?;
            self.count += 1;
            return Ok(());
        }
        if let Some(v) = v.get("quot") {
            self.flush()?;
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
                if self.jobs.len() >= 256 {
                    self.flush()?;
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
            if self.dependencies.contains(&e) {
                continue;
            }
            match self.t.nodes[e as usize] {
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
            self.dependencies.insert(e);
        }
        Ok(())
    }
    fn flush(&mut self) -> Result<()> {
        if self.jobs.is_empty() {
            return Ok(());
        }
        let jobs = std::mem::take(&mut self.jobs);
        let workers = self.threads.min(jobs.len());
        let next = std::sync::atomic::AtomicUsize::new(0);
        let forks = (0..workers).map(|_| self.t.fork()).collect::<Vec<_>>();
        std::thread::scope(|scope| -> Result<()> {
            let mut handles = Vec::new();
            for mut terms in forks {
                let env = &self.env;
                let jobs = &jobs;
                let next = &next;
                handles.push(
                    std::thread::Builder::new()
                        .stack_size(256 * 1024 * 1024)
                        .spawn_scoped(scope, move || -> Result<()> {
                            loop {
                                let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                let Some(job) = jobs.get(idx) else { break };
                                let cp = terms.checkpoint();
                                if std::env::var_os("KERNEL_PROGRESS").is_some() {
                                    eprintln!("checking {}", env.names[job.decl.name as usize]);
                                }
                                check_job(&mut terms, env, job)
                                    .map_err(|e| e.context(&env.names[job.decl.name as usize]))?;
                                terms.rewind(cp);
                            }
                            Ok(())
                        })
                        .map_err(|e| e.to_string())?,
                );
            }
            let mut result = Ok(());
            for h in handles {
                let r = h.join().unwrap_or_else(|_| Err("worker panic".into()));
                if result.is_ok() {
                    result = r;
                }
            }
            result
        })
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
    let mut ck = Checker::new(t, env, d.params.clone());
    let tt = ck.infer(d.ty, true)?;
    let tl = ck.sort(tt)?;
    if job.theorem && !ck.t.level_eq(tl, 0) {
        return Err("theorem type is not a proposition".into());
    }
    if let Some(value) = job.value {
        let vt = ck.infer(value, true)?;
        if !ck.defeq(vt, d.ty)? {
            return Err(format!(
                "value has type {}, expected {}",
                ck.show(vt, 8),
                ck.show(d.ty, 8)
            )
            .into());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn indices_and_numeric_name_components_are_unbounded_naturals() {
        let source = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":184467440737095516160,"str":{"pre":0,"str":"test"}}
{"in":2,"num":{"pre":184467440737095516160,"i":340282366920938463463374607431768211456}}
{"ie":184467440737095516161,"sort":0}
{"axiom":{"name":2,"levelParams":[],"type":184467440737095516161,"isUnsafe":false}}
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
