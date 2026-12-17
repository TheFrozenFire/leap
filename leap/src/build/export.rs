#![forbid(unsafe_code)]
//! `leap export`: a built module's environment as lean4export NDJSON (format 3.1.0), ported from the exporter dean pins
//! (dean-monorepo `lean4export/Export.lean`) so that the same environment gives the same bytes after the header. That
//! matters because dean's declaration cache addresses what the export says, binder names included. Two of stock's
//! choices are easy to miss: terms are numbered up to Lean's `Expr` equality, which ignores binder names and infos, so
//! the first occurrence of a term decides the names every later equal one is written with; and an inductive's
//! recursors come in `NameSet` order, which is `Name.quickCmp`, by name hash first.
use super::const_section::{ConstSection, DecodeMemo, MutStoreSink};
use super::deps::DependencySet;
use crate::artifact::Section;
use crate::env::{Block, Const, Hints, Kind, Store};
use crate::expr::{E, Expr, ProjIndex};
use crate::level::{LNode, Level, LevelStore};
use crate::name::{Name, Part};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use std::io::Write;

/// lean4export's options (`--export-mdata` is refused: comparator never passes it).
#[derive(Clone, Copy, Default)]
pub struct Options {
    pub export_unsafe: bool,
    pub ignore_missing: bool,
}

/// Write the export of `targets` (each with its dependency closure) from the environment of `modules`, or of every
/// non-internal constant when `targets` is `None`, to `out`.
pub fn run(set_dir: &std::path::Path, modules: &[String], targets: Option<&[String]>, opts: Options, out: &mut dyn Write) -> Result<(), String> {
    let set = DependencySet::load(set_dir);
    let index: FxHashMap<&str, usize> = set.names().enumerate().map(|(k, n)| (n, k)).collect();
    // The import closure, in the set's (build) order.
    let mut wanted = vec![false; set.modules.len()];
    let mut stack = Vec::new();
    for m in modules {
        stack.push(*index.get(m.as_str()).ok_or_else(|| format!("unknown module '{m}': not built in {}", set_dir.display()))?);
    }
    while let Some(k) = stack.pop() {
        if std::mem::replace(&mut wanted[k], true) { continue; }
        for d in &set.modules[k].header.direct {
            stack.push(*index.get(d.module.as_str()).ok_or_else(|| format!("{} imports {}, which the set lacks", set.modules[k].header.module, d.module))?);
        }
    }
    // A closure can hold more modules than a process may keep files open.
    let maps = (0..set.modules.len()).filter(|&k| wanted[k]).map(|k| set.modules[k].open().into_section(Section::Constants))
        .collect::<Result<Vec<_>, _>>()?;
    let mut sources = Vec::with_capacity(maps.len());
    for (map, range) in &maps {
        let bytes = &map[range.clone()];
        sources.push(if super::const_section::is_const_section(bytes) {
            Source::Lazy(ConstSection::parse(bytes)?, DecodeMemo::default())
        } else {
            Source::Eager(Vec::new(), bytes)
        });
    }
    export(Env::new(sources), targets, opts, out)
}

/// [`run`] over stock's environment instead of an artifact set: `dir` holds the per-module binary export of a module's
/// closure (`bench/term-elab/export`'s `leapexport MODULE --modules=DIR`), which keeps binder names and infos. With the
/// same environment on both sides, this export and stock lean4export's must be the same bytes after the header.
pub fn run_stock(dir: &std::path::Path, targets: Option<&[String]>, opts: Options, out: &mut dyn Write) -> Result<(), String> {
    let modules = std::fs::read_to_string(dir.join("modules.txt")).map_err(|e| format!("{}: {e}", dir.display()))?;
    let files = (0..modules.lines().count()).map(|i| std::fs::read(dir.join(format!("{i}.bin"))).map_err(|e| format!("{i}.bin: {e}")))
        .collect::<Result<Vec<_>, _>>()?;
    export(Env::new(files.iter().map(|b| Source::Eager(Vec::new(), b)).collect()), targets, opts, out)
}

fn export(mut env: Env<'_>, targets: Option<&[String]>, opts: Options, out: &mut dyn Write) -> Result<(), String> {
    let targets: Vec<Name> = match targets {
        Some(ts) => ts.iter().map(|t| parse_name(&mut env.st.names, t)).collect::<Result<_, _>>()?,
        None => {
            // Stock's order here is its `HashMap`'s; the targeted form, which comparator uses, has the caller's.
            let all: Vec<Name> = env.order.clone();
            all.into_iter().filter(|&n| !env.st.names.is_internal(n)).collect()
        }
    };
    let mut x = Exporter::new(env, opts, out);
    x.line(&format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"leap\",\"version\":\"3.1.0\"}},\"format\":{{\"version\":\"3.1.0\"}},\"lean\":{{\"githash\":\"{}\",\"version\":\"{}\"}}}}}}",
        env!("LEAN_GITHASH"), lean_version()))?;
    for t in targets {
        x.constant(t)?;
    }
    x.out.flush().map_err(|e| e.to_string())
}

/// Lean's `versionString` for the toolchain (`leanprover/lean4:v4.36.0` → `4.36.0`).
fn lean_version() -> &'static str {
    let v = env!("LEAN_VERSION");
    let v = v.rsplit(':').next().unwrap_or(v);
    v.strip_prefix('v').unwrap_or(v)
}

/// A name as `Name.toString` prints it and `Syntax.decodeNameLit` reads it back: dot-separated, `«»` quoting a
/// component.
fn parse_name(names: &mut crate::name::Names, s: &str) -> Result<Name, String> {
    let mut n = Name::ANON;
    let mut part = String::new();
    let mut quoted = false;
    for c in s.chars() {
        match c {
            '«' if !quoted => quoted = true,
            '»' if quoted => quoted = false,
            '.' if !quoted => {
                if part.is_empty() { return Err(format!("invalid name '{s}'")); }
                n = names.str(n, &std::mem::take(&mut part));
            }
            c => part.push(c),
        }
    }
    if quoted || part.is_empty() { return Err(format!("invalid name '{s}'")); }
    Ok(names.str(n, &part))
}

#[allow(clippy::large_enum_variant)]
enum Source<'a> {
    Lazy(ConstSection<'a>, DecodeMemo),
    /// A constants section in the older binary export form (also `leapexport --modules`'), decoded whole up front.
    Eager(Vec<Const>, &'a [u8]),
}

/// The environment of the closure: constants by name, decoded on first use.
struct Env<'a> {
    st: Store,
    sources: Vec<Source<'a>>,
    /// Each constant's module and index in it.
    at: FxHashMap<Name, (u32, u32)>,
    /// Every constant, in module order and each module's order.
    order: Vec<Name>,
    decoded: FxHashMap<Name, std::rc::Rc<Const>>,
    /// Each module's recursors by name with their `all`, made when one of its inductives is exported.
    recursors: FxHashMap<u32, Vec<(Name, Vec<Name>)>>,
    no_renames: FxHashMap<Name, Name>,
}

impl<'a> Env<'a> {
    fn new(mut sources: Vec<Source<'a>>) -> Self {
        let mut st = Store::empty();
        let no_renames = FxHashMap::default();
        let mut at = FxHashMap::default();
        let mut order = Vec::new();
        for (m, src) in sources.iter_mut().enumerate() {
            match src {
                Source::Lazy(sec, memo) => {
                    let mut sink = MutStoreSink { st: &mut st, persist: false, renamed: &no_renames };
                    for i in 0..sec.const_count() {
                        let n = sec.decode_name(sec.const_name_and_lparams(i).0, &mut sink, memo);
                        at.insert(n, (m as u32, i as u32));
                        order.push(n);
                    }
                }
                Source::Eager(consts, bytes) => {
                    let (s, cs) = crate::ingest::read_module(std::mem::replace(&mut st, Store::empty()), bytes);
                    st = s;
                    for (i, c) in cs.iter().enumerate() {
                        at.insert(c.name, (m as u32, i as u32));
                        order.push(c.name);
                    }
                    *consts = cs;
                }
            }
        }
        Env { st, sources, at, order, decoded: FxHashMap::default(), recursors: FxHashMap::default(), no_renames }
    }

    fn find(&mut self, n: Name) -> Option<std::rc::Rc<Const>> {
        if let Some(c) = self.decoded.get(&n) { return Some(c.clone()); }
        let &(m, i) = self.at.get(&n)?;
        let c = match &mut self.sources[m as usize] {
            Source::Lazy(sec, memo) => {
                let mut sink = MutStoreSink { st: &mut self.st, persist: false, renamed: &self.no_renames };
                sec.decode_const(i as usize, None, &mut sink, memo)
            }
            Source::Eager(consts, _) => consts[i as usize].clone(),
        };
        let c = std::rc::Rc::new(c);
        self.decoded.insert(n, c.clone());
        Some(c)
    }

    /// The recursors whose `all` names `ind` (lean4export's `recursorMap`), sorted as a `NameSet`. The kernel adds an
    /// inductive's recursors with it, so they are in its module.
    fn recursors_of(&mut self, ind: Name) -> Vec<Name> {
        let Some(&(m, _)) = self.at.get(&ind) else { return Vec::new() };
        if !self.recursors.contains_key(&m) {
            let mut recs = Vec::new();
            match &mut self.sources[m as usize] {
                Source::Lazy(sec, memo) => {
                    let mut sink = MutStoreSink { st: &mut self.st, persist: false, renamed: &self.no_renames };
                    for i in 0..sec.const_count() {
                        if sec.kind_tag(i) != Kind::RECURSOR { continue; }
                        let (c, _) = sec.decode_const_shell(i, None, false, &mut sink, memo);
                        if let Kind::Rec { all, .. } = c.kind { recs.push((c.name, all)); }
                    }
                }
                Source::Eager(consts, _) => {
                    for c in consts.iter() {
                        if let Kind::Rec { all, .. } = &c.kind { recs.push((c.name, all.clone())); }
                    }
                }
            }
            self.recursors.insert(m, recs);
        }
        let mut out: Vec<Name> = self.recursors[&m].iter().filter(|(_, all)| all.contains(&ind)).map(|(n, _)| *n).collect();
        let names = &self.st.names;
        out.sort_by(|&a, &b| quick_cmp(names, a, b));
        out.dedup();
        out
    }
}

/// Lean's `Name.quickCmp`: by hash, then component by component from the last.
fn quick_cmp(names: &crate::name::Names, mut a: Name, mut b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    let h = names.lean_hash(a).cmp(&names.lean_hash(b));
    if h != Equal { return h; }
    loop {
        if a == b { return Equal; }
        if a.is_anon() { return Less; }
        if b.is_anon() { return Greater; }
        let c = match (names.part(a), names.part(b)) {
            (Part::Num(x), Part::Num(y)) => x.cmp(&y),
            (Part::Num(_), Part::Str(_)) => Less,
            (Part::Str(_), Part::Num(_)) => Greater,
            (Part::Str(x), Part::Str(y)) => names.sym_str(x).as_bytes().cmp(names.sym_str(y).as_bytes()),
        };
        if c != Equal { return c; }
        (a, b) = (names.prefix(a), names.prefix(b));
    }
}

/// A term's class under Lean's `Expr` equality with metadata removed and `nondep` cleared, as lean4export's
/// `removeMData` leaves it: binder names and binder infos do not count.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Class {
    BVar(u32),
    Sort(Level),
    Const(Name, crate::level::Levels),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32),
    Nat(u32),
    Str(u32),
    Proj(Name, ProjIndex, u32),
}

struct Exporter<'a, 'w> {
    env: Env<'a>,
    opts: Options,
    out: std::io::BufWriter<&'w mut dyn Write>,
    names: FxHashMap<Name, u64>,
    levels: FxHashMap<Level, u64>,
    exprs: FxHashMap<u32, u64>,
    class_of: FxHashMap<Expr, u32>,
    classes: FxHashMap<Class, u32>,
    nats: FxHashMap<BigUint, u32>,
    strs: FxHashMap<Box<str>, u32>,
    visited: FxHashSet<Name>,
}

impl<'a, 'w> Exporter<'a, 'w> {
    fn new(env: Env<'a>, opts: Options, out: &'w mut dyn Write) -> Self {
        let mut names = FxHashMap::default();
        names.insert(Name::ANON, 0);
        let mut levels = FxHashMap::default();
        levels.insert(LevelStore::ZERO, 0);
        Exporter {
            env, opts, out: std::io::BufWriter::with_capacity(1 << 20, out), names, levels, exprs: FxHashMap::default(),
            class_of: FxHashMap::default(), classes: FxHashMap::default(), nats: FxHashMap::default(), strs: FxHashMap::default(),
            visited: FxHashSet::default(),
        }
    }

    fn line(&mut self, s: &str) -> Result<(), String> {
        self.out.write_all(s.as_bytes()).and_then(|_| self.out.write_all(b"\n")).map_err(|e| e.to_string())
    }

    fn name(&mut self, n: Name) -> Result<u64, String> {
        if let Some(&i) = self.names.get(&n) { return Ok(i); }
        let pre = self.name(self.env.st.names.prefix(n))?;
        let i = self.names.len() as u64;
        let s = match self.env.st.names.part(n) {
            Part::Str(s) => format!("{{\"in\":{i},\"str\":{{\"pre\":{pre},\"str\":{}}}}}", json_str(self.env.st.names.sym_str(s))),
            Part::Num(k) => format!("{{\"in\":{i},\"num\":{{\"i\":{k},\"pre\":{pre}}}}}"),
        };
        self.line(&s)?;
        self.names.insert(n, i);
        Ok(i)
    }

    fn level(&mut self, l: Level) -> Result<u64, String> {
        if let Some(&i) = self.levels.get(&l) { return Ok(i); }
        let body = match self.env.st.lv.get(l) {
            LNode::Zero | LNode::MVar(_) => return Err("cannot export a level metavariable".into()),
            LNode::Succ(a) => format!("\"succ\":{}", self.level(a)?),
            LNode::Max(a, b) => { let (a, b) = (self.level(a)?, self.level(b)?); format!("\"max\":[{a},{b}]") }
            LNode::IMax(a, b) => { let (a, b) = (self.level(a)?, self.level(b)?); format!("\"imax\":[{a},{b}]") }
            LNode::Param(n) => format!("\"param\":{}", self.name(n)?),
        };
        // `Json.compress` sorts keys, and "il" precedes "imax", "max", "param" and "succ".
        let i = self.levels.len() as u64;
        self.line(&format!("{{\"il\":{i},{body}}}"))?;
        self.levels.insert(l, i);
        Ok(i)
    }

    /// lean4export's `dumpUparams`: the names, then each as a level.
    fn uparams(&mut self, ps: &[Name]) -> Result<String, String> {
        let mut ids = Vec::with_capacity(ps.len());
        for &p in ps { ids.push(self.name(p)?); }
        for &p in ps {
            let l = self.env.st.lv.param(p);
            self.level(l)?;
        }
        Ok(json_ids(&ids))
    }

    fn name_list(&mut self, ns: &[Name]) -> Result<String, String> {
        let mut ids = Vec::with_capacity(ns.len());
        for &n in ns { ids.push(self.name(n)?); }
        Ok(json_ids(&ids))
    }

    /// `e`'s class, metadata looked through.
    fn class(&mut self, e: Expr) -> u32 {
        if let Some(&c) = self.class_of.get(&e) { return c; }
        let key = match self.env.st.ex.get(e) {
            E::MData(_, b) => { let c = self.class(b); self.class_of.insert(e, c); return c; }
            E::BVar(i) => Class::BVar(i),
            E::FVar(_) | E::MVar(_) => Class::BVar(u32::MAX),
            E::Sort(l) => Class::Sort(l),
            E::Const(n, ls) => Class::Const(n, ls),
            E::App(f, a) => Class::App(self.class(f), self.class(a)),
            E::Lam(_, _, d, b) => Class::Lam(self.class(d), self.class(b)),
            E::Pi(_, _, d, b) => Class::Pi(self.class(d), self.class(b)),
            E::Let(_, t, v, b, _) => Class::Let(self.class(t), self.class(v), self.class(b)),
            E::Nat(_) | E::BigNat(_) => {
                let v = self.nat_value(e);
                let next = self.nats.len() as u32;
                Class::Nat(*self.nats.entry(v).or_insert(next))
            }
            E::Str(s) => {
                let s: Box<str> = self.env.st.ex.strs[s as usize].clone();
                let next = self.strs.len() as u32;
                Class::Str(*self.strs.entry(s).or_insert(next))
            }
            E::Proj(n, i, b) => Class::Proj(n, i, self.class(b)),
        };
        let next = self.classes.len() as u32;
        let c = *self.classes.entry(key).or_insert(next);
        self.class_of.insert(e, c);
        c
    }

    fn nat_value(&self, e: Expr) -> BigUint {
        match self.env.st.ex.get(e) {
            E::Nat(v) => BigUint::from(v),
            E::BigNat(i) => self.env.st.ex.bignats[i as usize].clone(),
            _ => unreachable!(),
        }
    }

    /// lean4export's `dumpExprAux` over `removeMData`'s result: each class written once, at its first occurrence.
    fn expr(&mut self, e: Expr) -> Result<u64, String> {
        let e = self.strip(e);
        let c = self.class(e);
        if let Some(&i) = self.exprs.get(&c) { return Ok(i); }
        // Children are written first and the index is the count after them, as `getIdx` numbers.
        let (before, after) = match self.env.st.ex.get(e) {
            E::MData(..) => unreachable!(),
            E::FVar(_) | E::MVar(_) => return Err("cannot export free variables or metavariables".into()),
            E::BVar(i) => (format!("\"bvar\":{i},"), String::new()),
            E::Nat(_) | E::BigNat(_) => {
                self.nat_deps()?;
                (String::new(), format!(",\"natVal\":\"{}\"", self.nat_value(e)))
            }
            E::Str(s) => {
                self.str_deps()?;
                (String::new(), format!(",\"strVal\":{}", json_str(&self.env.st.ex.strs[s as usize])))
            }
            E::Sort(l) => (String::new(), format!(",\"sort\":{}", self.level(l)?)),
            E::Const(n, ls) => {
                let n = self.name(n)?;
                let ls: Vec<Level> = self.env.st.lv.list_get(ls).to_vec();
                let mut us = Vec::with_capacity(ls.len());
                for l in ls { us.push(self.level(l)?); }
                (format!("\"const\":{{\"name\":{n},\"us\":{}}},", json_ids(&us)), String::new())
            }
            E::App(f, a) => {
                let f = self.expr(f)?;
                let a = self.expr(a)?;
                (format!("\"app\":{{\"arg\":{a},\"fn\":{f}}},"), String::new())
            }
            E::Lam(n, bi, d, b) => {
                let inner = self.binder(n, bi, d, b)?;
                (String::new(), format!(",\"lam\":{inner}"))
            }
            E::Pi(n, bi, d, b) => {
                let inner = self.binder(n, bi, d, b)?;
                (format!("\"forallE\":{inner},"), String::new())
            }
            E::Let(n, t, v, b, _) => {
                let n = self.name(n)?;
                let t = self.expr(t)?;
                let v = self.expr(v)?;
                let b = self.expr(b)?;
                (String::new(), format!(",\"letE\":{{\"body\":{b},\"name\":{n},\"nondep\":false,\"type\":{t},\"value\":{v}}}"))
            }
            E::Proj(s, i, b) => {
                let s = self.name(s)?;
                let i = match i {
                    ProjIndex::Small(i) => i.to_string(),
                    ProjIndex::Big(k) => self.env.st.ex.bignats[k as usize].to_string(),
                };
                let b = self.expr(b)?;
                (String::new(), format!(",\"proj\":{{\"idx\":{i},\"struct\":{b},\"typeName\":{s}}}"))
            }
        };
        let i = self.exprs.len() as u64;
        self.line(&format!("{{{before}\"ie\":{i}{after}}}"))?;
        self.exprs.insert(c, i);
        Ok(i)
    }

    fn binder(&mut self, n: Name, bi: crate::expr::BI, d: Expr, b: Expr) -> Result<String, String> {
        let n = self.name(n)?;
        let d = self.expr(d)?;
        let b = self.expr(b)?;
        Ok(format!("{{\"binderInfo\":\"{}\",\"body\":{b},\"name\":{n},\"type\":{d}}}", binder_info(bi)))
    }

    /// The first non-metadata node of `e`.
    fn strip(&self, mut e: Expr) -> Expr {
        while let E::MData(_, b) = self.env.st.ex.get(e) { e = b; }
        e
    }

    fn nat_deps(&mut self) -> Result<(), String> {
        let nat = self.env.st.names.of("Nat");
        if !self.visited.contains(&nat) && self.env.find(nat).is_some() { self.constant(nat)?; }
        Ok(())
    }

    fn str_deps(&mut self) -> Result<(), String> {
        for s in ["Char.ofNat", "String.ofList"] {
            let n = self.env.st.names.of(s);
            if !self.visited.contains(&n) && self.env.find(n).is_some() { self.constant(n)?; }
        }
        Ok(())
    }

    /// `Expr.getUsedConstants`: constants in the order a left-to-right traversal first meets them.
    fn used_constants(&self, e: Expr) -> Vec<Name> {
        let mut seen_nodes = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut out = Vec::new();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen_nodes.insert(e) { continue; }
            match self.env.st.ex.get(e) {
                E::Pi(_, _, d, b) | E::Lam(_, _, d, b) => { stack.push(b); stack.push(d); }
                E::MData(_, b) | E::Proj(_, _, b) => stack.push(b),
                E::Let(_, t, v, b, _) => { stack.push(b); stack.push(v); stack.push(t); }
                E::App(f, a) => { stack.push(a); stack.push(f); }
                E::Const(n, _) if seen.insert(n) => out.push(n),
                _ => {}
            }
        }
        out
    }

    fn deps(&mut self, e: Expr) -> Result<(), String> {
        for c in self.used_constants(e) { self.constant(c)?; }
        Ok(())
    }

    /// lean4export's `dumpConstant`.
    fn constant(&mut self, n: Name) -> Result<(), String> {
        let Some(c) = self.env.find(n) else {
            return if self.opts.ignore_missing { Ok(()) } else { Err(format!("Constant {} not found in environment.", self.env.st.names.display(n))) };
        };
        let is_partial = matches!(c.kind, Kind::Def { partial: true, .. });
        if ((c.unsafe_ || is_partial) && !self.opts.export_unsafe) || self.visited.contains(&n) { return Ok(()); }
        self.visited.insert(n);
        match &c.kind {
            Kind::Axiom => {
                self.deps(c.ty)?;
                let name = self.name(c.name)?;
                let lps = self.uparams(&c.lparams)?;
                let ty = self.expr(c.ty)?;
                self.line(&format!("{{\"axiom\":{{\"isUnsafe\":{},\"levelParams\":{lps},\"name\":{name},\"type\":{ty}}}}}", c.unsafe_))
            }
            Kind::Def { value, hints, all, partial } => {
                self.deps(c.ty)?;
                self.deps(*value)?;
                let name = self.name(c.name)?;
                let lps = self.uparams(&c.lparams)?;
                let ty = self.expr(c.ty)?;
                let v = self.expr(*value)?;
                let hints = match hints { Hints::Opaque => "\"opaque\"".into(), Hints::Abbrev => "\"abbrev\"".into(), Hints::Regular(h) => format!("{{\"regular\":{h}}}") };
                let safety = if c.unsafe_ { "unsafe" } else if *partial { "partial" } else { "safe" };
                let all = self.name_list(block(c.name, all).as_slice())?;
                self.line(&format!("{{\"def\":{{\"all\":{all},\"hints\":{hints},\"levelParams\":{lps},\"name\":{name},\"safety\":\"{safety}\",\"type\":{ty},\"value\":{v}}}}}"))
            }
            Kind::Opaque { value, all } => {
                self.deps(c.ty)?;
                self.deps(*value)?;
                let name = self.name(c.name)?;
                let lps = self.uparams(&c.lparams)?;
                let ty = self.expr(c.ty)?;
                let v = self.expr(*value)?;
                let all = self.name_list(block(c.name, all).as_slice())?;
                self.line(&format!("{{\"opaque\":{{\"all\":{all},\"isUnsafe\":{},\"levelParams\":{lps},\"name\":{name},\"type\":{ty},\"value\":{v}}}}}", c.unsafe_))
            }
            Kind::Thm { value, all } => {
                let value = value.expect_ready();
                self.deps(c.ty)?;
                self.deps(value)?;
                let name = self.name(c.name)?;
                let lps = self.uparams(&c.lparams)?;
                let ty = self.expr(c.ty)?;
                let v = self.expr(value)?;
                let all = self.name_list(block(c.name, all).as_slice())?;
                self.line(&format!("{{\"thm\":{{\"all\":{all},\"levelParams\":{lps},\"name\":{name},\"type\":{ty},\"value\":{v}}}}}"))
            }
            Kind::Quot(_) => {
                // The whole package, in `Declaration.quotDecl.getNames`' order, after `Eq`.
                let eq = self.env.st.names.of("Eq");
                self.constant(eq)?;
                for q in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
                    let qn = self.env.st.names.of(q);
                    let Some(qc) = self.env.find(qn) else {
                        return if self.opts.ignore_missing { Ok(()) } else { Err(format!("Constant {q} not found in environment.")) };
                    };
                    let Kind::Quot(k) = qc.kind else { return Err(format!("{q} is not a quotient constant")) };
                    self.visited.insert(qn);
                    let name = self.name(qc.name)?;
                    let lps = self.uparams(&qc.lparams)?;
                    let ty = self.expr(qc.ty)?;
                    let kind = ["type", "ctor", "lift", "ind"][k as usize];
                    self.line(&format!("{{\"quot\":{{\"kind\":\"{kind}\",\"levelParams\":{lps},\"name\":{name},\"type\":{ty}}}}}"))?;
                }
                Ok(())
            }
            Kind::Induct { all, .. } => self.inductive(c.name, all.clone()),
            Kind::Ctor { induct, .. } => self.constant(*induct),
            Kind::Rec { all, .. } => {
                for &i in all { self.constant(i)?; }
                Ok(())
            }
        }
    }

    fn inductive(&mut self, base: Name, all: Vec<Name>) -> Result<(), String> {
        let mut types = Vec::new();
        let mut ctors = Vec::new();
        let mut recursors: Vec<Name> = Vec::new();
        for &ind in &all {
            let t = self.env.find(ind).ok_or_else(|| format!("inductive {} not found", self.env.st.names.display(ind)))?;
            let Kind::Induct { ctors: cs, .. } = &t.kind else { return Err(format!("{} is not an inductive", self.env.st.names.display(ind))) };
            for &cn in cs {
                let ctor = self.env.find(cn).ok_or_else(|| format!("constructor {} not found", self.env.st.names.display(cn)))?;
                if !matches!(ctor.kind, Kind::Ctor { .. }) { return Err("Expected a `ConstantInfo.ctorInfo`.".into()); }
                ctors.push(ctor);
            }
            self.visited.insert(ind);
            self.deps(t.ty)?;
            types.push(t);
            // As lean4export does: the recursors of the block's first type, for each type.
            for r in self.env.recursors_of(base) {
                if !recursors.contains(&r) { recursors.push(r); }
            }
        }
        let names = &self.env.st.names;
        recursors.sort_by(|&a, &b| quick_cmp(names, a, b));
        for ctor in &ctors {
            self.visited.insert(ctor.name);
            self.deps(ctor.ty)?;
        }
        let mut recs = Vec::new();
        for &r in &recursors {
            let rc = self.env.find(r).ok_or_else(|| format!("recursor {} not found", self.env.st.names.display(r)))?;
            recs.push(rc);
        }
        for r in &recs {
            self.visited.insert(r.name);
            self.deps(r.ty)?;
        }
        for r in &recs {
            let Kind::Rec { rules, .. } = &r.kind else { unreachable!() };
            for rule in rules { self.deps(rule.rhs)?; }
        }
        let mut tj = Vec::new();
        for t in &types {
            let Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } = &t.kind else { unreachable!() };
            let name = self.name(t.name)?;
            let lps = self.uparams(&t.lparams)?;
            let ty = self.expr(t.ty)?;
            let all = self.name_list(all)?;
            let cs = self.name_list(ctors)?;
            tj.push(format!("{{\"all\":{all},\"ctors\":{cs},\"isRec\":{is_rec},\"isReflexive\":{reflexive},\"isUnsafe\":{},\"levelParams\":{lps},\"name\":{name},\"numIndices\":{nindices},\"numNested\":{nnested},\"numParams\":{nparams},\"type\":{ty}}}", t.unsafe_));
        }
        let mut cj = Vec::new();
        for c in &ctors {
            let Kind::Ctor { induct, cidx, nparams, nfields } = &c.kind else { unreachable!() };
            let name = self.name(c.name)?;
            let lps = self.uparams(&c.lparams)?;
            let ty = self.expr(c.ty)?;
            let induct = self.name(*induct)?;
            cj.push(format!("{{\"cidx\":{cidx},\"induct\":{induct},\"isUnsafe\":{},\"levelParams\":{lps},\"name\":{name},\"numFields\":{nfields},\"numParams\":{nparams},\"type\":{ty}}}", c.unsafe_));
        }
        let mut rj = Vec::new();
        for r in &recs {
            let Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } = &r.kind else { unreachable!() };
            let name = self.name(r.name)?;
            let lps = self.uparams(&r.lparams)?;
            let ty = self.expr(r.ty)?;
            let all = self.name_list(all)?;
            let mut rules_j = Vec::with_capacity(rules.len());
            for rule in rules {
                let ctor = self.name(rule.ctor)?;
                let rhs = self.expr(rule.rhs)?;
                rules_j.push(format!("{{\"ctor\":{ctor},\"nfields\":{},\"rhs\":{rhs}}}", rule.nfields));
            }
            rj.push(format!("{{\"all\":{all},\"isUnsafe\":{},\"k\":{k},\"levelParams\":{lps},\"name\":{name},\"numIndices\":{nindices},\"numMinors\":{nminors},\"numMotives\":{nmotives},\"numParams\":{nparams},\"rules\":[{}],\"type\":{ty}}}", r.unsafe_, rules_j.join(",")));
        }
        self.line(&format!("{{\"inductive\":{{\"ctors\":[{}],\"recs\":[{}],\"types\":[{}]}}}}", cj.join(","), rj.join(","), tj.join(",")))
    }
}

/// Lean's `all` of a definition, theorem or opaque constant.
fn block(name: Name, b: &Block) -> Vec<Name> {
    match b {
        Block::Alone => vec![name],
        Block::Mutual(all) => all.clone(),
    }
}

fn binder_info(bi: crate::expr::BI) -> &'static str {
    match bi {
        crate::expr::BI::Default => "default",
        crate::expr::BI::Implicit => "implicit",
        crate::expr::BI::StrictImplicit => "strictImplicit",
        crate::expr::BI::Inst => "instImplicit",
    }
}

fn json_ids(ids: &[u64]) -> String {
    let mut s = String::from("[");
    for (k, i) in ids.iter().enumerate() {
        if k > 0 { s.push(','); }
        s.push_str(&i.to_string());
    }
    s.push(']');
    s
}

/// A string as Lean's `Json.compress` renders it (`Lean.Json.escape`): `"` `\` and newline and carriage return
/// escaped by name, other characters below U+0020 as `\u00XX` with lowercase hex digits, everything else as is.
fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env as KernelEnv, LazyExpr};
    use crate::expr::BI;

    /// Export `consts` (one module) for `targets`, without the header line.
    fn export(st: &Store, consts: &[&Const], targets: &[&str]) -> Vec<String> {
        let bytes = super::super::const_section::write(st, consts, &KernelEnv::new(Vec::new()));
        let env = Env::new(vec![Source::Lazy(ConstSection::parse(&bytes).unwrap(), DecodeMemo::default())]);
        let mut out = Vec::new();
        let mut x = Exporter::new(env, Options::default(), &mut out);
        for t in targets {
            let n = parse_name(&mut x.env.st.names, t).unwrap();
            x.constant(n).unwrap();
        }
        x.out.flush().unwrap();
        drop(x);
        String::from_utf8(out).unwrap().lines().map(str::to_owned).collect()
    }

    #[test]
    fn terms_are_numbered_up_to_binder_names_and_infos_and_metadata() {
        let mut st = Store::empty();
        let prop = st.prop();
        let b0 = st.bvar(0);
        let (a, b) = (st.names.of("a"), st.names.of("b"));
        // `∀ a : Prop, a` and `∀ {b : Prop}, b`: one term to Lean's `Expr` equality.
        let first = st.pi(a, BI::Default, prop, b0);
        let second = st.pi(b, BI::Implicit, prop, b0);
        let kv = st.ex.kvs.intern(Vec::new().into_boxed_slice());
        let second = st.mdata(crate::expr::KV(kv), second);
        let axiom = |st: &mut Store, n: &str, ty| Const { name: st.names.of(n), lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let (x, y) = (axiom(&mut st, "X", first), axiom(&mut st, "Y", second));
        let lines = export(&st, &[&x, &y], &["X", "Y"]);
        let terms: Vec<_> = lines.iter().filter(|l| l.contains("\"forallE\"")).collect();
        assert_eq!(terms.len(), 1, "{lines:?}");
        assert!(terms[0].contains("\"binderInfo\":\"default\""));
        let axioms: Vec<_> = lines.iter().filter(|l| l.starts_with("{\"axiom\"")).collect();
        assert_eq!(axioms.len(), 2);
        let ty = |l: &str| l.rsplit("\"type\":").next().unwrap().trim_end_matches('}').to_owned();
        assert_eq!(ty(axioms[0]), ty(axioms[1]));
        assert!(!lines.iter().any(|l| l.contains("\"str\":\"b\"")), "the second binder name is never written");
    }

    #[test]
    fn dependencies_come_first_and_theorems_keep_their_proofs() {
        let mut st = Store::empty();
        let prop = st.prop();
        let p = st.names.of("P");
        let p_e = st.cnst(p, &[]);
        let h = st.names.of("h");
        let hp = st.cnst(h, &[]);
        let ax = |name, ty| Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let (cp, ch) = (ax(p, prop), ax(h, p_e));
        let t = Const { name: st.names.of("T"), lparams: vec![], ty: p_e, kind: Kind::Thm { value: LazyExpr::ready(hp), all: Block::Alone }, unsafe_: false };
        let lines = export(&st, &[&cp, &ch, &t], &["T"]);
        let decls: Vec<_> = lines.iter().filter(|l| l.starts_with("{\"axiom\"") || l.starts_with("{\"thm\"")).collect();
        assert_eq!(decls.len(), 3);
        assert!(decls[0].starts_with("{\"axiom\"") && decls[1].starts_with("{\"axiom\"") && decls[2].starts_with("{\"thm\""));
        assert!(decls[2].contains("\"all\":[") && decls[2].contains("\"value\":"));
    }

    #[test]
    fn strings_render_as_lean_json_does() {
        assert_eq!(json_str("a\"b\\c\nd\re\tf\u{7f}λ"), "\"a\\\"b\\\\c\\nd\\re\\u0009f\u{7f}λ\"");
    }

    #[test]
    fn names_parse_with_guillemets() {
        let mut names = crate::name::Names::new();
        let n = parse_name(&mut names, "Foo.«bar.baz».qux").unwrap();
        assert_eq!(names.parts(n).len(), 3);
        assert!(parse_name(&mut names, "Foo..bar").is_err());
    }
}
