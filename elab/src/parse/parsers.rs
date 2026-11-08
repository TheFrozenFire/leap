//! The parser state of an environment (`Lean/Parser/Extension.lean`): the builtin categories, parsers and
//! tokens, rebuilt by replaying the registrations of Lean's builtin initializers in initialization order; the
//! parser aliases those register; and the scope a file starts from, adding the parser-extension entries of the
//! modules it sees. `ParserDescr`s are compiled as `compileParserDescr` does, through the combinators'
//! definitions.
use super::engine::{Behavior, Category, Ctx, Graph, Kinds, P, Pid, Scope, Scoped, Tables};
use super::eval::{Eval, Head, Memo, V};
use super::state::{Export, name_in};
use super::tokens::TokenTable;
use crate::env::Env;
use crate::expr::{E, Expr, Exprs};
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;
use serde_json::Value;
use std::rc::Rc;

type R<T> = Result<T, String>;

/// Lean constants the parser state is built with.
struct Consts {
    add_leading: Name,
    add_trailing: Name,
    register_alias: Name,
    register_category: Name,
    mk_category_antiquot: Name,
    parser: Name,
    trailing_parser: Name,
    descr: Name,
    trailing_descr: Name,
    leading_node: Name,
    trailing_node: Name,
    with_cache: Name,
    node_with_antiquot: Name,
    sep_by: Name,
    sep_by1: Name,
    symbol: Name,
    non_reserved_symbol: Name,
    unicode_symbol: Name,
    category_parser: Name,
    behaviors: [(Name, Behavior); 3],
    descr_ctors: FxHashMap<Name, &'static str>,
    alias_ctors: FxHashMap<Name, usize>,
}

impl Consts {
    fn new(n: &mut Names) -> Consts {
        let mut descr_ctors = FxHashMap::default();
        for c in ["const", "unary", "binary", "node", "nodeWithAntiquot", "sepBy", "sepBy1", "trailingNode", "symbol", "nonReservedSymbol", "unicodeSymbol", "parser", "cat"] {
            descr_ctors.insert(n.of(&format!("Lean.ParserDescr.{c}")), c);
        }
        let mut alias_ctors = FxHashMap::default();
        for (i, c) in ["const", "unary", "binary"].iter().enumerate() {
            alias_ctors.insert(n.of(&format!("Lean.Parser.AliasValue.{c}")), i);
        }
        Consts {
            add_leading: n.of("Lean.Parser.addBuiltinLeadingParser"),
            add_trailing: n.of("Lean.Parser.addBuiltinTrailingParser"),
            register_alias: n.of("Lean.Parser.registerAlias"),
            register_category: n.of("Lean.Parser.registerBuiltinParserAttribute"),
            mk_category_antiquot: n.of("Lean.Parser.mkCategoryAntiquotParser"),
            parser: n.of("Lean.Parser.Parser"),
            trailing_parser: n.of("Lean.Parser.TrailingParser"),
            descr: n.of("Lean.ParserDescr"),
            trailing_descr: n.of("Lean.TrailingParserDescr"),
            leading_node: n.of("Lean.Parser.leadingNode"),
            trailing_node: n.of("Lean.Parser.trailingNode"),
            with_cache: n.of("Lean.Parser.withCache"),
            node_with_antiquot: n.of("Lean.Parser.nodeWithAntiquot"),
            sep_by: n.of("Lean.Parser.sepBy"),
            sep_by1: n.of("Lean.Parser.sepBy1"),
            symbol: n.of("Lean.Parser.symbol"),
            non_reserved_symbol: n.of("Lean.Parser.nonReservedSymbol"),
            unicode_symbol: n.of("Lean.Parser.unicodeSymbol"),
            category_parser: n.of("Lean.Parser.categoryParser"),
            behaviors: [
                (n.of("Lean.Parser.LeadingIdentBehavior.default"), Behavior::Default),
                (n.of("Lean.Parser.LeadingIdentBehavior.symbol"), Behavior::Symbol),
                (n.of("Lean.Parser.LeadingIdentBehavior.both"), Behavior::Both),
            ],
            descr_ctors,
            alias_ctors,
        }
    }
}

/// The parsers of an environment.
pub struct Parsers {
    pub g: Graph,
    pub k: Kinds,
    c: Consts,
    memo: Memo,
    /// The builtin state.
    pub builtin: Scope,
    aliases: FxHashMap<Name, V>,
    /// Parser declarations compiled so far, with whether they are leading.
    decls: FxHashMap<Name, (bool, Pid)>,
    /// `antiquotExpr`, the module header's parser and token table, and the top-level command parser.
    pub antiquot_expr: Pid,
    pub header: Pid,
    pub header_tokens: TokenTable,
    pub command: Pid,
    /// Declarations that could not be read as parsers, with the reason.
    pub failures: Vec<(Name, String)>,
}

/// The environment the parsers are read from.
pub struct Src<'a> {
    pub names: &'a mut Names,
    pub ex: &'a Exprs,
    pub env: &'a Env,
}

impl Parsers {
    fn eval<T>(&mut self, src: &mut Src, f: impl FnOnce(&mut Eval) -> T) -> T {
        let memo = std::mem::take(&mut self.memo);
        let mut e = Eval::new(src.names, src.ex, src.env, &mut self.g, &self.k, memo);
        let r = f(&mut e);
        self.failures.append(&mut e.failures);
        self.memo = e.into_memo();
        r
    }

    /// Replay the builtin initializers `export` lists, in their order.
    pub fn new(src: &mut Src, export: &Export) -> Parsers {
        let k = Kinds::new(src.names);
        let c = Consts::new(src.names);
        let mut ps = Parsers {
            g: Graph::default(),
            k,
            c,
            memo: Memo::default(),
            builtin: Scope { tokens: TokenTable::default(), cats: FxHashMap::default(), scoped: Default::default(), active: Default::default() },
            aliases: FxHashMap::default(),
            decls: FxHashMap::default(),
            antiquot_expr: 0,
            header: 0,
            header_tokens: TokenTable::default(),
            command: 0,
            failures: Vec::new(),
        };
        for d in export.builtin["inits"].as_array().expect("inits") {
            let d = name_in(src.names, d);
            let v = src.env.get(d).and_then(|c| c.value()).unwrap_or_else(|| panic!("initializer {} not in the environment", src.names.display(d)));
            let mut regs = Vec::new();
            ps.registrations(src, v, &mut regs);
            for (head, args) in regs {
                if let Err(e) = ps.register(src, head, &args) {
                    panic!("initializer {}: {e}", src.names.display(d));
                }
            }
        }
        let antiquot_expr = src.names.of("Lean.Parser.antiquotExpr");
        let header = src.names.of("Lean.Parser.Module.header");
        let (ae, h) = ps.eval(src, |e| (e.parser_of(antiquot_expr), e.parser_of(header)));
        ps.antiquot_expr = ae.expect("antiquotExpr");
        ps.header = h.expect("Module.header");
        for tk in ps.g.info(ps.header).tokens.clone() {
            ps.header_tokens.insert(&tk);
        }
        let command = src.names.of("command");
        let cat = ps.g.add(P::Category(command, 0));
        ps.command = ps.g.add(P::WithPosition(cat));
        ps
    }

    /// The registration calls in an initializer's body, in execution order.
    fn registrations(&self, src: &Src, e: Expr, out: &mut Vec<(Name, Vec<Expr>)>) {
        let mut args = Vec::new();
        let mut f = e;
        while let E::App(g, a) = src.ex.get(f) {
            args.push(a);
            f = g;
        }
        args.reverse();
        if let E::Const(n, _) = src.ex.get(f) {
            let arity = [(self.c.add_leading, 4), (self.c.add_trailing, 4), (self.c.register_alias, 5), (self.c.register_category, 4)].iter().find(|(m, _)| *m == n).map(|x| x.1);
            if let Some(a) = arity
                && args.len() >= a
            {
                out.push((n, args[..a].to_vec()));
                return;
            }
        }
        match src.ex.get(f) {
            E::Lam(_, _, _, b) => self.registrations(src, b, out),
            E::Let(_, _, v, b, _) => {
                self.registrations(src, v, out);
                self.registrations(src, b, out);
            }
            E::MData(_, b) => self.registrations(src, b, out),
            _ => {}
        }
        for a in args {
            self.registrations(src, a, out);
        }
    }

    fn register(&mut self, src: &mut Src, head: Name, args: &[Expr]) -> R<()> {
        let empty = Rc::new(Vec::new());
        if head == self.c.register_category {
            let decl = self.eval(src, |e| e.eval(&empty, args[1]).and_then(|v| e.name(&Eval::thunk(v))))?;
            let behavior = self.eval(src, |e| e.eval(&empty, args[2]))?;
            let V::App(Head::Ctor(b), _) = behavior else { return Err("leading identifier behavior".into()) };
            let behavior = self.c.behaviors.iter().find(|x| x.0 == b).ok_or("leading identifier behavior")?.1;
            let cat = src.names.str(Name::ANON, src.names.last_str(decl).ok_or("category name")?.to_string().as_str());
            self.add_category(src, cat, decl, behavior)?;
            return Ok(());
        }
        if head == self.c.register_alias {
            let (n, v) = self.eval(src, |e| -> R<(Name, V)> {
                let n = e.eval(&empty, args[0])?;
                let n = e.name(&Eval::thunk(n))?;
                Ok((n, e.eval(&empty, args[2])?))
            })?;
            self.aliases.insert(n, v);
            return Ok(());
        }
        let (cat, decl, p, prio) = self.eval(src, |e| -> R<_> {
            let cat = e.eval(&empty, args[0]).and_then(|v| e.name(&Eval::thunk(v)))?;
            let decl = e.eval(&empty, args[1]).and_then(|v| e.name(&Eval::thunk(v)))?;
            let p = e.eval(&empty, args[2]).and_then(|v| e.to_parser(v))?;
            let prio = e.eval(&empty, args[3]).and_then(|v| e.nat(&Eval::thunk(v)))? as u32;
            Ok((cat, decl, p, prio))
        })?;
        let leading = head == self.c.add_leading;
        for tk in self.g.info(p).tokens.clone() {
            self.builtin.tokens.insert(&tk);
        }
        add_parser(&mut self.g, &mut self.builtin, cat, decl, leading, p, prio)
    }

    fn add_category(&mut self, src: &mut Src, cat: Name, decl: Name, behavior: Behavior) -> R<()> {
        let f = self.c.mk_category_antiquot;
        let antiquot = self.eval(src, |e| e.apply_parser(f, vec![V::Name(cat)]))?;
        self.builtin.cats.entry(cat).or_insert(Category { decl, behavior, tables: Tables::default(), antiquot, decls: FxHashMap::default() });
        Ok(())
    }

    /// The parser of a declaration (`mkParserOfConstant`), with whether it is leading.
    pub fn parser_of_decl(&mut self, src: &mut Src, scope: &Scope, decl: Name) -> R<(bool, Pid)> {
        if let Some(&r) = self.decls.get(&decl) {
            return Ok(r);
        }
        let c = src.env.get(decl).ok_or_else(|| format!("unknown parser {}", src.names.display(decl)))?;
        let E::Const(ty, _) = src.ex.get(c.ty) else { return Err("parser type".into()) };
        let r = if ty == self.c.parser || ty == self.c.trailing_parser {
            (ty == self.c.parser, self.eval(src, |e| e.parser_of(decl))?)
        } else if ty == self.c.descr || ty == self.c.trailing_descr {
            let v = self.eval(src, |e| e.eval(&Rc::new(Vec::new()), c.value().expect("parser description")))?;
            (ty == self.c.descr, self.compile(src, scope, v)?)
        } else {
            return Err(format!("unexpected parser type of {}", src.names.display(decl)));
        };
        self.decls.insert(decl, r);
        Ok(r)
    }

    /// `compileParserDescr`.
    fn compile(&mut self, src: &mut Src, scope: &Scope, d: V) -> R<Pid> {
        let V::App(Head::Ctor(c), args) = d else { return Err("parser description".into()) };
        let ctor = *self.c.descr_ctors.get(&c).ok_or("parser description constructor")?;
        let args: Vec<V> = self.eval(src, |e| args.iter().map(|a| e.force_pub(a)).collect::<R<Vec<V>>>())?;
        let name = |src: &mut Src, ps: &mut Parsers, v: &V| ps.eval(src, |e| e.name(&Eval::thunk(v.clone())));
        match ctor {
            "const" | "unary" | "binary" => {
                let n = name(src, self, &args[0])?;
                let alias = self.aliases.get(&n).cloned().ok_or_else(|| format!("parser alias {} not found", src.names.display(n)))?;
                let V::App(Head::Ctor(ac), aargs) = alias else { return Err("alias value".into()) };
                let arity = self.c.alias_ctors[&ac];
                let want = ["const", "unary", "binary"].iter().position(|x| *x == ctor).unwrap();
                if arity != want {
                    return Err(format!("parser alias {} has another arity", src.names.display(n)));
                }
                let mut ps = Vec::new();
                for a in &args[1..] {
                    ps.push(self.compile(src, scope, a.clone())?);
                }
                self.eval(src, |e| {
                    let mut v = e.force_pub(&aargs[1])?;
                    for p in ps {
                        v = e.apply(v, Eval::thunk(V::P(p)))?;
                    }
                    e.to_parser(v)
                })
            }
            "node" => {
                let p = self.compile(src, scope, args[2].clone())?;
                let f = self.c.leading_node;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone(), V::P(p)]))
            }
            "nodeWithAntiquot" => {
                let p = self.compile(src, scope, args[2].clone())?;
                let (f, wc) = (self.c.node_with_antiquot, self.c.with_cache);
                self.eval(src, |e| {
                    let t = e.of_bool_v(true);
                    let q = e.apply_parser(f, vec![args[0].clone(), args[1].clone(), V::P(p), t])?;
                    e.apply_parser(wc, vec![args[1].clone(), V::P(q)])
                })
            }
            "sepBy" | "sepBy1" => {
                let p = self.compile(src, scope, args[0].clone())?;
                let psep = self.compile(src, scope, args[2].clone())?;
                let f = if ctor == "sepBy" { self.c.sep_by } else { self.c.sep_by1 };
                self.eval(src, |e| e.apply_parser(f, vec![V::P(p), args[1].clone(), V::P(psep), args[3].clone()]))
            }
            "trailingNode" => {
                let p = self.compile(src, scope, args[3].clone())?;
                let f = self.c.trailing_node;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone(), args[2].clone(), V::P(p)]))
            }
            "symbol" => {
                let f = self.c.symbol;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone()]))
            }
            "nonReservedSymbol" => {
                let f = self.c.non_reserved_symbol;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone()]))
            }
            "unicodeSymbol" => {
                let f = self.c.unicode_symbol;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone(), args[2].clone()]))
            }
            "parser" => {
                let n = name(src, self, &args[0])?;
                Ok(self.parser_of_decl(src, scope, n)?.1)
            }
            "cat" => {
                let n = name(src, self, &args[0])?;
                if !scope.cats.contains_key(&n) {
                    return Err(format!("unknown parser category `{}`", src.names.display(n)));
                }
                let f = self.c.category_parser;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone()]))
            }
            _ => unreachable!(),
        }
    }

    /// The scope a file importing `imports` starts from: the builtin state and the global entries of the
    /// modules it sees, in import order, with their scoped entries ready to activate.
    pub fn scope(&mut self, src: &mut Src, export: &Export, imports: &[String]) -> Scope {
        let mut scope = self.builtin.clone();
        let mut scoped: FxHashMap<Name, Vec<Scoped>> = FxHashMap::default();
        for m in export.visible(imports) {
            for e in &export.modules[m].entries {
                let r = match e.get("scoped") {
                    None => self.add_entry(src, &mut scope, e),
                    Some(ns) => {
                        let ns = name_in(src.names, ns);
                        self.scoped_entry(src, &scope, e).map(|x| scoped.entry(ns).or_default().extend(x))
                    }
                };
                if let Err(err) = r {
                    self.failures.push((Name::ANON, format!("{m}: {err}")));
                }
            }
        }
        scope.scoped = Rc::new(scoped);
        scope
    }

    /// A scoped entry, read for activation.
    fn scoped_entry(&mut self, src: &mut Src, scope: &Scope, e: &Value) -> R<Option<Scoped>> {
        if let Some(t) = e.get("token").and_then(Value::as_str) {
            return Ok(Some(Scoped::Token(t.into())));
        }
        if let Some(c) = e.get("category") {
            let cat = name_in(src.names, c);
            let decl = name_in(src.names, &e["decl"]);
            let behavior = behavior_of(&e["behavior"]);
            let f = self.c.mk_category_antiquot;
            let antiquot = self.eval(src, |e| e.apply_parser(f, vec![V::Name(cat)]))?;
            return Ok(Some(Scoped::Category(cat, Category { decl, behavior, tables: Tables::default(), antiquot, decls: FxHashMap::default() })));
        }
        if let Some(d) = e.get("parser") {
            let decl = name_in(src.names, d);
            let cat = name_in(src.names, &e["cat"]);
            let prio = e["prio"].as_u64().expect("priority") as u32;
            let (leading, p) = self.parser_of_decl(src, scope, decl).map_err(|e| format!("{}: {e}", src.names.display(decl)))?;
            let first = self.g.info(p).first.clone();
            return Ok(Some(Scoped::Parser { cat, decl, leading, p, prio, first }));
        }
        Ok(None)
    }

    /// Add a parser-extension entry (`ParserExtension.addEntryImpl`).
    pub fn add_entry(&mut self, src: &mut Src, scope: &mut Scope, e: &Value) -> R<()> {
        if let Some(t) = e.get("token").and_then(Value::as_str) {
            scope.tokens.insert(t);
        } else if let Some(c) = e.get("category") {
            let cat = name_in(src.names, c);
            let decl = name_in(src.names, &e["decl"]);
            let behavior = behavior_of(&e["behavior"]);
            if !scope.cats.contains_key(&cat) {
                let f = self.c.mk_category_antiquot;
                let antiquot = self.eval(src, |e| e.apply_parser(f, vec![V::Name(cat)]))?;
                scope.cats.insert(cat, Category { decl, behavior, tables: Tables::default(), antiquot, decls: FxHashMap::default() });
            }
        } else if let Some(d) = e.get("parser") {
            let decl = name_in(src.names, d);
            let cat = name_in(src.names, &e["cat"]);
            let prio = e["prio"].as_u64().expect("priority") as u32;
            let (leading, p) = self.parser_of_decl(src, scope, decl).map_err(|e| format!("{}: {e}", src.names.display(decl)))?;
            add_parser(&mut self.g, scope, cat, decl, leading, p, prio)?;
        }
        Ok(())
    }

    /// The context a command is parsed in.
    pub fn ctx(scope: Rc<Scope>) -> Ctx {
        Ctx { prec: 0, quot_depth: 0, suppress_inside_quot: false, saved_pos: None, forbidden: Rc::new(Vec::new()), scope, verso: false, verso_module: None }
    }
}

fn behavior_of(v: &Value) -> Behavior {
    match v.as_str() {
        Some("default") => Behavior::Default,
        Some("symbol") => Behavior::Symbol,
        _ => Behavior::Both,
    }
}

/// `addParser`.
pub fn add_parser(g: &mut Graph, scope: &mut Scope, cat: Name, decl: Name, leading: bool, p: Pid, prio: u32) -> R<()> {
    let first = g.info(p).first.clone();
    scope.cats.get_mut(&cat).ok_or("unknown parser category")?.add(decl, leading, p, prio, &first);
    Ok(())
}

/// Remove a declaration's parser from a category (the scaffold's view of a scoped parser going out of scope).
pub fn remove_parser(scope: &mut Scope, cat: Name, decl: Name) {
    let Some(ct) = scope.cats.get_mut(&cat) else { return };
    let Some(p) = ct.decls.remove(&decl) else { return };
    let t = &mut ct.tables;
    for v in t.leading_table.values_mut().chain(t.trailing_table.values_mut()) {
        v.retain(|x| x.0 != p);
    }
    t.leading_parsers.retain(|x| x.0 != p);
    t.trailing_parsers.retain(|x| x.0 != p);
}
