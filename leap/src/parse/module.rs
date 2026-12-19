//! Parsing a file (`Lean/Parser/Module.lean`): the header, then one command at a time from where the last one
//! stopped, recovering from errors as stock does; and the [`Frontend`] a driver runs a file with, which keeps
//! the parser state between commands.
use super::engine::{Antiquot, Arg, Ctx, Engine, Graph, Interp, Kinds, P, Pid, Scope, St, line_starts};
use super::eval::{Preds, Rt, V};
use super::tokens::TokenTable;
use super::parsers::{Parsers, Src};
use super::state::{Entry, Export, Import};
use super::stx::{Info, Stx};
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// A file being parsed, and where its next command starts (`ModuleParserState`).
pub struct File {
    pub src: Rc<str>,
    pub(crate) lines: Vec<u32>,
    pub pos: u32,
    pub recovering: bool,
    has_leading: bool,
    /// Unsupported parsers run, by declaration.
    pub unsupported: FxHashMap<Name, u32>,
    lean_error: Option<(Name, String)>,
    /// Parser declarations the last command named that are not read yet: read them
    /// (`Parsers::parser_of_decl`), [`File::rewind`] and parse the command again.
    pub needed: Vec<Name>,
    pub needed_scoped: Vec<Name>,
    pub needed_lean_binds: Vec<Pid>,
    /// The errors parsing the last command reported (`parseCommand`'s messages): where each is, where its range ends,
    /// and its text.
    pub errors: Vec<(u32, Option<u32>, String)>,
    /// The options `doc.verso` and `doc.verso.module` of the scope the next command is parsed in (the parser
    /// context's `options`).
    pub verso: bool,
    pub verso_module: Option<bool>,
}

/// Where a file's next command starts, to parse it again.
#[derive(Clone, Copy)]
pub struct Mark {
    pos: u32,
    recovering: bool,
    has_leading: bool,
}

impl File {
    pub fn new(src: &str) -> File {
        File { src: src.into(), lines: line_starts(src), pos: 0, recovering: false, has_leading: true, unsupported: FxHashMap::default(), lean_error: None, needed: Vec::new(), needed_scoped: Vec::new(), needed_lean_binds: Vec::new(), errors: Vec::new(), verso: false, verso_module: None }
    }

    pub fn mark(&self) -> Mark {
        Mark { pos: self.pos, recovering: self.recovering, has_leading: self.has_leading }
    }
    pub fn rewind(&mut self, m: Mark) {
        (self.pos, self.recovering, self.has_leading) = (m.pos, m.recovering, m.has_leading);
    }

    /// `parseHeader` (`Lean/Parser/Module.lean:67–115`).
    pub fn header(&mut self, ps: &Parsers, rt: &mut dyn Interp) -> Stx {
        let scope = Rc::new(Scope { tokens: ps.header_tokens.clone(), ..ps.builtin.clone() });
        let c = Parsers::ctx(scope);
        let mut e = Engine::new(&ps.g, rt, &ps.k, &self.src, &self.lines, ps.antiquot_expr);
        let mut s = St::new(self.src.len(), 0);
        self.errors.clear();
        e.whitespace(&c, &mut s);
        if !s.has_error() {
            e.run(ps.header, &c, &mut s);
        }
        for (pos, trailing, err) in s.recovered.drain(..) {
            self.errors.push(err.report(pos, trailing));
        }
        if let Some(err) = s.err.as_ref() {
            self.errors.push(err.report(s.pos, s.last_trailing()));
        }
        let stx = if s.size() == 0 { Stx::Missing } else { s.back() };
        collect_header_modifier_errors(rt.names(), &stx, &mut self.errors);
        let (stx, set) = start_of_file_leading(&stx);
        self.pos = s.pos;
        self.recovering = s.has_error();
        self.has_leading = !set;
        stx
    }

    /// `parseCommand`: the next command in `scope`.
    pub fn command(&mut self, ps: &Parsers, rt: &mut dyn Interp, scope: &Rc<Scope>) -> Stx {
        let c = Ctx { verso: self.verso, verso_module: self.verso_module, ..Parsers::ctx(scope.clone()) };
        let mut e = Engine::new(&ps.g, rt, &ps.k, &self.src, &self.lines, ps.antiquot_expr);
        let mut stx;
        self.errors.clear();
        loop {
            if self.pos as usize >= self.src.len() {
                let p = self.pos;
                let atom = Stx::Atom(Info::Orig { lead: p, pos: p, trail: p, end: p }, "".into());
                stx = Stx::node(ps.k.eoi, vec![atom]);
                break;
            }
            let start = self.pos;
            let mut s = St::new(self.src.len(), start);
            e.whitespace(&c, &mut s);
            if !s.has_error() {
                e.run(ps.command, &c, &mut s);
            }
            for (pos, trailing, err) in s.recovered.drain(..) {
                self.errors.push(err.report(pos, trailing));
            }
            self.pos = s.pos;
            if self.recovering && s.size() > 0 && is_antiquot(&e, &s.back()) {
                continue;
            }
            if !s.has_error() {
                stx = s.back();
                self.recovering = false;
                break;
            }
            if self.pos == start {
                self.pos = e.token_end(&c, self.pos).unwrap_or(self.pos + 1);
            }
            let ignore = s.size() == 0 || s.back().head_info().and_then(Info::pos).is_none();
            if !(self.recovering && ignore) {
                let err = s.err.as_ref().expect("a parse error");
                self.errors.push(err.report(s.pos, s.last_trailing()));
            }
            self.recovering = true;
            if !ignore {
                stx = s.back();
                break;
            }
        }
        self.lean_error = e.lean_error.take();
        self.needed = std::mem::take(&mut e.needed);
        self.needed_scoped = std::mem::take(&mut e.needed_scoped);
        self.needed_lean_binds = std::mem::take(&mut e.needed_lean_binds);
        for (n, k) in e.unsupported.drain() {
            *self.unsupported.entry(n).or_default() += k;
        }
        if self.has_leading {
            stx = start_of_file_leading(&stx).0;
        }
        self.has_leading = false;
        stx
    }
}

fn is_antiquot(e: &Engine, stx: &Stx) -> bool {
    matches!(stx, Stx::Node(_, k, _) if e.rt.names().last_str(*k) == Some("antiquot"))
}

/// `setStartOfFileLeading`: the first token's leading whitespace starts at the start of the file.
fn start_of_file_leading(stx: &Stx) -> (Stx, bool) {
    match stx.head_info() {
        Some(Info::Orig { pos, trail, end, .. }) => (stx.set_head_info(Info::Orig { lead: 0, pos, trail, end }), true),
        _ => (stx.clone(), false),
    }
}

/// Whether a parsed header opens a `module` file (`Lean.Parser.Module.header` arg 0).
pub fn header_is_module(header: &Stx) -> bool {
    header.args().first().is_some_and(|p| !p.args().is_empty())
}

/// The modules a parsed header imports, `Init` first unless it says `prelude` (Lean's
/// `HeaderSyntax.imports`).
pub fn header_imports(names: &Names, header: &Stx) -> Vec<Import> {
    let a = header.args();
    let prelude = a.get(1).is_some_and(|p| !p.args().is_empty());
    let is_module = header_is_module(header);
    let mut out = Vec::new();
    if !prelude { out.push(Import { module: "Init".into(), exported: true, all: false }); }
    for i in a.get(2).map(Stx::args).unwrap_or_default() {
        if let Some(m) = i.args().iter().find_map(|a| if let Stx::Ident(_, _, m, _) = a { Some(*m) } else { None }) {
            let present = |index| i.args().get(index).is_some_and(|p: &Stx| !p.args().is_empty());
            out.push(Import { module: names.display(m), exported: !is_module || present(0), all: present(3) });
        }
    }
    out
}

/// How an entry a command adds is in force (Lean's `AttributeKind`): everywhere after it, in the
/// namespace's scope, or until the end of the current section or namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Global,
    Scoped(Name),
    Local,
}

/// A file's frontend as a driver runs it: the header, then the next command each time, with the parser
/// state the elaborated commands leave. The parser state is a stack, as Lean's `ScopedEnvExtension` keeps
/// it: [`Frontend::push_scope`] and [`Frontend::pop_scope`] at `namespace`, `section` and `end`; global
/// entries reach every level, scoped ones every level where their namespace is active, local ones the top and the
/// levels below it up to the first that delimits them.
pub struct Frontend {
    pub file: File,
    /// The parser state, innermost scope last.
    pub scopes: Vec<Rc<Scope>>,
    /// Whether each scope delimits local entries (`ScopedEnvExtension.State.delimitsLocal`), innermost last.
    pub delimits_local: Vec<bool>,
    /// The modules the header imports.
    pub imports: Vec<Import>,
    /// Whether the header declares `module` (`globalLevel != .private`).
    pub is_module: bool,
}

/// A frontend's parser state (`Frontend::save`).
pub struct Saved {
    scopes: Vec<Rc<Scope>>,
    delimits_local: Vec<bool>,
}

impl Frontend {
    /// Parse the header of `text`. [`Frontend::start`] then starts the parser state from its imports.
    pub fn new(ps: &Parsers, src: &mut Src, text: &str) -> (Frontend, Stx) {
        let mut file = File::new(text);
        let header = {
            let mut preds = Preds::new(ps.command_memo());
            let mut rt = Rt::new(src, &ps.k, file.src.clone(), &mut preds);
            file.header(ps, &mut rt)
        };
        let is_module = header_is_module(&header);
        let imports = header_imports(src.names(), &header);
        (Frontend { file, scopes: Vec::new(), delimits_local: Vec::new(), imports, is_module }, header)
    }

    /// The parser state the file starts from: what its imports declare.
    pub fn start(&mut self, ps: &mut Parsers, src: &mut Src, export: &Export) {
        self.scopes = vec![Rc::new(ps.scope(src, export, &self.imports, self.is_module))];
        self.delimits_local = vec![true];
    }

    /// Like [`Frontend::start`], for a single-module build that does not reuse prefix scopes.
    pub fn start_once(&mut self, ps: &mut Parsers, src: &mut Src, export: &Export) {
        self.scopes = vec![Rc::new(ps.scope_once(src, export, &self.imports, self.is_module))];
        self.delimits_local = vec![true];
    }

    /// The parser state in force.
    pub fn scope(&self) -> &Rc<Scope> {
        self.scopes.last().expect("parser state")
    }

    /// The next command (`Lean.Parser.Command.eoi` at the end of the file). Parser declarations it names
    /// that are not read yet (`parserOfStack`) are read, and the command parsed again.
    pub fn next_command(&mut self, ps: &mut Parsers, src: &mut Src) -> Stx {
        let mark = self.file.mark();
        loop {
            let stx = {
                let mut preds = Preds::new(ps.command_memo());
                let mut rt = Rt::new(src, &ps.k, self.file.src.clone(), &mut preds);
                let scope = self.scope().clone();
                self.file.command(ps, &mut rt, &scope)
            };
            if let Some(failure) = self.file.lean_error.take() { ps.failures.push(failure); }
            if self.file.needed.is_empty() && self.file.needed_scoped.is_empty() && self.file.needed_lean_binds.is_empty() {
                return stx;
            }
            for pid in std::mem::take(&mut self.file.needed_lean_binds) {
                if let Err((decl, e)) = ps.bind_lean_pid(src, pid) {
                    ps.failures.push((decl, e));
                }
            }
            for ns in std::mem::take(&mut self.file.needed_scoped) {
                self.materialize_scoped(ps, src, ns);
            }
            let cats = self.scope().cats.keys().copied().collect();
            for d in std::mem::take(&mut self.file.needed) {
                if ps.unreadable_without_lean(d) {
                    if let Err(e) = ps.read_in_lean(src, d) {
                        ps.failures.push((d, e));
                    }
                } else if let Err(e) = ps.parser_of_decl(src, &cats, d) {
                    ps.failures.push((d, e));
                    ps.mark_unsupported(d);
                }
            }
            self.file.rewind(mark);
        }
    }

    /// The end-of-input marker has no command body.
    pub fn is_eoi(ps: &Parsers, stx: &Stx) -> bool {
        stx.node_kind() == Some(ps.k.eoi)
    }

    /// Whether the frontend stops after elaborating this command (`Parser.isTerminalCommand`).
    pub fn is_terminal(ps: &Parsers, stx: &Stx) -> bool {
        stx.node_kind().is_some_and(|kind| kind == ps.k.eoi || kind == ps.k.exit || kind == ps.k.import)
    }

    /// Register an entry a command adds (`parserExtension.add`), as Lean's parser attribute does for a parser: its
    /// tokens first (`addToken`, each an entry of its own, of the attribute's kind), its node kinds (`collectKinds`,
    /// each by `addSyntaxNodeKind`, global), then the parser. A parser's declaration must be in the environment first.
    /// A command's node kind on its own is among its parser's. The entries registered, in order, with their kinds.
    pub fn register(&mut self, ps: &mut Parsers, src: &mut Src, e: &Entry, kind: Kind) -> Result<Vec<(Entry, Kind)>, String> {
        let cats = self.scope().cats.keys().copied().collect();
        let mut entries = Vec::new();
        match e {
            Entry::Parser { decl, .. } => {
                let (_, p) = ps.parser_of_decl(src, &cats, *decl)?;
                let info = ps.g.info(p);
                entries.extend(info.tokens.iter().map(|t| (Entry::Token(t.clone()), kind)));
                entries.extend(super::kind_set::order(src.names(), &info.kinds).into_iter().map(|k| (Entry::Kind(k), Kind::Global)));
            }
            _ => {}
        }
        entries.push((e.clone(), kind));
        for (en, kind) in &entries {
            let kind = *kind;
            let x = ps.read(src, &cats, en)?;
            // Lean's `stateStackModify`: the top, and each level below a top that does not delimit local entries.
            let local_from = self.delimits_local.iter().rposition(|&d| d).unwrap_or(0);
            for (i, s) in self.scopes.iter_mut().enumerate() {
                let s = Rc::make_mut(s);
                match kind {
                    Kind::Global => s.apply(&x),
                    Kind::Scoped(ns) => {
                        s.scoped.entry(ns).or_default().push_back(x.clone());
                        if s.active.contains(&ns) {
                            s.apply(&x);
                        }
                    }
                    Kind::Local => {
                        if i >= local_from {
                            s.apply(&x);
                        }
                    }
                }
            }
        }
        Ok(entries)
    }

    /// The parser state, for `Frontend::restore`.
    pub fn save(&self) -> Saved {
        Saved { scopes: self.scopes.clone(), delimits_local: self.delimits_local.clone() }
    }

    /// Go back to the parser state `save` gave.
    pub fn restore(&mut self, s: &Saved) {
        self.scopes.clone_from(&s.scopes);
        self.delimits_local.clone_from(&s.delimits_local);
    }

    /// `activateScoped`: the entries scoped to `ns` come into force in the current scope.
    fn materialize_scoped(&mut self, ps: &mut Parsers, src: &mut Src, ns: Name) {
        let Some(raw) = self.scope().deferred_scoped.get(&ns).cloned() else {
            return;
        };
        let mut cats: rustc_hash::FxHashSet<Name> = self.scope().cats.keys().copied().collect();
        let mut compiled = im::Vector::new();
        for (module, e) in raw.iter() {
            match ps.read(src, &cats, e) {
                Ok(x) => {
                    if let crate::parse::engine::Scoped::Category(c, _) = &x {
                        cats.insert(*c);
                    }
                    compiled.push_back(x);
                }
                Err(err) => {
                    ps.failures.push((Name::ANON, format!("{module}: {err}")));
                }
            }
        }
        for scope_rc in &mut self.scopes {
            if scope_rc.deferred_scoped.contains_key(&ns) {
                let s = Rc::make_mut(scope_rc);
                s.deferred_scoped.remove(&ns);
                if !compiled.is_empty() {
                    let mut combined = compiled.clone();
                    if let Some(existing) = s.scoped.remove(&ns) {
                        combined.append(existing);
                    }
                    s.scoped.insert(ns, combined);
                }
            }
        }
    }

    pub fn activate_with(&mut self, ps: &mut Parsers, src: &mut Src, ns: Name) {
        if self.scope().active.contains(&ns) {
            return;
        }
        self.materialize_scoped(ps, src, ns);
        Rc::make_mut(self.scopes.last_mut().expect("parser state")).activate(ns);
    }

    pub fn activate(&mut self, ns: Name) {
        if self.scope().active.contains(&ns) {
            return;
        }
        Rc::make_mut(self.scopes.last_mut().expect("parser state")).activate(ns);
    }
    pub fn push_scope(&mut self) {
        let top = self.scope().clone();
        self.scopes.push(top);
        self.delimits_local.push(true);
    }
    pub fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
            self.delimits_local.pop();
        }
    }
    /// `end_local_scope depth` (`setDelimitsLocal`): the innermost `depth` scopes no longer delimit local entries.
    pub fn end_local_scope(&mut self, depth: usize) {
        let n = self.delimits_local.len();
        for d in &mut self.delimits_local[n.saturating_sub(depth)..] {
            *d = false;
        }
    }
}

/// Format a module name as Lean's `Name.toString` does (guillemet-escaping components that are not
/// valid unescaped identifiers).
fn format_module_name(names: &Names, n: Name) -> String {
    if n.is_anon() {
        return "[anonymous]".into();
    }
    use super::chars::{is_id_first, is_id_rest};
    let mut s = String::new();
    for (i, p) in names.parts(n).into_iter().enumerate() {
        if i > 0 {
            s.push('.');
        }
        match p {
            crate::name::Part::Str(x) => {
                let part = names.sym_str(x);
                let mut chars = part.chars();
                if chars.next().is_some_and(is_id_first) && chars.all(is_id_rest) {
                    s.push_str(part);
                } else {
                    s.push('«');
                    s.push_str(part);
                    s.push('»');
                }
            }
            crate::name::Part::Num(k) => s.push_str(&k.to_string()),
        }
    }
    s
}

/// Semantic import-modifier validation from `Lean.Parser.parseHeader` (`Lean/Parser/Module.lean:87–108`).
fn collect_header_modifier_errors(names: &Names, stx: &Stx, errors: &mut Vec<(u32, Option<u32>, String)>) {
    let header_args = stx.args();
    if header_args.len() < 3 {
        return;
    }
    let module_present = !header_args[0].args().is_empty();
    let tk_range = |tk: &Stx| -> (u32, Option<u32>) {
        let pos = tk.head_info().and_then(Info::pos).unwrap_or(0);
        let end = tk.tail_info().and_then(Info::end).unwrap_or(pos);
        (pos, Some(end))
    };
    for imp in header_args[2].args() {
        let a = imp.args();
        // Matches `(Module.import| $[public%$pubTk?]? $[meta%$metaTk?]? import $[all%$allTk?]? $mod)`:
        // 6 children `[pub_opt, meta_opt, "import", all_opt, mod, partial_dot_opt]` with empty `partial_dot_opt`
        // and non-missing `mod`.
        if a.len() != 6 || matches!(a[4], Stx::Missing) || !a[5].args().is_empty() {
            continue;
        }
        let pub_tk = a[0].args().first().filter(|t| !matches!(t, Stx::Missing));
        let meta_tk = a[1].args().first().filter(|t| !matches!(t, Stx::Missing));
        let all_tk = a[3].args().first().filter(|t| !matches!(t, Stx::Missing));
        if !module_present {
            if let Some(tk) = pub_tk {
                let (p, e) = tk_range(tk);
                errors.push((p, e, "cannot use `public import` without `module`".into()));
            }
            if let Some(tk) = meta_tk {
                let (p, e) = tk_range(tk);
                errors.push((p, e, "cannot use `meta import` without `module`".into()));
            }
            if let Some(tk) = all_tk {
                let (p, e) = tk_range(tk);
                errors.push((p, e, "cannot use `import all` without `module`".into()));
            }
        } else if let Some(tk) = all_tk
            && pub_tk.is_some()
        {
            let mod_name = match &a[4] {
                Stx::Ident(_, _, m, _) => format_module_name(names, *m),
                _ => "[anonymous]".into(),
            };
            let (p, e) = tk_range(tk);
            errors.push((
                p,
                e,
                format!(
                    "cannot use `all` with `public import`; consider using separate `public import {mod_name}` and `import all {mod_name}` directives in order to import public data into the public scope and private data into the private scope."
                ),
            ));
        }
    }
}

/// Builtin token table of `Lean.Parser.Module.updateTokens (getTokenTable (← mkEmptyEnvironment))`
/// (`Lean/Parser/Module.lean:70`), so raw CLI header parsing tokenizes keywords and symbols
/// identically to stock `lean` without loading a toolchain export.
const HEADER_BUILTIN_TOKENS: &[&str] = &[
    "_", "$", "(", ")", ":", "::", ":=", "[", "]", "?", "*", "+", ",", ",*", ";", ";*",
    "{", "}", ".", "..", ".(", ".{", "@", "@[", "@&", "-", "->", "|", "|>.", "|*",
    "=/=", "=>", "=?=", "`", "`(", "`(tactic|", "/-!", "/--", "<", "<-", "<|", "<=", "!", "&",
    "⟩", "⟨", "⋯", "⦄", "⦃", "↦", "→", "←", "∀", "▸", "·", "λ",
    "mut", "mutual", "match", "match_expr", "macro", "macro_rules", "meta", "module",
    "monotonicity_by", "end", "ensure_expected_type%", "ensure_type_of%", "example", "export",
    "extends", "elab", "elab_rules", "elabToSyntax%", "else", "continue", "contract_eposts%",
    "coinductive", "coinductive_fixpoint", "clear%", "class", "catch", "idbg", "in",
    "inductive", "inductive_fixpoint", "instance", "infix", "infixr", "infixl",
    "inferInstanceAs", "initialize", "init_grind_norm", "init_quot", "include", "if", "import",
    "try", "trailing_parser", "tactic_tag", "tactic_alt", "tactic_name", "tactic_extension",
    "termination_by", "termination_by?", "type_of%", "theorem", "then", "throwNamedError",
    "throwNamedErrorAt", "binop_lazy%", "binop%", "binrel_no_prop%", "binrel%",
    "binder_predicate", "by", "break", "builtin_initialize", "Type", "StateRefT", "Sort",
    "Prop", "suffices", "sorry", "show", "show_term_elab", "structure", "struct_inst_default%",
    "scoped", "set_option", "section", "sepBy1(", "sepBy(", "syntax", "for", "for_in'%",
    "for_in%", "forall", "from", "fun", "finally", "wait_for_expected_type%",
    "wait_if_contains_mvar%", "wait_if_type_contains_mvar%", "wait_if_type_mvar%", "with",
    "with_weak_namespace", "with_decl_name%", "where", "while", "namespace", "nofun", "nomatch",
    "no_error_if_unused%", "no_implicit_lambda%", "no_index", "nonrec", "noncomputable",
    "notation", "panic!", "partial", "partial_fixpoint", "protected", "private",
    "private_decl%", "prelude", "prefix", "public", "postfix", "logNamedWarning",
    "logNamedWarningAt", "logNamedError", "logNamedErrorAt", "local", "let", "letI", "let_λ",
    "let_fun", "let_delayed", "let_tmp", "let_mvar%", "let_expr", "leading_parser", "leftact%",
    "hiding", "have", "haveI", "dbg_trace", "def", "default_or_ofNonempty%",
    "declare_syntax_cat", "decl_name%", "decreasing_by", "debug_assert!", "deriving",
    "deprecated_module", "deprecated_syntax", "do", "docs_to_verso", "unop%", "unsafe",
    "unreachable!", "unlock_limits", "unless", "until", "unicode(", "universe", "repeat",
    "return", "recommended_spelling", "recall", "recall?", "renaming",
    "register_error_explanation", "register_tactic_tag", "rightact%", "variable", "value_of%",
    "abbrev", "assert_not_imported", "assert_not_exists", "assert!", "axiom", "attribute",
    "add_decl_doc", "all", "omit", "open", "opaque", "#import_path", "#check",
    "#check_assertions", "#check_failure", "#exit", "#eval", "#eval!",
    "#show_deprecated_modules", "#synth", "#print", "#with_exporting", "#where", "#version",
    "#dump_async_env_state", "grind_pattern", "gen_injective_theorems%",
];

struct NullInterp<'a> {
    names: &'a mut Names,
}

impl Interp for NullInterp<'_> {
    fn names(&self) -> &Names { self.names }
    fn names_mut(&mut self) -> &mut Names { self.names }
    fn pred(&mut self, _: &V, _: Arg) -> Result<bool, String> { unreachable!("header parser has no predicates") }
    fn is_parser_decl(&mut self, _: Name) -> bool { false }
    fn resolve_parser(&mut self, _: Name, _: &[Name]) -> Vec<Name> { Vec::new() }
    fn resolve_namespace(&mut self, _: Name, _: &[Name]) -> Vec<Name> { Vec::new() }
    fn lean_run(&mut self, _: u32, _: &str, _: &Ctx, _: &mut St, _: &mut dyn FnMut(&mut dyn Interp, Pid, &str, &Ctx, &mut St)) -> Result<(), String> {
        unreachable!("header parser has no Lean parsers")
    }
    fn runs_lean(&self) -> bool { false }
}

struct RawHeaderGrammar {
    g: Graph,
    k: Kinds,
    scope: Rc<Scope>,
    header: Pid,
    antiquot_expr: Pid,
    names: Names,
}

impl RawHeaderGrammar {
    fn new() -> Self {
        let mut names = Names::new();
        let k = Kinds::new(&mut names);
        let mut g = Graph::default();
        let sym = |g: &mut Graph, s: &str| g.add(P::SymbolNoAntiquot(s.into()));
        let seq = |g: &mut Graph, a: Pid, b: Pid| g.add(P::AndThen(a, b));
        let opt = |g: &mut Graph, p: Pid| g.add(P::OptionalNoAntiquot(p));

        let raw_ident = g.add(P::IdentNoAntiquot);
        let lparen = sym(&mut g, "(");
        let rparen = sym(&mut g, ")");
        let paren_ident = {
            let p1 = seq(&mut g, lparen, raw_ident);
            seq(&mut g, p1, rparen)
        };
        let antiquot_expr = g.add(P::OrElse(raw_ident, paren_ident));

        let k_antiquot_name = names.of("antiquotName");
        let k_antiquot = names.of("antiquot");
        let mk_antiquot = |g: &mut Graph, names: &mut Names, label: &str, kind: Name, anonymous: bool| -> Pid {
            let aq_kind = names.append(kind, k_antiquot);
            let no_ws_colon = g.add(P::CheckNoWsBefore(format!("no space before ':{label}'").into()));
            let colon = sym(g, ":");
            let label_p = g.add(P::NonReservedSymbolNoAntiquot(label.into(), false));
            let np1 = seq(g, no_ws_colon, colon);
            let np2 = seq(g, np1, label_p);
            let name_node = g.add(P::Node(k_antiquot_name, np2));
            let name_p = if anonymous {
                let no_colon = g.add(P::CheckNoImmediateColon);
                let push_none = g.add(P::PushNone);
                let fallback = seq(g, no_colon, push_none);
                g.add(P::OrElse(name_node, fallback))
            } else {
                name_node
            };
            let dollar = sym(g, "$");
            let dollar_hidden = g.add(P::SetExpected(Rc::from([]), dollar));
            let no_ws_empty = g.add(P::CheckNoWsBefore("".into()));
            let extra_dollar_step = seq(g, no_ws_empty, dollar);
            let extra_dollars = g.add(P::ManyNoAntiquot(extra_dollar_step));
            let no_ws_splice = g.add(P::CheckNoWsBefore("no space before spliced term".into()));
            let p1 = seq(g, dollar_hidden, extra_dollars);
            let p2 = seq(g, p1, no_ws_splice);
            let p3 = seq(g, p2, antiquot_expr);
            let p4 = seq(g, p3, name_p);
            let atomic = g.add(P::Atomic(p4));
            g.add(P::Node(aq_kind, atomic))
        };

        let ident_aq = mk_antiquot(&mut g, &mut names, "ident", k.ident, true);
        let ident = g.add(P::WithAntiquot(ident_aq, raw_ident, Antiquot::TakeLongest));

        let k_module_tk = names.of("Lean.Parser.Module.moduleTk");
        let k_prelude = names.of("Lean.Parser.Module.prelude");
        let k_public = names.of("Lean.Parser.Module.public");
        let k_meta = names.of("Lean.Parser.Module.meta");
        let k_all = names.of("Lean.Parser.Module.all");
        let k_import = names.of("Lean.Parser.Module.import");
        let k_header = names.of("Lean.Parser.Module.header");

        let kw = |g: &mut Graph, names: &mut Names, label: &str, kind: Name, text: &str, anon: bool| -> Pid {
            let s = sym(g, text);
            let n = g.add(P::Node(kind, s));
            let aq = mk_antiquot(g, names, label, kind, anon);
            g.add(P::WithAntiquot(aq, n, Antiquot::TakeLongest))
        };

        let module_tk = kw(&mut g, &mut names, "moduleTk", k_module_tk, "module", true);
        let prelude_p = kw(&mut g, &mut names, "prelude", k_prelude, "prelude", true);
        let public_p = kw(&mut g, &mut names, "public", k_public, "public", false);
        let meta_p = kw(&mut g, &mut names, "meta", k_meta, "meta", false);
        let all_p = kw(&mut g, &mut names, "all", k_all, "all", false);

        // `identWithPartialTrailingDot := ident >> optional (checkNoWsBefore >> "." >> checkNoWsBefore >> ident)`
        let no_ws = g.add(P::CheckNoWsBefore("no space before".into()));
        let dot = sym(&mut g, ".");
        let dot_seq = {
            let d1 = seq(&mut g, no_ws, dot);
            let d2 = seq(&mut g, d1, no_ws);
            seq(&mut g, d2, ident)
        };
        let opt_dot = opt(&mut g, dot_seq);
        let ident_partial_dot = seq(&mut g, ident, opt_dot);

        // `import := atomic (optional public >> optional meta >> "import ") >> optional all >> identWithPartialTrailingDot`
        let opt_pub = opt(&mut g, public_p);
        let opt_meta = opt(&mut g, meta_p);
        let import_sym = sym(&mut g, "import");
        let import_prefix = {
            let p1 = seq(&mut g, opt_pub, opt_meta);
            let p2 = seq(&mut g, p1, import_sym);
            g.add(P::Atomic(p2))
        };
        let opt_all = opt(&mut g, all_p);
        let import_body = {
            let b1 = seq(&mut g, import_prefix, opt_all);
            seq(&mut g, b1, ident_partial_dot)
        };
        let import_node = g.add(P::Node(k_import, import_body));
        let import_aq = mk_antiquot(&mut g, &mut names, "import", k_import, true);
        let import_p = g.add(P::WithAntiquot(import_aq, import_node, Antiquot::TakeLongest));

        // `header := optional moduleTk >> optional prelude >> many import`
        let opt_mod = opt(&mut g, module_tk);
        let opt_pre = opt(&mut g, prelude_p);
        let many_imp = g.add(P::ManyNoAntiquot(import_p));
        let header_body = {
            let h1 = seq(&mut g, opt_mod, opt_pre);
            seq(&mut g, h1, many_imp)
        };
        let header = g.add(P::Node(k_header, header_body));

        let mut tokens = TokenTable::default();
        for &tk in HEADER_BUILTIN_TOKENS {
            tokens.insert(tk);
        }
        let scope = Rc::new(Scope {
            tokens,
            cats: Default::default(),
            scoped: Default::default(),
            deferred_scoped: Default::default(),
            active: Default::default(),
            kinds: Default::default(),
        });
        Self { g, k, scope, header, antiquot_expr, names }
    }
}

thread_local! {
    static RAW_HEADER_GRAMMAR: std::cell::RefCell<RawHeaderGrammar> =
        std::cell::RefCell::new(RawHeaderGrammar::new());
}

/// Parse a Lean file header with Lean's full `Parser.parseHeader` grammar and error reporting
/// (`Lean/Parser/Module.lean:67–115`), returning `(is_module, imports)` on success or all
/// `(start_byte, end_byte_opt, message)` diagnostics on error. Expects LF-normalized input
/// (`crlf_to_lf`).
pub fn parse_raw_header(
    source: &str,
) -> Result<(bool, Vec<crate::build::plan::Import>), Vec<(usize, Option<usize>, String)>> {
    RAW_HEADER_GRAMMAR.with(|cell| {
        let RawHeaderGrammar { g, k, scope, header, antiquot_expr, names } = &mut *cell.borrow_mut();
        let src_rc: Rc<str> = source.into();
        let lines = line_starts(source);
        let c = Parsers::ctx(scope.clone());
        let mut rt = NullInterp { names };
        let mut e = Engine::new(g, &mut rt, k, &src_rc, &lines, *antiquot_expr);
        let mut s = St::new(source.len(), 0);
        let mut errors = Vec::new();
        e.whitespace(&c, &mut s);
        if !s.has_error() {
            e.run(*header, &c, &mut s);
        }
        for (pos, trailing, err) in s.recovered.drain(..) {
            errors.push(err.report(pos, trailing));
        }
        if let Some(err) = s.err.as_ref() {
            errors.push(err.report(s.pos, s.last_trailing()));
        }
        let stx = if s.size() == 0 { Stx::Missing } else { s.back() };
        collect_header_modifier_errors(rt.names, &stx, &mut errors);
        if !errors.is_empty() {
            return Err(errors.into_iter().map(|(p, end, m)| (p as usize, end.map(|x| x as usize), m)).collect());
        }
        let is_module = header_is_module(&stx);
        let a = stx.args();
        let prelude = a.get(1).is_some_and(|p| !p.args().is_empty());
        let mut imports = Vec::new();
        if !prelude {
            imports.push(crate::build::plan::Import {
                module: "Init".into(),
                import_all: false,
                is_exported: true,
                is_meta: false,
            });
        }
        for imp in a.get(2).map(Stx::args).unwrap_or_default() {
            let ia = imp.args();
            let Some(Stx::Ident(_, _, m, _)) = ia.get(4) else {
                return Err(vec![(0, None, "import failed, trying to import module with anonymous name".into())]);
            };
            if m.is_anon() {
                return Err(vec![(0, None, "import failed, trying to import module with anonymous name".into())]);
            }
            let present = |idx| ia.get(idx).is_some_and(|p: &Stx| !p.args().is_empty());
            imports.push(crate::build::plan::Import {
                module: format_module_name(rt.names, *m),
                import_all: present(3),
                is_exported: !is_module || present(0),
                is_meta: present(1),
            });
        }
        Ok((is_module, imports))
    })
}

#[cfg(test)]
mod raw_header_tests {
    use super::parse_raw_header;

    fn fmt(src: &str, include_end: bool) -> Result<(bool, Vec<String>), Vec<String>> {
        let pos_to_lc = |pos: usize| {
            let prefix = &src[..pos.min(src.len())];
            let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
            let col = prefix.rsplit('\n').next().map_or(0, |s| s.chars().count());
            (line, col)
        };
        match parse_raw_header(src) {
            Ok((is_mod, imps)) => Ok((is_mod, imps.into_iter().map(|i| i.module).collect())),
            Err(errs) => Err(errs
                .into_iter()
                .map(|(p, end, m)| {
                    let (l, c) = pos_to_lc(p);
                    let end_s = match (include_end, end) {
                        (true, Some(ep)) => {
                            let (el, ec) = pos_to_lc(ep);
                            format!("-{el}:{ec}")
                        }
                        _ => String::new(),
                    };
                    format!("{l}:{c}{end_s}: error: {m}")
                })
                .collect()),
        }
    }

    #[test]
    fn raw_header_errors_match_stock_lean() {
        assert_eq!(fmt("import 1\n", false).unwrap_err(), ["1:6: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("import 1\n", true).unwrap_err(), ["1:6-1:8: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("  import   1\n", false).unwrap_err(), ["1:8: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("public import Init\n", false).unwrap_err(), ["1:0: error: cannot use `public import` without `module`"]);
        assert_eq!(fmt("public import Init\n", true).unwrap_err(), ["1:0-1:6: error: cannot use `public import` without `module`"]);
        assert_eq!(fmt("meta import Init\n", false).unwrap_err(), ["1:0: error: cannot use `meta import` without `module`"]);
        assert_eq!(fmt("import all Init\n", false).unwrap_err(), ["1:7: error: cannot use `import all` without `module`"]);
        assert_eq!(
            fmt("public meta import all Init\n", false).unwrap_err(),
            [
                "1:0: error: cannot use `public import` without `module`",
                "1:7: error: cannot use `meta import` without `module`",
                "1:19: error: cannot use `import all` without `module`",
            ]
        );
        assert_eq!(
            fmt("module\npublic import all Init\n", false).unwrap_err(),
            ["2:14: error: cannot use `all` with `public import`; consider using separate `public import Init` and `import all Init` directives in order to import public data into the public scope and private data into the private scope."]
        );
        assert_eq!(
            fmt("module\npublic meta import all A.B\n", false).unwrap_err(),
            ["2:19: error: cannot use `all` with `public import`; consider using separate `public import A.B` and `import all A.B` directives in order to import public data into the public scope and private data into the private scope."]
        );
        assert_eq!(fmt("import A.«β", false).unwrap_err(), ["1:10: error: unterminated identifier escape"]);
        assert_eq!(fmt("import A.«β", true).unwrap_err(), ["1:10: error: unterminated identifier escape"]);
        assert_eq!(fmt("import α.«β", false).unwrap_err(), ["1:10: error: unterminated identifier escape"]);
        assert_eq!(fmt("import", false).unwrap_err(), ["1:6: error: unexpected end of input; expected identifier"]);
        assert_eq!(fmt("import ", false).unwrap_err(), ["1:7: error: unexpected end of input; expected identifier"]);
        assert_eq!(fmt("import\n", false).unwrap_err(), ["2:0: error: unexpected end of input; expected identifier"]);
        assert_eq!(fmt("import A.\n", false).unwrap_err(), ["2:0: error: expected no space before"]);
        assert_eq!(fmt("import A.", false).unwrap_err(), ["1:9: error: unexpected end of input; expected identifier"]);
        assert_eq!(fmt("import A. B\n", false).unwrap_err(), ["1:10: error: expected no space before"]);
        assert_eq!(fmt("import A.1\n", false).unwrap_err(), ["1:9: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("import α.1\n", false).unwrap_err(), ["1:9: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("/- unterminated\nimport Init\n", false).unwrap_err(), ["3:0: error: unterminated comment"]);
        assert_eq!(
            fmt("public import Init\nimport 1\n", false).unwrap_err(),
            [
                "2:6: error: unexpected token; expected identifier",
                "1:0: error: cannot use `public import` without `module`",
            ]
        );
        assert_eq!(
            fmt("public import 1\n", false).unwrap_err(),
            ["1:13: error: unexpected token; expected identifier"]
        );
        assert_eq!(
            fmt("public import A.\n", false).unwrap_err(),
            ["2:0: error: expected no space before"]
        );
        assert_eq!(
            fmt("module\nimport all public Init\n", true).unwrap_err(),
            ["2:10-2:17: error: unexpected token 'public'; expected identifier"]
        );
        assert_eq!(fmt("import def\n", false).unwrap_err(), ["1:6: error: unexpected token 'def'; expected identifier"]);
        assert_eq!(fmt("import #check\n", false).unwrap_err(), ["1:6: error: unexpected token '#check'; expected identifier"]);
        assert_eq!(fmt("import\tInit\n", false).unwrap_err(), ["1:6: error: tabs are not allowed; please configure your editor to expand them"]);
        assert_eq!(fmt("import\rInit\n", false).unwrap_err(), ["1:6: error: isolated carriage returns are not allowed"]);
        assert_eq!(fmt("import $x\n", false).unwrap_err(), ["1:0: error: import failed, trying to import module with anonymous name"]);
        assert_eq!(fmt("import $(x)\n", false).unwrap_err(), ["1:0: error: import failed, trying to import module with anonymous name"]);
        assert_eq!(fmt("public import $x\n", false).unwrap_err(), ["1:0: error: cannot use `public import` without `module`"]);
        assert_eq!(fmt("import $\n", false).unwrap_err(), ["1:6: error: unexpected token '$'; expected identifier or no space before spliced term"]);
        assert_eq!(fmt("import $x:term\n", false).unwrap_err(), ["1:6: error: unexpected token '$'; expected 'ident' or identifier"]);
        // Valid headers and non-header commands starting with `public`/`meta`.
        assert_eq!(fmt("public def x := 1\n", false).unwrap(), (false, vec!["Init".into()]));
        assert_eq!(fmt("meta def x := 1\n", false).unwrap(), (false, vec!["Init".into()]));
        assert_eq!(fmt("import A.B..C\n", false).unwrap(), (false, vec!["Init".into(), "A.B".into()]));
        assert_eq!(fmt("import «def»\n", false).unwrap(), (false, vec!["Init".into(), "def".into()]));
        assert_eq!(fmt("module\nprelude\npublic meta import Foo.«a.b»\n", false).unwrap(), (true, vec!["Foo.«a.b»".into()]));
    }
}
