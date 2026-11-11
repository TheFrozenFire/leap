//! `initialize` and `builtin_initialize` (Lean's `elabInitialize`, `Lean.Elab.Declaration`): a module initializer is
//! declared as Lean's quotation expands the command, `initFn` a hygienic name of its own,
//!
//! - `initialize id : T ← seq`: `@[no_expose] private def initFn : IO T := with_decl_name% id do seq` and
//!   `@[init initFn, attrs…] opaque id : T`, the modifiers as given (`builtin_init` for `builtin_initialize`);
//! - `initialize seq`: `@[no_expose, attrs…, init] private def initFn : IO Unit := do seq`.
//!
//! The initializer runs when an importer loads the module, never in the module itself. A project's initializers need
//! the project's own IR to run in its importers, which leap does not have yet: the names an initializer's code
//! quotes (the attribute or extension it registers) are kept, and an importer that uses one fails as "project
//! initializer not run".
use super::Elab;
use crate::core::Core;
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::{Node, Pre, Syntax};
use std::cell::RefCell;
use std::rc::Rc;

/// A project's initializer: the declaration that runs it (the `opaque` or the `initFn`), and the names its code
/// quotes.
struct Initializer {
    decl: Name,
    quoted: Vec<Name>,
}

thread_local! {
    /// The initializers the build's modules declared, in order.
    static INITIALIZERS: RefCell<Vec<Initializer>> = const { RefCell::new(Vec::new()) };
    /// The quotation context of the top-level command being elaborated.
    static QUOT: RefCell<Quot> = RefCell::new(Quot::default());
}

/// Lean's quotation context of a top-level command (`withInitQuotContext` in `elabCommandTopLevel`): the context
/// name `<module>.<idx>._hygCtx`, `idx` the hash of the command's source, and the macro scopes it has given, which
/// start after `firstFrontendMacroScope` (1). `used` holds the indices the module's commands have taken. Lean also
/// takes one per declaration (the hash of its name); this skips those, which a command's index meets only on a
/// 32-bit hash collision.
#[derive(Default)]
struct Quot {
    module: Option<Name>,
    used: rustc_hash::FxHashSet<u32>,
    idx: Option<u32>,
    scope: u64,
}

impl<C: Core> Elab<C> {
    pub(super) fn elab_initialize(&mut self, c: &Syntax) -> R<()> {
        let (mods, kw, head, seq) = (c.arg(0), c.arg(1), c.arg(2), c.arg(3));
        let attr = if kw.has_atom("builtin_initialize") { "builtin_init" } else { "init" };
        // `declModifiers`: docComment, attributes, visibility, protected, meta | noncomputable, unsafe,
        // partial | nonrec.
        if mods.arg(3).nargs() > 0 || mods.arg(4).has_atom("noncomputable") || mods.arg(6).nargs() > 0 {
            return err("invalid initialization command, unexpected modifiers");
        }
        let meta = mods.arg(4);
        let unsafe_ = mods.arg(5);
        let init_fn = self.hygienic("initFn")?;
        let fn_id = Syntax::ident(init_fn);
        let user_attrs: Vec<Syntax> = attr_instances(&mods.arg(1));
        let quoted = self.quoted_names(&seq);
        let decl = if head.nargs() > 0 {
            // `id : T ←`: ident, typeSpec, `←`.
            let id = head.arg(0);
            let ty = head.arg(1).arg(1);
            let id_name = id.ident_name().unwrap_or(Name::ANON);
            let full = self.m.st().names.append(self.scope.ns, id_name);
            let full = if mods.arg(2).has_atom("private") { self.mk_private_name(full) } else { full };
            let block = self.do_block(&seq);
            let body = self.syn("Lean.Parser.Term.withDeclName", vec![Syntax::atom("with_decl_name%"), Syntax::node(Name::ANON, vec![]), Syntax::ident(full), block]);
            let no_expose = self.attr_simple("no_expose", None);
            let def_mods = self.modifiers(Syntax::node(Name::ANON, vec![]), vec![no_expose], true, &meta, &unsafe_);
            let io = self.io(ty.clone());
            let def = self.definition(&fn_id, io, body);
            let init_def = self.declaration(def_mods, def);
            let mut attrs = vec![self.attr_simple(attr, Some(&fn_id))];
            attrs.extend(user_attrs);
            let attrs = self.attributes(attrs);
            let opaque_mods = self.syn("Lean.Parser.Command.declModifiers", vec![mods.arg(0), attrs, mods.arg(2), Syntax::node(Name::ANON, vec![]), meta.clone(), Syntax::node(Name::ANON, vec![]), Syntax::node(Name::ANON, vec![])]);
            let did = self.decl_id(&id);
            let spec = self.type_spec(ty);
            let sig = self.syn("Lean.Parser.Command.declSig", vec![Syntax::node(Name::ANON, vec![]), spec]);
            let opaque = self.syn("Lean.Parser.Command.opaque", vec![Syntax::atom("opaque"), did, sig, Syntax::node(Name::ANON, vec![])]);
            let opaque_decl = self.declaration(opaque_mods, opaque);
            self.file_declaration(&init_def)?;
            self.file_declaration(&opaque_decl)?;
            full
        } else {
            let mut attrs = vec![self.attr_simple("no_expose", None)];
            attrs.extend(user_attrs);
            attrs.push(self.attr_simple(attr, None));
            let unit = self.global_ident("Unit");
            let def_mods = self.modifiers(mods.arg(0), attrs, true, &meta, &unsafe_);
            let io = self.io(unit);
            let block = self.do_block(&seq);
            let def = self.definition(&fn_id, io, block);
            let init_def = self.declaration(def_mods, def);
            self.file_declaration(&init_def)?;
            let n = self.m.st().names.append(self.scope.ns, init_fn);
            self.mk_private_name(n)
        };
        INITIALIZERS.with(|is| is.borrow_mut().push(Initializer { decl, quoted }));
        Ok(())
    }

    /// The `@[init f]` and `@[builtin_init f]` attributes (Lean's `registerInitAttr`): `decl` runs `f`, or itself
    /// when no `f` is given, when the module is imported. No record carries them: the module's own build does not
    /// run its initializers.
    pub(super) fn apply_init_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        let arg = inst.arg(1).arg(1);
        if arg.nargs() > 0 {
            let f = arg.arg(0).ident_name().unwrap_or(Name::ANON);
            if !self.resolve_global(f).iter().any(|(_, fields)| fields.is_empty()) {
                return err(format!("unknown initializer {}", self.m.st_ref().names.display(f)));
            }
        }
        let _ = decl;
        Ok(())
    }

    /// The error for an attribute the elaborator has no case for: a project initializer's that has not run when one
    /// quotes its name.
    pub(super) fn unsupported_attribute(&mut self, name: &str) -> crate::meta::Ex {
        let n = self.m.n(name);
        let by = INITIALIZERS.with(|is| is.borrow().iter().find(|i| i.quoted.contains(&n)).map(|i| i.decl));
        crate::meta::Ex::Error(match by {
            Some(d) => format!("project initializer not run: {} (registers {name})", self.m.st_ref().names.display(d)),
            None => format!("attribute not supported: {name}"),
        })
    }

    /// `with_decl_name% id e` (Lean's `elabWithDeclName`): `e` elaborated as part of the declaration `id`, its
    /// auxiliary declarations named after it; `with_decl_name% ?id e` takes `id` in the current namespace.
    pub(super) fn elab_with_decl_name(&mut self, stx: &Syntax, expected: Option<crate::expr::Expr>) -> R<crate::expr::Expr> {
        let id = stx.arg(2).ident_name().unwrap_or(Name::ANON);
        let id = if stx.arg(1).nargs() == 0 { id } else { self.m.st().names.append(self.scope.ns, id) };
        let saved = std::mem::replace(&mut self.decl_name, id);
        let r = self.with_aux_name_base(id, |e| e.elab(&stx.arg(3), expected));
        self.decl_name = saved;
        r
    }

    /// `decl_name%` (Lean's `elabDeclName`): the declaration being elaborated as a term, `quote declName`
    /// elaborated: a name of strings only is the quoted name `` `n `` (its `toExpr`: `Name.mkStrₖ` of up to eight
    /// strings, else the `Name.str` chain), any other the `Name.mkStr`/`Name.mkNum` applications `quote` writes.
    pub(super) fn elab_decl_name(&mut self) -> R<crate::expr::Expr> {
        let n = self.decl_name;
        if n.is_anon() {
            return err("invalid `decl_name%` macro, the declaration name is not available");
        }
        let parts = self.m.st_ref().names.parts(n);
        let strings: Option<Vec<String>> = parts
            .iter()
            .map(|p| match p {
                crate::name::Part::Str(s) => Some(self.m.st_ref().names.sym_str(*s).to_string()),
                _ => None,
            })
            .collect();
        // `getEscapedNameParts?`: string components, none containing `»`.
        match strings {
            Some(ss) if !ss.iter().any(|s| s.contains('»')) => {
                if ss.len() <= 8 {
                    let args: Vec<crate::expr::Expr> = ss.iter().map(|s| self.name_part_lit(s)).collect();
                    let f = format!("Lean.Name.mkStr{}", ss.len());
                    Ok(self.mk_const_app(&f, &[], &args))
                } else {
                    let mut e = self.mk_const_app("Lean.Name.anonymous", &[], &[]);
                    for s in &ss {
                        let l = self.name_part_lit(s);
                        e = self.mk_const_app("Lean.Name.str", &[], &[e, l]);
                    }
                    Ok(e)
                }
            }
            _ => {
                let mut e = self.mk_const_app("Lean.Name.anonymous", &[], &[]);
                for p in parts {
                    e = match p {
                        crate::name::Part::Str(s) => {
                            let s = self.m.st_ref().names.sym_str(s).to_string();
                            let l = self.name_part_lit(&s);
                            self.mk_const_app("Lean.Name.mkStr", &[], &[e, l])
                        }
                        crate::name::Part::Num(k) => {
                            let l = self.mk_nat_lit(k);
                            self.mk_const_app("Lean.Name.mkNum", &[], &[e, l])
                        }
                    };
                }
                Ok(e)
            }
        }
    }

    fn name_part_lit(&mut self, s: &str) -> crate::expr::Expr {
        let i = self.m.st().ex.strs.intern(s.into());
        self.m.st().mk(crate::expr::E::Str(i))
    }

    /// `base` with a fresh macro scope of the module (`base._@.M._hyg.k`), as a quotation gives an identifier of its
    /// own.
    /// Enter the top-level command `stx` of the module's source `text` (Lean's `elabCommandTopLevel`): its quotation
    /// context from the hash of its source between its first and last token, without surrounding whitespace, the
    /// index past those the module has used, its macro scopes starting afresh.
    pub fn enter_top_level_command(&mut self, stx: &crate::parse::stx::Stx, text: &str) {
        self.m.begin_heartbeats();
        let module = self.module;
        let span = source_span(stx);
        QUOT.with(|q| {
            let mut q = q.borrow_mut();
            if q.module != Some(module) {
                *q = Quot { module: Some(module), ..Quot::default() };
            }
            q.idx = span.and_then(|(a, b)| text.get(a as usize..b as usize)).map(|src| {
                let mut idx = lean_rt::name::string_hash(src.trim_matches([' ', '\t', '\r', '\n']).as_bytes()) as u32;
                while q.used.contains(&idx) {
                    idx = idx.wrapping_add(1);
                }
                q.used.insert(idx);
                idx
            });
            q.scope = 1;
        });
    }

    /// A fresh hygienic name `base`, as a quotation in the command's context makes it:
    /// `base._@.<module>.<idx>._hygCtx._hyg.<scope>`.
    fn hygienic(&mut self, base: &str) -> R<Name> {
        let Some((idx, k)) = QUOT.with(|q| {
            let mut q = q.borrow_mut();
            q.scope += 1;
            q.idx.map(|i| (i, q.scope))
        }) else {
            return err("initialize: the command has no source to name its quotation context after");
        };
        let names = &mut self.m.st().names;
        let mut n = names.str(Name::ANON, base);
        n = names.str(n, "_@");
        let module = self.module;
        n = names.append(n, module);
        n = names.num(n, idx as u64);
        n = names.str(n, "_hygCtx");
        n = names.str(n, "_hyg");
        Ok(names.num(n, k))
    }

    /// The names `seq` quotes (`` `x ``): what its code registers.
    fn quoted_names(&mut self, seq: &Syntax) -> Vec<Name> {
        let mut out = Vec::new();
        let mut stack = vec![seq.clone()];
        while let Some(s) = stack.pop() {
            if let Some(a) = s.atom_val()
                && let Some(t) = a.strip_prefix('`')
                && !t.starts_with('`')
            {
                out.push(self.m.n(t));
            }
            stack.extend(s.args().iter().cloned());
        }
        out
    }

    fn syn(&mut self, kind: &str, args: Vec<Syntax>) -> Syntax {
        let k = self.m.n(kind);
        Syntax::node(k, args)
    }

    /// An identifier that refers to the global constant `n` whatever is in scope, as a quotation's does.
    fn global_ident(&mut self, n: &str) -> Syntax {
        let n = self.m.n(n);
        Syntax(Rc::new(Node::Ident(n, vec![Pre::Decl(n, Vec::new())])))
    }

    fn io(&mut self, ty: Syntax) -> Syntax {
        let io = self.global_ident("IO");
        self.syn("Lean.Parser.Term.app", vec![io, Syntax::node(Name::ANON, vec![ty])])
    }

    fn do_block(&mut self, seq: &Syntax) -> Syntax {
        self.syn("Lean.Parser.Term.do", vec![Syntax::atom("do"), seq.clone()])
    }

    fn type_spec(&mut self, ty: Syntax) -> Syntax {
        self.syn("Lean.Parser.Term.typeSpec", vec![Syntax::atom(":"), ty])
    }

    fn decl_id(&mut self, id: &Syntax) -> Syntax {
        self.syn("Lean.Parser.Command.declId", vec![id.clone(), Syntax::node(Name::ANON, vec![])])
    }

    /// `def id : ty := body`.
    fn definition(&mut self, id: &Syntax, ty: Syntax, body: Syntax) -> Syntax {
        let spec = self.type_spec(ty);
        let sig = self.syn("Lean.Parser.Command.optDeclSig", vec![Syntax::node(Name::ANON, vec![]), Syntax::node(Name::ANON, vec![spec])]);
        let suffix = self.syn("Lean.Parser.Termination.suffix", vec![Syntax::node(Name::ANON, vec![]), Syntax::node(Name::ANON, vec![])]);
        let val = self.syn("Lean.Parser.Command.declValSimple", vec![Syntax::atom(":="), body, suffix, Syntax::node(Name::ANON, vec![])]);
        let did = self.decl_id(id);
        self.syn("Lean.Parser.Command.definition", vec![Syntax::atom("def"), did, sig, val, Syntax::node(Name::ANON, vec![])])
    }

    fn declaration(&mut self, mods: Syntax, d: Syntax) -> Syntax {
        self.syn("Lean.Parser.Command.declaration", vec![mods, d])
    }

    /// `doc @[attrs] private? meta? unsafe?` (private when `private_`).
    fn modifiers(&mut self, doc: Syntax, attrs: Vec<Syntax>, private_: bool, meta: &Syntax, unsafe_: &Syntax) -> Syntax {
        let attrs = self.attributes(attrs);
        let vis = if private_ {
            let p = self.syn("Lean.Parser.Command.private", vec![Syntax::atom("private")]);
            Syntax::node(Name::ANON, vec![p])
        } else {
            Syntax::node(Name::ANON, vec![])
        };
        self.syn("Lean.Parser.Command.declModifiers", vec![doc, attrs, vis, Syntax::node(Name::ANON, vec![]), meta.clone(), unsafe_.clone(), Syntax::node(Name::ANON, vec![])])
    }

    /// `@[a₁, a₂, …]`, or nothing for no attributes.
    fn attributes(&mut self, insts: Vec<Syntax>) -> Syntax {
        if insts.is_empty() {
            return Syntax::node(Name::ANON, vec![]);
        }
        let mut xs = Vec::new();
        for (i, a) in insts.into_iter().enumerate() {
            if i > 0 {
                xs.push(Syntax::atom(","));
            }
            xs.push(a);
        }
        let a = self.syn("Lean.Parser.Term.attributes", vec![Syntax::atom("@["), Syntax::node(Name::ANON, xs), Syntax::atom("]")]);
        Syntax::node(Name::ANON, vec![a])
    }

    /// `name arg?` as an `attrInstance` of `Attr.simple`.
    fn attr_simple(&mut self, name: &str, arg: Option<&Syntax>) -> Syntax {
        let kind = self.syn("Lean.Parser.Term.attrKind", vec![Syntax::node(Name::ANON, vec![])]);
        let n = self.m.n(name);
        let arg = Syntax::node(Name::ANON, arg.into_iter().cloned().collect());
        let simple = self.syn("Lean.Parser.Attr.simple", vec![Syntax::ident(n), arg]);
        self.syn("Lean.Parser.Term.attrInstance", vec![kind, simple])
    }
}

/// The `attrInstance`s of an optional `attributes` node (`@[a, b]`), separators dropped.
fn attr_instances(attrs: &Syntax) -> Vec<Syntax> {
    if attrs.nargs() == 0 {
        return Vec::new();
    }
    attrs.arg(0).arg(1).args().iter().filter(|a| a.atom_val().is_none()).cloned().collect()
}

/// The source span of `stx` from its first token's start to its last token's end (`getSubstring?` without leading
/// and trailing whitespace), when both come from the source.
fn source_span(stx: &crate::parse::stx::Stx) -> Option<(u32, u32)> {
    use crate::parse::stx::{Info, Stx};
    fn info(s: &Stx) -> Option<Info> {
        match s {
            Stx::Atom(i, _) | Stx::Ident(i, ..) if *i != Info::None => Some(*i),
            _ => None,
        }
    }
    fn first(s: &Stx) -> Option<Info> {
        match s {
            Stx::Node(_, _, args) => args.iter().find_map(first),
            s => info(s),
        }
    }
    fn last(s: &Stx) -> Option<Info> {
        match s {
            Stx::Node(_, _, args) => args.iter().rev().find_map(last),
            s => info(s),
        }
    }
    match (first(stx)?, last(stx)?) {
        (Info::Orig { pos, .. }, Info::Orig { end, .. }) => Some((pos, end)),
        _ => None,
    }
}
