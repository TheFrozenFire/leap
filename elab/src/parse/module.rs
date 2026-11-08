//! Parsing a file (`Lean/Parser/Module.lean`): the header, then one command at a time from where the last one
//! stopped, recovering from errors as stock does.
use super::engine::{Engine, Interp, Scope, St, line_starts};
use super::parsers::Parsers;
use super::stx::{Info, Stx};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// A file being parsed, and where its next command starts (`ModuleParserState`).
pub struct File<'a> {
    pub src: &'a str,
    lines: Vec<u32>,
    pub pos: u32,
    pub recovering: bool,
    has_leading: bool,
    /// Unsupported parsers run, by declaration.
    pub unsupported: FxHashMap<Name, u32>,
    /// Parser declarations the last command named that are not read yet: read them
    /// (`Parsers::parser_of_decl`), [`File::rewind`] and parse the command again.
    pub needed: Vec<Name>,
}

/// Where a file's next command starts, to parse it again.
#[derive(Clone, Copy)]
pub struct Mark {
    pos: u32,
    recovering: bool,
    has_leading: bool,
}

impl<'a> File<'a> {
    pub fn new(src: &'a str) -> File<'a> {
        File { src, lines: line_starts(src), pos: 0, recovering: false, has_leading: true, unsupported: FxHashMap::default(), needed: Vec::new() }
    }

    pub fn mark(&self) -> Mark {
        Mark { pos: self.pos, recovering: self.recovering, has_leading: self.has_leading }
    }
    pub fn rewind(&mut self, m: Mark) {
        (self.pos, self.recovering, self.has_leading) = (m.pos, m.recovering, m.has_leading);
    }

    /// `parseHeader`.
    pub fn header(&mut self, ps: &Parsers, rt: &mut dyn Interp) -> Stx {
        let scope = Rc::new(Scope { tokens: ps.header_tokens.clone(), ..ps.builtin.clone() });
        let c = Parsers::ctx(scope);
        let mut e = Engine::new(&ps.g, rt, &ps.k, self.src, &self.lines, ps.antiquot_expr);
        let mut s = St::new(self.src.len(), 0);
        e.whitespace(&c, &mut s);
        if !s.has_error() {
            e.run(ps.header, &c, &mut s);
        }
        let stx = if s.size() == 0 { Stx::Missing } else { s.back() };
        let (stx, set) = start_of_file_leading(&stx);
        self.pos = s.pos;
        self.recovering = s.has_error();
        self.has_leading = !set;
        stx
    }

    /// `parseCommand`: the next command in `scope`.
    pub fn command(&mut self, ps: &Parsers, rt: &mut dyn Interp, scope: &Rc<Scope>) -> Stx {
        let c = Parsers::ctx(scope.clone());
        let mut e = Engine::new(&ps.g, rt, &ps.k, self.src, &self.lines, ps.antiquot_expr);
        let mut stx;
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
            self.recovering = true;
            if !ignore {
                stx = s.back();
                break;
            }
        }
        self.needed = std::mem::take(&mut e.needed);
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
