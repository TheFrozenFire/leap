//! The parsers written in Lean (Mathlib's superscripts and subscripts, ...), which leap's parser runs through the
//! meta layer ([`LeanParsers`]): a parser's function runs from IR, and the parsers of ours it takes as arguments are
//! native parsers its code calls back.
use crate::elab::Elab;
use crate::elab::lean_meta::parser::{self as lp, FirstTokens, LeanParser, NativeParsers};
use crate::meta::Meta;
use crate::name::Name;
use crate::parse::engine::{Ctx, First, LeanParsers, Pid, St};
use std::cell::RefCell;

/// The Lean parsers of an elaborator's meta layer.
pub struct ElabLeanParsers {
    /// The elaborator, which outlives the parser state this is installed in and does not move meanwhile; the
    /// parser runs while the elaborator is not borrowed otherwise.
    e: *mut Elab<Meta>,
    parsers: RefCell<Vec<LeanParser>>,
}

impl ElabLeanParsers {
    pub fn new(e: &mut Elab<Meta>) -> ElabLeanParsers {
        ElabLeanParsers { e, parsers: RefCell::new(Vec::new()) }
    }
}

struct Native<'a>(&'a mut dyn FnMut(Pid, &str, &Ctx, &mut St));

impl NativeParsers for Native<'_> {
    fn run(&mut self, id: u32, input: &str, _file: &str, ctx: &Ctx, st: &mut St) {
        (self.0)(id, input, ctx, st)
    }
}

impl LeanParsers for ElabLeanParsers {
    fn eval(&self, decl: Name, args: &[Pid]) -> Result<(u32, First, Vec<std::rc::Rc<str>>), String> {
        let e = unsafe { &mut *self.e };
        let objs = args.iter().map(|&p| lp::native_parser(e, p)).collect::<Result<Vec<_>, _>>()?;
        let p = lp::eval_parser(e, decl, &objs)?;
        let first = match &p.first {
            FirstTokens::Epsilon => First::Epsilon,
            FirstTokens::Unknown => First::Unknown,
            FirstTokens::Tokens(ts) => First::Tokens(ts.clone()),
            FirstTokens::OptTokens(ts) => First::Opt(ts.clone()),
        };
        let tokens = p.tokens.clone();
        let mut ps = self.parsers.borrow_mut();
        ps.push(p);
        Ok(((ps.len() - 1) as u32, first, tokens))
    }

    fn run(&self, h: u32, input: &str, c: &Ctx, s: &mut St, native: &mut dyn FnMut(Pid, &str, &Ctx, &mut St)) -> Result<(), String> {
        let e = unsafe { &mut *self.e };
        let ps = self.parsers.borrow();
        lp::run_parser_fn(e, &ps[h as usize], input, "", c, s, &mut Native(native))
    }
}
