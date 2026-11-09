//! `leap-elab pretty-check FORMATS`: the layout of `FormatCases.lean`'s documents against Lean's.
use super::format::{Flatten, Format};
use serde_json::Value;

fn doc(v: &Value) -> Format {
    let a = v.as_array().expect("document");
    match a[0].as_str().unwrap() {
        "nil" => Format::Nil,
        "line" => Format::Line,
        "align" => Format::Align(a[1].as_bool().unwrap()),
        "text" => Format::text(a[1].as_str().unwrap()),
        "nest" => Format::nest(a[1].as_i64().unwrap(), doc(&a[2])),
        "app" => doc(&a[1]).append(doc(&a[2])),
        "group" => Format::Group(std::rc::Rc::new(doc(&a[1])), if a[2] == "fill" { Flatten::Fill } else { Flatten::AllOrNone }),
        "tag" => Format::tag(a[1].as_u64().unwrap(), doc(&a[2])),
        k => panic!("document {k}"),
    }
}

pub fn main(args: &[String]) {
    let text = std::fs::read_to_string(&args[0]).expect("FORMATS");
    let (mut n, mut ok) = (0, 0);
    for line in text.lines() {
        let v: Value = serde_json::from_str(line).expect("case");
        let got = doc(&v["f"]).pretty(v["w"].as_u64().unwrap() as usize, 0, 0);
        n += 1;
        if got == v["out"].as_str().unwrap() {
            ok += 1;
        } else if n - ok <= 5 {
            println!("width {}: {}\n   ours  {got:?}\n   stock {:?}", v["w"], v["f"], v["out"]);
        }
    }
    println!("formats {ok}/{n} laid out as Lean does");
}

/// A syntax tree as `PPDump.lean` writes it.
pub fn stx_of_json(names: &mut crate::name::Names, v: &Value) -> crate::parse::stx::Stx {
    use crate::parse::stx::{Info, Stx};
    use crate::syntax::Pre;
    let info = |v: &Value| -> Info {
        match v.as_array() {
            Some(a) if a[0] == "o" => Info::Orig { lead: a[1].as_u64().unwrap() as u32, pos: a[2].as_u64().unwrap() as u32, trail: a[3].as_u64().unwrap() as u32, end: a[4].as_u64().unwrap() as u32 },
            // The delaborator's positions (subexpression positions, which only tag the format) may not fit.
            Some(a) if a[0] == "s" => Info::Synth { pos: a[1].as_u64().unwrap_or(u64::MAX) as u32, end: a[2].as_u64().unwrap_or(u64::MAX) as u32, canonical: a[3].as_bool().unwrap_or(false) },
            _ => Info::None,
        }
    };
    if v.is_null() {
        return Stx::Missing;
    }
    if let Some(a) = v.get("a") {
        return Stx::Atom(info(&v["s"]), a.as_str().unwrap().into());
    }
    if let Some(i) = v.get("i") {
        let n = crate::parse::state::name_in(names, i);
        let pre = v["p"]
            .as_array()
            .map(|ps| {
                ps.iter()
                    .map(|p| match p.get("ns") {
                        Some(ns) => Pre::Namespace(crate::parse::state::name_in(names, ns)),
                        None => Pre::Decl(crate::parse::state::name_in(names, &p["decl"]), p["fields"].as_array().unwrap().iter().map(|f| f.as_str().unwrap().into()).collect()),
                    })
                    .collect()
            })
            .unwrap_or_default();
        return Stx::Ident(info(&v["s"]), (0, 0), n, pre);
    }
    let k = crate::parse::state::name_in(names, &v["k"]);
    let args: Vec<Stx> = v["c"].as_array().unwrap().iter().map(|c| stx_of_json(names, c)).collect();
    let i = v.get("s").map_or(Info::None, info);
    Stx::Node(i, k, args.into())
}

/// The formatter on stock's parenthesized syntax of a file's printed expressions (`PPDump.lean`'s), against the
/// text stock printed: per command, with the parser state the file's commands so far left.
#[derive(Default)]
pub struct FormatCheck {
    /// The printed expressions by command: stock's parenthesized syntax and text.
    by_command: std::collections::BTreeMap<u64, Vec<(Value, String)>>,
    pub total: usize,
    pub same: usize,
    pub failures: rustc_hash::FxHashMap<String, usize>,
    pub samples: Vec<String>,
}

impl FormatCheck {
    /// The records of `PPDump.lean`'s file `path`, if there is one.
    pub fn load(path: &std::path::Path) -> Option<FormatCheck> {
        let text = std::fs::read_to_string(path).ok()?;
        let mut c = FormatCheck::default();
        for line in text.lines() {
            let v: Value = serde_json::from_str(line).ok()?;
            if let Some(pp) = v.get("pp")
                && let (Some(paren), Some(t)) = (pp.get("paren"), pp["text"].as_str())
            {
                c.by_command.entry(pp["command"].as_u64().unwrap()).or_default().push((paren.clone(), t.to_string()));
            }
        }
        Some(c)
    }

    /// Format the printed expressions of command `idx` with the parser state in force.
    pub fn at_command(&mut self, idx: u64, ps: &mut crate::parse::parsers::Parsers, src: &mut crate::parse::parsers::Src, tokens: &crate::parse::tokens::TokenTable, module: &str) {
        let Some(items) = self.by_command.remove(&idx) else { return };
        for (paren, want) in items {
            self.total += 1;
            let stx = stx_of_json(src.names, &paren);
            let term = src.names.of("term");
            let got = super::formatter::Formatter::new(ps, src, tokens, super::formatter::Opts::default(), "").format_category(term, &stx).map(|f| f.pretty(super::format::DEF_WIDTH, 0, 0));
            match got {
                Ok(g) if g == want => self.same += 1,
                Ok(g) => {
                    *self.failures.entry("text differs".into()).or_default() += 1;
                    if self.samples.len() < 40 {
                        self.samples.push(format!("{module} command {idx}:\n      ours  {g:?}\n      stock {want:?}"));
                    }
                }
                Err(e) => {
                    let short: String = e.chars().take(100).collect();
                    *self.failures.entry(short).or_default() += 1;
                }
            }
        }
    }
}
