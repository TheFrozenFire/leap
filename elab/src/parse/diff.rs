//! The parse diff against stock Lean's syntax trees (`bench/file-build/parse.sh`): for each file, each command's
//! leaves (atoms, identifiers and literals, with their source information) against what leap's parser makes.
use super::lex::{Kind, Lexer, Tok};
use super::state::{Export, header_imports, header_tokens, name_of};
use serde_json::Value;

/// A leaf of a stock tree: its kind, and `start..stop` with whitespace to `trail`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Leaf {
    kind: Kind,
    start: usize,
    stop: usize,
    trail: usize,
}

/// One JSON line: syntax trees nest deeper than serde_json's default limit.
fn json(line: &str) -> Value {
    use serde::Deserialize;
    let mut de = serde_json::Deserializer::from_str(line);
    de.disable_recursion_limit();
    Value::deserialize(&mut de).expect("stock line")
}

fn lit_kind(k: &str) -> Option<Kind> {
    Some(match k {
        "num" | "fieldIdx" => Kind::Num,
        "scientific" => Kind::Scientific,
        "str" => Kind::Str,
        "char" => Kind::Char,
        "name" => Kind::Name,
        _ => return None,
    })
}

fn info(v: &Value) -> Option<(usize, usize, usize)> {
    let a = v.as_array()?;
    if a.first()?.as_str()? != "o" {
        return None;
    }
    let n = |i: usize| a[i].as_u64().unwrap() as usize;
    Some((n(2), n(4), n(3)))
}

fn leaves(v: &Value, lit: Option<Kind>, out: &mut Vec<Leaf>) {
    if v.get("a").is_some() {
        // The end of input is an empty atom.
        if let Some((start, stop, trail)) = info(&v["s"])
            && stop > start
        {
            out.push(Leaf { kind: lit.unwrap_or(Kind::Atom), start, stop, trail });
        }
    } else if v.get("i").is_some() {
        if let Some((start, stop, trail)) = info(&v["s"])
            && stop > start
        {
            out.push(Leaf { kind: Kind::Ident, start, stop, trail });
        }
    } else if let Some(c) = v.get("c").and_then(Value::as_array) {
        let k = name_of(&v["k"]);
        let lk = lit_kind(&k);
        for x in c {
            leaves(x, lk, out);
        }
    }
}

#[derive(Default)]
pub struct Stats {
    pub files: usize,
    pub files_ok: usize,
    pub commands: usize,
    pub commands_ok: usize,
    pub leaves: usize,
    pub leaves_ok: usize,
    pub stock_instr: u64,
    pub ours_instr: u64,
    pub bytes: u64,
    /// Errors stock's elaboration of the files reported (none expected).
    pub stock_errors: usize,
    /// Files whose source changed since stock's parse, left out.
    pub changed: usize,
    /// The first mismatch of some failing commands: file, command, ours, stock, source excerpt.
    pub samples: Vec<String>,
    pub reasons: rustc_hash::FxHashMap<String, usize>,
}

/// Lex one command from `start` until past `end`, the doc comment bodies included.
fn lex_command(lx: &Lexer, start: usize, end: usize) -> Vec<Result<Tok, String>> {
    let mut out = Vec::new();
    let mut i = start;
    let mut doc = false;
    let mut field = false;
    while i < end {
        // A numeral right after `.` is a field index, as the projection parser reads it.
        let r = if doc {
            lx.comment_body(i)
        } else if field && lx.src[i..].starts_with(|c: char| c.is_ascii_digit()) {
            lx.field_idx(i)
        } else {
            lx.token(i)
        };
        match r {
            Ok(t) => {
                let text = &lx.src[t.start..t.stop];
                doc = t.kind == Kind::Atom && matches!(text, "/--" | "/-!");
                field = t.kind == Kind::Atom && text == "." && t.trail == t.stop;
                i = t.trail.max(t.stop);
                out.push(Ok(t));
            }
            Err(e) => {
                out.push(Err(format!("{} at {}", e.msg, e.pos)));
                break;
            }
        }
    }
    out
}

/// Diff one file: `stock` is its `ParseDump.lean` output, `src` its source. With `scaffold`, the tokens stock's
/// commands add and remove are applied after each command (measurement scaffolding only).
pub fn diff_file(export: &Export, src: &str, stock: &str, scaffold: bool, name: &str, st: &mut Stats) {
    let mut table = export.token_table(&header_imports(src));
    let header = header_tokens();
    let mut ok = true;
    for (idx, line) in stock.lines().enumerate() {
        let v = json(line);
        if let Some(n) = v.get("errors").and_then(Value::as_u64) {
            st.stock_errors += n as usize;
            continue;
        }
        let stx = if idx == 0 { &v["header"] } else { &v["stx"] };
        st.stock_instr += v["instr"].as_u64().unwrap_or(0);
        if idx == 0 {
            st.bytes += v["bytes"].as_u64().unwrap_or(0);
        }
        let mut want = Vec::new();
        leaves(stx, None, &mut want);
        if !want.is_empty() {
            st.commands += 1;
            st.leaves += want.len();
            let lx = Lexer::new(src, if idx == 0 { &header } else { &table });
            let end = want.last().unwrap().stop;
            let i0 = crate::instr::count();
            let got = lex_command(&lx, want[0].start, end);
            st.ours_instr += crate::instr::count() - i0;
            let mut good = 0;
            let mut first_bad = None;
            for (k, w) in want.iter().enumerate() {
                match got.get(k) {
                    Some(Ok(t)) if t.kind == w.kind && t.start == w.start && t.stop == w.stop && t.trail == w.trail => good += 1,
                    g => {
                        if first_bad.is_none() {
                            first_bad = Some((k, g.cloned()));
                        }
                    }
                }
            }
            st.leaves_ok += good;
            if let Some((k, g)) = first_bad {
                ok = false;
                let w = want[k];
                let reason = match &g {
                    None => "ours shorter".to_string(),
                    Some(Err(e)) => format!("lex error: {}", e.split(" at ").next().unwrap()),
                    Some(Ok(t)) if t.start != w.start => "start".into(),
                    Some(Ok(t)) if t.kind != w.kind => format!("kind {:?} for stock {:?}", t.kind, w.kind),
                    Some(Ok(t)) if t.stop != w.stop => "stop".into(),
                    Some(Ok(_)) => "trailing whitespace".into(),
                };
                let wanted = std::env::var("LEAP_PARSE_DIFF_REASON").map_or(true, |r| reason.contains(r.as_str()));
                *st.reasons.entry(reason).or_default() += 1;
                if wanted && st.samples.len() < 40 {
                    let excerpt: String = src[w.start..].chars().take(40).collect::<String>().replace('\n', "⏎");
                    st.samples.push(format!("{name} command {idx}: ours {g:?}, stock {w:?} at «{excerpt}»"));
                }
            } else {
                st.commands_ok += 1;
            }
        }
        if scaffold && let Some(s) = v.get("state") {
            for t in s["tokAdd"].as_array().into_iter().flatten() {
                table.insert(t.as_str().unwrap());
            }
            for t in s["tokDel"].as_array().into_iter().flatten() {
                table.remove(t.as_str().unwrap());
            }
        }
    }
    st.files += 1;
    st.files_ok += ok as usize;
}

/// `parse-diff STOCK P=ROOT... [--stock-state-scaffold]`: the diff over every file of the projects, STOCK being
/// `parse.sh`'s output directory and ROOT each project's source directory.
pub fn main(args: &[String]) {
    let stock_dir = &args[0];
    let scaffold = args.iter().any(|a| a == "--stock-state-scaffold");
    for a in &args[1..] {
        let Some((p, root)) = a.split_once('=') else { continue };
        let dir = format!("{stock_dir}/{p}");
        let export = Export::load(&format!("{dir}/export.jsonl"));
        let mut st = Stats::default();
        let mut files = Vec::new();
        collect(std::path::Path::new(&dir), &mut files);
        files.sort();
        for f in files {
            let rel = f.strip_prefix(&dir).unwrap().trim_start_matches('/');
            let src_path = format!("{root}/{}.lean", rel.trim_end_matches(".jsonl"));
            let (Ok(src), Ok(stock)) = (std::fs::read_to_string(&src_path), std::fs::read_to_string(&f)) else { continue };
            // A source that changed since stock's parse cannot be compared.
            let bytes = stock.lines().next().map(json).and_then(|v| v["bytes"].as_u64());
            if bytes != Some(src.len() as u64) {
                st.changed += 1;
                continue;
            }
            diff_file(&export, &src, &stock, scaffold, rel, &mut st);
        }
        println!("== {p}: files {}/{}, commands {}/{}, leaves {}/{} ({:.2}%); lexing {:.1} M instructions, stock parse {:.1} M, {:.1} MB; stock elaboration errors {}; {} files changed since, left out",
            st.files_ok, st.files, st.commands_ok, st.commands, st.leaves_ok, st.leaves, 100.0 * st.leaves_ok as f64 / st.leaves.max(1) as f64,
            st.ours_instr as f64 / 1e6, st.stock_instr as f64 / 1e6, st.bytes as f64 / 1e6, st.stock_errors, st.changed);
        let mut rs: Vec<_> = st.reasons.iter().collect();
        rs.sort_by(|a, b| b.1.cmp(a.1));
        for (r, n) in rs.iter().take(12) {
            println!("   {n:6} {r}");
        }
        for s in st.samples.iter().take(15) {
            println!("   {s}");
        }
    }
}

fn collect(dir: &std::path::Path, out: &mut Vec<String>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() {
            collect(&p, out);
        } else if p.extension().is_some_and(|x| x == "jsonl") && p.file_name().is_some_and(|n| n != "export.jsonl") {
            out.push(p.to_string_lossy().into_owned());
        }
    }
}
