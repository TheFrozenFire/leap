//! The parser state a file starts from: the builtin tokens, and the parser-extension entries of the modules in
//! its import closure, from `bench/file-build/ParseExport.lean`'s output.
use super::lex::{Kind, Lexer};
use super::tokens::TokenTable;
use crate::name::{Name, Names};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;

#[derive(Default)]
pub struct Module {
    /// The modules it imports, in order.
    pub imports: Vec<String>,
    /// The modules it imports and makes visible to its importers (Lean's `Import.isExported`).
    pub exported: Vec<String>,
    /// Tokens the module declares globally.
    pub tokens: Vec<String>,
    /// Its parser-extension entries as `ParseExport.lean` writes them.
    pub entries: Vec<Value>,
}

#[derive(Default)]
pub struct Export {
    pub builtin_tokens: Vec<String>,
    /// The builtin state as `ParseExport.lean` writes it.
    pub builtin: Value,
    pub modules: FxHashMap<String, Module>,
}

/// A name as `ParseExport.lean` writes it (its components), interned.
pub fn name_in(names: &mut Names, v: &Value) -> Name {
    let mut n = Name::ANON;
    for p in v.as_array().expect("name") {
        n = match p {
            Value::String(s) => names.str(n, s),
            Value::Number(k) => names.num(n, k.as_u64().expect("name component")),
            _ => panic!("name component {p}"),
        };
    }
    n
}

pub fn name_of(v: &Value) -> String {
    let parts: Vec<String> = v.as_array().map_or(Vec::new(), |a| a.iter().map(|p| p.as_str().map_or_else(|| p.to_string(), str::to_string)).collect());
    parts.join(".")
}

impl Export {
    pub fn load(path: &str) -> Export {
        let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let mut out = Export::default();
        for line in text.lines() {
            let v: Value = serde_json::from_str(line).expect("export line");
            if let Some(b) = v.get("builtin") {
                out.builtin_tokens = b["tokens"].as_array().unwrap().iter().map(|t| t.as_str().unwrap().to_string()).collect();
                out.builtin = b.clone();
                continue;
            }
            let imports = v["imports"].as_array().unwrap().iter().map(|i| name_of(&i["module"])).collect();
            let exported = v["imports"].as_array().unwrap().iter().filter(|i| i["exported"].as_bool() == Some(true)).map(|i| name_of(&i["module"])).collect();
            let mut m = Module { imports, exported, tokens: Vec::new(), entries: v["entries"].as_array().unwrap().clone() };
            for e in v["entries"].as_array().unwrap() {
                if let Some(t) = e.get("token").and_then(Value::as_str)
                    && e.get("scoped").is_none()
                {
                    m.tokens.push(t.to_string());
                }
            }
            out.modules.insert(name_of(&v["module"]), m);
        }
        out
    }
    /// The modules whose entries a file importing `imports` sees, in the order Lean imports them: the
    /// imports and transitively the imports each of them exports, ordered as Lean's `importModules` visits
    /// the whole import graph (each module after its imports).
    pub fn visible<'s>(&'s self, imports: &'s [String]) -> Vec<&'s str> {
        let mut seen: FxHashSet<&str> = FxHashSet::default();
        let mut stack: Vec<&str> = imports.iter().map(String::as_str).collect();
        while let Some(m) = stack.pop() {
            if !seen.insert(m) {
                continue;
            }
            if let Some(md) = self.modules.get(m) {
                stack.extend(md.exported.iter().map(String::as_str));
            }
        }
        let mut order = Vec::new();
        let mut done: FxHashSet<&str> = FxHashSet::default();
        for m in imports {
            self.post_order(m, &mut done, &mut order);
        }
        order.retain(|m| seen.contains(m));
        order
    }
    fn post_order<'a>(&'a self, m: &'a str, done: &mut FxHashSet<&'a str>, out: &mut Vec<&'a str>) {
        if !done.insert(m) {
            return;
        }
        if let Some(md) = self.modules.get(m) {
            for i in &md.imports {
                self.post_order(i, done, out);
            }
        }
        out.push(m);
    }
    /// The builtin tokens and the global tokens of the modules a file importing `imports` sees.
    pub fn token_table(&self, imports: &[String]) -> TokenTable {
        let mut t = TokenTable::default();
        for tk in &self.builtin_tokens {
            t.insert(tk);
        }
        for m in self.visible(imports) {
            for tk in &self.modules[m].tokens {
                t.insert(tk);
            }
        }
        t
    }
}

/// The header's own token table (Lean's `Module.updateTokens` on an empty table).
pub fn header_tokens() -> TokenTable {
    let mut t = TokenTable::default();
    for tk in ["module", "prelude", "public", "meta", "all", "import"] {
        t.insert(tk);
    }
    t
}

/// The modules a file's header imports (`module`, `prelude`, then `public`/`meta` `import` `all`? name), with
/// `Init` unless the header says `prelude` (Lean's `HeaderSyntax.imports`).
pub fn header_imports(src: &str) -> Vec<String> {
    let tokens = header_tokens();
    let lx = Lexer::new(src, &tokens);
    let mut out = Vec::new();
    let mut prelude = false;
    let Ok(mut i) = lx.whitespace(0) else { return out };
    let mut want_name = false;
    while let Ok(t) = lx.token(i) {
        let text = &src[t.start..t.stop];
        match (t.kind, text) {
            (Kind::Atom, "prelude") if !want_name => prelude = true,
            (Kind::Atom, "module" | "public" | "meta" | "all") if !want_name || text == "all" => {}
            (Kind::Atom, "import") => want_name = true,
            (Kind::Ident, _) if want_name => {
                out.push(text.replace(['«', '»'], ""));
                want_name = false;
            }
            _ => break,
        }
        i = t.trail;
    }
    if !prelude {
        out.insert(0, "Init".to_string());
    }
    out
}
