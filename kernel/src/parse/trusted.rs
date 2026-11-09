//! Reading an export without checking it: Mathlib's declarations are
//! trusted (stock Lean checked them), so only the gate's own declarations
//! go through the kernel.
use super::*;

impl Input {
    /// Like `read`, but definitions, theorems, axioms and opaque constants
    /// are added without checking. Inductive types and quotients are added
    /// as `read` adds them, which derives their recursors.
    pub fn read_trusted(&mut self, input: impl Read + Send, size: Option<u64>) -> Result<()> {
        if let Some(size) = size {
            let nodes = usize::try_from(size / 48).unwrap_or(usize::MAX);
            self.t.reserve(nodes);
            self.exprs.dense.reserve(nodes);
        }
        let mut doc = crate::json::Document::default();
        crate::ingest::lines(input, |line_no, rest| {
            if line_no > 1 {
                if let Some(len) = self.fast_line(rest) {
                    return Ok(len);
                }
                if let Some((d, _, _, len)) = self.fast_declaration(rest) {
                    return self
                        .trusted_declaration(d)
                        .map(|()| len)
                        .map_err(|e| e.context(&format!("line {line_no}")));
                }
            }
            let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
            let line = std::str::from_utf8(&rest[..len]).map_err(|_| "input is not valid UTF-8")?;
            let record = crate::ingest::decode(&mut doc, line);
            let result = if line_no == 1 {
                record.and_then(metadata)
            } else {
                record.and_then(|r| match r {
                    Record::Other(v) => self.trusted_record(v),
                    r => self.commit(r),
                })
            };
            result
                .map(|()| len)
                .map_err(|e| e.context(&format!("line {line_no}")))
        })?;
        self.flush()
    }

    fn trusted_declaration(&mut self, d: Decl) -> Result<()> {
        if self.env.decls.contains_key(&d.name) {
            return Err(
                format!("duplicate declaration {}", self.env.names[d.name as usize]).into(),
            );
        }
        self.env.insert(d)?;
        self.count += 1;
        Ok(())
    }

    fn trusted_record(&mut self, v: Value<'_>) -> Result<()> {
        if v.get("inductive").is_some() || v.get("quot").is_some() {
            return self.record(v);
        }
        for key in ["axiom", "def", "opaque", "thm"] {
            if let Some(v) = v.get(key) {
                let kind = if key == "def" {
                    let value = self.expr(v.field("value")?)?;
                    let h = v.field("hints")?;
                    let hint = h.as_str().ok();
                    let hints = if hint.as_deref() == Some("abbrev") {
                        Hints::Abbrev
                    } else if hint.as_deref() == Some("opaque") {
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
                let mut d = self.base_decl(v, kind)?;
                if key == "def" {
                    match &*v.field("safety")?.as_str()? {
                        "safe" => {}
                        "unsafe" => d.unsafe_ = true,
                        "partial" => d.partial = true,
                        _ => return Err("unknown definition safety".into()),
                    }
                }
                return self.trusted_declaration(d);
            }
        }
        Err("unknown record".into())
    }
}
