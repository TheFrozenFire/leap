//! Resolve stock fragment declarations before any fragment terms are interned.
use super::*;

#[derive(Default)]
struct Plan {
    declarations: Vec<Name>,
    formers: FxHashMap<Name, usize>,
}

impl Input {
    pub(crate) fn read_trusted_fragment(&mut self, fragment: &[u8]) -> Result<()> {
        self.transaction_ready()?;
        self.ensure_reads()?;
        // Give the planning pass its own name indices; the reader checks the
        // stream's index order again while it interns terms.
        let names = std::mem::replace(&mut self.names, IndexMap::from_iter([(Index::Small(0), 0)]));
        let plan = self.plan_fragment(fragment);
        let indices = std::mem::replace(&mut self.names, names);
        let mut plan = plan?;
        for name in plan.declarations {
            self.declaration_name(name);
        }
        plan.formers.retain(|&name, _| self.visible_constant(name) != name);
        if !plan.formers.is_empty() {
            for &name in indices.dense.iter().chain(indices.sparse.values()) {
                self.plan_bootstrap_recursor(name, &plan.formers);
            }
        }
        self.read_trusted(fragment, None)
    }

    fn plan_fragment(&mut self, fragment: &[u8]) -> Result<Plan> {
        let mut plan = Plan::default();
        let mut doc = crate::json::Document::default();
        let fragment = fragment.strip_suffix(b"\n").unwrap_or(fragment);
        for (i, line) in fragment.split(|&byte| byte == b'\n').enumerate() {
            let result = (|| {
                let text = std::str::from_utf8(line).map_err(|_| "input is not valid UTF-8")?;
                let record = crate::ingest::decode(&mut doc, text)?;
                if i == 0 {
                    return metadata(record);
                }
                match record {
                    Record::Name(id, prefix, part) => self.name_record(id, prefix, part),
                    Record::Other(v) => plan.record(self, v),
                    Record::Level(..) | Record::Expr(..) => Ok(()),
                }
            })();
            result.map_err(|e| e.context(&format!("line {}", i + 1)))?;
        }
        Ok(plan)
    }
}

impl Plan {
    fn declaration(&mut self, input: &Input, record: Value<'_>) -> Result<Name> {
        let name = input.name(record.field("name")?)?;
        input.reject_copy_name(name)?;
        self.declarations.push(name);
        Ok(name)
    }

    fn record(&mut self, input: &Input, v: Value<'_>) -> Result<()> {
        if let Some(block) = v.get("inductive") {
            for (i, record) in block.field("types")?.elements()?.enumerate() {
                let name = self.declaration(input, record)?;
                if !flag(record, "isUnsafe")? {
                    let nested = if i == 0 { uint(record, "numNested")? } else { 0 };
                    self.formers.insert(name, nested);
                }
            }
            for record in block.field("ctors")?.elements()? {
                self.declaration(input, record)?;
            }
            for record in block.field("recs")?.elements()? {
                if flag(record, "isUnsafe")? {
                    self.declaration(input, record)?;
                } else {
                    input.reject_copy_name(input.name(record.field("name")?)?)?;
                }
            }
            return Ok(());
        }
        for key in ["quot", "axiom", "def", "opaque", "thm"] {
            if let Some(record) = v.get(key) {
                self.declaration(input, record)?;
                break;
            }
        }
        Ok(())
    }
}
