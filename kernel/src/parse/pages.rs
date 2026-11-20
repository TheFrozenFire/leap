//! Decoded page payloads share one module-boundary budget. The immutable image,
//! page directory and committed overlays have independent lifetimes.
use super::Input;
use crate::storage::PageCache;

const LIMIT: usize = 96 << 20;

pub(crate) fn trim_decoded_pages(input: &mut Input) {
    trim(input, LIMIT);
}

#[derive(Default)]
struct Budget {
    reclaimable: usize,
    pinned: usize,
    keep: Option<usize>,
}

impl Budget {
    fn visit(&mut self, cache: &mut impl PageCache) {
        if let Some(pages) = cache.pages_mut() {
            let bytes = pages.bytes();
            if let Some(keep) = self.keep {
                // Divide the budget in proportion to each cache's resident bytes.
                pages.trim((bytes as u128 * keep as u128 / self.reclaimable as u128) as usize);
            } else {
                self.reclaimable += bytes;
            }
        } else if self.keep.is_none()
            && let Some(pages) = cache.pages()
        {
            self.pinned += pages.bytes();
        }
    }

    fn visit_input(&mut self, input: &mut Input) {
        self.visit(&mut input.t.scope.nodes);
        self.visit(&mut input.t.scope.meta);
        if let Some(hints) = &mut input.t.hints.packed {
            self.visit(hints);
        }
        self.visit(&mut input.t.u.levels);
        self.visit(&mut input.t.u.map);
        self.visit(&mut input.env.names);
        self.visit(&mut input.env.name_keys);
        self.visit(&mut input.env.name_map);
        self.visit(&mut input.env.name_intern);
        self.visit(&mut input.env.decls);
    }
}

pub(crate) fn trim(input: &mut Input, limit: usize) {
    let mut budget = Budget::default();
    budget.visit_input(input);
    let available = limit.saturating_sub(budget.pinned);
    if budget.reclaimable > available {
        budget.keep = Some(available);
        budget.visit_input(input);
    }
}
