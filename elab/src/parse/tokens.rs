//! The token table: Lean's `TokenTable`, a trie of the declared tokens, matched by longest prefix.
use rustc_hash::FxHashSet;
use std::rc::Rc;

#[derive(Default, Clone)]
struct TrieNode {
    /// Children by byte, sorted.
    next: Vec<(u8, u32)>,
    /// Whether a token ends here.
    end: bool,
}

#[derive(Clone)]
pub struct TokenTable {
    set: FxHashSet<Rc<str>>,
    nodes: Vec<TrieNode>,
}

impl Default for TokenTable {
    fn default() -> TokenTable {
        TokenTable { set: FxHashSet::default(), nodes: vec![TrieNode::default()] }
    }
}

impl TokenTable {
    pub fn insert(&mut self, tk: &str) {
        if tk.is_empty() || !self.set.insert(tk.into()) {
            return;
        }
        let mut n = 0usize;
        for &b in tk.as_bytes() {
            n = match self.nodes[n].next.binary_search_by_key(&b, |&(c, _)| c) {
                Ok(i) => self.nodes[n].next[i].1 as usize,
                Err(i) => {
                    let m = self.nodes.len();
                    self.nodes.push(TrieNode::default());
                    self.nodes[n].next.insert(i, (b, m as u32));
                    m
                }
            };
        }
        self.nodes[n].end = true;
    }
    /// Remove a token: the trie is rebuilt, as removals are rare (scoped and local syntax going out of scope).
    pub fn contains(&self, tk: &str) -> bool {
        self.set.contains(tk)
    }
    pub fn remove(&mut self, tk: &str) {
        if !self.set.remove(tk) {
            return;
        }
        let all: Vec<Rc<str>> = self.set.drain().collect();
        *self = TokenTable::default();
        for t in all {
            self.insert(&t);
        }
    }
    /// The byte length of the longest token that `src[i..]` starts with (Lean's `Trie.matchPrefix`).
    pub fn longest_match(&self, src: &[u8], i: usize) -> Option<usize> {
        let mut n = 0usize;
        let mut best = None;
        let mut j = i;
        loop {
            if self.nodes[n].end {
                best = Some(j - i);
            }
            let Some(&b) = src.get(j) else { return best };
            match self.nodes[n].next.binary_search_by_key(&b, |&(c, _)| c) {
                Ok(k) => {
                    n = self.nodes[n].next[k].1 as usize;
                    j += 1;
                }
                Err(_) => return best,
            }
        }
    }
}
