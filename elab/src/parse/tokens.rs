//! The token table: Lean's `TokenTable`, a trie of the declared tokens, matched by longest prefix.
use im::HashSet;
use std::rc::Rc;

#[derive(Default, Clone)]
#[derive(serde::Serialize, serde::Deserialize)]
struct TrieNode {
    /// Children by byte, sorted.
    next: Vec<(u8, Rc<TrieNode>)>,
    /// Whether a token ends here.
    end: bool,
}

#[derive(Clone)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct TokenTable {
    set: HashSet<Rc<str>>,
    root: Rc<TrieNode>,
}

impl Default for TokenTable {
    fn default() -> TokenTable {
        TokenTable { set: HashSet::default(), root: Rc::new(TrieNode::default()) }
    }
}

impl TokenTable {
    pub fn iter(&self) -> impl Iterator<Item = &str> {
        self.set.iter().map(Rc::as_ref)
    }

    pub fn shares_root(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.root, &other.root)
    }

    pub fn insert(&mut self, tk: &str) {
        if tk.is_empty() || self.set.contains(tk) {
            return;
        }
        self.set.insert(tk.into());
        let mut node = Rc::make_mut(&mut self.root);
        for &b in tk.as_bytes() {
            let i = match node.next.binary_search_by_key(&b, |&(c, _)| c) {
                Ok(i) => i,
                Err(i) => {
                    node.next.insert(i, (b, Rc::new(TrieNode::default())));
                    i
                }
            };
            node = Rc::make_mut(&mut node.next[i].1);
        }
        node.end = true;
    }

    /// Remove a token: the trie is rebuilt, as removals are rare (scoped and local syntax going out of scope).
    pub fn contains(&self, tk: &str) -> bool {
        self.set.contains(tk)
    }
    pub fn remove(&mut self, tk: &str) {
        if self.set.remove(tk).is_none() {
            return;
        }
        let all: Vec<Rc<str>> = self.set.iter().cloned().collect();
        *self = TokenTable::default();
        for t in all {
            self.insert(&t);
        }
    }
    /// The byte length of the longest token that `src[i..]` starts with (Lean's `Trie.matchPrefix`).
    pub fn longest_match(&self, src: &[u8], i: usize) -> Option<usize> {
        let mut node = &*self.root;
        let mut best = None;
        let mut j = i;
        loop {
            if node.end {
                best = Some(j - i);
            }
            let Some(&b) = src.get(j) else { return best };
            match node.next.binary_search_by_key(&b, |&(c, _)| c) {
                Ok(k) => {
                    node = &node.next[k].1;
                    j += 1;
                }
                Err(_) => return best,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn token_layers_preserve_longest_match_and_scoped_removal() {
        let mut base = TokenTable::default();
        for token in ["-", "->", "→", "where"] { base.insert(token); }
        let mut layer = base.clone();
        layer.insert("-->");
        layer.insert("→+");
        layer.remove("->");
        assert_eq!(base.longest_match(b"->x", 0), Some(2));
        assert_eq!(layer.longest_match(b"->x", 0), Some(1));
        assert_eq!(base.longest_match(b"-->x", 0), Some(1));
        assert_eq!(layer.longest_match(b"-->x", 0), Some(3));
        assert_eq!(base.longest_match("→+".as_bytes(), 0), Some(3));
        assert_eq!(layer.longest_match("→+".as_bytes(), 0), Some(4));
        let restored: TokenTable = bincode::deserialize(&bincode::serialize(&layer).unwrap()).unwrap();
        assert_eq!(restored.longest_match(b"-->x", 0), Some(3));
        assert!(base.contains("->"));
        assert!(!restored.contains("->"));
    }
}
