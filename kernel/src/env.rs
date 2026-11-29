use crate::storage::{Map, StableHash, mix};
use crate::term::*;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use std::sync::Arc;
#[derive(Clone, Debug)]
pub struct Rule {
    pub ctor: Name,
    pub nfields: usize,
    pub rhs: Expr,
}
#[derive(Clone, Copy, Debug)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}
#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    Definition {
        value: Expr,
        hints: Hints,
    },
    Opaque,
    Inductive {
        params: usize,
        indices: usize,
        ctors: Vec<Name>,
        recursive: bool,
        reflexive: bool,
        nested: usize,
        all: Vec<Name>,
        /// The level of the former's result sort, as its block's former check found it.
        result: Level,
        /// The level of the former's index sorts (their maximum, `0` without indices), as its block's former check found it.
        index: Level,
    },
    Constructor {
        induct: Name,
        params: usize,
        fields: usize,
    },
    Recursor {
        params: usize,
        indices: usize,
        motives: usize,
        minors: usize,
        rules: Vec<Rule>,
        k: bool,
        induct: Name,
    },
    Quot(String),
}
/// Source data erased or normalized by the evaluator, retained for exact redeclaration checks.
#[derive(Clone, Debug)]
pub(crate) enum Identity {
    Body {
        value: Expr,
        theorem: bool,
    },
    /// A theorem's structural value fingerprint.
    Theorem {
        fingerprint: u128,
    },
    Inductive {
        params: usize,
        indices: usize,
        ctors: Vec<Name>,
        all: Vec<Name>,
        nested: usize,
        recursive: bool,
        reflexive: bool,
        unsafe_: bool,
    },
    Constructor {
        induct: Name,
        params: usize,
        fields: usize,
        unsafe_: bool,
    },
}
#[derive(Clone, Debug)]
pub struct Decl {
    pub name: Name,
    pub params: Vec<Name>,
    pub ty: Expr,
    pub kind: Kind,
    pub unsafe_: bool,
    pub partial: bool,
    pub(crate) identity: Option<Arc<Identity>>,
}
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum NameKey {
    Root,
    Str(Name, Arc<str>),
    Num(Name, BigUint),
}
/// Compact per-name metadata cached on checking snapshots for O(1) class,
/// delta-rank, and structure queries without hashing or dereferencing `Arc<Decl>`.
#[derive(Clone, Copy, Default)]
pub(crate) struct DeclMeta {
    /// 0=Opaque, 1=Definition, 2=Recursor, 3=Constructor, 4=Inductive,
    /// 5=QuotLift, 6=QuotInd, 7=QuotMk.
    pub(crate) class: u8,
    /// bit 0: declared; bit 1: nonrec_structure; bits 2..4: hints kind (0=opaque, 1=regular, 2=abbrev).
    pub(crate) flags: u8,
    pub(crate) height: u32,
}

/// Snapshot-bound dense declaration and metadata tables.
/// Holds `Arc` clones of the snapshotted `decls` and `name_map` so neither map
/// can be mutated in place while the cache is live; any mutation replaces the
/// `Arc` and invalidates `checking_cache()` via `Arc::ptr_eq`.
pub(crate) struct CheckingCache {
    decls: Arc<Map<Name, Arc<Decl>>>,
    name_map: Arc<Map<Arc<str>, Name>>,
    pub(crate) known: crate::nbe::Known,
    pub(crate) dense_decls: Option<Vec<Option<Arc<Decl>>>>,
    pub(crate) decl_meta: Option<Vec<DeclMeta>>,
    /// `Environment::known_position`.
    pub(crate) known_position: u32,
}

thread_local! {
    /// The position of the declaration this thread's check job checks (`u32::MAX` outside a job).
    static CUTOFF: std::cell::Cell<u32> = const { std::cell::Cell::new(u32::MAX) };
}

/// `f` with declaration lookups cut off after position `cutoff`, as a check job sees its environment
/// (`ideas/kernel-entry-points.md`, change 7).
pub(crate) fn cutoff() -> u32 {
    CUTOFF.get()
}

/// `f` with declaration lookups cut off after position `cutoff`.
pub(crate) fn with_cutoff<T>(cutoff: u32, f: impl FnOnce() -> T) -> T {
    struct Restore(u32);
    impl Drop for Restore {
        fn drop(&mut self) { CUTOFF.set(self.0) }
    }
    let _restore = Restore(CUTOFF.replace(cutoff));
    f()
}

const POSITION_CHUNK_BITS: u32 = 16;

/// Each declaration's installation position, by name: 0 for a name no installation of this input gave one (a
/// declaration of a loaded base), otherwise distinct, increasing, never reused (a rollback leaves the counter where it
/// is). The checking snapshots of an input share the table while its parser installs more.
pub(crate) struct Positions {
    chunks: Box<[std::sync::OnceLock<Box<[std::sync::atomic::AtomicU32]>>]>,
}

impl Default for Positions {
    fn default() -> Self {
        Self { chunks: (0..1usize << (32 - POSITION_CHUNK_BITS)).map(|_| std::sync::OnceLock::new()).collect() }
    }
}

impl Positions {
    #[inline(always)]
    fn get(&self, n: Name) -> u32 {
        let chunk = (n >> POSITION_CHUNK_BITS) as usize;
        let slot = (n & ((1 << POSITION_CHUNK_BITS) - 1)) as usize;
        self.chunks[chunk].get().map_or(0, |c| c[slot].load(std::sync::atomic::Ordering::Relaxed))
    }
    fn set(&self, n: Name, p: u32) {
        let chunk = (n >> POSITION_CHUNK_BITS) as usize;
        let slot = (n & ((1 << POSITION_CHUNK_BITS) - 1)) as usize;
        let c = self.chunks[chunk].get_or_init(|| (0..1usize << POSITION_CHUNK_BITS).map(|_| std::sync::atomic::AtomicU32::new(0)).collect());
        c[slot].store(p, std::sync::atomic::Ordering::Relaxed);
    }
}

#[derive(Default)]
pub struct Environment {
    pub(crate) positions: Arc<Positions>,
    /// The last position an installation gave.
    pub(crate) last_position: u32,
    pub decls: Arc<Map<Name, Arc<Decl>>>,
    pub names: crate::arena::Arena<Arc<str>>,
    pub name_map: Arc<Map<Arc<str>, Name>>,
    pub(crate) name_keys: crate::arena::Arena<NameKey>,
    pub(crate) name_intern: Map<NameKey, Name>,
    pub(crate) checking_cache: Option<Arc<CheckingCache>>,
}
impl Environment {
    #[inline(always)]
    pub(crate) fn checking_cache(&self) -> Option<&CheckingCache> {
        let cache = self.checking_cache.as_deref()?;
        if Arc::ptr_eq(&self.decls, &cache.decls) && Arc::ptr_eq(&self.name_map, &cache.name_map) {
            Some(cache)
        } else {
            None
        }
    }
    pub(crate) fn begin_transaction(&mut self) -> crate::check::Result<usize> {
        self.checking_cache = None;
        if Arc::strong_count(&self.decls) != 1 || Arc::strong_count(&self.name_map) != 1 {
            return Err("checkpoint requires exclusive environment maps".into());
        }
        assert!(
            self.names.freeze() && self.name_keys.freeze(),
            "cannot freeze names"
        );
        Arc::get_mut(&mut self.decls).unwrap().begin();
        Arc::get_mut(&mut self.name_map).unwrap().begin();
        self.name_intern.begin();
        Ok(self.names.len())
    }
    pub(crate) fn commit_transaction(&mut self) {
        Arc::get_mut(&mut self.decls)
            .expect("shared transaction environment")
            .commit();
        Arc::get_mut(&mut self.name_map)
            .expect("shared transaction names")
            .commit();
        self.name_intern.commit();
    }
    pub(crate) fn rollback_transaction(&mut self, names: usize) {
        self.checking_cache = None;
        Arc::get_mut(&mut self.decls)
            .expect("shared transaction environment")
            .rollback();
        Arc::get_mut(&mut self.name_map)
            .expect("shared transaction names")
            .rollback();
        self.name_intern.rollback();
        assert!(
            self.names.freeze() && self.name_keys.freeze(),
            "cannot freeze names"
        );
        assert!(
            self.names.truncate(names) && self.name_keys.truncate(names),
            "cannot rewind names"
        );
    }
    pub fn new() -> Self {
        let mut e = Self::default();
        e.names.push(Arc::from(""));
        e.name_keys.push(NameKey::Root);
        e.name_intern.insert(NameKey::Root, 0);
        copy_on_write(&mut e.name_map).insert(Arc::from(""), 0);
        e
    }
    /// Pre-size name and declaration tables for a fresh export of `nodes` expressions.
    pub(crate) fn reserve_for_export(&mut self, nodes: usize) {
        if self.names.len() > 1 || self.decls.len() > 0 {
            return;
        }
        let names_est = (nodes / 64).max(64);
        let decls_est = (nodes / 128).max(64);
        self.names.reserve(names_est);
        self.name_keys.reserve(names_est);
        self.name_intern.reserve(names_est);
        copy_on_write(&mut self.name_map).reserve(names_est);
        copy_on_write(&mut self.decls).reserve(decls_est);
    }

    /// Immutable checker view. Structural name records are shared through
    /// the same append-only arena as expressions. Only the parser interns names.
    pub fn snapshot_for_checking(&mut self) -> Self {
        assert!(self.names.freeze(), "cannot freeze displayed names");
        assert!(self.name_keys.freeze(), "cannot freeze structural names");
        let known = crate::nbe::Known::new(self);
        let (dense_decls, decl_meta) = if self.decls.is_local_only() {
            let n_names = self.names.len();
            let mut dense = vec![None; n_names];
            let mut meta = vec![DeclMeta::default(); n_names];
            for (&name, decl) in self.decls.iter() {
                let idx = name as usize;
                if idx < n_names {
                    let (class, flags, height) = match &decl.kind {
                        Kind::Definition { hints, .. } => match *hints {
                            Hints::Abbrev => (1, 1 | (2 << 2), 0),
                            Hints::Opaque => (1, 1, 0),
                            Hints::Regular(h) => (1, 1 | (1 << 2), h),
                        },
                        Kind::Recursor { .. } => (2, 1, 0),
                        Kind::Constructor { .. } => (3, 1, 0),
                        Kind::Inductive {
                            indices: 0,
                            ctors,
                            recursive: false,
                            ..
                        } if ctors.len() == 1 => (4, 1 | 2, 0),
                        Kind::Inductive { .. } => (4, 1, 0),
                        Kind::Quot(kind) => match kind.as_str() {
                            "lift" => (5, 1, 0),
                            "ind" => (6, 1, 0),
                            "ctor" => (7, 1, 0),
                            _ => (0, 1, 0),
                        },
                        _ => (0, 1, 0),
                    };
                    meta[idx] = DeclMeta {
                        class,
                        flags,
                        height,
                    };
                    dense[idx] = Some(Arc::clone(decl));
                }
            }
            (Some(dense), Some(meta))
        } else {
            (None, None)
        };
        let decls = Arc::clone(&self.decls);
        let name_map = Arc::clone(&self.name_map);
        let known_position = self.known_latest();
        let checking_cache = Some(Arc::new(CheckingCache {
            decls: Arc::clone(&decls),
            name_map: Arc::clone(&name_map),
            known,
            dense_decls,
            decl_meta,
            known_position,
        }));
        Self {
            positions: Arc::clone(&self.positions),
            last_position: self.last_position,
            decls,
            names: self.names.fork(),
            name_map,
            name_keys: self.name_keys.fork(),
            name_intern: Map::default(),
            checking_cache,
        }
    }
    pub fn name(&mut self, s: &str) -> Name {
        if let Some(&n) = self.name_map.get(s) {
            return n;
        }
        let bytes = s.as_bytes();
        let mut n = 0;
        let mut start = 0;
        let mut i = 0;
        while i <= bytes.len() {
            if i == bytes.len() || bytes[i] == b'.' {
                if i > start {
                    n = self.str_name(n, &s[start..i]);
                }
                start = i + 1;
            }
            i += 1;
        }
        n
    }
    pub fn str_name(&mut self, pre: Name, part: &str) -> Name {
        self.intern_name(NameKey::Str(pre, part.into()))
    }
    pub fn num_name(&mut self, pre: Name, num: BigUint) -> Name {
        self.intern_name(NameKey::Num(pre, num))
    }
    /// The structural form of `n`: its prefix and last component.
    pub fn name_key(&self, n: Name) -> &NameKey {
        &self.name_keys[n as usize]
    }
    fn intern_name(&mut self, key: NameKey) -> Name {
        let n = Name::try_from(self.names.len()).expect("name arena exhausted its index type");
        let entry = match self.name_intern.entry(key) {
            crate::storage::Entry::Occupied(found) => return found,
            crate::storage::Entry::Vacant(entry) => entry,
        };
        let (key, entry) = entry.with_key();
        let (pre, part) = match &key {
            NameKey::Root => return 0,
            NameKey::Str(pre, part) => (
                *pre,
                if needs_escape(part) {
                    let mut text = String::new();
                    text.push_str("«");
                    text.push_str(part);
                    text.push_str("»");
                    Arc::<str>::from(text)
                } else {
                    part.clone()
                },
            ),
            NameKey::Num(pre, i) => {
                let mut text = String::from("#");
                push_big_decimal(&mut text, i);
                (*pre, Arc::<str>::from(text))
            }
        };
        let display: Arc<str> = if pre == 0 {
            part
        } else {
            let prefix = &self.names[pre as usize];
            let mut text = String::with_capacity(prefix.len() + 1 + part.len());
            text.push_str(prefix);
            text.push('.');
            text.push_str(&part);
            text.into()
        };
        entry.insert(n);
        self.name_keys.push(key);
        self.names.push(display.clone());
        self.checking_cache = None;
        copy_on_write(&mut self.name_map).insert(display, n);
        n
    }
    pub fn replace_prefix(&mut self, n: Name, old: Name, new: Name) -> Option<Name> {
        if n == old {
            return Some(new);
        }
        match self.name_keys[n as usize].clone() {
            NameKey::Root => None,
            NameKey::Str(pre, s) => {
                let pre = self.replace_prefix(pre, old, new)?;
                Some(self.str_name(pre, &s))
            }
            NameKey::Num(pre, i) => {
                let pre = self.replace_prefix(pre, old, new)?;
                Some(self.num_name(pre, i))
            }
        }
    }
    /// Lean's `Name.appendAfter` extends the base of a macro-scoped name.
    pub fn append_after(&mut self, n: Name, suffix: &str) -> Name {
        let mut tail = n;
        while let NameKey::Num(pre, _) = self.name_key(tail) {
            tail = *pre;
        }
        let mut base = n;
        if let NameKey::Str(pre, s) = self.name_key(tail)
            && s.as_ref() == "_hyg"
        {
            let mut p = *pre;
            loop {
                match self.name_key(p) {
                    NameKey::Str(pre, s) if s.as_ref() == "_@" => {
                        base = *pre;
                        break;
                    }
                    NameKey::Str(pre, _) | NameKey::Num(pre, _) => p = *pre,
                    NameKey::Root => break,
                }
            }
        }
        let out = match self.name_key(base).clone() {
            NameKey::Str(pre, s) => {
                let mut text = String::with_capacity(s.len() + suffix.len());
                text.push_str(&s);
                text.push_str(suffix);
                self.str_name(pre, &text)
            }
            _ => self.str_name(base, suffix),
        };
        if base == n || tail == n {
            return out;
        }
        self.replace_prefix(n, base, out).expect("macro scope prefix")
    }
    /// The installed family whose block generates a recursor named `n`: `I` for `I.rec`, and for `I.rec_k` the
    /// block's first family `I` when `k` is at most its number of nested auxiliaries. The name belongs to that
    /// block's package also when an export omits the recursor, so [`Environment::taken`] counts it.
    pub(crate) fn recursor_family(&self, n: Name) -> Option<Name> {
        let NameKey::Str(family, part) = &self.name_keys[n as usize] else {
            return None;
        };
        let slot = match part.strip_prefix("rec")? {
            "" => 0,
            k => {
                let k = k.strip_prefix('_')?;
                if k.starts_with('0') || !k.bytes().all(|b| b.is_ascii_digit()) {
                    return None;
                }
                k.parse::<usize>().ok()?
            }
        };
        let Kind::Inductive { all, nested, .. } = &self.decls.get(family)?.kind else {
            return None;
        };
        (slot == 0 || (all.first() == Some(family) && slot <= *nested)).then_some(*family)
    }
    /// Whether a fresh declaration cannot have name `n`: a declaration has it, or it is a generated recursor name
    /// of an installed block ([`Environment::recursor_family`]).
    pub(crate) fn taken(&self, n: Name) -> bool {
        self.decls.contains_key(&n) || self.recursor_family(n).is_some()
    }
    pub fn has_root(&self, mut n: Name, root: &str) -> bool {
        loop {
            match &self.name_keys[n as usize] {
                NameKey::Str(0, s) => return s.as_ref() == root,
                NameKey::Str(pre, _) | NameKey::Num(pre, _) => n = *pre,
                NameKey::Root => return false,
            }
        }
    }
    pub fn same_name(&self, n: Name, other: &Self, m: Name) -> bool {
        match (&self.name_keys[n as usize], &other.name_keys[m as usize]) {
            (NameKey::Root, NameKey::Root) => true,
            (NameKey::Str(p, a), NameKey::Str(q, b)) => a == b && self.same_name(*p, other, *q),
            (NameKey::Num(p, a), NameKey::Num(q, b)) => a == b && self.same_name(*p, other, *q),
            _ => false,
        }
    }
    /// Whether the running check job may see declaration `n`: it was installed at or before the job's own
    /// position. Outside a job every declaration is seen.
    #[inline(always)]
    pub(crate) fn visible(&self, n: Name) -> bool {
        let cutoff = CUTOFF.get();
        cutoff == u32::MAX || self.positions.get(n) <= cutoff
    }
    /// The installation position of declaration `n`.
    pub(crate) fn position(&self, n: Name) -> u32 {
        self.positions.get(n)
    }
    /// Give the members `names` of one mutual block the first member's position, so that checking any member sees
    /// the whole block.
    pub(crate) fn share_position(&mut self, names: &[Name]) {
        let Some(&first) = names.first() else { return };
        let p = self.positions.get(first);
        for &n in &names[1..] {
            self.positions.set(n, p);
        }
    }
    /// The latest position of the builtins' declarations (`nbe::Known`): a job positioned earlier does not see all
    /// of them.
    pub(crate) fn known_position(&self) -> u32 {
        self.checking_cache().map_or_else(|| self.known_latest(), |c| c.known_position)
    }
    fn known_latest(&self) -> u32 {
        crate::nbe::Known::TEXTS.iter().filter_map(|t| self.name_map.get(*t)).filter(|n| self.decls.contains_key(n))
            .map(|&n| self.positions.get(n)).max().unwrap_or(0)
    }
    #[inline(always)]
    pub fn get(&self, n: Name) -> crate::check::Result<&Decl> {
        if !self.visible(n) {
            return Err(self.unknown_constant(n));
        }
        if let Some(dense) = self.checking_cache().and_then(|c| c.dense_decls.as_deref()) {
            return dense
                .get(n as usize)
                .and_then(|d| d.as_deref())
                .ok_or_else(|| self.unknown_constant(n));
        }
        self.decls
            .get(&n)
            .map(Arc::as_ref)
            .ok_or_else(|| self.unknown_constant(n))
    }
    #[inline(always)]
    pub(crate) fn contains_decl(&self, n: Name) -> bool {
        if !self.visible(n) {
            return false;
        }
        if let Some(meta) = self.checking_cache().and_then(|c| c.decl_meta.as_deref()) {
            return meta.get(n as usize).is_some_and(|m| m.flags & 1 != 0);
        }
        self.decls.contains_key(&n)
    }
    pub(crate) fn unknown_constant(&self, n: Name) -> crate::error::Error {
        let message = match self.names.try_get(n as usize) {
            Some(name) => format!("unknown constant {name}"),
            None => format!("unknown constant handle {n}"),
        };
        crate::error::Error::structured(crate::error::KernelException::UnknownConstant { name: n }, message)
    }
    pub fn insert(&mut self, d: Decl) -> crate::check::Result<()> {
        self.insert_arc(Arc::new(d))
    }
    pub(crate) fn insert_arc(&mut self, d: Arc<Decl>) -> crate::check::Result<()> {
        if d.name == 0 {
            return Err("a declaration cannot have the anonymous name".into());
        }
        if self.decls.contains_key(&d.name) {
            return Err(crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: d.name }, format!("duplicate declaration {}", self.names[d.name as usize])));
        }
        self.checking_cache = None;
        self.last_position = self.last_position.checked_add(1).ok_or("declaration positions exhausted")?;
        self.positions.set(d.name, self.last_position);
        copy_on_write(&mut self.decls).insert(d.name, d);
        Ok(())
    }
    /// Release the ingest-only name interning table once no more names will be
    /// interned into this environment (used by one-shot CLI checking before workers start).
    pub(crate) fn drop_intern_for_checking(&mut self) {
        self.name_intern = Map::default();
    }
    pub(crate) fn replace_view_declaration(&mut self, d: Arc<Decl>) {
        self.checking_cache = None;
        Arc::get_mut(&mut self.decls).expect("shared module environment").insert(d.name, d);
    }
}

/// Append the canonical decimal digits of a 64-bit unsigned integer.
pub fn push_decimal(text: &mut String, n: u64) {
    if n >= 10 {
        push_decimal(text, n / 10);
    }
    push_digit(text, (n % 10) as usize);
}

/// Append the canonical decimal digits of an arbitrary-size name component.
fn push_big_decimal(text: &mut String, n: &BigUint) {
    if let Some(small) = n.to_u64() {
        push_decimal(text, small);
        return;
    }
    let mut n = n.clone();
    let mut digits = Vec::new();
    let ten = BigUint::from(10u32);
    while n >= ten {
        let digit = (n.clone() % ten.clone()).to_u32().unwrap() as u8;
        digits.push(digit);
        n = n / ten.clone();
    }
    push_digit(text, n.to_u32().unwrap() as usize);
    push_reversed_digits(text, digits);
}

fn push_reversed_digits(text: &mut String, digits: Vec<u8>) {
    for digit in digits.into_iter().rev() {
        push_digit(text, digit as usize);
    }
}

fn push_digit(text: &mut String, digit: usize) {
    text.push_str(&"0123456789"[digit..digit + 1]);
}

/// Whether a name component is displayed between « and »: when it is empty,
/// starts with `#`, or contains `.`, `«` or `»`. UTF-8 encodes « as C2 AB and
/// » as C2 BB, and C2 starts a character wherever it occurs.
fn needs_escape(part: &str) -> bool {
    let b = part.as_bytes();
    if b.is_empty() || b[0] == b'#' {
        return true;
    }
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'.'
            || (b[i] == 0xC2 && i + 1 < b.len() && (b[i + 1] == 0xAB || b[i + 1] == 0xBB))
        {
            return true;
        }
        i += 1;
    }
    false
}

/// Copy-on-write access to shared contents.
pub fn copy_on_write<T: Clone>(shared: &mut Arc<T>) -> &mut T {
    if Arc::get_mut(shared).is_none() {
        *shared = Arc::new((**shared).clone());
    }
    match Arc::get_mut(shared) {
        Some(value) => value,
        None => panic!("copy-on-write contents must be uniquely owned"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn declarations_cannot_have_the_anonymous_name() {
        let mut env = Environment::new();
        let error = env
            .insert(Decl {
                name: 0,
                params: Vec::new(),
                ty: 0,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap_err();
        assert!(error.to_string().contains("anonymous name"), "{error}");
    }
    #[test]
    fn checking_snapshots_share_maps_until_a_writer_needs_them() {
        let mut env = Environment::new();
        let first = env.name("first");
        env.insert(Decl {
            name: first,
            params: Vec::new(),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let snapshot = env.snapshot_for_checking();
        assert!(Arc::ptr_eq(&env.decls, &snapshot.decls));
        assert!(Arc::ptr_eq(&env.name_map, &snapshot.name_map));
        let second = env.name("second");
        env.insert(Decl {
            name: second,
            params: Vec::new(),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        assert!(!Arc::ptr_eq(&env.decls, &snapshot.decls));
        assert!(!Arc::ptr_eq(&env.name_map, &snapshot.name_map));
        assert!(snapshot.decls.get(&second).is_none());
        assert!(snapshot.name_map.get("second").is_none());
        drop(snapshot);
        let decls = Arc::as_ptr(&env.decls);
        let names = Arc::as_ptr(&env.name_map);
        let third = env.name("third");
        env.insert(Decl {
            name: third,
            params: Vec::new(),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        assert_eq!(Arc::as_ptr(&env.decls), decls);
        assert_eq!(Arc::as_ptr(&env.name_map), names);
    }
    #[test]
    fn decimal_name_components_preserve_display_and_lookup() {
        let mut env = Environment::new();
        let prefix = env.name("prefix");
        for n in [0, 1, 9, 10, 99, 100, u64::MAX] {
            let mut text = String::from("suffix");
            push_decimal(&mut text, n);
            assert_eq!(text, format!("suffix{n}"));
        }
        for digits in [
            "0",
            "9",
            "10",
            "18446744073709551615",
            "18446744073709551616",
            "12345678901234567890123456789012345678901234567890",
        ] {
            let number = BigUint::parse_bytes(digits.as_bytes(), 10).unwrap();
            let name = env.num_name(prefix, number);
            let display = format!("prefix.#{digits}");
            assert_eq!(env.names[name as usize].as_ref(), display);
            assert_eq!(env.name_map.get(display.as_str()), Some(&name));
        }
        for component in ["", "#0", "a.b", "«x»", "α"] {
            let name = env.str_name(prefix, component);
            let display = if needs_escape(component) {
                format!("prefix.«{component}»")
            } else {
                format!("prefix.{component}")
            };
            assert_eq!(env.names[name as usize].as_ref(), display);
            let appended = env.append_after(name, "42");
            assert_eq!(appended, env.str_name(prefix, &format!("{component}42")));
        }
    }
    #[test]
    fn append_after_preserves_macro_scope_components() {
        let mut env = Environment::new();
        let field = env.name("a");
        let hypothesis = env.name("a_ih");
        let scoped = |env: &mut Environment, base| {
            let at = env.str_name(base, "_@");
            let imported = env.str_name(at, "Imported");
            let imported = env.num_name(imported, 42u8.into());
            let context = env.str_name(imported, "_internal");
            let marker = env.str_name(context, "_hyg");
            env.num_name(marker, 0u8.into())
        };
        let name = scoped(&mut env, field);
        let expected = scoped(&mut env, hypothesis);
        assert_eq!(env.append_after(name, "_ih"), expected);
        let ordinary = env.name("a._@.field");
        let ordinary_expected = env.name("a._@.field_ih");
        assert_eq!(env.append_after(ordinary, "_ih"), ordinary_expected);
    }
    #[test]
    fn immutable_name_snapshots_preserve_structural_identity() {
        let mut env = Environment::new();
        let a = env.name("a");
        let text = env.str_name(a, "#0");
        let numeric = env.num_name(a, 0u8.into());
        let snapshot = env.snapshot_for_checking();
        let _new = env.name("later.added");
        assert!(snapshot.same_name(text, &env, text));
        assert!(snapshot.same_name(numeric, &env, numeric));
        assert!(!snapshot.same_name(text, &env, numeric));
        assert_eq!(snapshot.names.len(), 4);
        drop(snapshot);
        let snapshot = env.snapshot_for_checking();
        assert_eq!(
            snapshot.name_map.get("later.added"),
            env.name_map.get("later.added")
        );
    }
    #[test]
    fn name_components_are_distinct() {
        let mut e = Environment::new();
        let flat = e.str_name(0, "a.b");
        let path = e.name("a.b");
        assert_ne!(flat, path);
        let a = e.name("a");
        let number = e.num_name(a, 0u8.into());
        let text = e.str_name(a, "#0");
        assert_ne!(number, text);
        assert_eq!(path, e.str_name(a, "b"));
    }
    #[test]
    fn snapshot_cache_invalidates_when_decls_are_mutated() {
        let mut env = Environment::new();
        let a = env.name("A");
        let b = env.name("B");
        env.insert(Decl {
            name: a,
            params: vec![],
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let mut snap = env.snapshot_for_checking();
        assert!(snap.checking_cache().is_some());
        assert!(snap.contains_decl(a) && !snap.contains_decl(b));
        // Direct mutation through `pub decls` invalidates the snapshot cache.
        snap.decls = Arc::new(Map::default());
        assert!(snap.checking_cache().is_none());
        assert!(!snap.contains_decl(a) && snap.get(a).is_err());
        // `insert` on a snapshot invalidates the snapshot cache too.
        let mut snap2 = env.snapshot_for_checking();
        snap2
            .insert(Decl {
                name: b,
                params: vec![],
                ty: 0,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        assert!(snap2.checking_cache().is_none());
        assert!(snap2.contains_decl(a) && snap2.contains_decl(b));
        drop((snap, snap2));

        // `replace_view_declaration` inside a transaction and rollback keep snapshots consistent.
        let cp = env.begin_transaction().unwrap();
        let replaced = Arc::new(Decl {
            name: a,
            params: vec![],
            ty: 0,
            kind: Kind::Opaque,
            unsafe_: true,
            partial: false,
            identity: None,
        });
        env.replace_view_declaration(replaced);
        let snap_tx = env.snapshot_for_checking();
        assert!(snap_tx.get(a).unwrap().unsafe_);
        assert!(matches!(snap_tx.get(a).unwrap().kind, Kind::Opaque));
        drop(snap_tx);
        env.rollback_transaction(cp);
        let snap_rb = env.snapshot_for_checking();
        assert!(!snap_rb.get(a).unwrap().unsafe_);
        assert!(matches!(snap_rb.get(a).unwrap().kind, Kind::Axiom));
    }
}

impl StableHash for NameKey {
    fn stable_hash(&self) -> u32 {
        let mut h = match self {
            Self::Root => return 0,
            Self::Str(pre, _) => mix(1, *pre as u64),
            Self::Num(pre, _) => mix(2, *pre as u64),
        };
        match self {
            Self::Str(_, s) => {
                for &b in s.as_bytes() {
                    h = mix(h, b as u64);
                }
            }
            Self::Num(_, n) => {
                for word in n.to_u32_digits() {
                    h = mix(h, word as u64);
                }
            }
            Self::Root => unreachable!(),
        }
        (h >> 32) as u32
    }
}
