//! The elaborator's names, levels, terms and constants as leap-kernel's, through its typed interface
//! (`leap_kernel::declaration`): interned into a kernel `Input` with its own constructors, so that nothing is written
//! out and read back. Two memos map ours to the kernel's handles: a lasting one for what outlives a declaration
//! (names, and the levels and terms `is_lasting` holds), and the declaration's own, cleared at [`ToKernel::reset`]
//! and at each part of a gate block ([`ToKernel::part`]). The kernel's terms leave out binder names and kinds and
//! `let`'s non-dependence flag; metadata, free and meta variables never reach it. Lasting entries are logged, so
//! that a rollback of the kernel's input to a checkpoint drops the ones made after it, whose handles it voids.
use crate::env::{Const, Hints, Kind, Store};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::name::{Name, Part};
use leap_kernel::declaration::{Constructor, Declaration, Inductive, InductiveBlock, QuotientKind, Safety, Signature};
use leap_kernel::parse::Input;
use leap_kernel::term::{self as kt, Node, Univ};
use rustc_hash::FxHashMap;

/// A lasting memo entry, logged for rollback.
enum Logged {
    Name(Name),
    Level(Level),
    Expr(Expr),
}

#[derive(Default)]
pub struct ToKernel {
    names: FxHashMap<Name, kt::Name>,
    levels: FxHashMap<Level, kt::Level>,
    exprs: FxHashMap<Expr, kt::Expr>,
    local_levels: FxHashMap<Level, kt::Level>,
    local_exprs: FxHashMap<Expr, kt::Expr>,
    log: Vec<Logged>,
    /// Constants declared under another name; while there are any, every term is the declaration's own (a lasting
    /// term may mention a renamed constant).
    rename: FxHashMap<Name, Name>,
}

/// Where a lasting memo stands: [`ToKernel::rollback`] returns to it.
#[derive(Clone, Copy)]
pub struct Checkpoint(usize);

impl ToKernel {
    pub fn new() -> ToKernel {
        ToKernel::default()
    }

    /// Forget the declaration's own terms and levels, and the renames.
    pub fn reset(&mut self) {
        self.local_exprs.clear();
        self.local_levels.clear();
        self.rename.clear();
    }
    /// Start a part of a gate block: its terms are converted afresh.
    pub fn part(&mut self) {
        self.local_exprs.clear();
        self.local_levels.clear();
    }
    /// Declare `from` as `to` from now on. Terms converted before keep their handles.
    pub fn rename(&mut self, from: Name, to: Name) {
        self.rename.insert(from, to);
        self.local_exprs.clear();
    }

    pub fn checkpoint(&self) -> Checkpoint {
        Checkpoint(self.log.len())
    }
    /// Drop what was memoized since `cp`, whose kernel handles a rollback of the input to the matching checkpoint
    /// invalidates, and the declaration's own.
    pub fn rollback(&mut self, cp: Checkpoint) {
        for l in self.log.drain(cp.0..) {
            match l {
                Logged::Name(n) => self.names.remove(&n),
                Logged::Level(l) => self.levels.remove(&l),
                Logged::Expr(e) => self.exprs.remove(&e),
            };
        }
        self.reset();
    }

    pub fn name(&mut self, st: &Store, k: &mut Input, n: Name) -> kt::Name {
        if n == Name::ANON {
            return 0;
        }
        if let Some(&h) = self.names.get(&n) {
            return h;
        }
        let pre = self.name(st, k, st.names.prefix(n));
        let h = match st.names.part(n) {
            Part::Str(s) => k.env.str_name(pre, st.names.sym_str(s)),
            Part::Num(i) => k.env.num_name(pre, i.into()),
        };
        self.names.insert(n, h);
        self.log.push(Logged::Name(n));
        h
    }

    pub fn level(&mut self, st: &Store, k: &mut Input, l: Level) -> kt::Level {
        let lasting = st.lv.is_lasting(l);
        let memo = if lasting { &self.levels } else { &self.local_levels };
        if let Some(&h) = memo.get(&l) {
            return h;
        }
        let u = match st.lv.get(l) {
            LNode::Zero => Univ::Zero,
            LNode::Succ(a) => Univ::Succ(self.level(st, k, a)),
            LNode::Max(a, b) => Univ::Max(self.level(st, k, a), self.level(st, k, b)),
            LNode::IMax(a, b) => Univ::IMax(self.level(st, k, a), self.level(st, k, b)),
            LNode::Param(n) => Univ::Param(self.name(st, k, n)),
            LNode::MVar(_) => panic!("level metavariable in a term for the kernel"),
        };
        let h = k.t.level(u);
        if lasting {
            self.levels.insert(l, h);
            self.log.push(Logged::Level(l));
        } else {
            self.local_levels.insert(l, h);
        }
        h
    }

    fn get(&self, st: &Store, e: Expr) -> Option<kt::Expr> {
        if self.rename.is_empty() && st.ex.is_lasting(e) { self.exprs.get(&e) } else { self.local_exprs.get(&e) }.copied()
    }
    fn put(&mut self, st: &Store, e: Expr, h: kt::Expr) {
        if self.rename.is_empty() && st.ex.is_lasting(e) {
            self.exprs.insert(e, h);
            self.log.push(Logged::Expr(e));
        } else {
            self.local_exprs.insert(e, h);
        }
    }

    pub fn expr(&mut self, st: &Store, k: &mut Input, e: Expr) -> kt::Expr {
        if let Some(h) = self.get(st, e) {
            return h;
        }
        // Children first, iteratively, to bound the native stack.
        let mut stack = vec![(e, false)];
        while let Some((x, done)) = stack.pop() {
            if self.get(st, x).is_some() {
                continue;
            }
            let kids: [Option<Expr>; 3] = match st.get(x) {
                E::App(f, a) => [Some(f), Some(a), None],
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => [Some(t), Some(b), None],
                E::Let(_, t, v, b, _) => [Some(t), Some(v), Some(b)],
                E::Proj(_, _, y) => [Some(y), None, None],
                _ => [None; 3],
            };
            if !done && kids.iter().flatten().any(|&c| self.get(st, c).is_none()) {
                stack.push((x, true));
                stack.extend(kids.iter().flatten().filter(|&&c| self.get(st, c).is_none()).map(|&c| (c, false)));
                continue;
            }
            let at = |me: &Self, c: Expr| me.get(st, c).expect("child converted first");
            let n = match st.get(x) {
                E::BVar(i) => Node::Bound(i),
                E::Sort(l) => Node::Sort(self.level(st, k, l)),
                E::Const(c, us) => {
                    let c = self.name(st, k, self.rename.get(&c).copied().unwrap_or(c));
                    let us: Vec<kt::Level> = st.lv.list_get(us).to_vec().into_iter().map(|l| self.level(st, k, l)).collect();
                    Node::Const(c, kt::universe_args(&us))
                }
                E::App(f, a) => Node::App(at(self, f), at(self, a)),
                E::Lam(_, _, t, b) => Node::Lam(at(self, t), at(self, b)),
                E::Pi(_, _, t, b) => Node::Pi(at(self, t), at(self, b)),
                E::Let(_, t, v, b, _) => Node::Let(at(self, t), at(self, v), at(self, b)),
                E::Proj(s, i, y) => Node::Proj(self.name(st, k, s), i, at(self, y)),
                E::Nat(n) => Node::Nat(std::sync::Arc::new(n.into())),
                E::BigNat(i) => Node::Nat(std::sync::Arc::new(st.ex.bignats[i as usize].clone())),
                E::Str(i) => Node::Str(std::sync::Arc::new(st.ex.strs[i as usize].to_string())),
                E::FVar(_) | E::MVar(_) => panic!("free or meta variable in a term for the kernel"),
                E::MData(..) => panic!("metadata in a term for the kernel"),
            };
            let h = k.t.node(n);
            self.put(st, x, h);
        }
        self.get(st, e).expect("converted")
    }

    fn signature(&mut self, st: &Store, k: &mut Input, c: &Const) -> Signature {
        let name = self.name(st, k, self.rename.get(&c.name).copied().unwrap_or(c.name));
        let params = c.lparams.iter().map(|&p| self.name(st, k, p)).collect();
        Signature { name, params, ty: self.expr(st, k, c.ty) }
    }

    /// Declare the constants `cs` and check them, as one transaction of the kernel's input: all are added, or the
    /// input and the memos are back where they were. An error names the constant whose declaration the kernel
    /// refused.
    pub fn constants(&mut self, st: &Store, k: &mut Input, cs: &[&Const]) -> Result<(), String> {
        let cp = k.checkpoint().map_err(|e| e.to_string())?;
        let memo = self.checkpoint();
        let r = self.declare(st, k, cs).and_then(|()| k.commit_checkpoint(&cp).map_err(|e| e.to_string()));
        if r.is_err() {
            k.rollback(cp).expect("rollback to the checkpoint");
            self.rollback(memo);
        }
        r
    }

    /// Declare the constants `cs` in order: an inductive type with its block (its types and constructors, by name
    /// among `cs`; the kernel makes the recursors), where its first type is. A definition's, theorem's or opaque's
    /// mutual block is not kept and is declared as itself alone.
    fn declare(&mut self, st: &Store, k: &mut Input, cs: &[&Const]) -> Result<(), String> {
        let by_name: FxHashMap<Name, &Const> = cs.iter().map(|c| (c.name, *c)).collect();
        let mut done = rustc_hash::FxHashSet::default();
        for c in cs {
            if !done.insert(c.name) {
                continue;
            }
            let d = match &c.kind {
                Kind::Axiom => Declaration::Axiom { signature: self.signature(st, k, c), unsafe_: c.unsafe_ },
                Kind::Def { value, hints } => {
                    let signature = self.signature(st, k, c);
                    let hints = match hints {
                        Hints::Opaque => leap_kernel::env::Hints::Opaque,
                        Hints::Abbrev => leap_kernel::env::Hints::Abbrev,
                        Hints::Regular(h) => leap_kernel::env::Hints::Regular(*h),
                    };
                    let safety = if c.unsafe_ { Safety::Unsafe } else { Safety::Safe };
                    Declaration::Definition { signature, value: self.expr(st, k, *value), hints, safety }
                }
                Kind::Thm { value } => Declaration::Theorem { signature: self.signature(st, k, c), value: self.expr(st, k, *value) },
                Kind::Opaque { value } => {
                    Declaration::Opaque { signature: self.signature(st, k, c), value: self.expr(st, k, *value), unsafe_: c.unsafe_ }
                }
                Kind::Quot(q) => {
                    let kind = [QuotientKind::Type, QuotientKind::Constructor, QuotientKind::Lift, QuotientKind::Induction][*q as usize];
                    Declaration::Quotient { signature: self.signature(st, k, c), kind }
                }
                Kind::Induct { all, .. } | Kind::Rec { all, .. } => {
                    let mut params = 0;
                    let mut types = Vec::new();
                    for x in all {
                        let t = by_name[x];
                        let Kind::Induct { nparams, nindices, ctors, is_rec, reflexive, nnested, .. } = &t.kind else { unreachable!() };
                        params = *nparams;
                        let constructors = (ctors.iter())
                            .map(|x| {
                                let k_ = by_name[x];
                                let Kind::Ctor { nfields, .. } = k_.kind else { unreachable!() };
                                done.insert(*x);
                                Constructor { signature: self.signature(st, k, k_), fields: nfields, unsafe_: k_.unsafe_ }
                            })
                            .collect();
                        done.insert(*x);
                        types.push(Inductive {
                            signature: self.signature(st, k, t),
                            indices: *nindices,
                            constructors,
                            nested: *nnested,
                            recursive: *is_rec,
                            reflexive: *reflexive,
                            unsafe_: t.unsafe_,
                        });
                    }
                    // The block's recursors are the kernel's.
                    for r in cs.iter().filter(|r| matches!(&r.kind, Kind::Rec { all: a, .. } if a == all)) {
                        done.insert(r.name);
                    }
                    Declaration::Inductive(InductiveBlock { params, types })
                }
                Kind::Ctor { .. } => continue,
            };
            k.declare(d).map_err(|e| format!("{}: {e}", st.names.display(c.name)))?;
        }
        Ok(())
    }
}
