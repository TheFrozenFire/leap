//! A diagnostic bookmarks the native metavariable trail. When rollback discards the part
//! a live bookmark refers to, the bookmarks share the writes that undo removed.
use super::{Delayed, MKind, MVarDecl, Meta, Undo};
use crate::{expr::Expr, level::Level, name::Name};
use rustc_hash::FxHashMap;
use std::{cell::OnceCell, fmt, hash::{Hash, Hasher}, rc::{Rc, Weak}};

#[derive(Clone)]
pub(crate) struct Version(Rc<Bookmark>);

impl PartialEq for Version {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Version {}

impl Hash for Version {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Rc::as_ptr(&self.0).hash(state);
    }
}

impl fmt::Debug for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Version").field(&self.0.trail).finish()
    }
}

struct Bookmark {
    trail: usize,
    branch: OnceCell<Branch>,
}

struct Branch {
    ancestor: Version,
    writes: Rc<[Change]>,
    start: usize,
}

#[derive(Default)]
pub(super) struct Versions(Vec<(usize, Weak<Bookmark>)>);

impl Versions {
    pub(super) fn capture(&mut self, trail: usize) -> Version {
        while let Some((position, bookmark)) = self.0.last() {
            if let Some(bookmark) = bookmark.upgrade() {
                if *position == trail { return Version(bookmark); }
                break;
            }
            self.0.pop();
        }
        let bookmark = Rc::new(Bookmark { trail, branch: OnceCell::new() });
        self.0.push((trail, Rc::downgrade(&bookmark)));
        Version(bookmark)
    }

    pub(super) fn rollback(&mut self, trail: usize) -> Option<Rollback> {
        let mut bookmarks = Vec::new();
        while self.0.last().is_some_and(|(position, _)| *position > trail) {
            if let Some(bookmark) = self.0.pop().unwrap().1.upgrade() {
                bookmarks.push(bookmark);
            }
        }
        bookmarks.reverse();
        (!bookmarks.is_empty()).then(|| Rollback { bookmarks, sealed: Vec::new(), writes: Vec::new() })
    }
}

pub(super) struct Rollback {
    bookmarks: Vec<Rc<Bookmark>>,
    sealed: Vec<(Rc<Bookmark>, usize)>,
    writes: Vec<Change>,
}

impl Rollback {
    pub(super) fn record(&mut self, m: &Meta, undo: &Undo) {
        if self.bookmarks.last().is_some_and(|b| b.trail == m.trail.len() + 1) {
            self.sealed.push((self.bookmarks.pop().unwrap(), self.writes.len()));
        }
        if !self.sealed.is_empty() && let Some(value) = Change::after(m, undo) {
            self.writes.push(value);
        }
    }

    pub(super) fn finish(self, versions: &mut Versions, trail: usize) {
        if self.sealed.is_empty() { return; }
        let ancestor = versions.capture(trail);
        let writes: Rc<[Change]> = self.writes.into();
        for (bookmark, start) in self.sealed {
            let branch = Branch { ancestor: ancestor.clone(), writes: writes.clone(), start };
            assert!(bookmark.branch.set(branch).is_ok(), "a live version is sealed once");
        }
    }
}

impl Version {
    pub(super) fn trail_position(&self) -> usize {
        self.0.trail
    }

    pub(super) fn bindings(&self, m: &Meta) -> Bindings {
        let mut cursor = self;
        let mut branches = Vec::new();
        while let Some(branch) = cursor.0.branch.get() {
            branches.push(branch);
            cursor = &branch.ancestor;
        }
        let mut bindings = Bindings::default();
        for undo in m.trail[cursor.0.trail..].iter().rev() {
            if let Some(value) = Change::before(undo) {
                bindings.apply(m, &value);
            }
        }
        for branch in branches.into_iter().rev() {
            for value in branch.writes[branch.start..].iter().rev() {
                bindings.apply(m, value);
            }
        }
        bindings
    }

    pub(super) fn indexed<'a>(&'a self, m: &Meta, history: &'a mut History) -> Indexed<'a> {
        let mut cursor = self;
        let mut branches = smallvec::SmallVec::new();
        while let Some(branch) = cursor.0.branch.get() {
            history.branches.entry(branch.writes.as_ptr()).or_insert_with(|| {
                let mut index = Index::default();
                for (pos, write) in branch.writes.iter().enumerate().rev() {
                    index.add(write.variable(), pos);
                }
                (branch.writes.clone(), index)
            });
            branches.push(branch);
            cursor = &branch.ancestor;
        }
        let from = cursor.0.trail;
        if history.revision != m.assignment_revision() || history.end != m.trail.len() {
            history.revision = m.assignment_revision();
            history.end = m.trail.len();
            history.floor = history.end;
            history.live.0.clear();
        }
        for pos in (from..history.floor).rev() {
            if let Some(var) = undo_variable(&m.trail[pos]) {
                history.live.add(var, pos);
            }
        }
        history.floor = history.floor.min(from);
        Indexed { from, branches, history }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Variable {
    Expr(u32),
    Level(u32),
}

fn undo_variable(undo: &Undo) -> Option<Variable> {
    Some(match *undo {
        Undo::Assign(i) | Undo::SetAssignment(i, _) | Undo::Reassign(i, _)
        | Undo::Delayed(i, _) | Undo::Kind(i, _) | Undo::UserName(i, _) | Undo::Redeclare(i, _) => Variable::Expr(i),
        Undo::LAssign(i, _) | Undo::LReassign(i, _) | Undo::LRedeclare(i, _) => Variable::Level(i),
        Undo::Zeta(..) => return None,
    })
}

#[derive(Default)]
struct Index(FxHashMap<Variable, smallvec::SmallVec<[usize; 2]>>);

impl Index {
    fn add(&mut self, variable: Variable, pos: usize) {
        self.0.entry(variable).or_default().push(pos);
    }

    fn writes(&self, variable: Variable, from: usize) -> impl Iterator<Item = usize> {
        self.0.get(&variable).into_iter().flatten().copied().take_while(move |&pos| pos >= from)
    }
}

/// Only the writes reached by a reader's versions are indexed, once for all its projections. A projection
/// visits the writes of its reachable variables, without scanning unrelated undo entries at each node.
pub(crate) struct History {
    live: Index,
    revision: u64,
    end: usize,
    floor: usize,
    branches: FxHashMap<*const Change, (Rc<[Change]>, Index)>,
}

impl Default for History {
    fn default() -> Self {
        Self { live: Index::default(), revision: u64::MAX, end: 0, floor: 0, branches: FxHashMap::default() }
    }
}

pub(super) struct Indexed<'a> {
    from: usize,
    branches: smallvec::SmallVec<[&'a Branch; 4]>,
    history: &'a History,
}

impl Indexed<'_> {
    fn changes<'a>(&'a self, m: &'a Meta, variable: Variable) -> impl Iterator<Item = Change> + 'a {
        let live = self.history.live.writes(variable, self.from).filter_map(|pos| Change::before(&m.trail[pos]));
        let branches = self.branches.iter().rev().flat_map(move |branch| {
            let (_, index) = &self.history.branches[&branch.writes.as_ptr()];
            index.writes(variable, branch.start).map(|pos| branch.writes[pos].clone())
        });
        live.chain(branches)
    }

    pub(super) fn expr(&self, m: &Meta, id: u32) -> (MVarDecl, Option<Expr>, Option<Delayed>) {
        let mut decl = m.mdecl(id).clone();
        let mut assignment = m.assignment(id);
        let mut delayed = m.dassign.get(&id).cloned();
        for change in self.changes(m, Variable::Expr(id)) {
            match change {
                Change::Assignment(_, value) => assignment = value,
                Change::Delayed(_, value) => delayed = value,
                Change::Kind(_, kind) => decl.kind = kind,
                Change::UserName(_, name) => decl.user_name = name,
                Change::Decl(_, value) => decl = *value,
                _ => unreachable!("expression metavariable change"),
            }
        }
        (decl, assignment, delayed)
    }

    pub(super) fn assignment(&self, m: &Meta, id: u32) -> Option<Expr> {
        let mut assignment = m.assignment(id);
        for change in self.changes(m, Variable::Expr(id)) {
            if let Change::Assignment(_, value) = change {
                assignment = value;
            }
        }
        assignment
    }

    pub(super) fn level(&self, m: &Meta, id: u32) -> (u32, Option<Level>) {
        let mut depth = m.lmvars[id as usize].depth;
        let mut assignment = m.lassignment(id);
        for change in self.changes(m, Variable::Level(id)) {
            match change {
                Change::LevelAssignment(_, value) => assignment = value,
                Change::LevelDepth(_, value) => depth = value,
                _ => unreachable!("universe metavariable change"),
            }
        }
        (depth, assignment)
    }
}

#[derive(Clone)]
enum Change {
    Assignment(u32, Option<Expr>),
    LevelAssignment(u32, Option<Level>),
    Delayed(u32, Option<Delayed>),
    Kind(u32, MKind),
    UserName(u32, Name),
    Decl(u32, Box<MVarDecl>),
    LevelDepth(u32, u32),
}

impl Change {
    fn variable(&self) -> Variable {
        match *self {
            Self::Assignment(i, _) | Self::Delayed(i, _) | Self::Kind(i, _)
            | Self::UserName(i, _) | Self::Decl(i, _) => Variable::Expr(i),
            Self::LevelAssignment(i, _) | Self::LevelDepth(i, _) => Variable::Level(i),
        }
    }

    fn after(m: &Meta, undo: &Undo) -> Option<Self> {
        Some(match *undo {
            Undo::Assign(i) | Undo::SetAssignment(i, _) | Undo::Reassign(i, _) =>
                Self::Assignment(i, m.assignment(i)),
            Undo::LAssign(i, _) | Undo::LReassign(i, _) =>
                Self::LevelAssignment(i, m.lassignment(i)),
            Undo::Delayed(i, _) => Self::Delayed(i, m.dassign.get(&i).cloned()),
            Undo::Kind(i, _) => Self::Kind(i, m.mdecl(i).kind),
            Undo::UserName(i, _) => Self::UserName(i, m.mdecl(i).user_name),
            Undo::Redeclare(i, _) => Self::Decl(i, Box::new(m.mdecl(i).clone())),
            Undo::LRedeclare(i, _) => Self::LevelDepth(i, m.lmvars[i as usize].depth),
            Undo::Zeta(..) => return None,
        })
    }

    fn before(undo: &Undo) -> Option<Self> {
        Some(match undo {
            &Undo::Assign(i) => Self::Assignment(i, None),
            &Undo::SetAssignment(i, value) | &Undo::Reassign(i, value) =>
                Self::Assignment(i, Some(value)),
            &Undo::LAssign(i, value) => Self::LevelAssignment(i, value),
            &Undo::LReassign(i, value) => Self::LevelAssignment(i, Some(value)),
            Undo::Delayed(i, value) => Self::Delayed(*i, value.as_deref().cloned()),
            &Undo::Kind(i, value) => Self::Kind(i, value),
            &Undo::UserName(i, value) => Self::UserName(i, value),
            Undo::Redeclare(i, value) => Self::Decl(*i, value.clone()),
            &Undo::LRedeclare(i, value) => Self::LevelDepth(i, value),
            Undo::Zeta(..) => return None,
        })
    }
}

#[derive(Default)]
pub(super) struct Bindings {
    pub(super) decls: FxHashMap<u32, MVarDecl>,
    pub(super) assignments: FxHashMap<u32, Option<Expr>>,
    pub(super) delayed: FxHashMap<u32, Option<Delayed>>,
    pub(super) level_assignments: FxHashMap<u32, Option<Level>>,
    pub(super) level_depths: FxHashMap<u32, u32>,
}

impl Bindings {
    fn apply(&mut self, m: &Meta, change: &Change) {
        match *change {
            Change::Assignment(i, value) => { self.assignments.insert(i, value); }
            Change::LevelAssignment(i, value) => { self.level_assignments.insert(i, value); }
            Change::Delayed(i, ref value) => { self.delayed.insert(i, value.clone()); }
            Change::Kind(i, kind) => self.decls.entry(i).or_insert_with(|| m.mdecl(i).clone()).kind = kind,
            Change::UserName(i, name) => self.decls.entry(i).or_insert_with(|| m.mdecl(i).clone()).user_name = name,
            Change::Decl(i, ref decl) => { self.decls.insert(i, (**decl).clone()); }
            Change::LevelDepth(i, depth) => { self.level_depths.insert(i, depth); }
        }
    }
}
