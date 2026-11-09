use super::*;
use std::sync::Arc;

/// An accepted input prefix. A checkpoint belongs to one input and cannot be
/// nested. Close it with `commit_checkpoint` after successful checking, or
/// consume it with `rollback` after failure. Do not retain storage forks or
/// environment snapshots across these operations.
pub struct Checkpoint {
    owner: Arc<()>,
    terms: (usize, usize),
    names: usize,
    dependencies: usize,
    count: usize,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration::{
        Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature,
    };
    use std::num::NonZeroUsize;

    fn input() -> Input {
        Input::new(NonZeroUsize::new(2).unwrap())
    }
    fn definition(name: Name, ty: Expr, value: Expr) -> Declaration {
        Declaration::Definition {
            signature: Signature {
                name,
                params: vec![],
                ty,
            },
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        }
    }

    #[test]
    fn failed_flush_requires_rollback_and_preserves_earlier_handles() {
        let mut i = input();
        let name = i.env.name("D");
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let prefix = (i.t.checkpoint(), i.env.names.len());
        let cp = i.checkpoint().unwrap();
        i.declare(definition(name, prop, prop)).unwrap();
        assert!(i.env.get(name).is_ok(), "queueing installs the candidate");
        assert!(i.flush().is_err());
        assert!(
            i.commit_checkpoint(&cp).is_err(),
            "a second flush cannot accept a failed batch"
        );
        assert!(i.declare(definition(name, ty, prop)).is_err());
        i.env.name("speculative.name");
        i.t.succ(one);
        i.t.app(prop, prop);
        i.rollback(cp).unwrap();
        assert_eq!((i.t.checkpoint(), i.env.names.len()), prefix);
        assert_eq!(i.env.name("D"), name);
        assert_eq!(i.t.succ(0), one);
        assert_eq!(i.t.node(Node::Sort(one)), ty);
        assert_eq!(i.t.node(Node::Sort(0)), prop);
        assert!(i.env.get(name).is_err());
        assert!(i.jobs.is_empty() && i.pending.is_empty() && i.stores.is_empty());
        let cp = i.checkpoint().unwrap();
        i.declare(definition(name, ty, prop)).unwrap();
        i.commit_checkpoint(&cp).unwrap();
        assert_eq!(i.count, 1);
        assert!(i.env.get(name).is_ok());
    }

    #[test]
    fn rollback_removes_partial_inductives_and_generated_recursors() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let names = i.env.names.len();
        let terms = i.t.checkpoint();
        let cp = i.checkpoint().unwrap();
        let n = i.env.name("N");
        let z = i.env.str_name(n, "z");
        let nt = i.t.constant(n, &[]);
        let block = InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: n,
                    params: vec![],
                    ty,
                },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: z,
                        params: vec![],
                        ty: nt,
                    },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        };
        i.declare(Declaration::Inductive(block)).unwrap();
        let bad = i.env.name("Bad");
        let ty = i.t.node(Node::Bound(0));
        i.declare(Declaration::Axiom {
            signature: Signature { name: bad, params: vec![], ty }, unsafe_: false,
        }).unwrap();
        assert!(i.flush().is_err());
        assert!(i.env.get(n).is_ok() && i.env.get(z).is_ok());
        assert!(i.env.get(i.env.name_map["N.rec"]).is_ok());
        i.rollback(cp).unwrap();
        assert_eq!(i.env.names.len(), names);
        assert_eq!(i.t.checkpoint(), terms);
        assert_eq!(i.env.decls.len(), 0);
        assert!(i.env.name_map.get("N").is_none());
    }

    #[test]
    fn rollback_joins_submitted_workers_and_discards_unsent_jobs() {
        let mut i = input();
        let bad = i.t.node(Node::Bound(0));
        let cp = i.checkpoint().unwrap();
        for n in 0..=BATCH {
            let name = i.env.name(&format!("D{n}"));
            i.declare(Declaration::Axiom {
                signature: Signature {
                    name,
                    params: vec![],
                    ty: bad,
                },
                unsafe_: false,
            })
            .unwrap();
        }
        assert!(!i.pending.is_empty() && !i.jobs.is_empty());
        i.rollback(cp).unwrap();
        assert!(i.pending.is_empty() && i.jobs.is_empty());
        assert_eq!(i.env.decls.len(), 0);
        assert_eq!(i.count, 0);
        assert_eq!(i.t.nodes.len(), 1);
    }

    #[test]
    fn rollback_restores_dependency_marks_and_ndjson_indices() {
        let mut i = input();
        let missing = i.env.name("Missing");
        let ty = i.t.constant(missing, &[]);
        let d = i.env.name("D");
        for _ in 0..2 {
            let cp = i.checkpoint().unwrap();
            let error = i
                .declare(Declaration::Axiom {
                    signature: Signature {
                        name: d,
                        params: vec![],
                        ty,
                    },
                    unsafe_: false,
                })
                .unwrap_err();
            assert!(error.to_string().contains("unknown constant"));
            i.rollback(cp).unwrap();
        }
        i.names.insert(Index::Small(5), 50);
        let cp = i.checkpoint().unwrap();
        i.names.insert(Index::Small(0), 99);
        for n in 1..=5 {
            i.names.insert(Index::Small(n), n as u32);
        }
        i.names.insert(Index::Small(5), 55);
        i.names.insert(Index::Small(100), 100);
        i.rollback(cp).unwrap();
        assert_eq!(i.names.dense, vec![0]);
        assert_eq!(i.names.sparse.len(), 1);
        assert_eq!(i.names.get(&Index::Small(5)), Some(&50));
    }
}

impl Input {
    pub(crate) fn transaction_ready(&self) -> Result<()> {
        if self.transaction_failed {
            Err("input transaction has failed; rollback required".into())
        } else {
            Ok(())
        }
    }
    pub(crate) fn transaction_result<T>(&mut self, result: Result<T>) -> Result<T> {
        if result.is_err() {
            self.transaction_failed = true;
        }
        result
    }
    /// Finish earlier checks and begin a transaction over declarations, names,
    /// terms, universes and NDJSON index maps. Existing handles stay valid.
    /// Journals record changes; the environment and term base are not copied.
    pub fn checkpoint(&mut self) -> Result<Checkpoint> {
        if self.transaction.is_some() {
            return Err("an input checkpoint is already active".into());
        }
        self.flush()?;
        self.t.freeze();
        let names = self.env.begin_transaction()?;
        self.names.begin();
        self.levels.begin();
        self.exprs.begin();
        let owner = Arc::new(());
        self.transaction = Some(owner.clone());
        Ok(Checkpoint {
            owner,
            terms: self.t.checkpoint(),
            names,
            dependencies: self.dependencies.len(),
            count: self.count,
        })
    }

    fn owns_checkpoint(&self, checkpoint: &Checkpoint) -> Result<()> {
        if self
            .transaction
            .as_ref()
            .is_some_and(|owner| Arc::ptr_eq(owner, &checkpoint.owner))
        {
            Ok(())
        } else {
            Err("checkpoint does not belong to this active input transaction".into())
        }
    }

    /// Check and retain the transaction. On error the checkpoint remains
    /// active: call `rollback(checkpoint)`. On success it is closed and the
    /// token must be dropped. No public handle is invalidated by committing.
    pub fn commit_checkpoint(&mut self, checkpoint: &Checkpoint) -> Result<()> {
        self.owns_checkpoint(checkpoint)?;
        self.flush()?;
        self.env.commit_transaction();
        self.names.commit();
        self.levels.commit();
        self.exprs.commit();
        self.dependency_undo.clear();
        self.transaction = None;
        self.transaction_failed = false;
        Ok(())
    }

    /// Join all workers, discard queued checks and restore the accepted
    /// prefix. All post-checkpoint declarations and handles are discarded.
    /// Earlier handles keep their exact meaning, including handles created
    /// immediately before the checkpoint. Removed numeric IDs may be reused;
    /// callers must discard memo entries created inside the transaction.
    pub fn rollback(&mut self, checkpoint: Checkpoint) -> Result<()> {
        self.owns_checkpoint(&checkpoint)?;
        let _ = self.finish();
        self.jobs.clear();
        self.stores.clear();
        self.checks = Store::default();
        // Batch submission can freeze terms beyond the checkpoint. Consolidate
        // the remaining suffix before rewinding the exclusive owner.
        self.t.freeze();
        self.t.rewind(checkpoint.terms);
        self.t.free_names.release();
        self.env.rollback_transaction(checkpoint.names);
        self.names.rollback();
        self.levels.rollback();
        self.exprs.rollback();
        for i in self.dependency_undo.drain(..) {
            if i < checkpoint.dependencies {
                self.dependencies[i] = false;
            }
        }
        self.dependencies.truncate(checkpoint.dependencies);
        self.count = checkpoint.count;
        self.transaction = None;
        self.transaction_failed = false;
        Ok(())
    }
}
