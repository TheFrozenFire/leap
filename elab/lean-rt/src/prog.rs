//! The form a function body runs in: the decoded IR ([`Code`]) flattened into an array of operations.
//!
//! Blocks and join points become ranges of the array and jumps become operation indices; `case` becomes a table
//! from constructor tag to alternative. Argument lists live in a side array, a variable each, and so do join point
//! parameters; an erased argument is the frame's last variable, which holds the box of 0. Types are reduced to what the operations need: the scalar width of `sproj`, `sset`,
//! `box` and `unbox`, and literals are decided into their value word when flattened.
use crate::ir::*;
use crate::obj::*;

/// A case table entry for a tag no alternative covers.
pub const NONE: u32 = u32::MAX;

/// A scalar type's width: what `sproj`, `sset`, `box` and `unbox` read, write or allocate.
#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(u8)]
pub enum Sc {
    U8,
    U16,
    U32,
    U64,
    USize,
    Float,
    Float32,
    /// Not a scalar (an object, or erased): `box`/`unbox` are the identity.
    Obj,
}

pub fn sc(t: &Ty) -> Sc {
    match t {
        Ty::U8 => Sc::U8,
        Ty::U16 => Sc::U16,
        Ty::U32 => Sc::U32,
        Ty::U64 => Sc::U64,
        Ty::USize => Sc::USize,
        Ty::Float => Sc::Float,
        Ty::Float32 => Sc::Float32,
        _ => Sc::Obj,
    }
}

/// An operation. `x` is the variable defined or updated, `a` the start of an argument list of `n` in [`Prog::args`].
#[derive(Clone, Copy, Debug)]
pub enum Op {
    /// A constructor with fields: `cidx`, object fields `size`, scalar area `scalar` bytes.
    Ctor { x: u32, cidx: u32, size: u32, scalar: u32, a: u32 },
    Reset { x: u32, n: u32, y: u32 },
    Reuse { x: u32, y: u32, cidx: u32, size: u32, scalar: u32, upd: bool, a: u32 },
    Proj { x: u32, i: u32, y: u32 },
    UProj { x: u32, i: u32, y: u32 },
    SProj { x: u32, n: u32, off: u32, y: u32, sc: Sc },
    Fap { x: u32, f: u32, a: u32, n: u32 },
    Pap { x: u32, f: u32, a: u32, n: u32 },
    Ap { x: u32, c: u32, a: u32, n: u32 },
    Box { x: u32, y: u32, sc: Sc },
    Unbox { x: u32, y: u32, sc: Sc },
    /// A value known when flattened: a literal, or a constructor without fields.
    Val { x: u32, v: u64 },
    IsShared { x: u32, y: u32 },
    Set { x: u32, i: u32, y: u32 },
    SetTag { x: u32, c: u32 },
    USet { x: u32, i: u32, y: u32 },
    SSet { x: u32, n: u32, off: u32, y: u32, sc: Sc },
    Inc { x: u32, n: u32 },
    Dec { x: u32 },
    Del { x: u32 },
    Ret { y: u32 },
    /// Assign the arguments to the join point's parameters (`params` in `args`, `n` of each), continue at `to`.
    Jmp { to: u32, params: u32, a: u32, n: u32 },
    /// Continue at `tables[t + tag]`, `tables[t + len]` for a tag past the table (`NONE`: no alternative).
    Case { y: u32, obj: bool, t: u32, len: u32 },
    /// A call of the function itself in tail position: rebind the parameters and start over.
    TailSelf { a: u32, n: u32 },
    Unreachable,
}

/// A flattened function body.
pub struct Prog {
    pub ops: Vec<Op>,
    pub args: Vec<u32>,
    pub tables: Vec<u32>,
    /// The frame size: one more than the largest variable index, and the variable of erased arguments.
    pub nvars: u32,
    /// The variables of the parameters, in order.
    pub params: Vec<u32>,
}

struct Fl<'a> {
    f: u32,
    code: &'a Code,
    p: Prog,
    /// The start of each join point, once emitted.
    jp_at: Vec<u32>,
}

impl Fl<'_> {
    fn arg(&mut self, a: &Arg) {
        self.p.args.push(match a {
            Arg::Var(v) => *v,
            Arg::Erased => self.code.nvars,
        });
    }
    fn args(&mut self, a: &[Arg]) -> u32 {
        let s = self.p.args.len() as u32;
        for a in a {
            self.arg(a);
        }
        s
    }
    fn op(&mut self, o: Op) -> u32 {
        self.p.ops.push(o);
        self.p.ops.len() as u32 - 1
    }

    /// Emit block `b` at the end of the operations, the blocks it branches to after it; its start.
    fn block(&mut self, b: &Block) -> u32 {
        let start = self.p.ops.len() as u32;
        let n = b.instrs.len();
        for (k, ins) in b.instrs.iter().enumerate() {
            match ins {
                Instr::VDecl(x, ty, e) => {
                    if let Expr::Fap(g, ys) = e
                        && *g == self.f
                        && k + 1 == n
                        && matches!(&*b.term, Term::Ret(Arg::Var(r)) if r == x)
                    {
                        let a = self.args(ys);
                        self.op(Op::TailSelf { a, n: ys.len() as u32 });
                        return start;
                    }
                    self.vdecl(*x, ty, e);
                }
                Instr::Set(x, i, y) => {
                    let y = match y {
                        Arg::Var(v) => *v,
                        Arg::Erased => self.code.nvars,
                    };
                    self.op(Op::Set { x: *x, i: *i, y });
                }
                Instr::SetTag(x, c) => {
                    self.op(Op::SetTag { x: *x, c: *c });
                }
                Instr::USet(x, i, y) => {
                    self.op(Op::USet { x: *x, i: *i, y: *y });
                }
                Instr::SSet(x, nn, off, y, ty) => {
                    self.op(Op::SSet { x: *x, n: *nn, off: *off, y: *y, sc: sc(ty) });
                }
                Instr::Inc(x, k, _) => {
                    self.op(Op::Inc { x: *x, n: *k });
                }
                Instr::Dec(x, _, _) => {
                    self.op(Op::Dec { x: *x });
                }
                Instr::Del(x) => {
                    self.op(Op::Del { x: *x });
                }
            }
        }
        match &*b.term {
            Term::Ret(a) => {
                let y = match a {
                    Arg::Var(v) => *v,
                    Arg::Erased => self.code.nvars,
                };
                self.op(Op::Ret { y });
            }
            Term::Unreachable => {
                self.op(Op::Unreachable);
            }
            Term::Jmp(j, ys) => {
                let jp = &self.code.jps[*j as usize];
                let params = self.p.args.len() as u32;
                for p in &jp.params {
                    self.p.args.push(p.x);
                }
                let a = self.args(ys);
                let at = self.op(Op::Jmp { to: 0, params, a, n: ys.len() as u32 });
                let to = self.join_point(*j);
                if let Op::Jmp { to: t, .. } = &mut self.p.ops[at as usize] {
                    *t = to;
                }
            }
            Term::Case(_, x, ty, alts) => {
                // The first alternative in order that covers a tag, as the tree's `case` picks it.
                let max = alts.iter().filter_map(|(c, _)| *c).max().map_or(0, |m| m as usize + 1);
                let t = self.p.tables.len() as u32;
                self.p.tables.resize(self.p.tables.len() + max + 1, NONE);
                let at = self.op(Op::Case { y: *x, obj: ty.is_obj(), t, len: max as u32 });
                let _ = at;
                let mut starts = Vec::with_capacity(alts.len());
                for (_, blk) in alts {
                    starts.push(self.block(blk));
                }
                for tag in 0..=max {
                    let pick = alts.iter().zip(&starts).find(|((c, _), _)| match c {
                        Some(c) => tag < max && *c as usize == tag,
                        None => true,
                    });
                    if let Some((_, &s)) = pick {
                        self.p.tables[t as usize + tag] = s;
                    }
                }
            }
        }
        start
    }

    fn join_point(&mut self, j: u32) -> u32 {
        if self.jp_at[j as usize] != NONE {
            return self.jp_at[j as usize];
        }
        let code = self.code;
        let s = self.block(&code.jps[j as usize].body);
        self.jp_at[j as usize] = s;
        s
    }

    fn vdecl(&mut self, x: u32, ty: &Ty, e: &Expr) {
        let o = match e {
            Expr::Ctor(info, ys) => {
                if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                    Op::Val { x, v: bx(info.cidx as usize) as u64 }
                } else {
                    let a = self.args(ys);
                    Op::Ctor { x, cidx: info.cidx, size: info.size, scalar: 8 * info.usize + info.ssize, a }
                }
            }
            Expr::Reset(nn, y) => Op::Reset { x, n: *nn, y: *y },
            Expr::Reuse(y, info, upd, ys) => {
                let a = self.args(ys);
                Op::Reuse { x, y: *y, cidx: info.cidx, size: info.size, scalar: 8 * info.usize + info.ssize, upd: *upd, a }
            }
            Expr::Proj(i, y) => Op::Proj { x, i: *i, y: *y },
            Expr::UProj(i, y) => Op::UProj { x, i: *i, y: *y },
            Expr::SProj(nn, off, y) => Op::SProj { x, n: *nn, off: *off, y: *y, sc: sc(ty) },
            Expr::Fap(g, ys) => {
                let a = self.args(ys);
                Op::Fap { x, f: *g, a, n: ys.len() as u32 }
            }
            Expr::Pap(g, ys) => {
                let a = self.args(ys);
                Op::Pap { x, f: *g, a, n: ys.len() as u32 }
            }
            Expr::Ap(c, ys) => {
                let a = self.args(ys);
                Op::Ap { x, c: *c, a, n: ys.len() as u32 }
            }
            Expr::Box(sty, y) => Op::Box { x, y: *y, sc: sc(sty) },
            Expr::Unbox(y) => Op::Unbox { x, y: *y, sc: sc(ty) },
            Expr::Lit(Lit::Str(s)) => Op::Val { x, v: *s as u64 },
            Expr::Lit(Lit::Num(n)) => Op::Val {
                x,
                v: if ty.is_obj() {
                    *n as u64
                } else if is_scalar(*n) {
                    unbx(*n) as u64
                } else {
                    let v = unsafe { mpz_value(*n) };
                    let (_, digits) = v.to_u64_digits();
                    digits.first().copied().unwrap_or(0)
                },
            },
            Expr::IsShared(y) => Op::IsShared { x, y: *y },
        };
        self.op(o);
    }
}

/// The flattened form of function `f`'s body.
pub fn flatten(f: u32, code: &Code) -> Prog {
    let mut fl = Fl { f, code, p: Prog { ops: Vec::new(), args: Vec::new(), tables: Vec::new(), nvars: code.nvars + 1, params: code.params.clone() }, jp_at: vec![NONE; code.jps.len()] };
    fl.block(&code.body);
    fl.p
}
