//! Building the environment snapshot from the binary lean4export streams of its modules (`leapexport --modules`,
//! see `bench/term-elab/export/LeapExport/Binary.lean`): their records in order, each a tag byte and its fields.
use crate::env::{Const, Env, Hints, Kind, RecRule, Store};
use crate::expr::{Base, E, Expr, Exprs, Node, BI};
use crate::level::{LNode, Level, LevelStore};
use crate::name::{Name, Names};
use num_bigint::BigUint;
use rustc_hash::FxHashMap;

struct Builder {
    st: Store,
    consts: Vec<Const>,
    index: FxHashMap<Name, u32>,
    names: Vec<Name>,
    levels: Vec<Level>,
    exprs: Vec<Expr>,
}

/// A cursor over the export.
struct R<'a> {
    b: &'a [u8],
    at: usize,
}

impl R<'_> {
    #[inline]
    fn byte(&mut self) -> u8 {
        let x = self.b[self.at];
        self.at += 1;
        x
    }
    #[inline]
    fn u(&mut self) -> u64 {
        let (mut x, mut shift) = (0u64, 0);
        loop {
            let b = self.byte();
            x |= ((b & 0x7f) as u64) << shift;
            if b < 0x80 {
                return x;
            }
            shift += 7;
            assert!(shift < 64, "a number beyond 64 bits");
        }
    }
    fn u32(&mut self) -> u32 {
        u32::try_from(self.u()).expect("a number beyond 32 bits")
    }
    /// A natural number of any size.
    fn big(&mut self) -> BigUint {
        let mut digits = Vec::new();
        loop {
            let b = self.byte();
            digits.push(b & 0x7f);
            if b < 0x80 {
                return BigUint::from_radix_le(&digits, 128).unwrap();
            }
        }
    }
    fn bool(&mut self) -> bool {
        self.byte() != 0
    }
    fn str(&mut self) -> &str {
        let n = self.u() as usize;
        let s = std::str::from_utf8(&self.b[self.at..self.at + n]).expect("a string in UTF-8");
        self.at += n;
        s
    }
}

impl Builder {
    fn name(&self, r: &mut R) -> Name {
        self.names[r.u() as usize]
    }
    fn names_of(&self, r: &mut R) -> Vec<Name> {
        (0..r.u()).map(|_| self.name(r)).collect()
    }
    fn level(&self, r: &mut R) -> Level {
        self.levels[r.u() as usize]
    }
    fn expr(&self, r: &mut R) -> Expr {
        self.exprs[r.u() as usize]
    }
    fn mk(&mut self, e: E) -> Expr {
        let n = Node::of(e);
        self.st.ex.intern(&self.st.lv, n)
    }
    fn add(&mut self, c: Const) {
        let i = self.consts.len() as u32;
        assert!(self.index.insert(c.name, i).is_none(), "duplicate constant");
        self.consts.push(c);
    }
    fn binfo(r: &mut R) -> BI {
        match r.byte() {
            0 => BI::Default,
            1 => BI::Implicit,
            2 => BI::StrictImplicit,
            _ => BI::Inst,
        }
    }
    /// A constant's name, universe parameters and type.
    fn common(&self, r: &mut R) -> (Name, Vec<Name>, Expr) {
        let name = self.name(r);
        let lparams = self.names_of(r);
        (name, lparams, self.expr(r))
    }
    fn record(&mut self, r: &mut R) {
        match r.byte() {
            1 => {
                let pre = self.name(r);
                let n = self.st.names.str(pre, r.str());
                self.names.push(n);
            }
            2 => {
                let pre = self.name(r);
                let n = self.st.names.num(pre, r.u());
                self.names.push(n);
            }
            t @ 3..=6 => {
                let l = match t {
                    3 => LNode::Succ(self.level(r)),
                    4 => LNode::Max(self.level(r), self.level(r)),
                    5 => LNode::IMax(self.level(r), self.level(r)),
                    _ => LNode::Param(self.name(r)),
                };
                let l = self.st.lv.mk(l);
                self.levels.push(l);
            }
            t @ 10..=20 => {
                let e = self.expr_record(t, r);
                self.exprs.push(e);
            }
            30 => {
                let (name, lparams, ty) = self.common(r);
                self.add(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: r.bool() });
            }
            31 => {
                let (name, lparams, ty) = self.common(r);
                let value = self.expr(r);
                let hints = match r.byte() {
                    0 => Hints::Opaque,
                    1 => Hints::Abbrev,
                    _ => Hints::Regular(r.u32()),
                };
                let unsafe_ = r.byte() != 1;
                self.names_of(r);
                self.add(Const { name, lparams, ty, kind: Kind::Def { value, hints }, unsafe_ });
            }
            32 => {
                let (name, lparams, ty) = self.common(r);
                let value = self.expr(r);
                self.names_of(r);
                self.add(Const { name, lparams, ty, kind: Kind::Opaque { value }, unsafe_: r.bool() });
            }
            33 => {
                let (name, lparams, ty) = self.common(r);
                let value = self.expr(r);
                self.names_of(r);
                self.add(Const { name, lparams, ty, kind: Kind::Thm { value }, unsafe_: false });
            }
            34 => {
                let (name, lparams, ty) = self.common(r);
                self.add(Const { name, lparams, ty, kind: Kind::Quot(r.byte()), unsafe_: false });
            }
            35 => {
                for _ in 0..r.u() {
                    let (name, lparams, ty) = self.common(r);
                    let (nparams, nindices) = (r.u32(), r.u32());
                    let (all, ctors) = (self.names_of(r), self.names_of(r));
                    let nnested = r.u32();
                    let (is_rec, reflexive, unsafe_) = (r.bool(), r.bool(), r.bool());
                    let kind = Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested };
                    self.add(Const { name, lparams, ty, kind, unsafe_ });
                }
                for _ in 0..r.u() {
                    let (name, lparams, ty) = self.common(r);
                    let induct = self.name(r);
                    let (cidx, nparams, nfields) = (r.u32(), r.u32(), r.u32());
                    let kind = Kind::Ctor { induct, cidx, nparams, nfields };
                    self.add(Const { name, lparams, ty, kind, unsafe_: r.bool() });
                }
                for _ in 0..r.u() {
                    let (name, lparams, ty) = self.common(r);
                    let all = self.names_of(r);
                    let (nparams, nindices, nmotives, nminors) = (r.u32(), r.u32(), r.u32(), r.u32());
                    let rules = (0..r.u())
                        .map(|_| {
                            let ctor = self.name(r);
                            let nfields = r.u32();
                            RecRule { ctor, nfields, rhs: self.expr(r) }
                        })
                        .collect();
                    let k = r.bool();
                    let kind = Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k };
                    self.add(Const { name, lparams, ty, kind, unsafe_: r.bool() });
                }
            }
            t => panic!("unknown record tag {t} at byte {}", r.at - 1),
        }
    }
    fn expr_record(&mut self, tag: u8, r: &mut R) -> Expr {
        let e = match tag {
            // Metadata is dropped: the record is the annotated term.
            10 => return self.expr(r),
            11 => E::BVar(r.u32()),
            12 => {
                let n = r.big();
                match u64::try_from(&n) {
                    Ok(k) => E::Nat(k),
                    Err(_) => E::BigNat(self.st.ex.bignats.intern(n)),
                }
            }
            13 => {
                let s = r.str().into();
                E::Str(self.st.ex.strs.intern(s))
            }
            14 => E::Sort(self.level(r)),
            15 => {
                let n = self.name(r);
                let us: Vec<Level> = (0..r.u()).map(|_| self.level(r)).collect();
                E::Const(n, self.st.lv.list(&us))
            }
            16 => E::App(self.expr(r), self.expr(r)),
            17 | 18 => {
                let (x, t, b) = (self.name(r), self.expr(r), self.expr(r));
                let bi = Self::binfo(r);
                if tag == 17 { E::Lam(x, bi, t, b) } else { E::Pi(x, bi, t, b) }
            }
            19 => E::Let(self.name(r), self.expr(r), self.expr(r), self.expr(r), r.bool()),
            _ => E::Proj(self.name(r), r.u32(), self.expr(r)),
        };
        self.mk(e)
    }
}

/// The environment of the module exports in `dir` (`leapexport --modules=DIR`): `i.bin` for the `i`-th module
/// of `modules.txt`, each numbering its names, levels and expressions from its start.
pub fn build(dir: &std::path::Path) -> (Store, Env) {
    let ex = Exprs::new(Base { nodes: &[], info: &[], table: &[] }, Vec::new(), Vec::new());
    let mut b = Builder {
        st: Store { names: Names::new(), lv: LevelStore::new(), ex, pool: Default::default() },
        consts: Vec::new(),
        index: FxHashMap::default(),
        names: Vec::new(),
        levels: Vec::new(),
        exprs: Vec::new(),
    };
    let modules = std::fs::read_to_string(dir.join("modules.txt")).expect("modules.txt").lines().count();
    for i in 0..modules {
        let export = crate::env::map(&dir.join(format!("{i}.bin")));
        (b.names, b.levels) = (vec![Name::ANON], vec![LevelStore::ZERO]);
        b.exprs.clear();
        let mut r = R { b: export, at: 0 };
        while r.at < export.len() {
            b.record(&mut r);
        }
    }
    (b.st, Env::new(b.consts))
}
