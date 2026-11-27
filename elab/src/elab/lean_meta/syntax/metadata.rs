//! Syntax-valued expression annotations keep the substrings which Lean code can inspect after the source file changes.
use super::*;
use crate::expr::syntax_value::{
    Resolved, Source, Substring, SyntaxName, SyntaxValue, Tree, intern_source,
};
use rustc_hash::FxHashMap;

pub(in crate::elab::lean_meta) fn metadata_syntax<C: Core>(
    h: &mut MetaHost<C>,
    stx: O,
) -> R<SyntaxValue> {
    fn name<C: Core>(h: &mut MetaHost<C>, n: O) -> SyntaxName {
        let n = native_name(h, n);
        SyntaxName::capture(&h.elab_held().m.st_ref().names, n)
    }
    fn span(
        o: O,
        indexes: &mut FxHashMap<O, usize>,
        sources: &mut Vec<Rc<str>>,
        current: &Option<(O, Rc<str>)>,
    ) -> R<Substring> {
        unsafe {
            let text = ctor_get(o, 0);
            let source = *indexes.entry(text).or_insert_with(|| {
                let string = match current {
                    Some((p, shared)) if *p == text && &**shared == str_ref(text) => shared.clone(),
                    _ => str_ref(text).into(),
                };
                intern_source(sources, &string)
            });
            Ok(Substring {
                source,
                start: super::super::nat(ctor_get(o, 1), "syntax position out of range")?,
                end: super::super::nat(ctor_get(o, 2), "syntax position out of range")?,
            })
        }
    }
    fn tree<C: Core>(
        h: &mut MetaHost<C>,
        o: O,
        indexes: &mut FxHashMap<O, usize>,
        sources: &mut Vec<Rc<str>>,
        current: &Option<(O, Rc<str>)>,
    ) -> R<Tree> {
        let at = |o| super::super::nat(o, "syntax position out of range");
        if is_scalar(o) {
            return Ok(Tree::Missing);
        }
        unsafe {
            let info = ctor_get(o, 0);
            let info = if is_scalar(info) {
                Source::None
            } else if tag(info) == 0 {
                Source::Original(
                    span(ctor_get(info, 0), indexes, sources, current)?,
                    at(ctor_get(info, 1))?,
                    span(ctor_get(info, 2), indexes, sources, current)?,
                    at(ctor_get(info, 3))?,
                )
            } else {
                Source::Synthetic(
                    super::synth_pos_of_lean(ctor_get(info, 0))? as usize,
                    super::synth_pos_of_lean(ctor_get(info, 1))? as usize,
                    *ctor_scalar(info, 2, 0) != 0,
                )
            };
            Ok(match tag(o) {
                1 => {
                    let args = ctor_get(o, 2);
                    Tree::Node(
                        info,
                        name(h, ctor_get(o, 1)),
                        (0..array_size(args))
                            .map(|i| tree(h, array_get(args, i), indexes, sources, current))
                            .collect::<R<_>>()?,
                    )
                }
                2 => Tree::Atom(info, str_ref(ctor_get(o, 1)).into()),
                3 => {
                    let mut ps = Vec::new();
                    let mut xs = ctor_get(o, 3);
                    while !is_scalar(xs) {
                        let p = ctor_get(xs, 0);
                        let n = name(h, ctor_get(p, 0));
                        ps.push(if tag(p) == 0 {
                            Resolved::Namespace(n)
                        } else {
                            let mut fields = Vec::new();
                            let mut fs = ctor_get(p, 1);
                            while !is_scalar(fs) {
                                fields.push(str_ref(ctor_get(fs, 0)).into());
                                fs = ctor_get(fs, 1);
                            }
                            Resolved::Decl(n, fields)
                        });
                        xs = ctor_get(xs, 1);
                    }
                    Tree::Ident(
                        info,
                        span(ctor_get(o, 1), indexes, sources, current)?,
                        name(h, ctor_get(o, 2)),
                        ps,
                    )
                }
                _ => unreachable!("Syntax constructor"),
            })
        }
    }
    let mut indexes = FxHashMap::default();
    let mut sources = Vec::new();
    let source = h.source;
    let current = h
        .elab_held()
        .parser_view
        .as_ref()
        .map(|v| (source, v.src.clone()));
    let tree = tree(h, stx, &mut indexes, &mut sources, &current)?;
    Ok(SyntaxValue { sources, tree })
}

pub(in crate::elab::lean_meta) fn lean_metadata_syntax<C: Core>(
    h: &mut MetaHost<C>,
    stx: &SyntaxValue,
) -> O {
    fn name<C: Core>(h: &mut MetaHost<C>, n: &SyntaxName) -> O {
        let n = n.intern(&mut h.elab_held().m.st().names);
        lean_name(h, n)
    }
    fn span(s: &Substring, strings: &[O]) -> O {
        let text = strings[s.source];
        inc(text);
        mk(0, &[text, bx(s.start), bx(s.end)])
    }
    fn info(i: &Source, strings: &[O]) -> O {
        match i {
            Source::None => bx(NO_INFO),
            Source::Original(lead, pos, trail, end) => mk(
                0,
                &[
                    span(lead, strings),
                    bx(*pos),
                    span(trail, strings),
                    bx(*end),
                ],
            ),
            Source::Synthetic(pos, end, canonical) => unsafe {
                let o = alloc_ctor(1, 2, 1);
                ctor_set(o, 0, super::synth_pos_to_lean(*pos as u32));
                ctor_set(o, 1, super::synth_pos_to_lean(*end as u32));
                *ctor_scalar(o, 2, 0) = *canonical as u8;
                o
            },
        }
    }
    fn tree<C: Core>(h: &mut MetaHost<C>, s: &Tree, strings: &[O]) -> O {
        match s {
            Tree::Missing => bx(0),
            Tree::Atom(i, a) => mk(2, &[info(i, strings), mk_string(a)]),
            Tree::Node(i, k, args) => {
                let args: Vec<_> = args.iter().map(|s| tree(h, s, strings)).collect();
                mk(
                    1,
                    &[
                        info(i, strings),
                        name(h, k),
                        lean_rt::prims::array::mk_array(&args),
                    ],
                )
            }
            Tree::Ident(i, raw, n, ps) => {
                let ps = ps
                    .iter()
                    .map(|p| match p {
                        Resolved::Namespace(n) => mk(0, &[name(h, n)]),
                        Resolved::Decl(n, fs) => mk(
                            1,
                            &[name(h, n), list(fs.iter().map(|s| mk_string(s)).collect())],
                        ),
                    })
                    .collect();
                mk(
                    3,
                    &[info(i, strings), span(raw, strings), name(h, n), list(ps)],
                )
            }
        }
    }
    let strings: Vec<O> = stx.sources.iter().map(|s| mk_string(s)).collect();
    let out = tree(h, &stx.tree, &strings);
    for s in strings {
        dec(s);
    }
    out
}
