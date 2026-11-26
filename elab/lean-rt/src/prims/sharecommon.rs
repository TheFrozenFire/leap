//! Pointer sharing for Lean runtime objects. The stateful variant uses the map and set operations
//! supplied by `ShareCommon.StateFactory`; the one-call variant keeps them in Rust for its call.
use super::*;
use rustc_hash::FxHashMap;
use std::ptr;

fn ignored(o: O) -> bool {
    if is_scalar(o) {
        return true;
    }
    matches!(
        unsafe { tag(o) },
        CLOSURE | THUNK | TASK | PROMISE | REF | EXTERNAL
    )
}

/// The part of an object's storage that contributes to its value, excluding unused capacity.
unsafe fn salient_size(o: O) -> usize {
    unsafe {
        match tag(o) {
            t if t <= MAX_CTOR_TAG => (*o).cs_sz as usize,
            ARRAY => 24 + 8 * array_size(o),
            SCALAR_ARRAY => 24 + sarray_elem(o) * array_size(o),
            STRING => 32 + str_size(o),
            CLOSURE => 24 + 8 * closure_fixed(o),
            REF | PROMISE => 16,
            THUNK | TASK | EXTERNAL => 24,
            _ => (*o).cs_sz as usize,
        }
    }
}

unsafe fn salient_body<'a>(o: O) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(o.cast::<u8>().add(8), salient_size(o) - 8) }
}

/// Equality of the salient bytes of a non-scalar object. Child objects compare by pointer.
pub(super) fn equal(a: O, b: O) -> bool {
    if a == b {
        return true;
    }
    if is_scalar(a) || is_scalar(b) {
        return false;
    }
    unsafe {
        let t = tag(a);
        if t != tag(b) {
            return false;
        }
        if t == MPZ {
            return mpz_value(a) == mpz_value(b);
        }
        if t == CLOSURE {
            let n = closure_fixed(a);
            return other(a) == other(b)
                && closure_fun(a) == closure_fun(b)
                && closure_arity(a) == closure_arity(b)
                && n == closure_fixed(b)
                && (0..n).all(|i| *closure_args(a).add(i) == *closure_args(b).add(i));
        }
        other(a) == other(b)
            && salient_size(a) == salient_size(b)
            && salient_body(a) == salient_body(b)
    }
}

fn combine_hash(mut h: u64, mut k: u64) -> u64 {
    const M: u64 = 0xc6a4_a793_5bd1_e995;
    k = k.wrapping_mul(M);
    k ^= k >> 47;
    k ^= M;
    h ^= k;
    h.wrapping_mul(M)
}

fn hash_bytes(bytes: &[u8], seed: u64) -> u64 {
    const M: u64 = 0xc6a4_a793_5bd1_e995;
    let mut h = seed ^ (bytes.len() as u64).wrapping_mul(M);
    let mut chunks = bytes.chunks_exact(8);
    for chunk in &mut chunks {
        let mut k = u64::from_le_bytes(chunk.try_into().expect("eight bytes"));
        k = k.wrapping_mul(M);
        k ^= k >> 47;
        k = k.wrapping_mul(M);
        h ^= k;
        h = h.wrapping_mul(M);
    }
    let rest = chunks.remainder();
    if !rest.is_empty() {
        for (i, &byte) in rest.iter().enumerate() {
            h ^= (byte as u64) << (8 * i);
        }
        h = h.wrapping_mul(M);
    }
    h ^= h >> 47;
    h = h.wrapping_mul(M);
    h ^ (h >> 47)
}

/// Lean's object hash over the salient body; big integers use their numeric low word.
pub(super) fn hash(o: O) -> u64 {
    if is_scalar(o) {
        return o as u64;
    }
    unsafe {
        let t = tag(o);
        if t == MPZ {
            let (sign, digits) = mpz_value(o).to_u32_digits();
            let low = digits.first().copied().unwrap_or(0);
            let low = if sign == num_bigint::Sign::Minus {
                low.wrapping_neg()
            } else {
                low
            };
            return combine_hash(t as u64, low as u64);
        }
        let seed = combine_hash(t as u64, other(o) as u64) as u32 as u64;
        if t == CLOSURE {
            let mut bytes = Vec::with_capacity(16 + 8 * closure_fixed(o));
            bytes.extend_from_slice(&closure_fun(o).to_le_bytes());
            bytes.extend_from_slice(&(closure_arity(o) as u16).to_le_bytes());
            bytes.extend_from_slice(&(closure_fixed(o) as u16).to_le_bytes());
            bytes.extend_from_slice(&[0; 4]);
            for i in 0..closure_fixed(o) {
                bytes.extend_from_slice(&(*closure_args(o).add(i) as usize).to_le_bytes());
            }
            return hash_bytes(&bytes, seed);
        }
        hash_bytes(salient_body(o), seed)
    }
}

struct Quick {
    cache: FxHashMap<usize, O>,
    set: FxHashMap<u64, Vec<O>>,
}

impl Quick {
    fn intern(&mut self, a: O) -> O {
        let key = hash(a);
        let bucket = self.set.entry(key).or_default();
        if let Some(&found) = bucket.iter().find(|&&o| equal(o, a)) {
            dec(a);
            inc(found);
            found
        } else {
            bucket.push(a);
            a
        }
    }

    fn visit(&mut self, a: O) -> O {
        if ignored(a) {
            inc(a);
            return a;
        }
        if let Some(&found) = self.cache.get(&(a as usize)) {
            inc(found);
            return found;
        }
        let result = unsafe {
            match tag(a) {
                MPZ | SCALAR_ARRAY | STRING => {
                    inc(a);
                    self.intern(a)
                }
                ARRAY => {
                    let n = array_size(a);
                    let copy = alloc_array(n, n);
                    for i in 0..n {
                        *array_data(copy).add(i) = self.visit(array_get(a, i));
                    }
                    self.intern(copy)
                }
                _ => {
                    let copy = copy_ctor(a);
                    for i in 0..ctor_num_objs(a) {
                        let old = ctor_get(copy, i);
                        let child = self.visit(old);
                        dec(old);
                        ctor_set(copy, i, child);
                    }
                    self.intern(copy)
                }
            }
        };
        self.cache.insert(a as usize, result);
        result
    }
}

pub(super) fn quick(a: O) -> R<Obj> {
    let mut sharing = Quick {
        cache: FxHashMap::default(),
        set: FxHashMap::default(),
    };
    Ok(unsafe { Obj::from_raw(sharing.visit(a)) })
}

struct State {
    factory: O,
    map: Obj,
    set: Obj,
}

impl State {
    fn new(factory: O, state: Obj) -> Self {
        let map = state.borrow().field(0).to_owned();
        let set = state.borrow().field(1).to_owned();
        Self { factory, map, set }
    }

    fn find<H: Host>(
        &mut self,
        rt: &mut Rt<H>,
        operation: usize,
        table: O,
        key: O,
    ) -> R<Option<Obj>> {
        let f = unsafe { ctor_get(self.factory, operation) };
        inc(f);
        inc(table);
        inc(key);
        let result = unsafe { Obj::from_raw(rt.apply(f, &[table, key])?) };
        if result.borrow().is_scalar() {
            return Ok(None);
        }
        Ok(Some(result.borrow().field(0).to_owned()))
    }

    fn map_find<H: Host>(&mut self, rt: &mut Rt<H>, key: O) -> R<Option<Obj>> {
        let map = self.map.borrow().raw();
        self.find(rt, 1, map, key)
    }

    fn set_find<H: Host>(&mut self, rt: &mut Rt<H>, key: O) -> R<Option<Obj>> {
        let set = self.set.borrow().raw();
        self.find(rt, 3, set, key)
    }

    fn map_insert<H: Host>(&mut self, rt: &mut Rt<H>, key: O, value: O) -> R<()> {
        let f = unsafe { ctor_get(self.factory, 2) };
        inc(f);
        inc(key);
        inc(value);
        let old = std::mem::replace(&mut self.map, Obj::scalar(0));
        self.map = unsafe { Obj::from_raw(rt.apply(f, &[old.into_raw(), key, value])?) };
        Ok(())
    }

    fn set_insert<H: Host>(&mut self, rt: &mut Rt<H>, key: O) -> R<()> {
        let f = unsafe { ctor_get(self.factory, 4) };
        inc(f);
        inc(key);
        let old = std::mem::replace(&mut self.set, Obj::scalar(0));
        self.set = unsafe { Obj::from_raw(rt.apply(f, &[old.into_raw(), key])?) };
        Ok(())
    }

    fn resolved<H: Host>(&mut self, rt: &mut Rt<H>, a: O) -> R<O> {
        if ignored(a) {
            inc(a);
            return Ok(a);
        }
        Ok(self.map_find(rt, a)?.expect("a shared child").into_raw())
    }

    fn clone_shared<H: Host>(&mut self, rt: &mut Rt<H>, a: O) -> R<Obj> {
        unsafe {
            let result = match tag(a) {
                ARRAY => {
                    let n = array_size(a);
                    let copy = alloc_array(n, n);
                    for i in 0..n {
                        *array_data(copy).add(i) = self.resolved(rt, array_get(a, i))?;
                    }
                    copy
                }
                SCALAR_ARRAY => {
                    let n = array_size(a);
                    let elem = sarray_elem(a);
                    let copy = alloc_sarray(elem, n, n);
                    ptr::copy_nonoverlapping(sarray_data(a), sarray_data(copy), elem * n);
                    copy
                }
                STRING => alloc_string_cap(str_bytes(a), str_size(a), str_len(a)),
                MPZ => alloc_mpz(mpz_value(a)),
                _ => {
                    let copy = copy_ctor(a);
                    for i in 0..ctor_num_objs(a) {
                        let old = ctor_get(copy, i);
                        let child = self.resolved(rt, old)?;
                        dec(old);
                        ctor_set(copy, i, child);
                    }
                    copy
                }
            };
            Ok(Obj::from_raw(result))
        }
    }

    fn save<H: Host>(&mut self, rt: &mut Rt<H>, original: O, candidate: Obj) -> R<()> {
        let found = self.set_find(rt, candidate.borrow().raw())?;
        match found {
            Some(found) => self.map_insert(rt, original, found.borrow().raw()),
            None => {
                self.set_insert(rt, candidate.borrow().raw())?;
                self.map_insert(rt, original, candidate.borrow().raw())?;
                self.map_insert(rt, candidate.borrow().raw(), candidate.borrow().raw())
            }
        }
    }

    fn finish(mut self, value: Obj) -> Obj {
        let map = std::mem::replace(&mut self.map, Obj::scalar(0));
        let set = std::mem::replace(&mut self.set, Obj::scalar(0));
        Obj::ctor(0, [value, Obj::ctor(0, [map, set], 0)], 0)
    }
}

pub(super) fn state<H: Host>(rt: &mut Rt<H>, factory: O, s: Obj, a: Obj) -> R<Obj> {
    let mut state = State::new(factory, s);
    let root = a.borrow().raw();
    if ignored(root) {
        return Ok(state.finish(a));
    }
    let mut todo = vec![(root, false)];
    while let Some((current, ready)) = todo.pop() {
        if ignored(current) || state.map_find(rt, current)?.is_some() {
            continue;
        }
        if !ready {
            todo.push((current, true));
            unsafe {
                match tag(current) {
                    ARRAY => {
                        for i in (0..array_size(current)).rev() {
                            todo.push((array_get(current, i), false));
                        }
                    }
                    t if t <= MAX_CTOR_TAG => {
                        for i in (0..ctor_num_objs(current)).rev() {
                            todo.push((ctor_get(current, i), false));
                        }
                    }
                    _ => {}
                }
            }
        } else {
            let candidate = state.clone_shared(rt, current)?;
            state.save(rt, current, candidate)?;
        }
    }
    let shared = state.map_find(rt, root)?.expect("shared root");
    Ok(state.finish(shared))
}
