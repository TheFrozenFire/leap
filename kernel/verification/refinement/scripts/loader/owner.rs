pub(crate) fn compare_owner_reads() {
    use std::panic::{catch_unwind, AssertUnwindSafe};

    let owners = Data::U32(Arc::new(vec![53, 19]));
    let slots = Data::U32(Arc::new(vec![0, 1, 2]));
    let ragged = Data::Bytes(Arc::new(vec![1, 0, 0]));
    assert_eq!(ragged.bytes().as_ptr() as usize % 4, 0);
    assert_eq!(bytemuck::try_cast_slice::<u8, u32>(ragged.bytes()).unwrap_err(),
               bytemuck::PodCastError::OutputSliceWouldHaveSlop);
    let make = |section, end| {
        let image = Image { count: 0, sections: vec![section] };
        OwnerMap::from_mapped(DenseIndex::new(&image, 1), owners.clone(), 0..end, 1)
    };
    let show = |result: std::thread::Result<Option<(u32, u32)>>| match result {
        Ok(Some((a, b))) => format!("ok (some ({a}#u32, {b}#u32))"),
        Ok(None) => "ok none".to_owned(),
        Err(_) => "fail Error.panic".to_owned(),
    };

    let map = make(slots, 8);
    let base = map.base.as_ref().unwrap();
    for key in [0, 1, 2, 3] {
        let answer = show(catch_unwind(AssertUnwindSafe(|| base.get(key))));
        println!("owner\tget\twords\t{key}\t{answer}");
    }

    let mut map = make(ragged.clone(), 8);
    println!("owner\tconstruct\tragged\t8\tok ()");
    let base = map.base.as_ref().unwrap();
    let result = catch_unwind(AssertUnwindSafe(|| base.get(u32::MAX)));
    assert!(result.is_err());
    println!("owner\tget\tragged\t{}\t{}", u32::MAX, show(result));

    // Seed a local overlay directly: inserting through OwnerMap on this malformed
    // fixture would itself perform a base lookup to update the count.
    map.local.insert(42, (7, 9));
    for key in [42, 43] {
        let answer = show(catch_unwind(AssertUnwindSafe(|| map.lookup_entry(key))));
        println!("owner\tlookup\tragged\t{key}\t{answer}");
    }

    let construction = catch_unwind(AssertUnwindSafe(|| make(ragged, 7)));
    assert!(construction.is_err());
    println!("owner\tconstruct\tragged\t7\tfail Error.panic");
}

pub(crate) fn compare_dense_ranges() {
    use std::panic::{catch_unwind, AssertUnwindSafe};

    #[repr(align(8))]
    struct Words([u32; 4]);
    impl AsRef<[u8]> for Words {
        fn as_ref(&self) -> &[u8] { bytemuck::cast_slice(&self.0) }
    }
    let raw = Arc::new(Words([0x0102_0304, 0x8000_00fe, 0, u32::MAX]));
    let all = raw.as_ref().as_ref();
    assert_eq!(all.as_ptr() as usize % 8, 0);
    for range in [0..0, 0..16, 4..12, 0..3, 1..5, 2..6, 3..7, 1..1] {
        let bytes = &all[range.clone()];
        let data = crate::flat::loaded_probe_section(raw.clone(), range.clone());
        let image = Image { count: 0, sections: vec![data] };
        let idx = DenseIndex::new(&image, 1);
        let got = catch_unwind(AssertUnwindSafe(|| idx.as_slice()));
        let independent = bytemuck::try_cast_slice::<_, u32>(bytes);
        let (relation, value) = match got {
            Ok(words) => {
                assert_eq!(words, independent.unwrap());
                ("aligned", format!("{words:?}"))
            }
            Err(_) if range.start % 4 == 0 => {
                assert_eq!(independent.unwrap_err(), bytemuck::PodCastError::OutputSliceWouldHaveSlop);
                ("aligned", "null".to_owned())
            }
            Err(_) => {
                assert_eq!(independent.unwrap_err(), bytemuck::PodCastError::TargetAlignmentGreaterAndInputNotAligned);
                ("misaligned", "null".to_owned())
            }
        };
        println!("dense-range\t{}\t{}\t{all:?}\t{relation}\t{value}", range.start, range.end);
    }
}
