pub(crate) fn check_rejection_values() {
    use Rejection::*;
    let variants = [
        Eof, Format, HashOrAbi, Identity, DeclarationCount, Size, SectionSize, Directory,
        SectionOffset, SectionBounds, SectionCount, Counts, HintIndex, TableCapacity,
    ];
    assert_eq!(variants.len(), std::mem::variant_count::<Rejection>());
    for variant in variants {
        let error = variant.into_io();
        let kind = error.kind();
        if variant == Eof {
            let short_read = (&[][..]).read_exact(&mut [0]).unwrap_err();
            assert_eq!(kind, io::ErrorKind::UnexpectedEof);
            assert_eq!(error.to_string(), short_read.to_string());
        } else {
            assert_eq!(kind, io::ErrorKind::InvalidData);
        }
        println!("rejection\t{variant:?}\t{kind:?}\t{error}");
    }
}

pub(crate) fn loaded_probe_section(backing: Backing, range: std::ops::Range<usize>) -> Data {
    Data::Loaded(Mapped(backing), range)
}
