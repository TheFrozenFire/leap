//! Opaque type for the general-purpose hash builder. No hash law is assumed.
use vstd::prelude::*;
verus! {
    #[verifier::external_body]
    #[verifier::external_type_specification]
    pub struct ExFxBuildHasher(rustc_hash::FxBuildHasher);
}
