// Erasure adapters for the generic executable scope traversal. These macros
// preserve executable body tokens; only contracts and ghost snapshots erase.
#[cfg(not(verus))]
macro_rules! snapshot {
    ($($expression:tt)*) => {
        std::marker::PhantomData::<()>
    };
}
#[cfg(verus)]
macro_rules! snapshot {
    ($($expression:tt)*) => { verus_exec_expr!(Ghost($($expression)*)) };
}

#[cfg(not(verus))]
macro_rules! verified_while {
    (($condition:expr) [$($contract:tt)*] $body:block) => {
        while $condition $body
    };
}
#[cfg(verus)]
macro_rules! verified_while {
    (($condition:expr) [$($contract:tt)*] $body:block) => {
        verus_exec_expr!(while $condition $($contract)* $body)
    };
}

#[cfg(not(verus))]
macro_rules! verified_generic_fn {
    ($(#[$attribute:meta])* $vis:vis fn $name:ident<$generic:ident: $bound:path>
        ($($arg:ident: $ty:ty),* $(,)?) -> ($ret:ident: $out:ty)
        [$($contract:tt)*] $body:block) => {
        $(#[$attribute])* $vis fn $name<$generic: $bound>($($arg: $ty),*) -> $out $body
    };
}
#[cfg(verus)]
macro_rules! verified_generic_fn {
    ($(#[$attribute:meta])* $vis:vis fn $name:ident<$generic:ident: $bound:path>
        ($($arg:ident: $ty:ty),* $(,)?) -> ($ret:ident: $out:ty)
        [$($contract:tt)*] $body:block) => {
        verus! { $(#[$attribute])* $vis fn $name<$generic: $bound>($($arg: $ty),*)
            -> ($ret: $out) $($contract)* $body }
    };
}

#[cfg(not(verus))]
macro_rules! verified_trait {
    ([$($header:tt)*] {
        $(fn $name:ident($($args:tt)*) -> ($ret:ident: $out:ty) [$($contract:tt)*];)*
    }) => {
        $($header)* { $(fn $name($($args)*) -> $out;)* }
    };
}
#[cfg(verus)]
macro_rules! verified_trait {
    ([$($header:tt)*] {
        $(fn $name:ident($($args:tt)*) -> ($ret:ident: $out:ty) [$($contract:tt)*];)*
    }) => {
        verus! { $($header)* { $(fn $name($($args)*) -> ($ret: $out) $($contract)*;)* } }
    };
}
