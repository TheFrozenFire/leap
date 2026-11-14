// The executable and verifier consume the same function body tokens.
// Rust erases contracts; Verus checks them. This small adapter is part of the
// verification infrastructure, not a premise about the algorithm's behavior.
#[cfg(not(verus))]
macro_rules! proof {
    ($($body:tt)*) => {};
}
#[cfg(not(verus))]
macro_rules! verified_fn {
    ($(#[$attr:meta])* $vis:vis fn $name:ident<$generic:ident>($($arg:ident: $ty:ty),* $(,)?) -> ($ret:ident: $out:ty)
        [$($contract:tt)*] $body:block) => {
        $(#[$attr])* $vis fn $name<$generic>($($arg: $ty),*) -> $out $body
    };
    ($(#[$attr:meta])* $vis:vis fn $name:ident($($arg:ident: $ty:ty),* $(,)?) -> ($ret:ident: $out:ty)
        [$($contract:tt)*] $body:block) => {
        $(#[$attr])* $vis fn $name($($arg: $ty),*) -> $out $body
    };
}
#[cfg(verus)]
macro_rules! verified_fn {
    ($(#[$attr:meta])* $vis:vis fn $name:ident<$generic:ident>($($arg:ident: $ty:ty),* $(,)?) -> ($ret:ident: $out:ty)
        [$($contract:tt)*] $body:block) => {
        verus! { $(#[$attr])* $vis fn $name<$generic>($($arg: $ty),*) -> ($ret: $out) $($contract)* $body }
    };
    ($(#[$attr:meta])* $vis:vis fn $name:ident($($arg:ident: $ty:ty),* $(,)?) -> ($ret:ident: $out:ty)
        [$($contract:tt)*] $body:block) => {
        verus! { $(#[$attr])* $vis fn $name($($arg: $ty),*) -> ($ret: $out) $($contract)* $body }
    };
}

#[cfg(not(verus))]
macro_rules! verified_items { ($($items:tt)*) => { $($items)* }; }
#[cfg(verus)]
macro_rules! verified_items { ($($items:tt)*) => { verus! { $($items)* } }; }

// Method contracts use the same erasure rule as free-function contracts above.
#[cfg(not(verus))]
macro_rules! verified_methods {
    () => {};
    (type $name:ident = $ty:ty; $($rest:tt)*) => {
        type $name = $ty;
        verified_methods! { $($rest)* }
    };
    ($vis:vis fn $name:ident(&$this:ident $(, $arg:ident: $ty:ty)* $(,)?)
        -> ($ret:ident: $out:ty) [$($contract:tt)*] $body:block $($rest:tt)*) => {
        $vis fn $name(&$this $(, $arg: $ty)*) -> $out $body
        verified_methods! { $($rest)* }
    };
    ($vis:vis fn $name:ident(&mut $this:ident $(, $arg:ident: $ty:ty)* $(,)?)
        -> ($ret:ident: $out:ty) [$($contract:tt)*] $body:block $($rest:tt)*) => {
        $vis fn $name(&mut $this $(, $arg: $ty)*) -> $out $body
        verified_methods! { $($rest)* }
    };
    ($vis:vis fn $name:ident($($arg:ident: $ty:ty),* $(,)?)
        -> ($ret:ident: $out:ty) [$($contract:tt)*] $body:block $($rest:tt)*) => {
        $vis fn $name($($arg: $ty),*) -> $out $body
        verified_methods! { $($rest)* }
    };
}
#[cfg(not(verus))]
macro_rules! verified_impl {
    ([$($header:tt)*] {$($methods:tt)*}) => {
        $($header)* { verified_methods! { $($methods)* } }
    };
}
#[cfg(verus)]
macro_rules! verified_impl {
    ([$($header:tt)*] {$($methods:tt)*}) => {
        verified_impl! { @methods [$($header)*] [] $($methods)* }
    };
    (@methods [$($header:tt)*] [$($done:tt)*]) => {
        verus! { $($header)* { $($done)* } }
    };
    (@methods [$($header:tt)*] [$($done:tt)*]
        type $name:ident = $ty:ty; $($rest:tt)*) => {
        verified_impl! { @methods [$($header)*]
            [$($done)* type $name = $ty;] $($rest)* }
    };
    (@methods [$($header:tt)*] [$($done:tt)*]
        $vis:vis fn $name:ident($($args:tt)*) -> ($ret:ident: $out:ty)
        [$($contract:tt)*] $body:block $($rest:tt)*) => {
        verified_impl! { @methods [$($header)*]
            [$($done)* $vis fn $name($($args)*) -> ($ret: $out) $($contract)* $body]
            $($rest)* }
    };
}
