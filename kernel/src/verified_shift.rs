//! Digit-based right shift, shared with its unbounded arithmetic proof.
#[cfg(verus)]
use crate::biguint_api::number;
#[cfg(verus)]
use crate::shift_model::*;
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
#[cfg(verus)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus)]
use vstd::prelude::*;

verified_fn! {
    pub(crate) fn shift_one(digits:&mut [u32]) -> (result:())
    [ ensures final(digits).len()==old(digits).len(),
            forall |i:int| 0<=i<old(digits).len() ==> #[trigger] final(digits)@[i]==one(old(digits)@,i),
            digits_value(final(digits)@)==digits_value(old(digits)@)/2, ]
    {
        let _before=snapshot!(digits@);
        let mut index=0usize;
        verified_while! { (index<digits.len()) [ invariant _before@==old(digits)@,digits.len()==_before@.len(),index<=digits.len(),
                forall |i:int| 0<=i<digits.len() ==> if i<index {#[trigger] digits@[i]==one(_before@,i)} else {digits@[i]==_before@[i]},
            decreases digits.len()-index, ] {
            let low=digits[index]/2;
            let carry=if index+1<digits.len() && digits[index+1]%2==1 {2147483648u32} else {0u32};
            digits[index]=low+carry;
            index+=1;
        } }
        proof! {one_value(_before@,digits@);}
    }
}

verified_fn! {
    pub(crate) fn shift_bits(digits:&mut [u32],bits:u32) -> (result:())
    [ ensures final(digits).len()==old(digits).len(),
            digits_value(final(digits)@)==digits_value(old(digits)@)/p2(bits as nat), ]
    {
        let _original=snapshot!(digits_value(digits@));
        let mut count=0u32;
        proof! {assert(p2(0)==1) by {reveal(p2);}}
        verified_while! { (count<bits) [ invariant _original@==digits_value(old(digits)@),digits.len()==old(digits).len(),count<=bits,
                digits_value(digits@)==_original@/p2(count as nat),
            decreases bits-count, ] {
            shift_one(digits);
            proof! {
                p2_positive(count as nat);
                lemma_div_denominator(_original@ as int,p2(count as nat) as int,2);
                assert(p2(count as nat+1)==2*p2(count as nat));
            }
            count+=1;
        } }
    }
}

verified_fn! {
    pub(crate) fn as_usize(value:&BigUint) -> (result:Option<usize>)
    [ ensures match result {Some(n)=>number(*value)==n,None=>number(*value)>usize::MAX}, ]
    {
        let raw=value.to_u64()?;
        if raw>usize::MAX as u64 {None} else {Some(raw as usize)}
    }
}

verified_fn! {
    pub(crate) fn shift_right(value:BigUint,count:&BigUint) -> (result:BigUint)
    [ ensures number(result)==number(value)/p2(number(*count)), ]
    {
        if count.to_u64()==Some(0) {
            proof! {assert(number(*count)==0);assert(p2(0)==1) by {reveal(p2);}}
            return value;
        }
        let mut quotient=count.to_u32_digits();
        let bits=if quotient.is_empty() {0} else {quotient[0]%32};
        proof! {remainder(quotient@);}
        shift_bits(&mut quotient,5);
        let quotient=BigUint::new(quotient);
        proof! {assert(p2(5)==32) by {reveal(p2);assert(p2(5)==32) by(compute);}
            lemma_fundamental_div_mod(number(*count) as int,32);}
        let mut digits=value.to_u32_digits();
        let words=match as_usize(&quotient) {
            Some(words)=>words,
            None=>{
                proof! {exhausted(digits@,number(*count),number(quotient));}
                return BigUint::zero();
            },
        };
        if words>=digits.len() {
            proof! {exhausted(digits@,number(*count),words as nat);}
            return BigUint::zero();
        }
        let _before=snapshot!(digits@);
        proof! {drop_digits(_before@,words as nat);}
        let mut suffix=digits.split_off(words);
        shift_bits(&mut suffix,bits);
        proof! {composition(number(value),number(*count),words as nat,bits as nat);}
        BigUint::new(suffix)
    }
}
