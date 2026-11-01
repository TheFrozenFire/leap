use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;
verus! {
    pub open spec fn p2(n:nat) -> nat
        decreases n,
    {if n==0 {1} else {2*p2((n-1) as nat)}}
    pub open spec fn digits_value(d:Seq<u32>) -> nat
        decreases d.len(),
    {if d.len()==0 {0} else {d[0] as nat+4294967296nat*digits_value(d.drop_first())}}
    pub open spec fn one(d:Seq<u32>,i:int) -> u32 {
        (d[i] as nat/2+if i+1<d.len() && d[i+1]%2==1 {2147483648nat} else {0nat}) as u32
    }
    pub proof fn one_value(before:Seq<u32>,after:Seq<u32>)
        requires after.len()==before.len(),forall |i:int|0<=i<before.len() ==> #[trigger] after[i]==one(before,i),
        ensures digits_value(after)==digits_value(before)/2,
        decreases before.len(),
    {
        if before.len()>0 {
            assert forall |i:int|0<=i<before.drop_first().len() implies #[trigger] after.drop_first()[i]==one(before.drop_first(),i) by {
                assert(after.drop_first()[i]==after[i+1]);
                assert(before.drop_first()[i]==before[i+1]);
                if i+2<before.len() {assert(before.drop_first()[i+1]==before[i+2]);}
            }
            one_value(before.drop_first(),after.drop_first());
            if before.len()>1 {
                lemma_fundamental_div_mod(digits_value(before.drop_first()) as int,2);
                lemma_fundamental_div_mod(before[0] as int,2);
                lemma_fundamental_div_mod(digits_value(before.drop_first().drop_first()) as int,2);
                assert(digits_value(before.drop_first())%2==before[1]%2);
            }
            lemma_fundamental_div_mod_converse_div(digits_value(before) as int,2,
                digits_value(after) as int,(before[0]%2) as int);
        }
    }
    pub proof fn p2_positive(n:nat)
        ensures p2(n)>0,
        decreases n,
    {if n>0 {p2_positive((n-1) as nat);}}
    pub proof fn p2_add(a:nat,b:nat)
        ensures p2(a+b)==p2(a)*p2(b),
        decreases a,
    {
        reveal_with_fuel(p2,2);
        if a>0 {
            p2_add((a-1) as nat,b);
            let x=p2((a-1) as nat);let y=p2(b);
            assert(2*(x*y)==(2*x)*y) by(nonlinear_arith);
            assert(p2(a+b)==2*p2(((a-1) as nat)+b));
            assert(p2(a)==2*x);
            assert(p2(((a-1) as nat)+b)==x*y);
            assert(p2(a+b)==p2(a)*p2(b));
        } else {
            assert(p2(a)==1);
            assert(p2(a+b)==p2(b));
            assert(1nat*p2(b)==p2(b));
        }
    }
    pub proof fn p2_mono(a:nat,b:nat)
        requires a<=b,
        ensures p2(a)<=p2(b),
        decreases b-a,
    {
        if a<b {p2_mono(a,(b-1) as nat);}
    }
    pub proof fn digits_bound(d:Seq<u32>)
        ensures digits_value(d)<p2(32*d.len()),
        decreases d.len(),
    {
        p2_positive(32*d.len());
        if d.len()>0 {
            digits_bound(d.drop_first());
            p2_add(32,32*d.drop_first().len());
            reveal(p2);
            assert(p2(32)==4294967296) by(compute);
            assert(p2(32*d.len())==4294967296nat*p2(32*d.drop_first().len()));
        }
    }
    pub proof fn drop_digits(d:Seq<u32>,words:nat)
        requires words<=d.len(),
        ensures digits_value(d.skip(words as int))==digits_value(d)/p2(32*words),
        decreases words,
    {
        p2_positive(32*words);
        if words>0 {
            drop_digits(d.drop_first(),(words-1) as nat);
            p2_positive(32*((words-1) as nat));
            lemma_fundamental_div_mod_converse_div(digits_value(d) as int,4294967296,
                digits_value(d.drop_first()) as int,d[0] as int);
            p2_add(32,32*((words-1) as nat));
            assert(p2(32)==4294967296) by {reveal(p2);assert(p2(32)==4294967296) by(compute);}
            assert(p2(32*words)==4294967296nat*p2(32*((words-1) as nat)));
            lemma_div_denominator(digits_value(d) as int,4294967296,p2(32*((words-1) as nat)) as int);
            assert(d.skip(words as int) =~= d.drop_first().skip(words as int-1));
            assert(digits_value(d)/4294967296nat==digits_value(d.drop_first()));
        } else {
            assert(d.skip(0) =~= d);
            reveal(p2);
        }
    }
    pub proof fn exhausted(d:Seq<u32>,count:nat,words:nat)
        requires words>=d.len(),32*words<=count,
        ensures digits_value(d)/p2(count)==0,
    {
        digits_bound(d);
        p2_positive(count);
        p2_mono(32*d.len(),count);
        assert(digits_value(d)<p2(count));
        lemma_fundamental_div_mod_converse_div(digits_value(d) as int,p2(count) as int,0,digits_value(d) as int);
    }
    pub proof fn composition(value:nat,count:nat,words:nat,bits:nat)
        requires words==count/32,bits==count%32,
        ensures (value/p2(32*words))/p2(bits)==value/p2(count),
    {
        p2_positive(32*words);p2_positive(bits);
        lemma_fundamental_div_mod(count as int,32);
        p2_add(32*words,bits);
        lemma_div_denominator(value as int,p2(32*words) as int,p2(bits) as int);
    }
    pub proof fn remainder(d:Seq<u32>)
        ensures digits_value(d)%32==if d.len()==0 {0} else {d[0]%32},
    {
        if d.len()>0 {
            assert(4294967296nat*digits_value(d.drop_first())%32==0);
        }
    }
}
