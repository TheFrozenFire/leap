use vstd::prelude::*;
verus! {
    pub enum Tree {
        Var(nat),
        Atom(u32),
        App(Box<Tree>, Box<Tree>),
        Bind(bool, Box<Tree>, Box<Tree>),
        Let(Box<Tree>, Box<Tree>, Box<Tree>),
        Proj(u32, u32, Box<Tree>),
    }
    pub type Env<V> = spec_fn(nat) -> V;
    pub type Algebra<V> = (
        spec_fn(u32) -> V,
        spec_fn(V,V) -> V,
        spec_fn(bool,V,spec_fn(V)->V) -> V,
        spec_fn(u32,u32,V) -> V,
    );
    pub open spec fn extensional<V>(algebra: Algebra<V>) -> bool {
        forall |k:bool, d:V, f:spec_fn(V)->V, g:spec_fn(V)->V|
            (forall |x:V| #[trigger] f(x) == g(x)) ==> #[trigger] (algebra.2)(k,d,f) == #[trigger] (algebra.2)(k,d,g)
    }
    pub open spec fn push<V>(env: Env<V>, x: V) -> Env<V> {
        |i:nat| if i == 0 { x } else { env((i-1) as nat) }
    }
    pub open spec fn lift_renaming(f: spec_fn(nat)->nat) -> spec_fn(nat)->nat {
        |i:nat| if i == 0 { 0 } else { f((i-1) as nat)+1 }
    }
    pub open spec fn rename(t: Tree, f: spec_fn(nat)->nat) -> Tree
        decreases t,
    {
        match t {
            Tree::Var(i) => Tree::Var(f(i)),
            Tree::Atom(a) => Tree::Atom(a),
            Tree::App(a,b) => Tree::App(Box::new(rename(*a,f)),Box::new(rename(*b,f))),
            Tree::Bind(k,a,b) => Tree::Bind(k,Box::new(rename(*a,f)),Box::new(rename(*b,lift_renaming(f)))),
            Tree::Let(a,v,b) => Tree::Let(Box::new(rename(*a,f)),Box::new(rename(*v,f)),Box::new(rename(*b,lift_renaming(f)))),
            Tree::Proj(n,i,a) => Tree::Proj(n,i,Box::new(rename(*a,f))),
        }
    }
    pub open spec fn reading<V>(t: Tree, env: Env<V>, algebra: Algebra<V>) -> V
        decreases t,
    {
        match t {
            Tree::Var(i) => env(i),
            Tree::Atom(a) => (algebra.0)(a),
            Tree::App(a,b) => (algebra.1)(reading(*a,env,algebra),reading(*b,env,algebra)),
            Tree::Bind(k,a,b) => (algebra.2)(k,reading(*a,env,algebra),|x:V| reading(*b,push(env,x),algebra)),
            Tree::Let(_,v,b) => reading(*b,push(env,reading(*v,env,algebra)),algebra),
            Tree::Proj(n,i,a) => (algebra.3)(n,i,reading(*a,env,algebra)),
        }
    }
    pub proof fn renaming_environment<V>(f: spec_fn(nat)->nat, env: Env<V>, x: V)
        ensures (|i:nat| push(env,x)(lift_renaming(f)(i))) == push(|i:nat| env(f(i)),x),
    {
        assert((|i:nat| push(env,x)(lift_renaming(f)(i))) =~= push(|i:nat| env(f(i)),x));
    }
    pub proof fn renaming_reading<V>(t: Tree, f: spec_fn(nat)->nat, env: Env<V>, algebra: Algebra<V>)
        ensures reading(rename(t,f),env,algebra) == reading(t,|i:nat|env(f(i)),algebra),
        decreases t,
    {
        all_algebras_extensional(algebra);
        reveal_with_fuel(reading, 3);
        reveal_with_fuel(rename, 2);
        match t {
            Tree::Var(_) | Tree::Atom(_) => {},
            Tree::App(a,b) => {
                renaming_reading(*a,f,env,algebra);
                renaming_reading(*b,f,env,algebra);
                assert(reading(rename(t,f),env,algebra) == reading(t,|i:nat|env(f(i)),algebra));
            },
            Tree::Bind(k,a,b) => {
                renaming_reading(*a,f,env,algebra);
                assert forall |x:V| reading(rename(*b,lift_renaming(f)),push(env,x),algebra)
                    == reading(*b,push(|i:nat|env(f(i)),x),algebra) by {
                    renaming_reading(*b,lift_renaming(f),push(env,x),algebra);
                    renaming_environment(f,env,x);
                }
                assert((|x:V| reading(rename(*b,lift_renaming(f)),push(env,x),algebra)) =~=
                    (|x:V| reading(*b,push(|i:nat|env(f(i)),x),algebra)));
                assert(reading(rename(t,f),env,algebra) == reading(t,|i:nat|env(f(i)),algebra));
            },
            Tree::Let(_,v,b) => {
                renaming_reading(*v,f,env,algebra);
                let x = reading(*v,|i:nat|env(f(i)),algebra);
                renaming_reading(*b,lift_renaming(f),push(env,x),algebra);
                renaming_environment(f,env,x);
                assert(reading(rename(t,f),env,algebra) == reading(t,|i:nat|env(f(i)),algebra));
            },
            Tree::Proj(_,_,a) => { renaming_reading(*a,f,env,algebra); },
        }
    }
    pub open spec fn increment() -> spec_fn(nat)->nat { |j:nat| j+1 }
    pub open spec fn lift_substitution(sigma: spec_fn(nat)->Tree) -> spec_fn(nat)->Tree {
        |i:nat| if i == 0 { Tree::Var(0) }
            else { rename(sigma((i-1) as nat),increment()) }
    }
    pub open spec fn substitute(t: Tree, sigma: spec_fn(nat)->Tree) -> Tree
        decreases t,
    {
        match t {
            Tree::Var(i) => sigma(i),
            Tree::Atom(a) => Tree::Atom(a),
            Tree::App(a,b) => Tree::App(Box::new(substitute(*a,sigma)),Box::new(substitute(*b,sigma))),
            Tree::Bind(k,a,b) => Tree::Bind(k,Box::new(substitute(*a,sigma)),Box::new(substitute(*b,lift_substitution(sigma)))),
            Tree::Let(a,v,b) => Tree::Let(Box::new(substitute(*a,sigma)),Box::new(substitute(*v,sigma)),Box::new(substitute(*b,lift_substitution(sigma)))),
            Tree::Proj(n,i,a) => Tree::Proj(n,i,Box::new(substitute(*a,sigma))),
        }
    }
    pub proof fn substitution_environment<V>(sigma: spec_fn(nat)->Tree, env: Env<V>, x:V, algebra:Algebra<V>)
        ensures (|i:nat|reading(lift_substitution(sigma)(i),push(env,x),algebra))
            == push(|i:nat|reading(sigma(i),env,algebra),x),
    {
        reveal_with_fuel(reading,2);
        assert forall |i:nat| #[trigger] reading(lift_substitution(sigma)(i),push(env,x),algebra)
            == push(|j:nat|reading(sigma(j),env,algebra),x)(i) by {
            if i > 0 {
                renaming_reading(sigma((i-1) as nat),increment(),push(env,x),algebra);
                assert((|j:nat|push(env,x)(increment()(j))) =~= env);
            }
        }
        assert((|i:nat|reading(lift_substitution(sigma)(i),push(env,x),algebra)) =~=
            push(|i:nat|reading(sigma(i),env,algebra),x));
    }
    pub proof fn substitution_reading<V>(t: Tree, sigma: spec_fn(nat)->Tree, env:Env<V>, algebra:Algebra<V>)
        ensures reading(substitute(t,sigma),env,algebra)
            == reading(t,|i:nat|reading(sigma(i),env,algebra),algebra),
        decreases t,
    {
        all_algebras_extensional(algebra);
        reveal_with_fuel(reading,3);
        reveal_with_fuel(substitute,2);
        match t {
            Tree::Var(_) | Tree::Atom(_) => {},
            Tree::App(a,b) => {
                substitution_reading(*a,sigma,env,algebra);
                substitution_reading(*b,sigma,env,algebra);
            },
            Tree::Bind(k,a,b) => {
                substitution_reading(*a,sigma,env,algebra);
                assert forall |x:V| reading(substitute(*b,lift_substitution(sigma)),push(env,x),algebra)
                    == reading(*b,push(|i:nat|reading(sigma(i),env,algebra),x),algebra) by {
                    substitution_reading(*b,lift_substitution(sigma),push(env,x),algebra);
                    substitution_environment(sigma,env,x,algebra);
                }
                assert((|x:V|reading(substitute(*b,lift_substitution(sigma)),push(env,x),algebra)) =~=
                    (|x:V|reading(*b,push(|i:nat|reading(sigma(i),env,algebra),x),algebra)));
            },
            Tree::Let(_,v,b) => {
                substitution_reading(*v,sigma,env,algebra);
                let x = reading(*v,|i:nat|reading(sigma(i),env,algebra),algebra);
                substitution_reading(*b,lift_substitution(sigma),push(env,x),algebra);
                substitution_environment(sigma,env,x,algebra);
            },
            Tree::Proj(_,_,a) => substitution_reading(*a,sigma,env,algebra),
        }
    }

    pub open spec fn single(value:Tree) -> spec_fn(nat)->Tree {
        |i:nat| if i == 0 { value } else { Tree::Var((i-1) as nat) }
    }
    pub proof fn single_substitution_reading<V>(body:Tree,value:Tree,env:Env<V>,algebra:Algebra<V>)
        ensures reading(substitute(body,single(value)),env,algebra)
            == reading(body,push(env,reading(value,env,algebra)),algebra),
    {
        reveal_with_fuel(reading,2);
        substitution_reading(body,single(value),env,algebra);
        assert((|i:nat|reading(single(value)(i),env,algebra)) =~= push(env,reading(value,env,algebra)));
    }
    pub open spec fn beta_law<V>(algebra:Algebra<V>,member:spec_fn(V,V)->bool) -> bool {
        forall |domain:V, f:spec_fn(V)->V, argument:V| member(argument,domain)
            ==> #[trigger] (algebra.1)((algebra.2)(true,domain,f),argument) == f(argument)
    }
    pub proof fn beta_substitution<V>(domain:Tree,body:Tree,value:Tree,env:Env<V>,algebra:Algebra<V>,member:spec_fn(V,V)->bool)
        requires beta_law(algebra,member),
            member(reading(value,env,algebra),reading(domain,env,algebra)),
        ensures reading(Tree::App(Box::new(Tree::Bind(true,Box::new(domain),Box::new(body))),Box::new(value)),env,algebra)
            == reading(substitute(body,single(value)),env,algebra),
    {
        all_algebras_extensional(algebra);
        reveal_with_fuel(reading,3);
        single_substitution_reading(body,value,env,algebra);
    }
    pub proof fn zeta_substitution<V>(domain:Tree,value:Tree,body:Tree,env:Env<V>,algebra:Algebra<V>)
        ensures reading(Tree::Let(Box::new(domain),Box::new(value),Box::new(body)),env,algebra)
            == reading(substitute(body,single(value)),env,algebra),
    {
        single_substitution_reading(body,value,env,algebra);
    }

    // The algebra hypotheses allow an inhabited domain; the semantic theorems
    // are not consequences of inconsistent or universally empty premises.
    pub open spec fn inhabited_example() -> Algebra<bool> {
        (|n:u32| n % 2 == 0,
         |f:bool,a:bool| f,
         |k:bool,d:bool,f:spec_fn(bool)->bool| if d { f(false) } else { true },
         |n:u32,i:u32,v:bool| v)
    }
    pub open spec fn example_member() -> spec_fn(bool,bool)->bool {
        |a:bool,d:bool| d && !a
    }
    pub proof fn hypotheses_have_an_inhabited_instance()
        ensures extensional(inhabited_example()), beta_law(inhabited_example(),example_member()),
            example_member()(false,true),
    {}

    pub proof fn reading_environment_extensional<V>(t:Tree,env1:Env<V>,env2:Env<V>,algebra:Algebra<V>)
        requires forall |i:nat| #[trigger] env1(i) == env2(i),
        ensures reading(t,env1,algebra) == reading(t,env2,algebra),
    {
        assert(env1 =~= env2);
    }
    pub proof fn all_algebras_extensional<V>(algebra:Algebra<V>)
        ensures extensional(algebra),
    {
        assert forall |k:bool,d:V,f:spec_fn(V)->V,g:spec_fn(V)->V|
            (forall |x:V| #[trigger] f(x) == g(x))
            implies #[trigger] (algebra.2)(k,d,f) == #[trigger] (algebra.2)(k,d,g) by {
            assert(f =~= g);
        }
    }

    pub open spec fn compose(f:spec_fn(nat)->nat,g:spec_fn(nat)->nat) -> spec_fn(nat)->nat {
        |i:nat| g(f(i))
    }
    pub proof fn lift_composition(f:spec_fn(nat)->nat,g:spec_fn(nat)->nat)
        ensures lift_renaming(compose(f,g)) == compose(lift_renaming(f),lift_renaming(g)),
    {
        assert(lift_renaming(compose(f,g)) =~= compose(lift_renaming(f),lift_renaming(g)));
    }
    pub proof fn renaming_composition(t:Tree,f:spec_fn(nat)->nat,g:spec_fn(nat)->nat)
        ensures rename(rename(t,f),g) == rename(t,compose(f,g)),
        decreases t,
    {
        reveal_with_fuel(rename,3);
        match t {
            Tree::Var(_) | Tree::Atom(_) => {},
            Tree::App(a,b) => { renaming_composition(*a,f,g); renaming_composition(*b,f,g); },
            Tree::Bind(_,a,b) => {
                renaming_composition(*a,f,g);
                renaming_composition(*b,lift_renaming(f),lift_renaming(g));
                lift_composition(f,g);
            },
            Tree::Let(a,v,b) => {
                renaming_composition(*a,f,g); renaming_composition(*v,f,g);
                renaming_composition(*b,lift_renaming(f),lift_renaming(g));
                lift_composition(f,g);
            },
            Tree::Proj(_,_,a) => renaming_composition(*a,f,g),
        }
    }
    pub open spec fn offset(cutoff:nat,amount:nat) -> spec_fn(nat)->nat {
        |i:nat| if i < cutoff { i } else { i+amount }
    }
    pub proof fn lifted_offset(cutoff:nat,amount:nat)
        ensures lift_renaming(offset(cutoff,amount)) == offset(cutoff+1,amount),
    {
        assert(lift_renaming(offset(cutoff,amount)) =~= offset(cutoff+1,amount));
    }
    pub proof fn shifts_compose(t:Tree,a:nat,b:nat)
        ensures rename(rename(t,offset(0,a)),offset(0,b)) == rename(t,offset(0,a+b)),
    {
        renaming_composition(t,offset(0,a),offset(0,b));
        assert(compose(offset(0,a),offset(0,b)) =~= offset(0,a+b));
    }
    pub open spec fn at_depth(value:Tree,depth:nat) -> spec_fn(nat)->Tree {
        |i:nat| if i < depth { Tree::Var(i) } else if i == depth {
            rename(value,offset(0,depth))
        } else { Tree::Var((i-1) as nat) }
    }
    pub proof fn lifted_at_depth(value:Tree,depth:nat)
        ensures lift_substitution(at_depth(value,depth)) == at_depth(value,depth+1),
    {
        assert(increment() =~= offset(0,1));
        shifts_compose(value,depth,1);
        assert forall |i:nat| #[trigger] lift_substitution(at_depth(value,depth))(i)
            == at_depth(value,depth+1)(i) by {
            if i > 0 && i == depth+1 {
                assert(rename(rename(value,offset(0,depth)),increment()) == rename(value,offset(0,depth+1)));
            }
        }
        assert(lift_substitution(at_depth(value,depth)) =~= at_depth(value,depth+1));
    }
    pub open spec fn substitute_at(t:Tree,value:Tree,depth:nat) -> Tree
        decreases t,
    {
        match t {
            Tree::Var(i) => at_depth(value,depth)(i),
            Tree::Atom(a) => Tree::Atom(a),
            Tree::App(a,b) => Tree::App(Box::new(substitute_at(*a,value,depth)),Box::new(substitute_at(*b,value,depth))),
            Tree::Bind(k,a,b) => Tree::Bind(k,Box::new(substitute_at(*a,value,depth)),Box::new(substitute_at(*b,value,depth+1))),
            Tree::Let(a,v,b) => Tree::Let(Box::new(substitute_at(*a,value,depth)),Box::new(substitute_at(*v,value,depth)),Box::new(substitute_at(*b,value,depth+1))),
            Tree::Proj(n,i,a) => Tree::Proj(n,i,Box::new(substitute_at(*a,value,depth))),
        }
    }
    pub proof fn substitution_at_refines_general(t:Tree,value:Tree,depth:nat)
        ensures substitute_at(t,value,depth) == substitute(t,at_depth(value,depth)),
        decreases t,
    {
        reveal_with_fuel(substitute_at,2);
        reveal_with_fuel(substitute,2);
        match t {
            Tree::Var(_) | Tree::Atom(_) => {},
            Tree::App(a,b) => {
                substitution_at_refines_general(*a,value,depth);
                substitution_at_refines_general(*b,value,depth);
            },
            Tree::Bind(_,a,b) => {
                substitution_at_refines_general(*a,value,depth);
                substitution_at_refines_general(*b,value,depth+1);
                lifted_at_depth(value,depth);
            },
            Tree::Let(a,v,b) => {
                substitution_at_refines_general(*a,value,depth);
                substitution_at_refines_general(*v,value,depth);
                substitution_at_refines_general(*b,value,depth+1);
                lifted_at_depth(value,depth);
            },
            Tree::Proj(_,_,a) => substitution_at_refines_general(*a,value,depth),
        }
    }

    pub open spec fn identity() -> spec_fn(nat)->nat { |i:nat|i }
    pub proof fn renaming_identity(t:Tree)
        ensures rename(t,identity()) == t,
        decreases t,
    {
        reveal_with_fuel(rename,2);
        assert(lift_renaming(identity()) =~= identity());
        match t {
            Tree::Var(_) | Tree::Atom(_) => {},
            Tree::App(a,b) => { renaming_identity(*a); renaming_identity(*b); },
            Tree::Bind(_,a,b) => { renaming_identity(*a); renaming_identity(*b); },
            Tree::Let(a,v,b) => { renaming_identity(*a); renaming_identity(*v); renaming_identity(*b); },
            Tree::Proj(_,_,a) => renaming_identity(*a),
        }
    }
    pub proof fn at_depth_zero(value:Tree)
        ensures at_depth(value,0) == single(value),
    {
        renaming_identity(value);
        assert(offset(0,0) =~= identity());
        assert(at_depth(value,0) =~= single(value));
    }
    pub proof fn depth_zero_substitution_reading<V>(body:Tree,value:Tree,env:Env<V>,algebra:Algebra<V>)
        ensures reading(substitute_at(body,value,0),env,algebra)
            == reading(body,push(env,reading(value,env,algebra)),algebra),
    {
        substitution_at_refines_general(body,value,0);
        at_depth_zero(value);
        single_substitution_reading(body,value,env,algebra);
    }
    pub open spec fn block(values:Seq<Tree>,depth:nat) -> spec_fn(nat)->Tree {
        |i:nat| if i < depth { Tree::Var(i) }
            else if i-depth < values.len() { rename(values[values.len()-1-(i-depth)],offset(0,depth)) }
            else { Tree::Var((i-values.len()) as nat) }
    }
    pub proof fn lifted_block(values:Seq<Tree>,depth:nat)
        ensures lift_substitution(block(values,depth)) == block(values,depth+1),
    {
        assert(increment() =~= offset(0,1));
        assert forall |i:nat| #[trigger] lift_substitution(block(values,depth))(i)
            == block(values,depth+1)(i) by {
            if i > depth && i-1-depth < values.len() {
                let j = values.len()-1-(i-1-depth);
                shifts_compose(values[j],depth,1);
            }
        }
        assert(lift_substitution(block(values,depth)) =~= block(values,depth+1));
    }
    pub open spec fn substitute_block(t:Tree,values:Seq<Tree>,depth:nat) -> Tree
        decreases t,
    {
        match t {
            Tree::Var(i) => block(values,depth)(i),
            Tree::Atom(a) => Tree::Atom(a),
            Tree::App(a,b) => Tree::App(Box::new(substitute_block(*a,values,depth)),Box::new(substitute_block(*b,values,depth))),
            Tree::Bind(k,a,b) => Tree::Bind(k,Box::new(substitute_block(*a,values,depth)),Box::new(substitute_block(*b,values,depth+1))),
            Tree::Let(a,v,b) => Tree::Let(Box::new(substitute_block(*a,values,depth)),Box::new(substitute_block(*v,values,depth)),Box::new(substitute_block(*b,values,depth+1))),
            Tree::Proj(n,i,a) => Tree::Proj(n,i,Box::new(substitute_block(*a,values,depth))),
        }
    }
    pub proof fn block_refines_general(t:Tree,values:Seq<Tree>,depth:nat)
        ensures substitute_block(t,values,depth) == substitute(t,block(values,depth)),
        decreases t,
    {
        reveal_with_fuel(substitute_block,2);
        reveal_with_fuel(substitute,2);
        match t {
            Tree::Var(_) | Tree::Atom(_) => {},
            Tree::App(a,b) => { block_refines_general(*a,values,depth); block_refines_general(*b,values,depth); },
            Tree::Bind(_,a,b) => {
                block_refines_general(*a,values,depth); block_refines_general(*b,values,depth+1);
                lifted_block(values,depth);
            },
            Tree::Let(a,v,b) => {
                block_refines_general(*a,values,depth); block_refines_general(*v,values,depth);
                block_refines_general(*b,values,depth+1); lifted_block(values,depth);
            },
            Tree::Proj(_,_,a) => block_refines_general(*a,values,depth),
        }
    }
    pub open spec fn block_env<V>(values:Seq<Tree>,env:Env<V>,algebra:Algebra<V>) -> Env<V> {
        |i:nat| if i < values.len() { reading(values[values.len()-1-i],env,algebra) }
            else { env((i-values.len()) as nat) }
    }
    pub proof fn block_substitution_reading<V>(t:Tree,values:Seq<Tree>,env:Env<V>,algebra:Algebra<V>)
        ensures reading(substitute_block(t,values,0),env,algebra) == reading(t,block_env(values,env,algebra),algebra),
    {
        block_refines_general(t,values,0);
        substitution_reading(t,block(values,0),env,algebra);
        assert(offset(0,0) =~= identity());
        assert forall |i:nat| #[trigger] reading(block(values,0)(i),env,algebra)
            == block_env(values,env,algebra)(i) by {
            if i < values.len() { renaming_identity(values[values.len()-1-i]); }
        }
        assert((|i:nat|reading(block(values,0)(i),env,algebra)) =~= block_env(values,env,algebra));
    }

    pub open spec fn max_bound(a:nat,b:nat) -> nat { if a >= b { a } else { b } }
    pub open spec fn predecessor(a:nat) -> nat { if a == 0 { 0 } else { (a-1) as nat } }
    pub open spec fn loose(t:Tree) -> nat
        decreases t,
    {
        match t {
            Tree::Var(i) => i+1,
            Tree::Atom(_) => 0,
            Tree::App(a,b) => max_bound(loose(*a),loose(*b)),
            Tree::Bind(_,a,b) => max_bound(loose(*a),predecessor(loose(*b))),
            Tree::Let(a,v,b) => max_bound(loose(*a),max_bound(loose(*v),predecessor(loose(*b)))),
            Tree::Proj(_,_,a) => loose(*a),
        }
    }
    pub proof fn closed_shift_identity(t:Tree,cutoff:nat,amount:nat)
        requires loose(t) <= cutoff,
        ensures rename(t,offset(cutoff,amount)) == t,
        decreases t,
    {
        reveal_with_fuel(rename,2);
        match t {
            Tree::Var(_) | Tree::Atom(_) => {},
            Tree::App(a,b) => { closed_shift_identity(*a,cutoff,amount); closed_shift_identity(*b,cutoff,amount); },
            Tree::Bind(_,a,b) => {
                closed_shift_identity(*a,cutoff,amount);
                closed_shift_identity(*b,cutoff+1,amount);
                lifted_offset(cutoff,amount);
            },
            Tree::Let(a,v,b) => {
                closed_shift_identity(*a,cutoff,amount); closed_shift_identity(*v,cutoff,amount);
                closed_shift_identity(*b,cutoff+1,amount); lifted_offset(cutoff,amount);
            },
            Tree::Proj(_,_,a) => closed_shift_identity(*a,cutoff,amount),
        }
    }
    pub proof fn closed_substitution_identity(t:Tree,sigma:spec_fn(nat)->Tree,depth:nat)
        requires loose(t) <= depth,
            forall |i:nat| i < depth ==> #[trigger] sigma(i) == Tree::Var(i),
        ensures substitute(t,sigma) == t,
        decreases t,
    {
        reveal_with_fuel(substitute,2);
        match t {
            Tree::Var(_) | Tree::Atom(_) => {},
            Tree::App(a,b) => {
                closed_substitution_identity(*a,sigma,depth);
                closed_substitution_identity(*b,sigma,depth);
            },
            Tree::Bind(_,a,b) => {
                closed_substitution_identity(*a,sigma,depth);
                assert forall |i:nat| i < depth+1
                    implies #[trigger] lift_substitution(sigma)(i) == Tree::Var(i) by {}
                closed_substitution_identity(*b,lift_substitution(sigma),depth+1);
            },
            Tree::Let(a,v,b) => {
                closed_substitution_identity(*a,sigma,depth);
                closed_substitution_identity(*v,sigma,depth);
                assert forall |i:nat| i < depth+1
                    implies #[trigger] lift_substitution(sigma)(i) == Tree::Var(i) by {}
                closed_substitution_identity(*b,lift_substitution(sigma),depth+1);
            },
            Tree::Proj(_,_,a) => closed_substitution_identity(*a,sigma,depth),
        }
    }
    pub proof fn closed_single_identity(t:Tree,value:Tree,depth:nat)
        requires loose(t) <= depth,
        ensures substitute_at(t,value,depth) == t,
    {
        substitution_at_refines_general(t,value,depth);
        closed_substitution_identity(t,at_depth(value,depth),depth);
    }
    pub proof fn singleton_scope_block(t:Tree,values:Seq<Tree>,depth:nat)
        requires loose(t)<=depth+1,values.len()>0,
        ensures substitute_block(t,values,depth)==substitute_at(t,values.last(),depth),
        decreases t,
    {
        reveal_with_fuel(substitute_block,2);reveal_with_fuel(substitute_at,2);
        match t {
            Tree::App(a,b)=>{singleton_scope_block(*a,values,depth);singleton_scope_block(*b,values,depth);},
            Tree::Bind(_,a,b)=>{singleton_scope_block(*a,values,depth);singleton_scope_block(*b,values,depth+1);},
            Tree::Let(a,v,b)=>{singleton_scope_block(*a,values,depth);singleton_scope_block(*v,values,depth);singleton_scope_block(*b,values,depth+1);},
            Tree::Proj(_,_,a)=>singleton_scope_block(*a,values,depth),_=>{},
        }
    }
    pub proof fn empty_block_identity(t:Tree,depth:nat)
        ensures substitute_block(t,Seq::empty(),depth)==t,
        decreases t,
    {
        reveal_with_fuel(substitute_block,2);
        match t {
            Tree::App(a,b)=>{empty_block_identity(*a,depth);empty_block_identity(*b,depth);},
            Tree::Bind(_,a,b)=>{empty_block_identity(*a,depth);empty_block_identity(*b,depth+1);},
            Tree::Let(a,v,b)=>{empty_block_identity(*a,depth);empty_block_identity(*v,depth);empty_block_identity(*b,depth+1);},
            Tree::Proj(_,_,a)=>empty_block_identity(*a,depth),_=>{},
        }
    }
    pub proof fn closed_block_identity(t:Tree,values:Seq<Tree>,depth:nat)
        requires loose(t) <= depth,
        ensures substitute_block(t,values,depth) == t,
    {
        block_refines_general(t,values,depth);
        closed_substitution_identity(t,block(values,depth),depth);
    }

}
fn main() {}
