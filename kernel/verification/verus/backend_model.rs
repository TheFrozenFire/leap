//! Concrete scope-storage model. Hash hints carry no semantic invariant.
use vstd::prelude::*;
use crate::{expr_ast::Node,dag,metadata_model,scope_store,cache_model};
verus! {
    pub open spec fn rigid(node:Node) -> bool {
        match node {Node::Bound(_)|Node::App(..)|Node::Lam(..)|Node::Pi(..)|Node::Let(..)|Node::Proj(..)=>false,_=>true}
    }
    pub open spec fn payloads(nodes:Seq<Node>,flags:Seq<bool>) -> IMap<u32,(Node,bool)> {
        IMap::new(|key:u32|key<nodes.len() && rigid(nodes[key as int]),|key:u32|(nodes[key as int],flags[key as int]))
    }
    pub proof fn payloads_valid(nodes:Seq<Node>,flags:Seq<bool>)
        requires nodes.len()<=u32::MAX as nat+1,flags.len()==nodes.len(),
        ensures forall |i:int| 0<=i<nodes.len() ==> match #[trigger] metadata_model::cells(nodes)[i] {
            dag::Cell::Atom(key)=>payloads(nodes,flags).contains_key(key),_=>true,
        },
    {
        assert forall |i:int| 0<=i<nodes.len() implies match #[trigger] metadata_model::cells(nodes)[i] {
            dag::Cell::Atom(key)=>payloads(nodes,flags).contains_key(key),_=>true,
        } by {
            assert(i==i as u32 as int);
            assert(metadata_model::cells(nodes)[i]==metadata_model::cell(nodes[i],i as nat));
            match nodes[i] {Node::Bound(_)|Node::App(..)|Node::Lam(..)|Node::Pi(..)|Node::Let(..)|Node::Proj(..)=>{},_=>{}}
        }
    }
    pub proof fn payloads_append(nodes:Seq<Node>,flags:Seq<bool>,node:Node,flag:bool)
        requires nodes.len()<=u32::MAX,flags.len()==nodes.len(),!rigid(node),
        ensures payloads(nodes.push(node),flags.push(flag))==payloads(nodes,flags),
    {
        assert forall |key:u32| #[trigger] payloads(nodes.push(node),flags.push(flag)).contains_key(key)
            ==payloads(nodes,flags).contains_key(key) by {
            if key as nat==nodes.len() {assert(!rigid(nodes.push(node)[key as int]));}
        }
        assert(payloads(nodes.push(node),flags.push(flag)) =~= payloads(nodes,flags));
    }
    pub open spec fn meaning(nodes:Seq<dag::Cell>,args:Seq<u32>,kind:u8,key:(u32,u32,u32),result:u32) -> bool {
        if kind==0 {dag::cache_entry(nodes,(key.0 as nat,key.1 as nat,key.2 as nat),result as nat)}
        else if kind==1 {scope_store::abstract_entry(nodes,key.0,key.1,key.2,result)}
        else if kind==2 {scope_store::block_entry(nodes,args,key.0,key.2,result)}
        else {false}
    }
    pub open spec fn meanings(nodes:Seq<dag::Cell>,args:Seq<u32>,kind:u8) -> spec_fn((u32,u32,u32),u32)->bool {
        |key:(u32,u32,u32),result:u32|meaning(nodes,args,kind,key,result)
    }
    pub proof fn entry_extension(old:Seq<dag::Cell>,new:Seq<dag::Cell>,args:Seq<u32>,kind:u8,key:(u32,u32,u32),result:u32)
        requires dag::agrees(old,new,old.len()),meaning(old,args,kind,key,result),
            forall |i:int| 0<=i<args.len() ==> #[trigger] args[i]<old.len(),
        ensures meaning(new,args,kind,key,result),
    {
        dag::unfold_prefix(old,new,old.len(),key.0 as nat);
        dag::unfold_prefix(old,new,old.len(),result as nat);
        if kind==0 {dag::unfold_prefix(old,new,old.len(),key.1 as nat);}
        else if kind==2 {scope_store::arguments_stable(old,new,args);}
    }
    pub proof fn cache_extension(cache:Map<u128,u32>,old:Seq<dag::Cell>,new:Seq<dag::Cell>,args:Seq<u32>,kind:u8)
        requires dag::agrees(old,new,old.len()),cache_model::consistent(cache,meanings(old,args,kind)),
            forall |i:int| 0<=i<args.len() ==> #[trigger] args[i]<old.len(),
        ensures cache_model::consistent(cache,meanings(new,args,kind)),
    {
        assert forall |key:(u32,u32,u32),result:u32| #[trigger] meanings(old,args,kind)(key,result)
            implies meanings(new,args,kind)(key,result) by {entry_extension(old,new,args,kind,key,result);}
        cache_model::strengthen(cache,meanings(old,args,kind),meanings(new,args,kind));
    }
    pub open spec fn read_poly(nodes:Seq<Node>,flags:Seq<bool>,index:nat) -> bool
        decreases index,
    {
        if index>=nodes.len() || index>=flags.len() || !dag::earlier(metadata_model::cell(nodes[index as int],index),index) {false}
        else {match nodes[index as int] {
            Node::Sort(_)|Node::Const(..)=>flags[index as int],
            Node::App(a,b)|Node::Lam(a,b)|Node::Pi(a,b)=>read_poly(nodes,flags,a as nat)||read_poly(nodes,flags,b as nat),
            Node::Let(a,v,b)=>read_poly(nodes,flags,a as nat)||read_poly(nodes,flags,v as nat)||read_poly(nodes,flags,b as nat),
            Node::Proj(_,_,a)=>read_poly(nodes,flags,a as nat),_=>false,
        }}
    }
    pub open spec fn poly_safe(nodes:Seq<Node>,flags:Seq<bool>) -> bool {
        nodes.len()==flags.len() && forall |i:int| 0<=i<nodes.len() && !#[trigger] flags[i] ==> !read_poly(nodes,flags,i as nat)
    }
    pub proof fn poly_prefix(old:Seq<Node>,new:Seq<Node>,a:Seq<bool>,b:Seq<bool>,length:nat,index:nat)
        requires length<=old.len(),length<=new.len(),length<=a.len(),length<=b.len(),index<length,
            forall |i:int| 0<=i<length ==> old[i]==new[i] && a[i]==b[i],
        ensures read_poly(old,a,index)==read_poly(new,b,index),
        decreases index,
    {
        reveal_with_fuel(read_poly,2);
        assert(old[index as int]==new[index as int]);assert(a[index as int]==b[index as int]);
        if dag::earlier(metadata_model::cell(old[index as int],index),index) {
            match old[index as int] {
                Node::App(x,y)|Node::Lam(x,y)|Node::Pi(x,y)=>{poly_prefix(old,new,a,b,length,x as nat);poly_prefix(old,new,a,b,length,y as nat);},
                Node::Let(x,v,y)=>{poly_prefix(old,new,a,b,length,x as nat);poly_prefix(old,new,a,b,length,v as nat);poly_prefix(old,new,a,b,length,y as nat);},
                Node::Proj(_,_,x)=>{poly_prefix(old,new,a,b,length,x as nat);},_=>{},
            }
        }
    }
    pub proof fn poly_append(nodes:Seq<Node>,flags:Seq<bool>,node:Node)
        requires poly_safe(nodes,flags),
        ensures poly_safe(nodes.push(node),flags.push(true)),
    {
        assert forall |i:int| 0<=i<nodes.push(node).len() && !flags.push(true)[i]
            implies !#[trigger] read_poly(nodes.push(node),flags.push(true),i as nat) by {
            assert(i<nodes.len());
            poly_prefix(nodes,nodes.push(node),flags,flags.push(true),nodes.len(),i as nat);
        }
    }

    pub proof fn retained_invariant(nodes:Seq<Node>,bounds:Seq<u64>,free:Seq<u32>,flags:Seq<bool>,names:Map<u128,u32>,length:nat)
        requires dag::acyclic(metadata_model::cells(nodes)),
            dag::exact_metadata(metadata_model::cells(nodes),bounds.map(|i:int,x:u64|x as nat)),
            metadata_model::exact_free(nodes,free.map(|i:int,x:u32|x as nat)),
            poly_safe(nodes,flags),free_named(nodes,names),length<=nodes.len(),
        ensures dag::acyclic(metadata_model::cells(nodes.take(length as int))),
            dag::exact_metadata(metadata_model::cells(nodes.take(length as int)),bounds.take(length as int).map(|i:int,x:u64|x as nat)),
            metadata_model::exact_free(nodes.take(length as int),free.take(length as int).map(|i:int,x:u32|x as nat)),
            poly_safe(nodes.take(length as int),flags.take(length as int)),free_named(nodes.take(length as int),names),
    {
        assert(metadata_model::cells(nodes.take(length as int)) =~= metadata_model::cells(nodes).take(length as int));
        assert(bounds.take(length as int).map(|i:int,x:u64|x as nat) =~= bounds.map(|i:int,x:u64|x as nat).take(length as int));
        assert(free.take(length as int).map(|i:int,x:u32|x as nat) =~= free.map(|i:int,x:u32|x as nat).take(length as int));
        dag::rewind_preserves_acyclicity(metadata_model::cells(nodes),length);
        dag::rewind_metadata(metadata_model::cells(nodes),bounds.map(|i:int,x:u64|x as nat),length);
        metadata_model::rewind_free(nodes,free.map(|i:int,x:u32|x as nat),length);
        assert forall |i:int| 0<=i<length && !flags.take(length as int)[i]
            implies !#[trigger] read_poly(nodes.take(length as int),flags.take(length as int),i as nat) by {
            poly_prefix(nodes,nodes.take(length as int),flags,flags.take(length as int),length,i as nat);
        }
        assert forall |i:int| 0<=i<length implies match #[trigger] nodes.take(length as int)[i] {
            Node::Free(var)=>names.contains_key(free_key(var)) && names[free_key(var)] as int==i,_=>true,
        } by {assert(nodes.take(length as int)[i]==nodes[i]);}
    }

    pub open spec fn free_key(var:u32) -> u128 {crate::verified_cache::encoded((var,0,0))}
    pub open spec fn free_named(nodes:Seq<Node>,names:Map<u128,u32>) -> bool {
        forall |i:int| 0<=i<nodes.len() ==> match #[trigger] nodes[i] {
            Node::Free(var)=>names.contains_key(free_key(var)) && names[free_key(var)] as int==i,_=>true,
        }
    }
    pub open spec fn resolves_free(nodes:Seq<Node>,names:Map<u128,u32>,var:u32) -> bool {
        names.contains_key(free_key(var)) && names[free_key(var)]<nodes.len()
            && nodes[names[free_key(var)] as int]==Node::Free(var)
    }
    pub proof fn absent_free(nodes:Seq<Node>,names:Map<u128,u32>,var:u32)
        requires free_named(nodes,names),!resolves_free(nodes,names,var),
        ensures forall |i:int| 0<=i<nodes.len() ==> #[trigger] nodes[i]!=Node::Free(var),
    {
        assert forall |i:int| 0<=i<nodes.len() implies #[trigger] nodes[i]!=Node::Free(var) by {
            if nodes[i]==Node::Free(var) {assert(names[free_key(var)] as int==i);}
        }
    }
    pub proof fn free_unique(nodes:Seq<Node>,names:Map<u128,u32>,var:u32,a:int,b:int)
        requires free_named(nodes,names),0<=a<nodes.len(),0<=b<nodes.len(),
            nodes[a]==Node::Free(var),nodes[b]==Node::Free(var),
        ensures a==b,
    {}
    pub proof fn free_named_append(nodes:Seq<Node>,names:Map<u128,u32>,node:Node)
        requires free_named(nodes,names),!matches!(node,Node::Free(_)),
        ensures free_named(nodes.push(node),names),
    {
        assert forall |i:int| 0<=i<nodes.push(node).len() implies match #[trigger] nodes.push(node)[i] {
            Node::Free(var)=>names.contains_key(free_key(var)) && names[free_key(var)] as int==i,_=>true,
        } by {if i<nodes.len() {assert(nodes.push(node)[i]==nodes[i]);}}
    }
    pub proof fn free_named_new(nodes:Seq<Node>,names:Map<u128,u32>,var:u32)
        requires free_named(nodes,names),nodes.len()<=u32::MAX,
            forall |i:int| 0<=i<nodes.len() ==> #[trigger] nodes[i]!=Node::Free(var),
        ensures free_named(nodes.push(Node::Free(var)),names.insert(free_key(var),nodes.len() as u32)),
    {
        assert forall |i:int| 0<=i<nodes.push(Node::Free(var)).len() implies match #[trigger] nodes.push(Node::Free(var))[i] {
            Node::Free(v)=>names.insert(free_key(var),nodes.len() as u32).contains_key(free_key(v))
                && names.insert(free_key(var),nodes.len() as u32)[free_key(v)] as int==i,_=>true,
        } by {
            if i<nodes.len() {
                assert(nodes.push(Node::Free(var))[i]==nodes[i]);
                if let Node::Free(v)=nodes[i] {
                    if free_key(v)==free_key(var) {cache_model::injective((v,0,0),(var,0,0));assert(false);}
                }
            }
        }
    }

    pub proof fn free_poly_append(nodes:Seq<Node>,flags:Seq<bool>,var:u32)
        requires poly_safe(nodes,flags),
        ensures poly_safe(nodes.push(Node::Free(var)),flags.push(false)),
    {
        assert forall |i:int| 0<=i<nodes.push(Node::Free(var)).len() && !flags.push(false)[i]
            implies !#[trigger] read_poly(nodes.push(Node::Free(var)),flags.push(false),i as nat) by {
            if i<nodes.len() {poly_prefix(nodes,nodes.push(Node::Free(var)),flags,flags.push(false),nodes.len(),i as nat);}
            else {assert(i==nodes.len());reveal_with_fuel(read_poly,2);}
        }
    }

    pub open spec fn poly_step(flags:Seq<bool>,node:Node,leaf:bool) -> bool {
        match node {
            Node::Sort(_)|Node::Const(..)=>leaf,
            Node::App(a,b)|Node::Lam(a,b)|Node::Pi(a,b)=>flags[a as int]||flags[b as int],
            Node::Let(a,v,b)=>flags[a as int]||flags[v as int]||flags[b as int],
            Node::Proj(_,_,a)=>flags[a as int],_=>false,
        }
    }
    pub proof fn poly_append_step(nodes:Seq<Node>,flags:Seq<bool>,node:Node,leaf:bool)
        requires poly_safe(nodes,flags),dag::earlier(metadata_model::cell(node,nodes.len()),nodes.len()),
        ensures poly_safe(nodes.push(node),flags.push(poly_step(flags,node,leaf))),
    {
        let next=flags.push(poly_step(flags,node,leaf));
        assert forall |i:int| 0<=i<nodes.push(node).len() && !next[i]
            implies !#[trigger] read_poly(nodes.push(node),next,i as nat) by {
            if i<nodes.len() {poly_prefix(nodes,nodes.push(node),flags,next,nodes.len(),i as nat);}
            else {
                assert(i==nodes.len());
                reveal_with_fuel(read_poly,2);
                match node {
                    Node::App(a,b)|Node::Lam(a,b)|Node::Pi(a,b)=>{
                        poly_prefix(nodes,nodes.push(node),flags,next,nodes.len(),a as nat);
                        poly_prefix(nodes,nodes.push(node),flags,next,nodes.len(),b as nat);
                        assert(!flags[a as int] && !flags[b as int]);
                        assert(!read_poly(nodes,flags,a as nat));assert(!read_poly(nodes,flags,b as nat));
                    },
                    Node::Let(a,v,b)=>{
                        poly_prefix(nodes,nodes.push(node),flags,next,nodes.len(),a as nat);
                        poly_prefix(nodes,nodes.push(node),flags,next,nodes.len(),v as nat);
                        poly_prefix(nodes,nodes.push(node),flags,next,nodes.len(),b as nat);
                        assert(!flags[a as int] && !flags[v as int] && !flags[b as int]);
                        assert(!read_poly(nodes,flags,a as nat));assert(!read_poly(nodes,flags,v as nat));assert(!read_poly(nodes,flags,b as nat));
                    },
                    Node::Proj(_,_,a)=>{
                        poly_prefix(nodes,nodes.push(node),flags,next,nodes.len(),a as nat);
                        assert(!flags[a as int]);assert(!read_poly(nodes,flags,a as nat));
                    },_=>{},
                }
            }
        }
    }

}
