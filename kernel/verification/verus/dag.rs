//! Storage-to-tree lemmas. The Rust Node-to-Cell correspondence and recursive
//! transformation loop remain separate refinement obligations.
use vstd::prelude::*;
#[path = "substitution.rs"]
pub mod syntax;
use syntax::{Tree,loose,substitute_at};
verus! {
    pub enum Cell {
        Var(nat), Atom(u32), App(nat,nat), Bind(bool,nat,nat),
        Let(nat,nat,nat), Proj(u32,u32,nat),
    }
    pub open spec fn earlier(cell:Cell,index:nat) -> bool {
        match cell {
            Cell::Var(_) | Cell::Atom(_) => true,
            Cell::App(a,b) | Cell::Bind(_,a,b) => a < index && b < index,
            Cell::Let(a,v,b) => a < index && v < index && b < index,
            Cell::Proj(_,_,a) => a < index,
        }
    }
    pub open spec fn acyclic(nodes:Seq<Cell>) -> bool {
        forall |i:int| 0 <= i < nodes.len() ==> #[trigger] earlier(nodes[i],i as nat)
    }
    pub proof fn acyclic_at(nodes:Seq<Cell>,index:int)
        requires acyclic(nodes), 0 <= index < nodes.len(),
        ensures earlier(nodes[index],index as nat),
    {}
    // Totalized outside the well-founded arena invariant. On an acyclic arena,
    // every reached child is earlier and these fallback branches are unused.
    pub open spec fn unfold(nodes:Seq<Cell>, index:nat) -> Tree
        decreases index,
    {
        if index >= nodes.len() { Tree::Atom(0) }
        else {
            let cell=nodes[index as int];
            if !earlier(cell,index) { Tree::Atom(0) }
            else { match cell {
                Cell::Var(i) => Tree::Var(i),
                Cell::Atom(a) => Tree::Atom(a),
                Cell::App(a,b) => Tree::App(Box::new(unfold(nodes,a)),Box::new(unfold(nodes,b))),
                Cell::Bind(k,a,b) => Tree::Bind(k,Box::new(unfold(nodes,a)),Box::new(unfold(nodes,b))),
                Cell::Let(a,v,b) => Tree::Let(Box::new(unfold(nodes,a)),Box::new(unfold(nodes,v)),Box::new(unfold(nodes,b))),
                Cell::Proj(n,i,a) => Tree::Proj(n,i,Box::new(unfold(nodes,a))),
            }}
        }
    }
    pub open spec fn agrees(a:Seq<Cell>,b:Seq<Cell>,n:nat) -> bool {
        n <= a.len() && n <= b.len() &&
            forall |i:int| 0 <= i < n ==> a[i] == b[i]
    }
    pub proof fn unfold_prefix(a:Seq<Cell>,b:Seq<Cell>,n:nat,index:nat)
        requires agrees(a,b,n), index < n,
        ensures unfold(a,index) == unfold(b,index),
        decreases index,
    {
        reveal_with_fuel(unfold,2);
        let cell=a[index as int];
        assert(cell==b[index as int]);
        if earlier(cell,index) {
            match cell {
                Cell::Var(_) | Cell::Atom(_) => {},
                Cell::App(x,y) | Cell::Bind(_,x,y) => {
                    unfold_prefix(a,b,n,x); unfold_prefix(a,b,n,y);
                },
                Cell::Let(x,v,y) => {
                    unfold_prefix(a,b,n,x); unfold_prefix(a,b,n,v); unfold_prefix(a,b,n,y);
                },
                Cell::Proj(_,_,x) => { unfold_prefix(a,b,n,x); },
            }
        }
    }
    pub proof fn append_preserves_meaning(nodes:Seq<Cell>,cell:Cell,index:nat)
        requires index < nodes.len(),
        ensures unfold(nodes.push(cell),index) == unfold(nodes,index),
    {
        assert(agrees(nodes.push(cell),nodes,nodes.len()));
        unfold_prefix(nodes.push(cell),nodes,nodes.len(),index);
    }
    pub proof fn rewind_preserves_meaning(nodes:Seq<Cell>,checkpoint:nat,index:nat)
        requires checkpoint <= nodes.len(), index < checkpoint,
        ensures unfold(nodes.take(checkpoint as int),index) == unfold(nodes,index),
    {
        assert(agrees(nodes.take(checkpoint as int),nodes,checkpoint));
        unfold_prefix(nodes.take(checkpoint as int),nodes,checkpoint,index);
    }
    pub proof fn append_preserves_acyclicity(nodes:Seq<Cell>,cell:Cell)
        requires acyclic(nodes), earlier(cell,nodes.len()),
        ensures acyclic(nodes.push(cell)),
    {
        assert forall |i:int| 0 <= i < nodes.push(cell).len()
            implies #[trigger] earlier(nodes.push(cell)[i],i as nat) by {
            if i < nodes.len() { assert(nodes.push(cell)[i]==nodes[i]); }
        }
    }
    pub proof fn rewind_preserves_acyclicity(nodes:Seq<Cell>,checkpoint:nat)
        requires acyclic(nodes), checkpoint <= nodes.len(),
        ensures acyclic(nodes.take(checkpoint as int)),
    {
        assert forall |i:int| 0 <= i < nodes.take(checkpoint as int).len()
            implies #[trigger] earlier(nodes.take(checkpoint as int)[i],i as nat) by {
            assert(nodes.take(checkpoint as int)[i]==nodes[i]);
        }
    }
    pub type Cache = Map<(nat,nat,nat),nat>;
    pub open spec fn cache_entry(nodes:Seq<Cell>,key:(nat,nat,nat),result:nat) -> bool {
        key.0 < nodes.len() && key.1 < nodes.len() && result < nodes.len() &&
            unfold(nodes,result)==substitute_at(unfold(nodes,key.0),unfold(nodes,key.1),key.2)
    }
    pub open spec fn cache_valid(nodes:Seq<Cell>,cache:Cache) -> bool {
        forall |key:(nat,nat,nat)| cache.contains_key(key)
            ==> #[trigger] cache_entry(nodes,key,cache[key])
    }
    pub proof fn cache_survives_extension(old:Seq<Cell>,new:Seq<Cell>,cache:Cache)
        requires agrees(old,new,old.len()), cache_valid(old,cache),
        ensures cache_valid(new,cache),
    {
        assert forall |key:(nat,nat,nat)| cache.contains_key(key)
            implies #[trigger] cache_entry(new,key,cache[key]) by {
            assert(cache_entry(old,key,cache[key]));
            unfold_prefix(old,new,old.len(),key.0);
            unfold_prefix(old,new,old.len(),key.1);
            unfold_prefix(old,new,old.len(),cache[key]);
        }
    }
    pub proof fn cache_insert(nodes:Seq<Cell>,cache:Cache,key:(nat,nat,nat),result:nat)
        requires cache_valid(nodes,cache), cache_entry(nodes,key,result),
        ensures cache_valid(nodes,cache.insert(key,result)),
    {
        assert forall |other:(nat,nat,nat)| cache.insert(key,result).contains_key(other)
            implies #[trigger] cache_entry(nodes,other,cache.insert(key,result)[other]) by {
            if other != key { assert(cache.contains_key(other)); }
        }
    }
    pub proof fn cache_survives_rewind(nodes:Seq<Cell>,checkpoint:nat,cache:Cache)
        requires checkpoint <= nodes.len(), cache_valid(nodes,cache),
            forall |key:(nat,nat,nat)| cache.contains_key(key) ==>
                key.0 < checkpoint && key.1 < checkpoint && #[trigger] cache[key] < checkpoint,
        ensures cache_valid(nodes.take(checkpoint as int),cache),
    {
        assert forall |key:(nat,nat,nat)| cache.contains_key(key)
            implies #[trigger] cache_entry(nodes.take(checkpoint as int),key,cache[key]) by {
            assert(cache_entry(nodes,key,cache[key]));
            rewind_preserves_meaning(nodes,checkpoint,key.0);
            rewind_preserves_meaning(nodes,checkpoint,key.1);
            rewind_preserves_meaning(nodes,checkpoint,cache[key]);
        }
    }
    pub open spec fn cell_scope(counts:Seq<nat>,cell:Cell) -> nat {
        match cell {
            Cell::Var(i) => i+1,
            Cell::Atom(_) => 0,
            Cell::App(a,b) => syntax::max_bound(counts[a as int],counts[b as int]),
            Cell::Bind(_,a,b) => syntax::max_bound(counts[a as int],syntax::predecessor(counts[b as int])),
            Cell::Let(a,v,b) => syntax::max_bound(counts[a as int],
                syntax::max_bound(counts[v as int],syntax::predecessor(counts[b as int]))),
            Cell::Proj(_,_,a) => counts[a as int],
        }
    }
    pub open spec fn exact_metadata(nodes:Seq<Cell>,counts:Seq<nat>) -> bool {
        nodes.len()==counts.len() && forall |i:int| 0 <= i < nodes.len()
            ==> #[trigger] counts[i] == loose(unfold(nodes,i as nat))
    }
    pub proof fn append_metadata(nodes:Seq<Cell>,counts:Seq<nat>,cell:Cell)
        requires acyclic(nodes), exact_metadata(nodes,counts), earlier(cell,nodes.len()),
        ensures exact_metadata(nodes.push(cell),counts.push(cell_scope(counts,cell))),
    {
        let extended=nodes.push(cell);
        let metadata=counts.push(cell_scope(counts,cell));
        assert forall |i:int| 0 <= i < extended.len()
            implies metadata[i] == loose(#[trigger] unfold(extended,i as nat)) by {
            if i < nodes.len() {
                append_preserves_meaning(nodes,cell,i as nat);
                assert(counts[i]==loose(unfold(nodes,i as nat)));
            } else {
                reveal_with_fuel(unfold,2);
                reveal_with_fuel(loose,2);
                assert(i == nodes.len());
                assert(metadata[i] == cell_scope(counts,cell));
                assert(extended[i]==cell);
                match cell {
                    Cell::Var(_) | Cell::Atom(_) => {},
                    Cell::App(a,b) | Cell::Bind(_,a,b) => {
                        assert(counts[a as int]==loose(unfold(nodes,a)));
                        assert(counts[b as int]==loose(unfold(nodes,b)));
                        append_preserves_meaning(nodes,cell,a);
                        append_preserves_meaning(nodes,cell,b);
                        assert(metadata[i] == loose(unfold(extended,i as nat)));
                    },
                    Cell::Let(a,v,b) => {
                        assert(counts[a as int]==loose(unfold(nodes,a)));
                        assert(counts[v as int]==loose(unfold(nodes,v)));
                        assert(counts[b as int]==loose(unfold(nodes,b)));
                        append_preserves_meaning(nodes,cell,a);
                        append_preserves_meaning(nodes,cell,v);
                        append_preserves_meaning(nodes,cell,b);
                    },
                    Cell::Proj(_,_,a) => {
                        assert(counts[a as int]==loose(unfold(nodes,a)));
                        append_preserves_meaning(nodes,cell,a);
                    },
                }
            }
        }
    }
    pub proof fn rewind_metadata(nodes:Seq<Cell>,counts:Seq<nat>,checkpoint:nat)
        requires exact_metadata(nodes,counts), checkpoint <= nodes.len(),
        ensures exact_metadata(nodes.take(checkpoint as int),counts.take(checkpoint as int)),
    {
        assert forall |i:int| 0 <= i < checkpoint
            implies counts.take(checkpoint as int)[i]
                == loose(#[trigger] unfold(nodes.take(checkpoint as int),i as nat)) by {
            rewind_preserves_meaning(nodes,checkpoint,i as nat);
        }
    }
    pub proof fn cleared_cache_is_valid(nodes:Seq<Cell>)
        ensures cache_valid(nodes,Map::empty()),
    {}
}
fn main() {}
