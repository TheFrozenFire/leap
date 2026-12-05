//! Application arguments with a small inline prefix and an exact slice view.
#[cfg(verus)]
use vstd::prelude::*;
verified_items! {
    const INLINE:usize=8;
    enum Repr {Inline([u32;INLINE],usize),Heap(Vec<u32>)}
    pub(crate) struct Arguments {repr:Repr}
}
#[cfg(verus)]
verus! {
    impl View for Arguments {
        type V=Seq<u32>;
        closed spec fn view(&self) -> Seq<u32> {
            match self.repr {
                Repr::Inline(data,length)=>data@.take(if length<INLINE {length as int} else {INLINE as int}),
                Repr::Heap(data)=>data@,
            }
        }
    }
}
verified_fn! {
    fn spilled(data:&[u32;INLINE],value:u32) -> (result:Vec<u32>)
    [ensures result@==data@.push(value),]
    {
        let mut values=Vec::with_capacity(INLINE*2);let mut i=0usize;
        verified_while! {(i<INLINE) [invariant i<=INLINE,values@==data@.take(i as int),decreases INLINE-i,] {
            values.push(data[i]);i+=1;
            proof! {assert(values@ =~= data@.take(i as int));}
        }}
        values.push(value);values
    }
}
verified_impl! {
    [impl Arguments] {
        pub(crate) fn new() -> (result:Self)
        [ensures result@==Seq::<u32>::empty(),]
        {Self{repr:Repr::Inline([0;INLINE],0)}}
        pub(crate) fn as_slice(&self) -> (result:&[u32])
        [ensures result@==self@,]
        {match &self.repr {
            Repr::Inline(data,length)=>{let length=if *length<INLINE {*length} else {INLINE};&data[..length]},
            Repr::Heap(data)=>data.as_slice(),
        }}
        fn as_mut_slice(&mut self) -> (result:&mut [u32])
        [ensures result@==old(self)@,final(self)@==final(result)@,]
        {match &mut self.repr {
            Repr::Inline(data,length)=>{let length=if *length<INLINE {*length} else {INLINE};&mut data[..length]},
            Repr::Heap(data)=>data.as_mut_slice(),
        }}
        pub(crate) fn push(&mut self,value:u32) -> (_done:())
        [requires self@.len()<usize::MAX,ensures final(self)@==old(self)@.push(value),]
        {
            match &mut self.repr {
                Repr::Inline(data,length)=>{
                    if *length<INLINE {data[*length]=value;*length+=1;}
                    else {let values=spilled(data,value);self.repr=Repr::Heap(values);}
                },
                Repr::Heap(data)=>data.push(value),
            }
        }
        pub(crate) fn reverse(&mut self) -> (_done:())
        [ensures final(self)@==old(self)@.reverse(),]
        {self.as_mut_slice().reverse();}
    }
}
verified_impl! {
    [impl std::ops::Deref for Arguments] {
        type Target=[u32];
        fn deref(&self) -> (result:&Self::Target)
        [ensures result@==self@,]
        {self.as_slice()}
    }
}
