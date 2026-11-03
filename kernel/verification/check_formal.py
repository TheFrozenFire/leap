#!/usr/bin/env python3
"""Fail-closed Verus gate with immutable inputs and semantic negative controls."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import signal
from verifier_result import passed as proof_passed
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERUS = Path(os.environ.get('VERUS', ROOT/'target/verification-tools/verus-x86-linux/verus'))
OUT = ROOT/'verification/results'
paths = ['src/verified_macros.rs', 'src/verified_level.rs', 'src/verified_scope.rs',
         'verification/verus/universe.rs', 'verification/verus/scope.rs',
         'verification/verus/lambda.rs', 'verification/verus/substitution.rs',
         'src/verified_arena.rs', 'verification/verus/arena.rs',
         'verification/verus/std_arc.rs', 'verification/verus/dag.rs',
         'verification/verus/engine.rs', 'src/verified_engine_macros.rs',
         'src/scope_store.rs', 'src/verified_scope_engine.rs',
         'src/level_ast.rs', 'src/verified_universe.rs',
         'verification/verus/normalization.rs',
         'verification/verus/normalization_model.rs', 'src/verified_shift.rs',
         'verification/verus/shift.rs', 'verification/verus/shift_model.rs',
         'verification/verus/biguint_api.rs', 'verification/verus/biguint_type.rs',
         'src/expr_ast.rs','src/verified_metadata.rs','src/verified_cache.rs',
         'verification/verus/cache.rs','src/verified_driver.rs','src/error_ast.rs',
         'verification/verus/driver.rs','src/verified_interner.rs','src/scope_backend.rs',
         'verification/verus/interner.rs','verification/verus/fx_type.rs',
         'verification/verus/backend.rs','verification/verus/backend_model.rs',
         'verification/verus/metadata.rs','verification/verus/metadata_model.rs',
         'verification/verus/product.rs',
         'verification/verus/quotient_model.rs','verification/verus/abstraction.rs',
         'verification/verus/fixed_point.rs', 'verification/verus/logical_model.rs', 'Cargo.toml', 'Cargo.lock',
         'verification/check_formal.py','verification/verifier_result.py',
         'verification/test_verifier_result.py','.github/workflows/verification.yml']
paths += ['verification/fuzz_false.py','verification/summarize_results.py','build.sh','run.sh','verification/verus/fold_constancy.rs','src/verified_level_subst.rs','verification/verus/level_subst_model.rs','verification/verus/marker_obstruction.rs','src/verified_node_eq.rs', 'verification/verus/node_eq.rs', 'verification/verus/node_model.rs', 'verification/verus/biguint_eq.rs', 'verification/verus/level_reading.rs', 'verification/verus/level_scope_model.rs', 'verification/verus/level_scope.rs', 'src/verified_level_scope.rs', 'verification/verus/factory_model.rs', 'src/verified_leaf_scope.rs', 'verification/verus/level_store_model.rs', 'verification/verus/level_store.rs', 'src/verified_level_store.rs']
paths += ['src/small_args.rs', 'verification/verus/small_args.rs']
paths += ['src/universe_args.rs','verification/verus/universe_args.rs', 'src/verified_structural.rs', 'verification/verus/structural.rs', 'verification/verus/structural_model.rs']
paths += ['verification/performance/check_arena_cases.py','verification/performance/arena-case-index.json']
snapshot = {p:(ROOT/p).read_text() for p in paths}
if not VERUS.is_file():
    raise SystemExit('Verus is required. Set VERUS to the pinned verifier executable.')
version = subprocess.run([str(VERUS),'--version'],capture_output=True,text=True,check=True,timeout=10).stdout
if 'Version: 0.2026.10.18.7d82994' not in version:
    raise SystemExit('The pinned Verus version is required.')
minimum_verified = {
    'universe-args-production':7,
    'small-args-production':9,'structural-production':59,'node-equality-production':30,'level-scope-production':16,'level-store-production':95,
    'fold-constancy-model':4,
    'marker-obstruction-model':3,
    'arena-production':10,'production':10,'cache-production':14,'driver-production':16,
    'lambda-model':2,'scope-production':9,'substitution-model':34,'dag-model':47,
    'abstraction-model':57,'engine-model':91,'normalization-production':56,
    'shift-production':18,'metadata-production':98,'interner-production':16,'backend-production':216,'product-model':9,
    'quotient-model':22,'fixed-point-model':10,'logical-model':14,
}

artifacts = subprocess.run(['cargo','build','--locked','--message-format=json'],cwd=ROOT,
                           capture_output=True,text=True,check=True,timeout=120)
biguint_externs = {}
for line in artifacts.stdout.splitlines():
    item = json.loads(line)
    if item.get('reason') == 'compiler-artifact' and item['target']['name'] in ['num_bigint','num_traits','rustc_hash']:
        biguint_externs[item['target']['name']] = next(
            path for path in item['filenames'] if path.endswith('.rlib'))
assert len(biguint_externs) == 3
rows = []
with tempfile.TemporaryDirectory(prefix='verus-run-',dir=ROOT/'target') as temp:
    work = Path(temp)
    (work/'universe_args.rs').write_text(snapshot['src/universe_args.rs'])
    macros = work/'macros.rs'
    macros.write_text(snapshot['src/verified_macros.rs'])
    engine_macros=work/'engine_macros.rs'
    engine_macros.write_text(snapshot['src/verified_engine_macros.rs'])

    def verify(name, proof, expected, changed=True, function=None, standard_library=False,
               shared_macros=False, level_macros=False, function_module=None,
               bigint_library=False,opaque_bigint=False,opaque_fx=False,node_library=False,arc_library=None):
        check = work/(name+'-proof.rs')
        check.write_text(proof)
        command = [str(VERUS),'--cfg','verus',str(check)]
        if not standard_library:
            command.insert(1,'--no-cheating')
        if shared_macros:
            command += ['--cfg','scope_macros_provided','--cfg','abstraction_shared_syntax','--cfg','cache_shared_source']
        if level_macros:
            command += ['--cfg','level_macros_provided']
        if bigint_library or opaque_bigint or opaque_fx:
            command += ['-L','dependency='+str(ROOT/'target/debug/deps')]
            for crate,path in biguint_externs.items():
                command += ['--extern',crate+'='+path]
        if function:
            command += (['--verify-only-module',function_module] if function_module else ['--verify-root'])
            command += ['--verify-function',function]
        process = subprocess.Popen(command,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                                   text=True,start_new_session=True)
        timed_out = False
        try:
            stdout,stderr = process.communicate(timeout=120)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid,signal.SIGKILL)
            stdout,stderr = process.communicate()
        output = stdout+stderr+('\nVerifier timed out.\n' if timed_out else '')
        log = OUT/('verus-'+name+'.log')
        log.write_text(output)
        passed = proof_passed(output,process.returncode,expected,changed,timed_out,
                              minimum_verified[name] if expected==0 else 0)
        row = dict(case=name,exit_code=process.returncode,passed=passed,log=str(log.relative_to(ROOT)),
                   trusted_standard_library=['std::sync::Arc::get_mut'] if (arc_library if arc_library is not None else standard_library and not bigint_library) else [],
                   trusted_library_apis=['BigUint::to_u32_digits','BigUint::new',
                     '<BigUint as ToPrimitive>::to_u64','<BigUint as Zero>::zero'] if bigint_library else [],
                   trusted_external_types=(['BigUint'] if bigint_library or opaque_bigint else [])
                       + (['FxBuildHasher'] if opaque_fx else []))
        if node_library:
            row['trusted_library_apis'] += ['<BigUint as PartialEq>::eq','<BigUint as Clone>::clone']
        print(json.dumps(row),flush=True)
        rows.append(row)

    # The arena uses one documented std API absent from vstd. Only that
    # infrastructure file may declare a trusted specification; checker source
    # and its wrapper may not add assumptions or proof holes.
    import re
    forbidden = re.compile(r'\b(assume|admit|assume_specification|axiom|external(?:_[a-z_]+)?)\b')
    trusted_specs={'verification/verus/std_arc.rs','verification/verus/biguint_type.rs',
                   'verification/verus/biguint_api.rs','verification/verus/biguint_eq.rs','verification/verus/fx_type.rs'}
    for path in paths:
        if path.endswith('.rs') and path not in trusted_specs and forbidden.search(snapshot[path]):
            raise SystemExit('Proof hole or extra assumption in '+path)
    std = work/'std_arc.rs'
    std.write_text(snapshot['verification/verus/std_arc.rs'])
    small=snapshot['src/small_args.rs']
    for name,body,expected,function in [
        ('small-args-production',small,0,None),
        ('small-args-wrong-inline-value',small.replace('data[*length]=value','data[*length]=0'),1,'push'),
        ('small-args-wrong-spill',small.replace('values.push(data[i])','values.push(0)'),1,'spilled'),
        ('small-args-skip-reverse',small.replace('{self.as_mut_slice().reverse();}','{}'),1,'reverse'),
        ('small-args-short-read',small.replace('&data[..length]','&data[..0]'),1,'as_slice'),
        ('small-args-short-write',small.replace('&mut data[..length]','&mut data[..0]'),1,'as_mut_slice'),
        ('small-args-nonempty-default',small.replace('Repr::Inline([0;INLINE],0)','Repr::Inline([0;INLINE],1)'),1,'new'),
    ]:
        source=work/(name+'-body.rs');source.write_text(body)
        proof=snapshot['verification/verus/small_args.rs'].replace('include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            'include!("../../src/verified_engine_macros.rs");','include!("'+str(engine_macros)+'");').replace('"../../src/small_args.rs"','"'+str(source)+'"')
        verify(name,proof,expected,body!=small,function=function,function_module='small_args')

    arena = snapshot['src/verified_arena.rs']
    for name, body, expected in [
        ('arena-production',arena,0),
        ('arena-freeze-drops-tail',arena.replace('base.append(&mut self.tail);','self.tail.clear();'),1),
        ('arena-freeze-claims-private-ready',arena.replace('if self.private {return false;}','if self.private {return true;}'),1),
        ('arena-wrong-index',arena.replace('&self.base[i]', '&self.base[0]'),1),
        ('arena-wrong-index-adapter',arena.replace('{ self.get(i) }','{ self.get(0) }'),1),
        ('arena-wrong-rewind',arena.replace('self.tail.split_off(n - self.base.len())',
            'self.tail.split_off(self.tail.len())'),1),
    ]:
        source = work/(name+'-body.rs')
        source.write_text(body)
        proof = snapshot['verification/verus/arena.rs'].replace(
            'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            '#[path = "../../src/verified_arena.rs"]','#[path = "'+str(source)+'"]')
        verify(name,proof,expected,body != arena,standard_library=True)

    def shared_cases(wrapper, helper, cases):
        original = snapshot[helper]
        for name, source, expected in cases:
            body = work/(name+'-body.rs')
            body.write_text(source)
            proof = snapshot[wrapper].replace('include!("../../src/verified_macros.rs");',
                'include!("'+str(macros)+'");').replace('include!("../../'+helper+'");',
                'include!("'+str(body)+'");')
            verify(name,proof,expected,source != original)

    level = snapshot['src/verified_level.rs']
    shared_cases('verification/verus/universe.rs','src/verified_level.rs',[
        ('production',level,0),
        ('reversed-comparison',level.replace('a <= b && (a_key.is_none() || a_key == b_key)\n',
            'a >= b && (a_key.is_none() || a_key == b_key)\n'),1),
        ('ignore-rhs',level.replace('if start == rhs.len() {\n            false',
            'if start == rhs.len() {\n            true'),1),
    ])

    cache_body=snapshot['src/verified_cache.rs']
    cache_proof=snapshot['verification/verus/cache.rs']
    for name,body,model,expected,function,function_module in [
        ('cache-production',cache_body,cache_proof,0,None,None),
        ('cache-drop-third-index',cache_body.replace(
            '{((a as u128)<<64) | ((b as u128)<<32) | c as u128}',
            '{((a as u128)<<64) | ((b as u128)<<32)}'),cache_proof,1,'pack','verified_cache'),
        ('cache-wrong-hit',cache_body.replace('Some(value)=>Some(*value)','Some(value)=>Some(0)'),
             cache_proof,1,'get','verified_cache'),
        ('cache-wrong-insert',cache_body.replace('pack(key.0,key.1,key.2)','pack(key.0,key.1,0)'),
             cache_proof,1,'insert','verified_cache'),
        ('cache-no-clear',cache_body.replace('{self.data.clear();}','{}'),
             cache_proof,1,'clear','verified_cache'),
        ('cache-no-release',cache_body.replace('{self.data=CacheMap::default();}','{}'),
             cache_proof,1,'release','verified_cache'),
        ('cache-unchecked-insert',cache_body,cache_proof.replace(
            'requires consistent(cache,meaning),meaning(key,result),',
            'requires consistent(cache,meaning),'),1,'correct_insert',None),
        ('cache-aliasing-model',cache_body.replace('| key.2 as u128','| 0u128'),
             cache_proof,1,'injective',None),
    ]:
        source=work/(name+'-body.rs');source.write_text(body)
        proof=model.replace('include!("../../src/verified_macros.rs");',
            'include!("'+str(macros)+'");').replace(
            '#[path="../../src/verified_cache.rs"]','#[path="'+str(source)+'"]')
        verify(name,proof,expected,body!=cache_body or model!=cache_proof,
               function=function,function_module=function_module)


    args_body=snapshot['src/universe_args.rs']
    for name,body,expected,function in [
        ('universe-args-production',args_body,0,None),
        ('universe-args-discard-values',args_body.replace(
            '{if values.is_empty() {Self(None)} else {Self(Some(Arc::new(values)))}}',
            '{let _=values;Self(None)}'),1,'new'),
        ('universe-args-copy-zero',args_body.replace('copied.push(values[i]);','copied.push(0);'),1,'from_slice'),
        ('universe-args-empty-clone',args_body.replace(
            '{Self(match &self.0 {Some(values)=>Some(values.clone()),None=>None})}',
            '{Self(None)}'),1,'clone'),
        ('universe-args-empty-slice',args_body.replace(
            '{match &self.0 {Some(values)=>values.as_slice(),None=>&[]}}','{&[]}'),1,'as_slice'),
    ]:
        source=work/(name+'-body.rs');source.write_text(body)
        proof=snapshot['verification/verus/universe_args.rs'].replace(
            'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            'include!("../../src/verified_engine_macros.rs");','include!("'+str(engine_macros)+'");').replace(
            '#[path="../../src/universe_args.rs"]','#[path="'+str(source)+'"]')
        verify(name,proof,expected,body!=args_body,function=function,function_module='universe_args')

    driver_body=snapshot['src/verified_driver.rs']
    error_body=snapshot['src/error_ast.rs']
    driver_proof=snapshot['verification/verus/driver.rs']
    for name,body,error,model,expected,function,function_module in [
        ('driver-production',driver_body,error_body,driver_proof,0,None,None),
        ('driver-zero-workers',driver_body.replace(
            '{if configured<jobs {configured} else {jobs}}','{0}'),error_body,
            driver_proof,1,'workers','verified_driver'),
        ('driver-forget-first-error',driver_body.replace(
            '{if self.result.is_ok() {self.result=next;}}','{self.result=next;}'),error_body,
            driver_proof,1,'add','verified_driver'),
        ('driver-successful-finish',driver_body.replace('{this.result}','{Ok(())}'),error_body,
            driver_proof,1,'finish','verified_driver'),
        ('driver-zero-error-status',driver_body,error_body.replace(
            '{match self {Self::Invalid(_)=>1i32,Self::Unsupported(_)=>2i32}}','{0}'),
            driver_proof,1,'exit_code','error_ast'),
        ('driver-zero-verdict',driver_body.replace(
            '{match error {None=>0,Some(error)=>error.exit_code()}}','{0}'),error_body,
            driver_proof,1,'status','verified_driver'),
        ('driver-reissued-job',driver_body,error_body,driver_proof.replace(
            'next:s.next+1','next:s.next'),1,'claim_valid',None),
        ('driver-dropped-completion',driver_body,error_body,driver_proof.replace(
            'done:s.done.insert(s.active[worker])','done:s.done'),1,'complete_valid',None),
        ('driver-premature-join',driver_body,error_body,driver_proof.replace(
            'w>0,s.stopped.len()==w,','w>0,s.stopped.len()<w,'),1,'accepts_all_jobs',None),
        ('driver-unchecked-completion',driver_body,error_body,driver_proof.replace(
            's.active.contains_key(worker),good(s.active[worker]),','s.active.contains_key(worker),'),
            1,'complete_good',None),
    ]:
        source=work/(name+'-body.rs');source.write_text(body)
        errors=work/(name+'-error.rs');errors.write_text(error)
        proof=model.replace('include!("../../src/verified_macros.rs");',
            'include!("'+str(macros)+'");').replace(
            '#[path="../../src/verified_driver.rs"]','#[path="'+str(source)+'"]').replace(
            '#[path="../../src/error_ast.rs"]','#[path="'+str(errors)+'"]')
        verify(name,proof,expected,body!=driver_body or error!=error_body or model!=driver_proof,
               function=function,function_module=function_module)

    lam = snapshot['verification/verus/lambda.rs']
    verify('lambda-model',lam,0)
    mutant = lam.replace('types[x].contains(a[x]) && types[x].contains(b[x])','true')
    verify('lambda-unchecked-bodies',mutant,1,mutant != lam)
    scope = snapshot['src/verified_scope.rs']
    shared_cases('verification/verus/scope.rs','src/verified_scope.rs',[
        ('scope-production',scope,0),
        ('scope-saturated-count',scope.replace('{ index as u64 + 1 }', '{ if index == u32::MAX { index as u64 } else { index as u64 + 1 } }'),1),
        ('scope-reversed-arguments',scope.replace('count - 1 - relative','relative'),1),
        ('scope-shift-captures-binder',scope.replace('if index < cutoff {\n            Some(index)',
            'if index <= cutoff {\n            Some(index)'),1),
    ])
    subst = snapshot['verification/verus/substitution.rs']
    verify('substitution-model',subst,0)
    mutant = subst.replace('substitute(*b,lift_substitution(sigma))','substitute(*b,sigma)',1)
    verify('substitution-captures-binder',mutant,1,mutant != subst)
    mutant = subst.replace(
        'Tree::Let(a,v,b) => Tree::Let(Box::new(rename(*a,f)),Box::new(rename(*v,f)),Box::new(rename(*b,lift_renaming(f))))',
        'Tree::Let(a,v,b) => Tree::Let(Box::new(rename(*a,f)),Box::new(rename(*v,f)),Box::new(rename(*b,f)))',1)
    mutant += """
verus! {
    pub proof fn negative_control_let()
        ensures rename(Tree::Let(Box::new(Tree::Atom(0)),Box::new(Tree::Atom(1)),Box::new(Tree::Var(0))),increment())
            == Tree::Let(Box::new(Tree::Atom(0)),Box::new(Tree::Atom(1)),Box::new(Tree::Var(0))),
    { reveal_with_fuel(rename,3); }
}
"""
    verify('renaming-captures-let',mutant,1,True,'negative_control_let')
    (work/'substitution.rs').write_text(subst)
    dag = snapshot['verification/verus/dag.rs']
    verify('dag-model',dag,0)
    mutant = dag.replace('requires cache_valid(nodes,cache), cache_entry(nodes,key,result),',
        'requires cache_valid(nodes,cache),')
    verify('dag-unchecked-cache-insert',mutant,1,mutant != dag)
    mutant = dag.replace('key.0 < checkpoint && key.1 < checkpoint && #[trigger] cache[key] < checkpoint',
        'true')
    verify('dag-dangling-cache',mutant,1,mutant != dag)
    (work/'dag.rs').write_text(dag)
    abstraction=snapshot['verification/verus/abstraction.rs']
    (work/'abstraction.rs').write_text(abstraction)
    verify('abstraction-model',abstraction,0)
    mutant=abstraction.replace('abstract_atom(*b,target,depth+1)',
                               'abstract_atom(*b,target,depth)',1)
    verify('abstraction-captures-binder',mutant,1,mutant!=abstraction,'abstraction_reading')
    mutant=abstraction.replace('requires loose(t)==0,','requires true,')
    verify('abstraction-open-input',mutant,1,mutant!=abstraction,'closes_outer_atom')
    scope_body = work/'scope-body.rs'
    scope_body.write_text(scope)
    (work/'scope.rs').write_text(snapshot['verification/verus/scope.rs'].replace(
        'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
        'include!("../../src/verified_scope.rs");','include!("'+str(scope_body)+'");'))
    store=work/'scope_store.rs'
    store.write_text(snapshot['src/scope_store.rs'])
    engine_body=snapshot['src/verified_scope_engine.rs']
    for name,body,expected in [
        ('engine-model',engine_body,0),
        ('engine-shift-captures-binder',engine_body.replace(
            'shift(store,b,next,amount)','shift(store,b,cutoff,amount)',1),1),
        ('engine-wrong-cache-result',engine_body.replace(
            'if let Some(r)=store.cached_subst(e,value,depth) { return Some(r); }',
            'if let Some(r)=store.cached_subst(e,value,depth) { return Some(value); }'),1),
        ('engine-reversed-arguments',engine_body,1),
        ('engine-abstraction-wrong-depth',engine_body.replace(
            'Shape::Bound(depth)','Shape::Bound(0)'),1),
        ('engine-abstraction-wrong-cache',engine_body.replace(
            'if let Some(r)=store.cached_abstract(e,target,depth) { return Some(r); }',
            'if let Some(r)=store.cached_abstract(e,target,depth) { return Some(target); }'),1),
        ('engine-abstraction-bad-skip',engine_body.replace(
            'if !store.may_contain_atom(e,target)',
            'if store.may_contain_atom(e,target)'),1),
    ]:
        source=work/(name+'-body.rs')
        source.write_text(body)
        proof=snapshot['verification/verus/engine.rs'].replace(
            'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            'include!("../../src/verified_engine_macros.rs");','include!("'+str(engine_macros)+'");').replace(
            '#[path="../../src/scope_store.rs"]','#[path="'+str(store)+'"]').replace(
            '#[path="../../src/verified_scope_engine.rs"]','#[path="'+str(source)+'"]')
        changed=body!=engine_body
        if name=='engine-reversed-arguments':
            original_proof=proof
            proof=proof.replace(
                'fn argument(&self,index:usize) -> (result:u32) { self.arguments[index] }',
                'fn argument(&self,index:usize) -> (result:u32) { self.arguments[self.arguments.len()-1-index] }')
            changed=proof!=original_proof
        verify(name,proof,expected,changed,shared_macros=True)

    # The complete level algorithm reads the same verified arena. Its only
    # explicit extra specification remains the standard Arc API above.
    (work/'level_ast.rs').write_text(snapshot['src/level_ast.rs'])
    (work/'level_reading.rs').write_text(snapshot['verification/verus/level_reading.rs'])
    (work/'normalization_model.rs').write_text(snapshot['verification/verus/normalization_model.rs'])
    (work/'universe.rs').write_text(snapshot['verification/verus/universe.rs'].replace(
        'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
        'include!("../../src/verified_level.rs");','include!("'+str(work/'production-body.rs')+'");'))
    (work/'normalization-arena.rs').write_text(arena)
    normalization=snapshot['src/verified_universe.rs']
    for name,body,expected,function in [
        ('normalization-production',normalization,0,None),
        ('normalization-positive-is-zero',normalization.replace(
            'Some(true)=>poly.push((Some(name),1))','Some(true)=>poly.push((Some(name),0))'),1,'normalize'),
        ('normalization-zero-is-positive',normalization.replace(
            'if offset>0 {','if offset==0 {'),1,'classify'),
        ('normalization-unchecked-positive-branch',normalization.replace(
            'let result=compare(source,a,b,&positive);','let result=true;'),1,'compare'),
    ]:
        source=work/(name+'-body.rs')
        source.write_text(body)
        proof=snapshot['verification/verus/normalization.rs'].replace(
            'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            'include!("../../src/verified_engine_macros.rs");','include!("'+str(engine_macros)+'");').replace(
            '#[path="../../src/verified_arena.rs"]','#[path="'+str(work/'normalization-arena.rs')+'"]').replace(
            '#[path="../../src/level_ast.rs"]','#[path="'+str(work/'level_ast.rs')+'"]').replace(
            '#[path="../../src/verified_universe.rs"]','#[path="'+str(source)+'"]')
        verify(name,proof,expected,body!=normalization,function=function,
               standard_library=True,level_macros=True,function_module='verified_universe')

    (work/'shift_model.rs').write_text(snapshot['verification/verus/shift_model.rs'])
    (work/'biguint_api.rs').write_text(snapshot['verification/verus/biguint_api.rs'])
    (work/'biguint_type.rs').write_text(snapshot['verification/verus/biguint_type.rs'])
    shift=snapshot['src/verified_shift.rs']
    for name,body,expected,function in [
        ('shift-production',shift,0,None),
        ('shift-discard-carry',shift.replace('2147483648u32','0u32'),1,'shift_one'),
        ('shift-ignore-remainder',shift.replace('shift_bits(&mut suffix,bits);',
            'shift_bits(&mut suffix,0);'),1,'shift_right'),
        ('shift-large-bit-count-is-zero',shift.replace(
            'let mut quotient=count.to_u32_digits();',
            'if as_usize(count).is_none() {return BigUint::zero();}\n        let mut quotient=count.to_u32_digits();'),1,'shift_right'),
    ]:
        source=work/(name+'-body.rs')
        source.write_text(body)
        proof=snapshot['verification/verus/shift.rs'].replace(
            'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            'include!("../../src/verified_engine_macros.rs");','include!("'+str(engine_macros)+'");').replace(
            '#[path="../../src/verified_shift.rs"]','#[path="'+str(source)+'"]')
        verify(name,proof,expected,body!=shift,function=function,standard_library=True,
               function_module='verified_shift',bigint_library=True)


    (work/'metadata_model.rs').write_text(snapshot['verification/verus/metadata_model.rs'])
    (work/'expr_ast.rs').write_text(snapshot['src/expr_ast.rs'])
    metadata=snapshot['src/verified_metadata.rs']
    for name,body,model,expected,function,function_module in [
        ('metadata-production',metadata,snapshot['verification/verus/metadata_model.rs'],0,None,None),
        ('metadata-free-zero',metadata.replace('        Some((bound,atoms))\n    }','        Some((bound,0))\n    }'),
             snapshot['verification/verus/metadata_model.rs'],1,'scopes','verified_metadata'),
        ('metadata-binder-no-decrement',metadata.replace(
             'verified_scope::binder_bound(loose[*a as usize],loose[*b as usize])',
             'verified_scope::scope_join(loose[*a as usize],loose[*b as usize])'),
             snapshot['verification/verus/metadata_model.rs'],1,'scopes','verified_metadata'),
        ('metadata-wrong-shape',metadata.replace('Node::Bound(i)=>Shape::Bound(*i)',
             'Node::Bound(i)=>Shape::Bound(0)'),
             snapshot['verification/verus/metadata_model.rs'],1,'shape','verified_metadata'),
        ('metadata-wrong-free-skip',metadata.replace('let found=free[e as usize] > *var;',
             'let found=false;'),
             snapshot['verification/verus/metadata_model.rs'],1,'may_contain_free','verified_metadata'),
        ('metadata-unchecked-free-bound',metadata,
             # A single free variable is the counterexample to omitting the
             # bound. Fixing that witness avoids inconclusive SMT model search
             # over arbitrary sequences; the production proof body is retained.
             snapshot['verification/verus/metadata_model.rs'].replace('read_free(nodes,e as nat)<=var,','nodes.len()==1,e==0,target==0,var==0,'),
             1,'free_absent','metadata_model'),
    ]:
        source=work/(name+'-body.rs');source.write_text(body)
        (work/'metadata_model.rs').write_text(model)
        proof=snapshot['verification/verus/metadata.rs'].replace(
            'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            'include!("../../src/verified_engine_macros.rs");','include!("'+str(engine_macros)+'");').replace(
            '#[path="../../src/verified_arena.rs"]','#[path="'+str(work/'normalization-arena.rs')+'"]').replace(
            '#[path="../../src/expr_ast.rs"]','#[path="'+str(work/'expr_ast.rs')+'"]').replace(
            '#[path="../../src/scope_store.rs"]','#[path="'+str(store)+'"]').replace(
            '#[path="../../src/verified_metadata.rs"]','#[path="'+str(source)+'"]')
        changed=body!=metadata or model!=snapshot['verification/verus/metadata_model.rs']
        verify(name,proof,expected,changed,function=function,function_module=function_module,
               standard_library=True,shared_macros=True,opaque_bigint=True)


    (work/'fx_type.rs').write_text(snapshot['verification/verus/fx_type.rs'])
    interner=snapshot['src/verified_interner.rs']
    (work/'verified_interner.rs').write_text(interner)
    for name,body,expected,function in [
        ('interner-production',interner,0,None),
        ('interner-freeze-retains-private-tail',interner.replace('self.tail=FxHashMap::default();\n                true','true'),1,'freeze'),
        ('interner-unchecked-fork',interner.replace('requires self.frozen(),','requires true,'),1,'fork'),
    ]:
        source=work/(name+'-body.rs');source.write_text(body)
        proof=snapshot['verification/verus/interner.rs'].replace(
            'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            'include!("../../src/verified_engine_macros.rs");','include!("'+str(engine_macros)+'");').replace(
            '#[path="../../src/verified_interner.rs"]','#[path="'+str(source)+'"]')
        verify(name,proof,expected,body!=interner,function=function,function_module='verified_interner',
               standard_library=True,opaque_fx=True)

    (work/'metadata_model.rs').write_text(snapshot['verification/verus/metadata_model.rs'])
    (work/'backend_model.rs').write_text(snapshot['verification/verus/backend_model.rs'])
    (work/'cache.rs').write_text(snapshot['verification/verus/cache.rs'])
    (work/'backend-engine.rs').write_text(snapshot['src/verified_scope_engine.rs'])
    (work/'backend-metadata.rs').write_text(snapshot['src/verified_metadata.rs'])
    for path in ['verification/verus/node_model.rs','verification/verus/biguint_eq.rs',
                 'verification/verus/level_scope_model.rs','verification/verus/factory_model.rs',
                 'verification/verus/level_store_model.rs','src/verified_node_eq.rs',
                 'src/verified_level_scope.rs','src/verified_leaf_scope.rs','src/verified_level_store.rs',
                 'src/verified_level_subst.rs','src/verified_universe.rs','verification/verus/level_subst_model.rs','src/small_args.rs']:
        (work/Path(path).name).write_text(snapshot[path])

    def factory_wrapper(root,helper,body):
        source=work/'factory-case-body.rs';source.write_text(body)
        proof=snapshot[root].replace('include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            'include!("../../src/verified_engine_macros.rs");','include!("'+str(engine_macros)+'");')
        for path in ['src/verified_arena.rs','src/expr_ast.rs','src/level_ast.rs',
                     'src/verified_interner.rs','src/verified_node_eq.rs','src/verified_level_scope.rs','src/verified_level_store.rs',
                     'src/verified_universe.rs','src/verified_level_subst.rs', 'src/verified_structural.rs','src/small_args.rs']:
            target=source if path==helper else work/Path(path).name
            if path=='src/verified_arena.rs':target=work/'normalization-arena.rs'
            proof=proof.replace('"../../'+path+'"','"'+str(target)+'"')
        return proof

    eq=snapshot['src/verified_node_eq.rs']
    for name,body,expected,function in [
        ('node-equality-production',eq,0,None),
        ('node-equality-ignore-levels',eq.replace('a==b && same_indices(x.as_slice(),y.as_slice())','a==b'),1,'same'),
        ('node-equality-every-natural-equal',eq.replace('<BigUint as PartialEq>::eq(a,b)','true'),1,'same'),
        ('node-equality-clone-wrong-bound',eq.replace('Node::Bound(i)=>Node::Bound(*i)','Node::Bound(i)=>Node::Bound(0)'),1,'clone_hint'),
        ('node-equality-unchecked-children',eq.replace('(*a as usize)<length && (*b as usize)<length','true'),1,'children_before'),
    ]:
        verify(name,factory_wrapper('verification/verus/node_eq.rs','src/verified_node_eq.rs',body),expected,body!=eq,
               function=function,function_module='verified_node_eq',standard_library=True,bigint_library=True,node_library=True,arc_library=False)
    structural=snapshot['src/verified_structural.rs']
    (work/'structural_model.rs').write_text(snapshot['verification/verus/structural_model.rs'])
    for name,body,expected,function in [
        ('structural-production',structural,0,None),
        ('spine-count-twice',structural.replace('head=f;count+=1;','head=f;count+=2;'),1,'head_arity'),
        ('spine-pushes-function',structural.replace('args.push(a);','args.push(f);'),1,'spine'),
        ('spine-reverses-twice',structural.replace('args.reverse();','args.reverse();args.reverse();'),1,'spine'),
        ('structural-skip-second-child',structural.replace('same(nodes,*x,*u)&&same(nodes,*y,*v)','same(nodes,*x,*u)'),1,'same'),
        ('structural-ignore-projection-index',structural.replace('n==m&&i==j&&same(nodes,*x,*y)','n==m&&same(nodes,*x,*y)'),1,'same'),
        ('structural-everything-equal',structural.replace('if a==b {return true;}','return true;'),1,'same'),
        ('telescope-ignores-binder',structural.replace('count+=1;body=tail;','body=tail;'),1,'sort_telescope'),
        ('telescope-wrong-sort',structural.replace('Node::Sort(level)=>return Some((count,level))','Node::Sort(level)=>return Some((count,0))'),1,'sort_telescope'),
        ('structural-reject-identical',structural.replace('if a==b {return true;}','if a==b {return false;}'),1,'same'),
    ]:
        verify(name,factory_wrapper('verification/verus/structural.rs','src/verified_structural.rs',body),expected,body!=structural,
            function=function,function_module='verified_structural',standard_library=True,bigint_library=True,node_library=True,arc_library=True)
    level_scope=snapshot['src/verified_level_scope.rs']
    for name,body,expected in [
        ('level-scope-production',level_scope,0),
        ('level-scope-allow-unknown',level_scope.replace('params.contains(name)','true'),1),
        ('level-scope-skip-successor',level_scope.replace('*a<index && allowed(source,*a,params)','true'),1),
    ]:
        verify(name,factory_wrapper('verification/verus/level_scope.rs','src/verified_level_scope.rs',body),expected,body!=level_scope,
               function=None if expected==0 else 'allowed',function_module='verified_level_scope',standard_library=True)
    level_store=snapshot['src/verified_level_store.rs']
    for name,body,expected,function in [
        ('level-store-production',level_store,0,None),
        ('level-maximum-wrong-zero',level_store.replace('if b==0 {return Some(a);}','if b==0 {return Some(0);}'),1,'make_max'),
        ('level-imax-wrong-zero',level_store.replace('if b==0 {return Some(0);}','if b==0 {return Some(a);}'),1,'make_imax'),
        ('level-imax-unchecked-positive',level_store.replace('if crate::verified_universe::definitely_positive(source,b)','if true'),1,'make_imax'),
        ('level-store-rewind-wrong-prefix',level_store.replace('source.drain_from(length)','source.drain_from(0)'),1,'rewind'),
        ('level-store-unchecked-hint',level_store.replace('if same(old,&node)','if true'),1,'intern'),
        ('level-store-unchecked-children',level_store.replace('if !fits(node,length)','if false'),1,'intern'),
        ('level-store-wrong-record',level_store.replace('source.push(node);','source.push(Univ::Zero);'),1,'intern'),
    ]:
        verify(name,factory_wrapper('verification/verus/level_store.rs','src/verified_level_store.rs',body),expected,body!=level_store,
               function=function,function_module='verified_level_store',standard_library=True,opaque_fx=True,level_macros=True)

    level_subst=snapshot['src/verified_level_subst.rs']
    for name,body,function in [
        ('level-identity-ignores-name',level_subst.replace('if *name!=params[i] {return false;}',''), 'identity'),
        ('level-identity-rejects-everything',level_subst.replace('if params.len()!=args.len() {return false;}','return false;'), 'identity'),
        ('level-subst-wrong-lookup',level_subst.replace('return Some(args[i]);','return Some(args[0]);'),'lookup'),
        ('level-subst-ignore-parameter',level_subst.replace('let result=lookup(params,args,name);','let result=None::<u32>;'),'substitute'),
        ('level-subst-ignore-successor',level_subst.replace('let Some(a)=substitute(source,hints,child,params,args)','let Some(a)=Some(child)'),'substitute'),
        ('level-subst-reuse-left',level_subst.replace('let Some(b)=substitute(source,hints,right,params,args)','let Some(b)=substitute(source,hints,left,params,args)'),'substitute'),
    ]:
        verify(name,factory_wrapper('verification/verus/level_store.rs','src/verified_level_subst.rs',body),1,body!=level_subst,
               function=function,function_module='verified_level_subst',standard_library=True,opaque_fx=True,level_macros=True)

    backend=snapshot['src/scope_backend.rs']
    for name,body,expected,function in [
        ('backend-production',backend,0,None),
        ('backend-scope-one-wrong-value',backend.replace('let value=values[values.len()-1];','let value=values[0];'),1,'many'),
        ('backend-scope-one-allows-two',backend.replace('if self.bound(e)==1','if self.bound(e)<=2'),1,'many'),
        ('backend-empty-block-allows-singleton',backend.replace('if values.is_empty() {','if values.len()<2 {'),1,'many'),
        ('backend-closed-block-allows-loose',backend.replace('if self.bound(e)==0','if self.bound(e)<=1'),1,'many'),
        ('backend-freeze-skips-free',backend.replace('self.free.freeze() && ',''),1,'freeze'),
        ('backend-extra-import-allocation',backend.replace('let result=self.node(node,leaf,hints);','let result=self.node(node,leaf,hints); let _extra=self.free_variable(0);'),1,'import'),
        ('backend-import-parameters-ignored',backend.replace('let leaf=crate::verified_leaf_scope::parameters(&node,levels);','let leaf=false;'),1,'import'),
        ('backend-extra-factory-allocation',backend.replace('let result=self.node(node,leaf,true);','let result=self.node(node,leaf,true); let _extra=self.free_variable(0);'),1,'construct'),
        ('backend-fork-forgot-free-names',backend.replace('free_names:self.free_names.fork()','free_names:Cache::default()'),1,'fork'),
        ('backend-rewind-stale-caches',backend.replace('self.subst_cache.release();self.abstract_cache.release();self.block_cache.release();self.values.clear();','self.values.clear();'),1,'rewind'),
        ('backend-rewind-wrong-prefix',backend.replace('self.nodes.drain_from(length)','self.nodes.drain_from(0)'),1,'rewind'),
        ('backend-wrong-free-identity',backend.replace('if *found==var','if true'),1,'free_variable'),
        ('backend-unchecked-general-hint',backend.replace('if crate::verified_node_eq::same(old,&node) && respects','if respects'),1,'Storage::node'),
        ('backend-forgot-free-identity',backend.replace('self.free_names.insert((var,0,0),index);',''),1,'free_variable'),
        ('backend-leaf-parameters-ignored',backend.replace('let leaf=crate::verified_leaf_scope::parameters(&node,levels);','let leaf=false;'),1,'construct'),
        ('backend-trust-unchecked-hint',backend.replace('if same_node(node,&candidate)',
             'if true'),1,'intern'),
        ('backend-wrong-node',backend.replace('Shape::App(a,b)=>Some(Node::App(a,b))',
             'Shape::App(a,b)=>Some(Node::App(b,a))'),1,'make_node'),
        ('backend-wrong-free-bound',backend.replace('self.free.push(atoms);','self.free.push(0);'),1,'intern'),
        ('backend-wrong-cache-hit',backend.replace('let result=self.subst_cache.get(&(e,value,depth));',
             'let result=self.subst_cache.get(&(e,value,depth)).map(|_|value);'),1,'cached_subst'),
        ('backend-wrong-cache-insert',backend.replace('self.subst_cache.insert((e,value,depth),result);',
             'self.subst_cache.insert((e,value,depth),e);'),1,'save_subst'),
        ('backend-stale-block-arguments',backend.replace('self.block_cache.clear();',''),1,'set_arguments'),
        ('backend-skip-polymorphic-subtree',backend.replace('self.polymorphic.push(flag);',
             'self.polymorphic.push(false);',1),1,'intern'),
    ]:
        source=work/(name+'-body.rs');source.write_text(body)
        proof=snapshot['verification/verus/backend.rs'].replace(
            'include!("../../src/verified_macros.rs");','include!("'+str(macros)+'");').replace(
            'include!("../../src/verified_engine_macros.rs");','include!("'+str(engine_macros)+'");').replace(
            '#[path="../../src/verified_arena.rs"]','#[path="'+str(work/'normalization-arena.rs')+'"]').replace(
            '#[path="../../src/expr_ast.rs"]','#[path="'+str(work/'expr_ast.rs')+'"]').replace(
            '#[path="../../src/verified_interner.rs"]','#[path="'+str(work/'verified_interner.rs')+'"]').replace(
            '#[path="../../src/verified_cache.rs"]','#[path="'+str(work/'cache-production-body.rs')+'"]').replace(
            '#[path="../../src/scope_store.rs"]','#[path="'+str(store)+'"]').replace(
            '#[path="../../src/verified_metadata.rs"]','#[path="'+str(work/'backend-metadata.rs')+'"]').replace(
            '#[path="../../src/verified_scope_engine.rs"]','#[path="'+str(work/'backend-engine.rs')+'"]').replace(
            '#[path="../../src/scope_backend.rs"]','#[path="'+str(source)+'"]')
        for path in ['src/level_ast.rs','src/verified_level_scope.rs','src/verified_leaf_scope.rs','src/verified_node_eq.rs']:
            proof=proof.replace('"../../'+path+'"','"'+str(work/Path(path).name)+'"')
        verify(name,proof,expected,body!=backend,function=function,function_module='scope_backend',
               standard_library=True,shared_macros=True,bigint_library=True,node_library=True,arc_library=True,opaque_fx=True)

    # Check the new global leaf/frame premises against the original backend.
    positive_backend_proof=proof.replace(str(source),str(work/'backend-production-body.rs'))
    factory=snapshot['verification/verus/factory_model.rs']
    altered=factory.replace('extension(old,new,a,b,result),monomorphic_leaves(old,a,levels),','extension(old,new,a,b,result),')
    (work/'factory_model.rs').write_text(altered)
    verify('factory-no-old-leaf-invariant',positive_backend_proof,1,altered!=factory,
           function='preserves_leaves',function_module='factory_model',standard_library=True,
           shared_macros=True,bigint_library=True,node_library=True,arc_library=True,opaque_fx=True)
    (work/'factory_model.rs').write_text(factory)
    scope_model=snapshot['verification/verus/level_scope_model.rs']
    altered=scope_model.replace('old.len()<=new.len() && forall |i:int| 0<=i<old.len() ==> old[i]==new[i]','old.len()<=new.len()')
    (work/'level_scope_model.rs').write_text(altered)
    verify('level-scope-missing-prefix-equality',factory_wrapper('verification/verus/level_scope.rs','src/verified_level_scope.rs',level_scope),1,altered!=scope_model,
           function='allowed_prefix',function_module='level_scope_model',standard_library=True)
    (work/'level_scope_model.rs').write_text(scope_model)

    product=snapshot['verification/verus/product.rs']
    for name,proof,expected,function in [
        ('product-model',product,0,None),
        ('product-unchecked-lambda',product.replace(
            'separated(fibres[x],marker) && fibres[x].contains(body[x])',
            'separated(fibres[x],marker)'),1,'lambda_member'),
        ('product-outside-application',product.replace(
            'product(domain,fibres,marker,encode).contains(f),domain.contains(a),',
            'product(domain,fibres,marker,encode).contains(f),'),1,'application_member'),
        ('product-unseparated-eta',product.replace(
            '            forall |x:V| #[trigger] domain.contains(x) ==> separated(fibres[x],marker),\n',
            ''),1,'eta'),
        ('product-outside-beta',product.replace(
            'domain.subset_of(body.dom()),domain.contains(a),graphs_good',
            'domain.subset_of(body.dom()),graphs_good'),1,'beta'),
    ]:
        verify(name,proof,expected,proof!=product,function=function)

    quotient=snapshot['verification/verus/quotient_model.rs']
    for name,proof,expected,function in [
        ('quotient-model',quotient,0,None),
        ('quotient-unchecked-respect',quotient.replace(
            'representation(a,r,tag,decode,pick),respects(a,r,f),a.contains(x),',
            'representation(a,r,tag,decode,pick),a.contains(x),'),1,'lift_computes'),
        ('quotient-unchecked-decoder',quotient.replace(
            'decode(tag(class(a,r,x)))==class(a,r,x)\n            &&',
            'true\n            &&'),1,'lift_computes'),
        ('quotient-proof-collision',quotient.replace(
            'requires forall |x:V| #[trigger] a.contains(x) ==> tag(class(a,r,x))!=marker,',
            'requires true,'),1,'quotient_excludes_proof'),
        ('quotient-prop-outside-source',quotient.replace(
            'requires a==ISet::empty() || a==ISet::empty().insert(marker),a.contains(x),\n        ensures f(marker)==f(x),',
            'requires a==ISet::empty() || a==ISet::empty().insert(marker),\n        ensures f(marker)==f(x),'),1,'prop_lift_computes'),
        ('quotient-colliding-class-tags',quotient.replace(
            'requires tag_injective(a,r,tag),','requires true,'),1,'representation_constructed'),
        ('quotient-raw-relation',quotient.replace(
            'a.contains(x) && a.contains(y) && forall |p:spec_fn(V)->bool| #[trigger] invariant(a,r,p) ==> p(x)==p(y)',
            'a.contains(x) && a.contains(y) && r(x,y)'),1,'reflexive'),
    ]:
        verify(name,proof,expected,proof!=quotient,function=function)


    fixed=snapshot['verification/verus/fixed_point.rs']
    for name,proof,expected,function in [
        ('fixed-point-model',fixed,0,None),
        ('fixed-point-unchecked-monotonicity',fixed.replace(
            'requires monotone(bound,f),bounded(bound,f),',
            'requires bounded(bound,f),'),1,'least_is_prefixed'),
        ('fixed-point-unbounded-operator',fixed.replace(
            'requires monotone(bound,f),bounded(bound,f),',
            'requires monotone(bound,f),'),1,'least_is_prefixed'),
        ('fixed-point-unchecked-constructor',fixed.replace(
            'requires witnesses.contains(w),bound.contains(encode(w)),',
            'requires bound.contains(encode(w)), '),1,'constructor_closed'),
        ('fixed-point-negative-occurrence',fixed.replace(
            'candidate.contains(child(w,p))','!candidate.contains(child(w,p))'),1,'constructor_positive'),
        ('fixed-point-unchecked-induction',fixed.replace(
            'requires forall |w:W| witnesses.contains(w) && bound.contains(encode(w))\n'
            '            && children_in(w,ISet::new(|value:V|bound.contains(value) && p(value)),positions,child)\n'
            '            ==> #[trigger] p(encode(w)),','requires true,'),1,'constructor_induction'),
    ]:
        verify(name,proof,expected,proof!=fixed,function=function)


    fold=snapshot['verification/verus/fold_constancy.rs']
    for name,body,expected,function in [
        ('fold-constancy-model',fold,0,None),
        ('fold-no-well-foundedness',fold.replace('well_founded(witnesses,before),deterministic','deterministic'),1,'witness_independence'),
        ('fold-no-child-descent',fold.replace(' && before(child(w,p),w)',''),1,'witness_independence'),
        ('fold-no-child-index',fold.replace(' && index(child(w,p))==child_index(index(w),p)',''),1,'witness_independence'),
        ('fold-no-recursive-equation',fold.replace('forall |w:W| #[trigger] witnesses.contains(w) ==> fold(w)==step(index(w),results(w,index,positions,child,fold)),','true,'),1,'witness_independence'),
    ]:
        verify(name,body,expected,body!=fold,function=function)

    marker=snapshot['verification/verus/marker_obstruction.rs']
    for name,body,expected,function in [
        ('marker-obstruction-model',marker,0,None),
        ('marker-no-identity-collision',marker.replace('marker==encode(a,b)','true'),1,'no_transport'),
        ('marker-no-proof-application-law',marker.replace('(forall |x:V| #[trigger] apply(marker,x)==marker)','true'),1,'no_transport'),
        ('marker-no-predicate-orientation',marker.replace('predicate(a),!predicate(b),',''),1,'no_transport'),
    ]:
        verify(name,body,expected,body!=marker,function=function)

    logical=snapshot['verification/verus/logical_model.rs']
    for name,proof,expected,function in [
        ('logical-model',logical,0,None),
        ('logical-nonproposition-propext',logical.replace(
            'requires proposition(marker,p),proposition(marker,q),iff(marker,p,q).contains(h),',
            'requires iff(marker,p,q).contains(h),'),1,'propext'),
        ('logical-uninhabited-choice',logical.replace(
            'requires truth(marker,inhabited(a)).contains(h),','requires true,'),1,'classical_choice'),
        ('logical-unchecked-equality-elimination',logical.replace(
            'requires equality(marker,a,b).contains(h),motive(a,marker).contains(base),',
            'requires motive(a,marker).contains(base),'),1,'equality_elimination'),
        ('logical-nonconstant-proof-recursor',logical.replace(
            'forall |a:W,b:W| witnesses.contains(a) && witnesses.contains(b) ==> #[trigger] rule(a)==#[trigger] rule(b),',
            'true,',1),1,'erased_recursor_computation'),
        ('logical-data-proof-rule',logical.replace(
            'requires proposition(marker,motive),','requires true,'),1,'erased_proof_rule_constancy'),
        ('logical-false-inhabited',logical.replace(
            'truth(marker,false).contains(x)','truth(marker,true).contains(x)'),1,'false_has_no_member'),
    ]:
        verify(name,proof,expected,proof!=logical,function=function)

unchanged = all((ROOT/p).read_text()==s for p,s in snapshot.items())
record = dict(results=rows,inputs_unchanged=unchanged,verifier_version=version.strip(),
              verifier_sha256=hashlib.sha256(VERUS.read_bytes()).hexdigest(),
              sha256={p:hashlib.sha256(s.encode()).hexdigest() for p,s in snapshot.items()})
(OUT/'verus.json').write_text(json.dumps(record,indent=2)+'\n')
raise SystemExit(0 if unchanged and all(r['passed'] for r in rows) else 1)
