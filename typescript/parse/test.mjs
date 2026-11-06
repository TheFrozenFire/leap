import assert from 'node:assert/strict';
import { test } from 'node:test';
import { mkdtempSync, readdirSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { translate } from './ts2ast.ts';
import { translateTyped } from './typed.ts';
import { serialize, serializeString, numberBits } from './serialize.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const corpus = resolve(here, '../semantics/test/programs');
const runner = resolve(here, '../semantics/.lake/build/bin/jsrun');
function fixture(extension, source, action) {
  const dir = mkdtempSync(join(tmpdir(), 'leap-parser-test-'));
  const file = join(dir, 'fixture.' + extension);
  try { writeFileSync(file, source); return action(file); }
  finally { rmSync(dir, { recursive: true, force: true }); }
}
function tags(value, result) {
  if (!value || typeof value !== 'object') return;
  if (value.tag) result.add(value.tag);
  for (const v of Object.values(value)) tags(v, result);
}

test('corpus covers every syntax constructor and operator, and Lean decodes every module', () => {
  const found = new Set();
  const names = readdirSync(corpus).filter(f => /\.(js|ts)$/.test(f));
  assert.ok(names.length >= 60);
  for (const name of names) {
    const ast = translate(join(corpus, name));
    tags(ast, found);
    fixture('json', JSON.stringify(ast), file => {
      const result = spawnSync(runner, [file, 'main', '0'], { encoding: 'utf8' });
      assert.equal(result.error, undefined, name);
      assert.equal(result.status, 0, `${name}: ${result.stderr}`);
      assert.equal(result.stdout, 'out-of-fuel\n', name);
    });
  }
  for (const tag of `num str bool null undefined template ident this array object function unary binary logical cond assign update member index call new seq expr spread hole init lit computed default mk decl funDecl block empty if while doWhile for forOf return break continue throw try labeled switch neg plus not bitNot typeof void add sub mul div rem exp lt gt le ge strictEq strictNe looseEq looseNe bitAnd bitOr bitXor shl sar shr instanceof in and or nullish var let const`.split(' ')) {
    assert.ok(found.has(tag), `missing constructor/operator ${tag}`);
  }
});

test('CLI prints JSON and reports failures on stderr', () => {
  const file = join(corpus, 'bool_true.js');
  const result = spawnSync(process.execPath, [join(here, 'ts2ast.ts'), file], { encoding: 'utf8' });
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(JSON.parse(result.stdout), translate(file));
  fixture('js', 'class X {}', file => {
    const bad = spawnSync(process.execPath, [join(here, 'ts2ast.ts'), file], { encoding: 'utf8' });
    assert.equal(bad.status, 1);
    assert.equal(bad.stdout, '');
    assert.match(bad.stderr, /fixture\.js:1:1: unsupported statement ClassDeclaration/);
  });
});

test('binary64 and UTF-16 literals preserve engine values', () => {
  const ast = fixture('js', 'export function main() { return [0.1, 0xFF, 0b10, 1_000, 9007199254740993, "\\ud800😀", `a${true}b`]; }', translate);
  const array = ast.body[0].args[1].args[3][0].args[0];
  const elements = array.args[0];
  assert.deepEqual(elements.slice(0, 5).map(e => e.args[0].args[0]), [0.1, 255, 2, 1000, 9007199254740992].map(numberBits));
  assert.deepEqual(elements[5].args[0].args[0], [0xd800, 0xd83d, 0xde00]);
  assert.deepEqual(elements[6].args[0].args[0], [[97], [98]]);
});

test('undefined is a literal only when it denotes the realm binding', () => {
  const global = translate(join(corpus, 'global_undefined.js'));
  const shadow = translate(join(corpus, 'shadow_undefined.js'));
  assert.equal(global.body[0].args[1].args[3][0].args[0].tag, 'undefined');
  assert.deepEqual(shadow.body[0].args[1].args[3][1].args[0], { tag: 'ident', args: ['undefined'] });
  const assigned = fixture('js', 'export function main() { undefined = true; }', translate);
  assert.deepEqual(assigned.body[0].args[1].args[3][0].args[0].args[1], { tag: 'ident', args: ['undefined'] });
});

test('strict TypeScript checking and type erasure', () => {
  fixture('ts', 'export function main(): boolean { const x: number = "bad"; return true; }', file => {
    assert.throws(() => translate(file), /fixture\.ts:1:\d+: Type 'string' is not assignable to type 'number'/);
  });
  fixture('ts', 'export function main(x) { return x; }', file => {
    assert.throws(() => translate(file), /implicitly has an 'any' type/);
  });
  assert.doesNotThrow(() => fixture('js', 'export function main(x) { return x.missing; }', translate));
  assert.doesNotThrow(() => translate(join(corpus, 'types.ts')));
  assert.doesNotThrow(() => translate(join(corpus, 'assertions.ts')));
});

test('unsupported syntax and ECMAScript early errors have source locations', () => {
  for (const source of [
    'class X {}', 'const x = {get a() { return true; }};', 'const x = {set a(v) {}};',
    'function* f() {}', 'async function f() {}', 'const f = async () => true;',
    'const x = a?.b;', 'const x = a?.();', 'const x = a?.[true];',
    'function f() { return arguments; }', 'delete x.a;', 'const x = /a/;',
    'import x from "x";', 'export * from "x";', 'export {x} from "x";',
    'export default true;', 'for (const x in {}) {}', 'for await (const x of []) {}',
    'let x; x &&= true;', 'let x; x ||= true;', 'let x; x ??= true;',
    'const x = 1n;', 'const x = tag`a`;', 'const x = import("x");',
    'const x = new.target;', 'const x = super.a;', 'debugger;',
    'let a; [a] = [];', 'const x = eval("true");', 'using x = {};',
    'const x = true; const x = false;', 'return true;', 'break missing;',
    'continue;', 'let x: boolean = true;', 'export {missing};',
  ]) fixture('js', source, file => assert.throws(() => translate(file), /fixture\.js:\d+:\d+: /, source));
});

test('serialization matches JS.serialize for supported values', () => {
  assert.equal(serialize([undefined, null, true, false, , -0, NaN, Infinity, '\ud800']), '[u,null,true,false,,n:8000000000000000,n:nan,n:7ff0000000000000,"d800"]');
  assert.equal(serializeString('😀'), '"d83dde00"');
  assert.equal(serialize({z: true, 10: false, 2: null, a: undefined}), '{"0032":null,"00310030":false,"007a":true,"0061":u}');
  assert.equal(serialize(() => true), 'function');
  assert.equal(serialize(new Error('x')), 'error:"004500720072006f0072"');
  const cyclic = {}; cyclic.self = cyclic;
  assert.equal(serialize(cyclic), '{"00730065006c0066":'.repeat(8) + '…' + '}'.repeat(8));
  const nested = []; let outer = nested;
  for (let i = 0; i < 8; i++) outer = [outer];
  assert.equal(serialize(outer), '['.repeat(8) + '…' + ']'.repeat(8));
});

test('Node runner catches thrown values, including module initialization, and erases TypeScript', () => {
  for (const [ext, source, expected] of [
    ['js', 'export function main() { throw true; }', 'throw:true\n'],
    ['js', 'throw null; export function main() {}', 'throw:null\n'],
    ['ts', 'export function main(): boolean { return <boolean>true; }', 'true\n'],
  ]) fixture(ext, source, file => {
    const result = spawnSync(process.execPath, [join(here, 'node-run.mjs'), file], { encoding: 'utf8' });
    assert.equal(result.status, 0, result.stderr);
    assert.equal(result.stdout, expected);
  });
});

test('differential harness reports out of fuel without running an infinite Node program', () => {
  fixture('js', 'export function main() { for (;;) {} }', file => {
    const result = spawnSync(process.execPath, [join(here, 'difftest.mjs'), dirname(file)], { encoding: 'utf8', timeout: 70000 });
    assert.equal(result.error, undefined);
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stdout, /out of fuel fixture\.js/);
    assert.match(result.stdout, /pass: 0, fail: 0, unsupported: 0, out of fuel: 1/);
  });
});

test('typed mode keeps the module and annotates functions, bindings and literals by path', () => {
  const file = resolve(here, '../examples/sorting/sort.ts');
  const typed = translateTyped(file);
  assert.deepEqual(typed.module, translate(file));
  const at = path => typed.types.find(([p]) => p.join() === path.join())?.[1];
  const numberArray = { tag: 'array', args: [{ tag: 'number', args: [] }, false] };
  assert.deepEqual(at([0, 1]), { tag: 'fn', args: [[], { tag: 'unknown', args: [] }, [{ tag: 'number', args: [] }, numberArray], null, numberArray] });
  assert.deepEqual(at([0, 1, 1, 1]), numberArray);
  assert.ok(typed.positions.length > typed.types.length);
  fixture('ts', 'export function main(x: any): number { return x; }', file => {
    assert.throws(() => translateTyped(file), /fixture\.ts:1:25: 'any' is unsupported in typed code/);
  });
});
