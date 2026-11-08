import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { createRequire, registerHooks } from 'node:module';
import { dirname, extname, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const ts = createRequire(new URL('../../parse/package.json', import.meta.url))('typescript');
assert.equal(process.argv.length, 3, 'usage: node estoolkit/check.mjs UPSTREAM_CHECKOUT');
const upstream = resolve(process.argv[2]);
const commit = 'c70e15eab45a4b6e34a3c29041ded945266a20d7';
assert.equal(execFileSync('git', ['-C', upstream, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim(), commit);
execFileSync('git', ['-C', upstream, 'diff', '--exit-code', commit, '--', 'src']);

// Resolve and erase TypeScript as the upstream compiler does, including imports used only as types.
registerHooks({
  resolve(specifier, context, nextResolve) {
    if (specifier.startsWith('.') && extname(specifier) === '') specifier += '.ts';
    return nextResolve(specifier, context);
  },
  load(url, context, nextLoad) {
    if (!url.endsWith('.ts')) return nextLoad(url, context);
    const { outputText, diagnostics } = ts.transpileModule(readFileSync(fileURLToPath(url), 'utf8'), {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
      reportDiagnostics: true,
    });
    assert.equal(diagnostics.length, 0);
    return { format: 'module', source: outputText, shortCircuit: true };
  },
});

const original = (await import(pathToFileURL(resolve(upstream, 'src/compat/array/sortedIndex.ts')).href)).sortedIndex;
const adapted = (await import(new URL('./sortedIndex.ts', import.meta.url).href)).sortedIndex;
const values = [-Infinity, -1, -0, 0, 1, Infinity];
let cases = 0;
function check(xs, first, remaining) {
  for (const value of values) {
    const before = xs.slice();
    const actual = adapted(xs, value);
    assert.equal(actual, original(xs, value));
    assert.ok(0 <= actual && actual <= xs.length);
    assert.ok(xs.slice(0, actual).every(x => x < value));
    assert.ok(xs.slice(actual).every(x => value <= x));
    assert.deepEqual(xs, before);
    cases++;
  }
  if (remaining === 0) return;
  for (let i = first; i < values.length; i++) check([...xs, values[i]], i, remaining - 1);
}
check([], 0, 6);
console.log(`sortedIndex: ${cases} differential and insertion-order checks against ${commit}`);
