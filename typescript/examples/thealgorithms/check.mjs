import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

// The upstream checkout is deliberately kept outside this repository.
const ts = createRequire(new URL('../../parse/package.json', import.meta.url))('typescript');
const upstream = process.argv[2];
assert.equal(process.argv.length, 3, 'usage: node thealgorithms/check.mjs UPSTREAM_CHECKOUT');
const commit = '19b4ced86c99815f142d4a46a028f55487b8038a';
assert.equal(execFileSync('git', ['-C', upstream, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim(), commit);
const here = dirname(fileURLToPath(import.meta.url));
const examples = dirname(here);
const temporary = mkdtempSync(join(examples, '.thealgorithms-check-'));

function runLean(source) {
  const leanFile = join(temporary, 'Check.lean');
  writeFileSync(leanFile, source);
  const run = spawnSync('lake', ['env', 'lean', '-j1', leanFile], {
    cwd: examples, encoding: 'utf8', timeout: 120_000,
  });
  assert.equal(run.error, undefined);
  assert.equal(run.signal, null);
  return { status: run.status, output: run.stdout + run.stderr };
}

const blocked = [
  ['binary_search.ts', 'verification supports number, boolean, string, and primitive arrays'],
  ['bubble_sort.ts', 'verification assignment requires a local identifier'],
  ['counting_sort.ts', 'verification does not support NewExpression'],
  ['cycle_sort.ts', 'verification supports number, boolean, string, and primitive arrays'],
  ['gnome_sort.ts', 'verification assignment requires a local identifier'],
  ['heap_sort.ts', 'verification supports number, boolean, string, and primitive arrays'],
  ['insertion_sort.ts', 'verification assignment requires a local identifier'],
  ['interpolation_search.ts', 'expected nat, found number'],
  ['jump_search.ts', 'verification supports Math.floor(n / 2)'],
  ['quick_sort.ts', 'expected nat, found number'],
  ['selection_sort.ts', 'verification assignment requires a mutable scalar'],
  ['shell_sort.ts', 'verification does not support operator >>'],
];

try {
  const accepted = runLean(`import TheAlgorithms
namespace Recheck
verify_ts ${JSON.stringify(resolve(here, 'linear_search.ts'))}
verify_ts ${JSON.stringify(resolve(here, 'merge_sort.ts'))}
end Recheck
`);
  assert.equal(accepted.status, 0, accepted.output);
  assert.equal(accepted.output.trim(), '', 'accepted proofs must be warning-free');
  console.log('Verified semantic links and functional proofs: linearSearch, mergeSort');
  for (const [file, diagnostic] of blocked) {
    const path = resolve(here, 'blocked', file);
    const result = runLean(`import JS.Verify\nverify_ts ${JSON.stringify(path)}\n`);
    assert.notEqual(result.status, 0, `${file}: unexpectedly accepted`);
    assert.ok(result.output.includes(diagnostic), `${file}: unexpected diagnostic:\n${result.output}`);
    console.log(`Blocked ${file}: ${diagnostic}`);
  }
  // Check the recursive binary implementation independently of the earlier declaration.
  const binary = readFileSync(join(here, 'blocked/binary_search.ts'), 'utf8');
  const recursive = binary.slice(binary.indexOf('export function binarySearchRecursive'));
  const recursiveFile = join(temporary, 'binary_recursive.ts');
  writeFileSync(recursiveFile, recursive);
  const rejection = runLean(`import JS.Verify\nverify_ts ${JSON.stringify(recursiveFile)}\n`);
  assert.notEqual(rejection.status, 0);
  assert.ok(rejection.output.includes(blocked[0][1]), rejection.output);
  console.log(`Blocked binarySearchRecursive independently: ${blocked[0][1]}`);

  const load = async text => {
    const { outputText, diagnostics } = ts.transpileModule(text, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
      reportDiagnostics: true,
    });
    assert.equal(diagnostics.length, 0);
    return import(`data:text/javascript;base64,${Buffer.from(outputText).toString('base64')}`);
  };
  const original = file => execFileSync('git', ['-C', upstream, 'show', `${commit}:${file}`], { encoding: 'utf8' });
  const originalSearch = (await load(original('search/linear_search.ts'))).linearSearch;
  const originalSort = (await load(original('sorts/merge_sort.ts'))).mergeSort;
  const patchedSearch = (await load(readFileSync(join(here, 'linear_search.ts'), 'utf8'))).linearSearch;
  const patchedSort = (await load(readFileSync(join(here, 'merge_sort.ts'), 'utf8'))).mergeSort;
  const values = [-Infinity, -1, -0, 0, 1, Infinity, NaN];
  let arrays = 0;
  function checkArray(xs) {
    arrays++;
    for (const target of values) assert.equal(patchedSearch(xs, target), originalSearch(xs, target));
    const before = xs.slice();
    const expected = originalSort(xs);
    const actual = patchedSort(xs);
    assert.equal(actual.length, expected.length);
    assert.ok(actual.every((value, index) => Object.is(value, expected[index])), `merge mismatch for ${xs}`);
    assert.deepEqual(xs, before, 'merge sort must preserve its input');
    assert.notEqual(actual, xs, 'merge sort must return a fresh array, including empty and singleton inputs');
    if (!xs.some(Number.isNaN)) {
      assert.ok(actual.every((value, index) => index === 0 || actual[index - 1] <= value));
    }
  }
  function enumerate(xs, remaining) {
    checkArray(xs);
    if (remaining === 0) return;
    for (const value of values) enumerate([...xs, value], remaining - 1);
  }
  enumerate([], 4);
  console.log(`Differential checks against ${commit}: ${arrays} arrays, ${arrays * values.length} searches, ${arrays} sorts`);
} finally {
  rmSync(temporary, { recursive: true, force: true });
}
