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
    cwd: examples, encoding: 'utf8', timeout: 900_000,
  });
  assert.equal(run.error, undefined);
  assert.equal(run.signal, null);
  return { status: run.status, output: run.stdout + run.stderr };
}

const blocked = [
  ['counting_sort.ts', 'verification supports numbers, Booleans, strings, records and arrays of these, not any'],
  ['cycle_sort.ts', 'cannot find a measure for this loop; add a @decreases tag'],
  ['quick_sort.ts', 'unsupported Math.random'],
];

try {
  for (const file of ['TheAlgorithms/LinearSearch.lean', 'TheAlgorithms/MergeSort.lean']) {
    const accepted = runLean(readFileSync(join(examples, file), 'utf8'));
    assert.equal(accepted.status, 0, accepted.output);
    assert.equal(accepted.output.trim(), '', `${file}: accepted proofs must be warning-free`);
  }
  console.log('Verified semantic links and contracts: linearSearch, mergeSort');
  for (const [file, diagnostic] of blocked) {
    const path = resolve(here, 'blocked', file);
    const result = runLean(`import JS.Verify\nverify_ts ${JSON.stringify(path)}\n`);
    assert.notEqual(result.status, 0, `${file}: unexpectedly accepted`);
    assert.ok(result.output.includes(diagnostic), `${file}: unexpected diagnostic:\n${result.output}`);
    console.log(`Blocked ${file}: ${diagnostic}`);
  }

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
