import assert from 'node:assert/strict';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { generate } from './verify.ts';

const semantics = fileURLToPath(new URL('../semantics/', import.meta.url));

test('the emitted Lean file checks independently of verify_ts', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    const file = fileURLToPath(new URL('../examples/generated/isEmpty.ts', import.meta.url));
    const output = generate(file);
    assert.doesNotMatch(output, /\b(sorry|native_decide)\b/);
    const lean = join(dir, 'Verify.lean');
    writeFileSync(lean, output);
    const result = spawnSync('lake', ['env', 'lean', '-j', '1', '-M', '14336', lean], { cwd: semantics, encoding: 'utf8', timeout: 180_000 });
    assert.equal(result.error, undefined);
    assert.equal(result.status, 0, result.stdout + result.stderr);
    assert.doesNotMatch(result.stdout + result.stderr, /warning:/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('verification rejects unsupported syntax and unsafe heap mutation at their source', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    for (const [name, body, diagnostic] of [
      ['unbounded', 'const ys: number[] = []; while (true) { ys.push(1); } return ys;', /decreasing length-bounded counter/],
      ['mutation', 'const ys = xs; xs.push(1); return ys;', /fresh unshared array/],
      ['alias', 'const ys: number[] = []; const shared = ys; ys.push(1); return shared;', /fresh unshared array/],
      ['assignment', 'const x = 0; x = 1; return xs;', /constant/],
    ]) {
      const file = join(dir, `${name}.ts`);
      writeFileSync(file, `export function ${name}(xs: number[]): number[] {\n  ${body}\n}\n`);
      assert.throws(() => generate(file), error => {
        assert.match(error.message, new RegExp(`${name}\\.ts:2:\\d+:`));
        assert.match(error.message, diagnostic);
        return true;
      });
    }
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('Lean rejects undischarged indexing, termination and safe integer obligations', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    for (const [name, body, type] of [
      ['index', 'return xs[0];', 'number'],
      ['recursion', 'return recursion(xs);', 'number[]'],
      ['underflow', 'const n = xs.length - 1; return n;', 'number'],
      ['cycle', 'if (xs.length === 0) return true; return partner(xs); } export function partner(xs: number[]): boolean { return cycle(xs);', 'boolean'],
      ['overflow', 'const n = xs.length + 9007199254740991; return n;', 'number'],
    ]) {
      const file = join(dir, `${name}.ts`);
      writeFileSync(file, `export function ${name}(xs: number[]): ${type} {\n  ${body}\n}\n`);
      const lean = join(dir, 'Reject.lean');
      writeFileSync(lean, `import JS.Verify\nverify_ts ${JSON.stringify(file)}\n`);
      const result = spawnSync('lake', ['env', 'lean', '-j', '1', '-M', '14336', lean], { cwd: semantics, encoding: 'utf8', timeout: 180_000 });
      assert.equal(result.error, undefined);
      assert.notEqual(result.status, 0, `${name} must fail verification`);
      assert.match(result.stdout + result.stderr, new RegExp(`${name}\\.ts:[12]:\\d+:`));
    }
  } finally {
    rmSync(dir, { recursive: true });
  }
});
