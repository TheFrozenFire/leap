import { readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { translate } from '../../../parse/ts2ast.ts';
import { fuel, timeoutMs, matches, readable, asyncPrelude } from './config.mjs';

const here = fileURLToPath(new URL('.', import.meta.url));
const [suite, temp] = process.argv.slice(2);
const jsrun = resolve(here, '../../.lake/build/bin/jsrun');
const harness = new Map();
function include(name) {
  if (!harness.has(name)) harness.set(name, readFileSync(join(suite, 'harness', name), 'utf8'));
  return harness.get(name);
}
function run(command, args) {
  const result = spawnSync(command, args, { encoding: 'utf8', timeout: timeoutMs,
    killSignal: 'SIGKILL', maxBuffer: 2 * 1024 ** 2 });
  if (result.error || result.signal || result.status !== 0) {
    throw new Error(`${command}: ${result.error?.code ?? result.signal ?? `exit ${result.status}`}: ${result.stderr?.slice(0, 2000)}`);
  }
  return result.stdout.trimEnd();
}

process.on('message', task => {
  try {
    const { path, includes, negative, async } = task;
    const source = readFileSync(join(suite, path), 'utf8');
    const early = negative && ['parse', 'resolution'].includes(negative.phase);
    const combined = early ? source : (async ? asyncPrelude : '') +
      [...new Set(['assert.js', 'sta.js', ...includes])].map(include).join('\n') + '\n' + source;
    const file = join(temp, 'test.js');
    writeFileSync(file, combined);
    let ast;
    try {
      ast = translate(file);
    } catch (error) {
      const reason = error.message.replaceAll(temp + '/', '');
      if (!early) {
        process.send({ category: 'frontend-rejected', reason });
        return;
      }
      // Translation rejection for unsupported syntax is not a successful early-error check.
      const check = spawnSync(process.execPath, ['--check', '--input-type=module'], { input: source,
        encoding: 'utf8', timeout: timeoutMs, killSignal: 'SIGKILL' });
      if (check.error || check.signal) throw new Error(`early-error oracle: ${check.error?.code ?? check.signal}`);
      const syntaxRejection = !/unsupported|outside Expr\.assign|only local named value exports|requires an identifier/.test(reason);
      process.send({ category: 'early-negative', reason,
        early: negative.phase === 'parse' && check.status !== 0 && syntaxRejection ? 'correctly-rejected'
          : negative.phase === 'resolution' ? 'resolution-not-modelled'
          : 'unsupported-or-module-only', node: check.status === 0 ? 'syntax accepted' : 'syntax rejected' });
      return;
    }
    if (early) {
      process.send({ category: 'early-negative', early: 'missed', reason: 'frontend accepted an early negative', expected: `${negative.phase}: ${negative.type}` });
      return;
    }
    const astFile = join(temp, 'ast.json');
    writeFileSync(astFile, JSON.stringify(ast));
    const outcome = JSON.parse(run(jsrun, [astFile, '--module', String(fuel)]));
    if (outcome.status === 'out-of-fuel') {
      process.send({ category: 'out-of-fuel', reason: outcome.status });
      return;
    }
    if (outcome.status === 'unsupported' || outcome.status === 'limit') {
      process.send({ category: outcome.status, reason: outcome.reason });
      return;
    }
    const expected = async ? 'Test262:AsyncTestComplete' : negative ? `throw ${negative.type}` : 'normal completion';
    if (matches(outcome, negative, async)) {
      process.send({ category: 'pass', outcome, expected });
      return;
    }
    // Confirm the expected outcome with the identical module in an isolated Node realm.
    const moduleFile = join(temp, 'test.mjs');
    writeFileSync(moduleFile, combined);
    const node = JSON.parse(run(process.execPath, [join(here, 'node-module.mjs'), moduleFile]));
    const display = result => (result.status === 'completed' ? 'normal completion'
      : result.status === 'pending' ? 'pending'
      : `throw:${readable(result.value)} (${result.errorType ?? 'non-error'})`) +
      (result.output?.length ? ` output ${JSON.stringify(result.output)}` : '');
    process.send({ category: matches(node, negative, async) ? 'fail' : 'module-incompatible',
      outcome, actual: display(outcome), expected, node: display(node) });
  } catch (error) {
    process.send({ category: 'resource-limit', reason: error.message });
  }
});
