import { translateModule } from '../parse/ts2ast.ts';
import { translateTyped } from '../parse/typed.ts';
import { generate } from '../parse/verify.ts';
import { readFileSync, writeFileSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, basename } from 'node:path';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import ts from '../parse/node_modules/typescript/lib/typescript.js';
import { sliceText } from './inventory.ts';

const job = JSON.parse(readFileSync(process.argv[2], 'utf8'));
const work = mkdtempSync(join(tmpdir(), 'leap-survey-'));
let file = job.file;
let probe: string | undefined;
const normalize = (s: string) => s.replaceAll(file, job.file).replaceAll(basename(file, '.ts'), basename(job.file, '.ts')).replaceAll(job.corpusRoot + '/', '').replaceAll(job.repo + '/', '<leap>/').replaceAll(work, '<temporary>');
const issue = (s: string) => {
  const text = normalize(s.trim());
  const original = normalize(job.file).replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const match = new RegExp(`(${original}):(\\d+):(\\d+):\\s*([^\\n]+)`).exec(text) ?? /(?:^|\n)([^\n]*?):(\d+):(\d+):\s*([^\n]+)/.exec(text);
  return { position: match ? { file: match[1], line: +match[2], column: +match[3] } : null,
    reason: match ? match[4] : text.split('\n')[0], detail: text.slice(0, 6000) };
};
const failure = (e: unknown) => ({ status: 'rejected', diagnostic: issue(e instanceof Error ? e.message : String(e)) });
const accepted = () => ({ status: 'accepted' });
const blocked = (by: string) => ({ status: 'blocked', by });
const run = (cmd: string, args: string[]) => {
  const p = spawnSync('/usr/bin/prlimit', ['--as=17179869184', '--', cmd, ...args], {
    cwd: join(job.repo, 'typescript/semantics'), encoding: 'utf8', timeout: 60000, maxBuffer: 2 ** 20, env: { ...process.env, LEAN_NUM_THREADS: '1' },
  });
  if (p.error || p.signal) return { status: 'resource-limit', diagnostic: issue(`${p.error?.message ?? p.signal}\n${p.stdout ?? ''}${p.stderr ?? ''}`) };
  const output = `${p.stdout}${p.stderr}`;
  return p.status === 0 ? accepted() : { status: 'rejected', diagnostic: issue(output), exitCode: p.status };
};
const result: Record<string, unknown> = {};
try {
  if (job.statements) {
    const source = ts.createSourceFile(file, readFileSync(file, 'utf8'), ts.ScriptTarget.Latest, true);
    // Sibling placement keeps relative import resolution identical to the original file.
    probe = file.replace(/\.ts$/, `.leap-survey-${process.pid}.ts`);
    writeFileSync(file.replace(/\.ts$/, `.leap-survey-${process.pid}.ts`), sliceText(source, job.statements.map((i: number) => source.statements[i])), { flag: 'wx' });
    file = probe;
  }
  try { translateModule(file); result.frontend = accepted(); }
  catch (e) { result.frontend = failure(e); }
  if ((result.frontend as { status: string }).status !== 'accepted') {
    result.typedFrontend = blocked('frontend'); result.typechecker = blocked('frontend'); result.generator = blocked('frontend'); result.verify = blocked('frontend');
  } else {
    try {
      const typed = translateTyped(file);
      result.typedFrontend = accepted();
      const ast = join(work, 'typed.json'); writeFileSync(ast, JSON.stringify(typed));
      result.typechecker = run(join(job.repo, 'typescript/semantics/.lake/build/bin/jstypecheck'), [ast]);
    } catch (e) { result.typedFrontend = failure(e); result.typechecker = blocked('typedFrontend'); }
    try {
      const generated = generate(file);
      result.generator = { ...accepted(), bytes: Buffer.byteLength(generated), sha256: createHash('sha256').update(normalize(generated)).digest('hex') };
      const lean = join(work, 'Check.lean');
      writeFileSync(lean, `import JS.Verify\nset_option maxHeartbeats 2000000\nverify_ts ${JSON.stringify(file)}\n`);
      result.verify = run('lake', ['env', 'lean', '-j', '1', '-M', '14336', lean]);
    } catch (e) { result.generator = failure(e); result.verify = blocked('generator'); }
  }
  process.stdout.write(JSON.stringify(result));
} finally {
  if (probe) rmSync(probe, { force: true });
  rmSync(work, { recursive: true, force: true });
}
