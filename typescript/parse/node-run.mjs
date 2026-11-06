import { resolve } from 'node:path';
import { readFileSync } from 'node:fs';
import { format, types } from 'node:util';
import { serialize, serializeString } from './serialize.mjs';

// The output trace of console.log, and the outcome, serialized once the event loop is empty.
const output = [];
let outcome;
console.log = function log(...args) { output.push(format(...args)); };
function print() {
  process.stdout.write(output.map(line => 'log:' + serializeString(line) + '\n').join('') + (outcome ? outcome() : 'pending') + '\n');
}
// The host does not track unhandled rejections; an uncaught exception ends the run.
process.on('unhandledRejection', () => {});
process.on('uncaughtException', value => {
  outcome = () => 'throw:' + serialize(value);
  process.exit(0);
});
process.on('exit', () => {
  print();
  process.exitCode = 0;
});

let result;
try {
  const file = resolve(process.argv[2]);
  let source = readFileSync(file, 'utf8');
  if (file.endsWith('.ts')) {
    const ts = (await import('typescript')).default;
    source = ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText;
  }
  const module = await import('data:text/javascript;base64,' + Buffer.from(source).toString('base64'));
  result = Reflect.apply(module.main, undefined, []);
} catch (value) {
  outcome = () => 'throw:' + serialize(value);
}
if (!outcome) {
  try {
    const value = types.isPromise(result) ? await result : result;
    outcome = () => serialize(value);
  } catch (value) {
    outcome = () => 'throw:' + serialize(value);
  }
}
