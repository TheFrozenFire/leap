import { resolve } from 'node:path';
import { readFileSync } from 'node:fs';
import { serialize } from './serialize.mjs';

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
  let result;
  try {
    const main = module.main;
    result = serialize(Reflect.apply(main, undefined, []));
  } catch (value) {
    result = 'throw:' + serialize(value);
  }
  process.stdout.write(result + '\n');
} catch (value) {
  process.stdout.write('throw:' + serialize(value) + '\n');
}
