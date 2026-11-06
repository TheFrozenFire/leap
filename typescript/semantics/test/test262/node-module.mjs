import { pathToFileURL } from 'node:url';
import { format } from 'node:util';
import { serialize } from '../../../parse/serialize.mjs';

// The module's outcome and console output once the event loop is empty; the host ignores
// unhandled rejections, and an uncaught exception ends the run.
const output = [];
let outcome = { status: 'pending' };
console.log = function log(...args) { output.push(format(...args)); };
const threw = error => ({ status: 'threw', value: serialize(error),
  errorType: error !== null && typeof error === 'object' ? error.constructor?.name ?? null : null });
process.on('unhandledRejection', () => {});
process.on('uncaughtException', error => { outcome = threw(error); process.exit(0); });
process.on('exit', () => {
  process.stdout.write(JSON.stringify({ ...outcome, output }));
  process.exitCode = 0;
});
try {
  await import(pathToFileURL(process.argv[2]).href);
  outcome = { status: 'completed' };
} catch (error) {
  outcome = threw(error);
}
