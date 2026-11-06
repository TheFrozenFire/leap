import { pathToFileURL } from 'node:url';
import { serialize } from '../../../parse/serialize.mjs';

try {
  await import(pathToFileURL(process.argv[2]).href);
  process.stdout.write(JSON.stringify({ status: 'completed' }));
} catch (error) {
  process.stdout.write(JSON.stringify({ status: 'threw', value: serialize(error),
    errorType: error !== null && typeof error === 'object' ? error.constructor?.name ?? null : null }));
}
