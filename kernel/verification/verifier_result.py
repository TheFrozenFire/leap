"""Fail-closed classification of Verus output; no compilation error is evidence."""
import re

def passed(output, code, expected, changed, timed_out, minimum_verified=0):
    if timed_out or code != expected or 'resource limit' in output.lower() or 'timed out' in output.lower():
        return False
    summaries = re.findall(r'^verification results:: (\d+) verified, (\d+) errors( \(partial verification with `--verify-\*`\))?\s*$', output, re.M)
    if len(summaries) != 1:
        return False
    verified, errors = map(int, summaries[0][:2])
    partial = bool(summaries[0][2])
    if expected == 0:
        return not partial and errors == 0 and verified >= minimum_verified
    if expected != 1 or not changed or errors == 0 or re.search(r'^error\[E\d+\]', output, re.M):
        return False
    return bool(re.search(r'^error: (?:postcondition not satisfied|precondition not satisfied|assertion failed|invariant not satisfied)\b', output, re.M))
