#!/usr/bin/env python3
"""Combine the elaborator's results and the gate's verdicts into the scoreboard.

score.py OUT BASELINE: reads OUT/elab.jsonl, OUT/gate.jsonl and the corpus's stock baseline (baseline.jsonl), writes
OUT/score.json and prints the numbers."""
import json, sys, collections

out, baseline = sys.argv[1], sys.argv[2]
stock = sum(json.loads(l)["instructions"] for l in open(baseline))
elab = [json.loads(l) for l in open(f"{out}/elab.jsonl")]
gate = {g["index"]: g for g in map(json.loads, open(f"{out}/gate.jsonl"))}
n = len(elab)
passed = [e for e in elab if gate.get(e["index"], {}).get("pass")]
instr = sum(e["instructions"] for e in elab)
stages = collections.Counter(gate[e["index"]]["stage"] for e in elab if e["index"] in gate and not gate[e["index"]]["pass"])
score = {
    "declarations": n,
    "elaborated": sum(e["ok"] for e in elab),
    "passed": len(passed),
    "pass_rate": len(passed) / n if n else 0,
    "instructions": instr,
    "instructions_passed": sum(e["instructions"] for e in passed),
    "stock_instructions": stock,
    "failures_by_stage": dict(stages),
}
json.dump(score, open(f"{out}/score.json", "w"), indent=1)
print(f"pass {len(passed)}/{n} ({100 * score['pass_rate']:.1f}%), elaborated {score['elaborated']}")
print(f"instructions {instr / 1e9:.2f} G (passing: {score['instructions_passed'] / 1e9:.2f} G); stock Lean {stock / 1e9:.1f} G")
print("failures by stage:", dict(stages))
