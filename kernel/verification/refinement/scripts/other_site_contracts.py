#!/usr/bin/env python3
"""Run on Boat after building TransferProofs and the mapping's modules.

Run python3 scripts/other_site_contracts.py to report proof-statement coverage
over the current OTHER set. The reviewed mapping is keyed by canonical Twin
body. A reply-level theorem needs a Twin-run bridge in the same entry.
Statement status records a matching run premise. The AXIOMS rows list
transitive dependencies for both the theorem and any bridge.
"""

from collections import defaultdict
import hashlib
import subprocess
import tomllib

from transfer_inventory import (
    HERE, TRANSFER_SITES, identify_instances, read_inventory, source_name, transitive_sites,
)


from run_contracts import inspect_declarations, run_lean


def check_entry(body, entry, checks, instance):
    contract = entry["theorem"]
    bridge = entry.get("bridge")
    for role, name in (("contract", contract), ("bridge", bridge)):
        if name and checks[name][0] in {"missing", "not-theorem"}:
            print("BAD_DECLARATION", body, role, name, checks[name][0], sep="\t")
    if any(checks[name][0] in {"missing", "not-theorem"} for name in (contract, bridge) if name):
        return "missing-declaration"

    run_theorem = bridge or contract
    candidates = {instance(raw): mode for raw, mode in checks[run_theorem][2]}
    if body not in candidates:
        print("RUN_MISMATCH", body, run_theorem, *sorted(candidates), sep="\t")
        return "run-mismatch"
    print("RUN_MATCH", body, run_theorem, candidates[body], sep="\t")
    return "statement-present"


def main():
    mapping_text = (HERE / "other_site_contracts.toml").read_text()
    mapping = tomllib.loads(mapping_text)
    entries = mapping["contracts"]
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE.parent, text=True).strip()
    print("HEAD", head, sep="\t")
    print("MAPPING_SHA256", hashlib.sha256(mapping_text.encode()).hexdigest(), sep="\t")
    raw = run_lean("TransferInventory.lean")
    roots, raw_bodies, aliases, _ = read_inventory(raw)
    _, bodies, instance = identify_instances(roots, raw_bodies, aliases)
    others = {body: sites - TRANSFER_SITES for body, sites in transitive_sites(bodies).items()
              if sites - TRANSFER_SITES}
    names = {
        name for entry in entries.values()
        for name in (entry["theorem"], entry.get("bridge")) if name
    }
    checks = inspect_declarations(mapping["modules"], names)
    for name, (status, axioms, _) in sorted(checks.items()):
        print("AXIOMS", name, status, *sorted(set(axioms)), sep="\t")
    for body in sorted(entries.keys() - others.keys()):
        print("STALE_KEY", body, entries[body]["theorem"], sep="\t")

    sources = defaultdict(set)
    statement_bodies = set()
    for body, sites in sorted(others.items()):
        source = source_name(body)
        sources[source].add(body)
        entry = entries.get(body)
        statement = check_entry(body, entry, checks, instance) if entry else "unmapped"
        if statement == "statement-present":
            statement_bodies.add(body)
        contract, bridge = (entry["theorem"], entry.get("bridge", "")) if entry else ("", "")
        for site in sorted(sites):
            print("OTHER", site, source, body, statement, contract, checks[contract][0] if contract else "",
                  bridge, checks[bridge][0] if bridge else "", sep="\t")

    print("SUMMARY", "statements_by_instance", len(statement_bodies), len(others), sep="\t")
    print("SUMMARY", "statements_by_source",
          sum(instances <= statement_bodies for instances in sources.values()), len(sources), sep="\t")


if __name__ == "__main__":
    main()
