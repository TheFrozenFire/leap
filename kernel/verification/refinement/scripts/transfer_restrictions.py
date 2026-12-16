"""Check reviewed call-site restriction records for restricted-only Row T bodies.

Mechanically checks the exact reached direct caller set, caller coverage (clean
unrestricted supplier or acyclic verified restriction record), absence of ENTRY
reachability, roots, recursion, and cycles. That every call site inside each
listed caller passes the restricted argument value remains a reviewed fact.
"""

from pathlib import Path
import tomllib


HERE = Path(__file__).resolve().parent


def check_restriction_mapping(
    roots, bodies, transfers, indexed, proved, recorded_borrows, path=None
):
    config_path = path if path is not None else HERE / "transfer_restrictions.toml"
    mapping = tomllib.loads(config_path.read_text()) if config_path.exists() else {}
    entries = mapping.get("restrictions", {})

    direct_callers_of = {}
    entry_reachers_of = {}
    schema_status = {}
    for body, entry in sorted(entries.items()):
        direct_callers = {c for c, b in bodies.items() if body in b.calls}
        entry_reachers = {c for c, b in bodies.items() if body in b.entries}
        direct_callers_of[body] = direct_callers
        entry_reachers_of[body] = entry_reachers

        theorem = entry.get("theorem", "")
        restriction = entry.get("restriction", "").strip()
        callers_list = entry.get("callers", [])
        listed_callers = set(callers_list)

        if body not in transfers or body in proved or body in recorded_borrows:
            status = "stale-restriction"
        elif body in roots:
            status = "root-body"
        elif bodies[body].recursive or body in direct_callers:
            status = "recursive-body"
        elif entry_reachers:
            status = "entry-reachable"
        elif not restriction:
            status = "missing-restriction"
        elif not any(
            e.name == theorem
            and e.kind == "transfer"
            and e.status == "clean"
            and e.arg_shape == "restricted"
            for e in indexed.get(body, ())
        ):
            status = "invalid-theorem"
        elif not callers_list or len(listed_callers) != len(callers_list):
            status = "invalid-callers"
        elif direct_callers - listed_callers:
            status = "unlisted-caller"
        elif listed_callers - direct_callers:
            status = "stale-caller"
        else:
            status = "schema-ok"
        schema_status[body] = status

    # Acyclic fixed-point over caller coverage: a record closes only when every
    # direct caller is clean-unrestricted (`proved`) or an already-closed record.
    covered = set(proved)
    closed_records = set()
    candidates = {b for b, st in schema_status.items() if st == "schema-ok"}
    changed = True
    while changed:
        changed = False
        for body in sorted(candidates - closed_records):
            if direct_callers_of[body] <= covered:
                closed_records.add(body)
                covered.add(body)
                changed = True

    # Detect cycles among schema-ok records that failed to close.
    remaining = candidates - closed_records
    in_cycle = set()
    for body in remaining:
        # Walk direct callers restricted to `remaining` to see if `body` reaches itself.
        seen = set()
        stack = [c for c in direct_callers_of[body] if c in remaining]
        while stack:
            cur = stack.pop()
            if cur == body:
                in_cycle.add(body)
                break
            if cur not in seen:
                seen.add(cur)
                stack.extend(c for c in direct_callers_of[cur] if c in remaining)

    accepted = {}
    invalid = set()
    for body, entry in sorted(entries.items()):
        st = schema_status[body]
        direct_callers = direct_callers_of[body]
        uncovered = direct_callers - covered
        if st == "schema-ok":
            if body in closed_records:
                final_status = "recorded"
                accepted[body] = entry
            elif body in in_cycle:
                final_status = "cycle"
                invalid.add(body)
            else:
                final_status = "open"
        else:
            final_status = st
            invalid.add(body)
        print(
            "RESTRICTION_RECORD",
            body,
            final_status,
            entry.get("theorem", ""),
            entry.get("restriction", ""),
            ",".join(sorted(direct_callers)),
            ",".join(sorted(uncovered)),
            "call-sites:reviewed",
            sep="\t",
        )
    print("SUMMARY", "restriction_records_closed", len(accepted), len(entries), sep="\t")
    return accepted, invalid
