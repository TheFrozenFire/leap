#!/usr/bin/env python3
"""On Boat, run lake build TransferProofs && python3 scripts/transfer_obligations.py.

The report traces input and return projections in elaborated Twin bodies.
INPUT rows give body argument numbers and field paths, starting at zero.
FRAME rows group return demands by source producer and field. FRAME_INSTANCE
rows retain the specialization, and UNRESOLVED rows list unsupported shapes.
A constructor-qualified component refers to a field available in that branch.
Projection-only counts are candidates for replay without new arena frames.
"""

from collections import defaultdict, deque
from dataclasses import dataclass, field
from functools import cache
import json
import os
import subprocess
import sys
import tempfile

from transfer_inventory import (
    HERE, TRANSFER_SITES, equation_index, identify_instances, read_inventory,
    source_name, transitive_sites,
)


# Accessors.get_packed_transfer discharges the direct page-read cases from
# FlatBaseOK of this boundary's first argument.
PAGE_PRIMITIVE = "Kernel.storage.Base.get_packed"
MAX_PROJECTION_DEPTH = 24


@dataclass
class Requirements:
    inputs: set[tuple[int, tuple[str, ...]]] = field(default_factory=set)
    frames: set[tuple[str, tuple[str, ...]]] = field(default_factory=set)
    unresolved: set[str] = field(default_factory=set)

    def update(self, other):
        grows = bool(other.inputs - self.inputs or other.frames - self.frames or other.unresolved - self.unresolved)
        self.inputs.update(other.inputs)
        self.frames.update(other.frames)
        self.unresolved.update(other.unresolved)
        return grows


def run_lean(script, variables=None):
    result = subprocess.run(
        ["lake", "env", "lean", str(HERE / script)], cwd=HERE.parent, text=True,
        stdout=subprocess.PIPE, env={**os.environ, **(variables or {})},
    )
    if result.returncode:
        for line in result.stdout.splitlines():
            if not line.startswith("TRACE\t"):
                print(line, file=sys.stderr)
        result.check_returncode()
    return result.stdout


def trace_bodies(names, canonical):
    with tempfile.NamedTemporaryFile(mode="w", prefix="leap-transfer-obligations-") as roots:
        roots.write("".join(f"{name}\n" for name in sorted(names)))
        roots.flush()
        result = run_lean("TransferObligations.lean", {"LEAP_TRANSFER_OBLIGATION_INPUT": roots.name})
    calls = defaultdict(list)
    unresolved = defaultdict(set)
    returns = {}
    for row in result.splitlines():
        if not row.startswith("TRACE\t"):
            continue
        name, edges, holes, result = json.loads(row.split("\t", 1)[1])
        name = canonical(name)
        returns[name] = result
        calls[name].extend((canonical(target), args) for target, args in edges)
        unresolved[name].update(holes)
    return calls, unresolved, returns


def request(origin, path, required, returned, calls, owner):
    if len(path) > MAX_PROJECTION_DEPTH:
        required.unresolved.add("projection depth exceeds the spike bound")
        return
    tag, *parts = origin
    if tag == "dead":
        return
    if tag == "input":
        required.inputs.add((parts[0], path))
    elif tag == "field":
        parent, index, constructor = parts
        selector = f"{constructor}:{index}" if constructor else str(index)
        request(parent, (selector, *path), required, returned, calls, owner)
    elif tag == "tuple":
        constructor, fields = parts
        if not path:
            required.frames.add((constructor, ()))
        else:
            expected, _, index = path[0].rpartition(":")
            if expected and expected != constructor:
                return
            if int(index) < len(fields):
                request(fields[int(index)], path[1:], required, returned, calls, owner)
            else:
                required.unresolved.add(f"projection through {constructor}")
    elif tag == "alternatives":
        for choice in parts[0]:
            request(choice, path, required, returned, calls, owner)
    elif tag == "invoked":
        target, args = calls[owner][parts[0]]
        substitute(returned(target, path), args, required, returned, calls, owner)
    elif tag == "produced":
        operation = parts[0]
        if " " in operation or operation.startswith("Leap.Statement.PureSite."):
            required.unresolved.add(operation)
        else:
            required.frames.add((operation, path))
    else:
        raise ValueError(f"unknown origin tag: {tag}")


def substitute(inner, args, required, returned, calls, owner):
    required.frames.update(inner.frames)
    required.unresolved.update(inner.unresolved)
    for position, path in inner.inputs:
        if position < len(args):
            request(args[position], path, required, returned, calls, owner)
        else:
            required.unresolved.add("missing applied argument")


def return_analyzer(returns, calls, unresolved):
    # Avoid expansion across a loop backedge. The returned fields are the
    # invariant boundary there. Acyclic wrappers pass through to their actual
    # producers wherever the expression exposes the corresponding projection.
    loop_members = {name for name, edges in calls.items() if any(target == name for target, _ in edges)}
    analyzing = set()

    @cache
    def returned(target, path):
        if target in loop_members or target not in returns:
            return Requirements(frames={(target, path)})
        if target in analyzing:
            return Requirements(unresolved={f"cyclic return projection of {target}"})
        result = Requirements(unresolved=set(unresolved[target]))
        analyzing.add(target)
        request(returns[target], path, result, returned, calls, target)
        analyzing.remove(target)
        return result

    return returned


def solve(bodies, page_bodies, calls, unresolved, returns):
    nodes = set(page_bodies) | {name for name in returns if "#loop" in name}
    returned = return_analyzer(returns, calls, unresolved)
    requirements = {name: Requirements(unresolved=set(unresolved[name])) for name in nodes}
    callers = defaultdict(set)
    for name in nodes:
        if source_name(name) == PAGE_PRIMITIVE:
            requirements[name].inputs.add((0, ()))
            continue
        if name not in returns:
            requirements[name].unresolved.add("body was not traced")
            continue
        visited_children = {target for target, _ in calls[name]}
        local = [target for target in visited_children if "#loop" in target]
        visited_children.update(target for child in local for target, _ in calls[child])
        expected = bodies[name].calls & page_bodies if name in bodies else set()
        for omitted in expected - visited_children:
            requirements[name].unresolved.add(f"untraced edge to {omitted}")
        for target, _ in calls[name]:
            if target in nodes:
                callers[target].add(name)

    active = deque(nodes)
    pending = set(nodes)
    while active:
        name = active.popleft()
        pending.remove(name)
        req = Requirements()
        for target, args in calls[name]:
            if target not in nodes:
                continue
            inner = requirements[target]
            req.frames.update(inner.frames)
            req.unresolved.update(inner.unresolved)
            for position, path in inner.inputs:
                if position < len(args):
                    supplied = Requirements()
                    request(args[position], path, supplied, returned, calls, name)
                    if target == name:
                        growing = {key for key in supplied.inputs if len(key[1]) > len(path)}
                        if growing:
                            supplied.unresolved.add(f"structural invariant for {name}")
                            supplied.inputs.difference_update(growing)
                    req.update(supplied)
                else:
                    req.unresolved.add(f"missing applied argument of {target}")
        if requirements[name].update(req):
            for caller in callers[name] - pending:
                active.append(caller)
                pending.add(caller)
    return requirements


def main():
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE.parent, text=True).strip()
    print("HEAD", head, sep="\t")
    roots, raw_bodies, aliases, equations = read_inventory(run_lean("TransferInventory.lean"))
    _, bodies, instance = identify_instances(roots, raw_bodies, aliases)
    indexed, _ = equation_index(equations, instance)
    sites = transitive_sites(bodies)
    scoped = {name for name, effects in sites.items() if effects and effects <= TRANSFER_SITES}
    missing = {name for name in scoped if not any(proof.status == "clean" for proof in indexed[name])}
    page_bodies = {name for name in scoped if "pagesGet" in sites[name]}
    unexpected = {
        name for name in page_bodies if "pagesGet" in bodies[name].sites and source_name(name) != PAGE_PRIMITIVE
    }
    if unexpected:
        raise ValueError(f"unrecognized page read boundaries: {', '.join(sorted(unexpected))}")

    def canonical(name):
        base, sep, suffix = name.partition("#")
        return instance(base) + sep + suffix

    def producer(name):
        base, sep, suffix = name.partition("#")
        return source_name(base) + sep + suffix

    # Inspect one emitted copy of each actual instantiation.
    representatives = {}
    for raw in sorted(raw_bodies):
        name = instance(raw)
        if name in page_bodies and source_name(name) != PAGE_PRIMITIVE:
            representatives.setdefault(name, raw)
    calls, unresolved, returns = trace_bodies(representatives.values(), canonical)
    requirements = solve(bodies, page_bodies, calls, unresolved, returns)

    by_source = defaultdict(Requirements)
    for name in sorted(missing):
        req = requirements.get(name, Requirements())
        by_source[source_name(name)].update(req)
        state = "unresolved" if req.unresolved else "frames" if req.frames else "projections"
        print("BODY", state, name, len(req.inputs), len(req.frames), len(req.unresolved), sep="\t")
        for position, path in sorted(req.inputs):
            print("INPUT", name, position, ".".join(path), sep="\t")
    frame_users = defaultdict(set)
    frame_instances = defaultdict(set)
    gap_users = defaultdict(set)
    projection_only = frame_only = 0
    for name, req in sorted(by_source.items()):
        status = "unresolved" if req.unresolved else "frames" if req.frames else "projections"
        projection_only += status == "projections"
        frame_only += status == "frames"
        print("SOURCE", status, name, sep="\t")
        for operation, path in req.frames:
            frame_instances[(operation, path)].add(name)
            frame_users[(producer(operation), path)].add(name)
        for gap in req.unresolved:
            gap_users[gap].add(name)
    for (operation, path), users in sorted(frame_users.items()):
        print("FRAME", operation, ".".join(map(str, path)), *sorted(users), sep="\t")
    for (operation, path), users in sorted(frame_instances.items()):
        print("FRAME_INSTANCE", operation, ".".join(path), *sorted(users), sep="\t")
    for gap, users in sorted(gap_users.items()):
        print("UNRESOLVED", gap, *sorted(users), sep="\t")

    print("SUMMARY", "missing_source_names", len(by_source), sep="\t")
    print("SUMMARY", "projection_only", projection_only, sep="\t")
    print("SUMMARY", "need_obligations", len(by_source) - projection_only, sep="\t")
    print("SUMMARY", "sources_with_frames_and_no_gaps", frame_only, sep="\t")
    print("SUMMARY", "exclusive_borrow_only_sources",
          len(by_source.keys() - {source_name(name) for name in missing & page_bodies}), sep="\t")
    print("SUMMARY", "identified_frame_templates", len(frame_users), sep="\t")
    print("SUMMARY", "identified_frame_instances", len(frame_instances), sep="\t")
    print("SUMMARY", "unresolved_shapes", len(gap_users), sep="\t")
    print("SUMMARY", "sources_with_unresolved_shapes", sum(bool(req.unresolved) for req in by_source.values()), sep="\t")


if __name__ == "__main__":
    main()
