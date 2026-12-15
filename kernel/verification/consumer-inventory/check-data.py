"""Check an unpacked inventory against the published executables and the checked-in release records."""
import argparse
import json
from pathlib import Path

from replay import TARGETS, checksum


def read(path):
    return json.loads(path.read_text())


def require(condition, failure):
    if not condition:
        raise ValueError(failure)


def check(record, data, binaries):
    release = read(record / "release.json")
    capture = data / "capture"
    summary = data / "summary"
    native = data / "native"
    build = read(capture / "build.json")
    require((capture / "complete").is_file(), "compiler replay incomplete")
    require(release["build"] == build, "compiler build record changed")
    require(checksum(data / "cargo-build.log") == build["cargoLogSha256"], "Cargo log differs")
    for name, info in build["binaries"].items():
        require(checksum(binaries / name) == info["sha256"], f"deployed executable differs: {name}")
    files = read(data / "files.json")
    require(checksum(data / "files.json") == release["filesSha256"], "file index changed")
    for path, digest in files.items():
        require(checksum(data / path) == digest, f"capture file differs: {path}")
    for target in [*TARGETS, "leap-kernel", "lean-rt"]:
        for name in ("typed.tsv", "mono.tsv", "details.tsv", "argv.json", "build-env.json", "target.cfg"):
            require(f"capture/{target}/{name}" in files, f"missing {target} {name} in index")

    sites = read(summary / "leap-elab/sites.json")
    native_data = read(native / "native.json")
    require(native_data["executables"].keys() == build["binaries"].keys(), "native binary list differs")
    for name, info in native_data["executables"].items():
        require(info["sha256"] == build["binaries"][name]["sha256"], f"native executable differs: {name}")
    libs = {lib["elf"]: lib for lib in native_data["libraries"]}
    require(libs.keys() == {f.name for f in (binaries / "native").glob("*.so")}, "native library set differs")
    for name, lib in libs.items():
        require(checksum(binaries / "native" / name) == lib["sha256"], f"native library differs: {name}")
        require(checksum(native / f"{name}.jsonl") == lib["recordsSha256"], f"native descriptors differ: {name}")
    operations = {s["callee"] for s in sites["typedKernelSites"]}
    operations.update(s["callee"] for s in sites["monoBoundary"] if s["callee"].startswith("leap_kernel["))
    root_modes = set(sites["rootModes"])
    mode_summary = sites["modeSummary"]
    require(isinstance(mode_summary, dict) and set(mode_summary) == root_modes,
            "modeSummary keys differ from rootModes")
    for mode_name, info in mode_summary.items():
        require(
            isinstance(info, dict)
            and type(info.get("reachedNodes")) is int and info["reachedNodes"] >= 0
            and type(info.get("indirectSites")) is int and info["indirectSites"] >= 0
            and type(info.get("withoutCandidates")) is int
            and 0 <= info["withoutCandidates"] <= info["indirectSites"]
            and isinstance(info.get("processHandoffs"), list)
            and info["processHandoffs"] == sorted(set(info["processHandoffs"]))
            and set(info["processHandoffs"]).issubset(root_modes),
            f"invalid modeSummary entry for {mode_name}",
        )
    for name in ("cli", "elaborator-worker"):
        manifest = read(record / f"{name}.json")
        require(manifest == read(summary / f"{name}.json"), f"{name}: published manifest differs")
        require(manifest["consumer"] == name and manifest["binary"] == build["binaries"]["leap-elab"]
                and manifest["launcher"] == build["binaries"]["leap-launch"]
                and manifest["sourceCommit"] == build["sourceCommit"], f"{name}: build identity differs")
        require(checksum(data / manifest["siteIndex"]["path"]) == manifest["siteIndex"]["sha256"],
                f"{name}: site dictionary differs")
        roots = set(manifest["roots"])
        require(roots.issubset(root_modes), f"{name}: roots contain unknown mode")
        expected_handoffs = sorted({h for m in roots for h in mode_summary[m]["processHandoffs"]})
        require(manifest["processHandoffModes"] == expected_handoffs, f"{name}: processHandoffModes differs")
        expected_unresolved = {m: mode_summary[m]["withoutCandidates"] for m in sorted(roots)}
        require(manifest["unresolvedByMode"] == expected_unresolved, f"{name}: unresolvedByMode differs")
        listed = manifest["operationsWithReferences"]
        require(set(listed).isdisjoint(manifest["otherCompiledOperations"])
                and operations == set(listed).union(manifest["otherCompiledOperations"]),
                f"{name}: compiled operation missing or misclassified")
        for field, pool in (("typedSites", "typedKernelSites"), ("compiledSites", "monoBoundary")):
            expected = {(site["callee"], i) for i, site in enumerate(sites[pool])
                        if site["callee"].startswith("leap_kernel[") and roots.intersection(site["referencedFrom"])}
            actual = {(op, i) for op, refs in listed.items() for i in refs[field]}
            require(actual == expected, f"{name}: {field} references differ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("record", "data", "binaries"):
        parser.add_argument(key, type=Path)
    check(**vars(parser.parse_args()))
    print("Release binaries, compiler captures, native descriptors and both consumer inventories match.")
