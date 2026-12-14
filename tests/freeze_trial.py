"""Record or check the inputs to a held-out language evaluation."""

import argparse
import hashlib
import json
import sys
from os import walk
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
REQUIRED = {
    "Main.lean",
    "V.lean",
    "Workloads.lean",
    "Tests.lean",
    "tests/cli.sh",
    "tests/pool_memory.py",
    "tests/replay.sh",
    "tests/shortlist.py",
    "tests/visits.py",
    "tests/checked_index.py",
    "tests/word_flow.py",
    "tests/duplex.py",
    "tests/settlement.py",
    "tests/walk.py",
    "tests/loan.py",
    "tests/loan_shapes.py",
    "tests/ingest.py",
    "tests/loan_results.py",
    "tests/relay.py",
    "tests/nested.py",
    "tests/ranked.py",
    "tests/parcel_report.py",
    "tests/heartbeat.py",
    "tests/focus.py",
    "tests/audit.py",
    "tests/local_words.py",
    "tests/parcel_audit.py",
    "tests/preview.py",
    "tests/saved_words.py",
    "tests/funding.py",
    "tests/spare.py",
    "tests/variable_spare.py",
    "tests/measures.py",
    "tests/trim.py",
    "tests/modular.py",
    "tests/readiness.py",
    "tests/residuals.py",
    "tests/limited.py",
    "tests/word_scope.py",
    "tests/owner_alias.py",
    "tests/selection_baseline.py",
    "README.md",
    "docs/Resources.md",
    "docs/Interactions.md",
    "docs/Funding.md",
    "docs/Roadmap.md",
    "docs/workloads.md",
    "docs/ResourceFlow.md",
    "docs/Ownership.md",
    "docs/Modularity.md",
    "tests/freeze_trial.py",
    "trials/04-latency/kit/v",
    "trials/05-clipping/kit/v",
    "trials/06-telemetry/kit/v",
    "trials/07-intake/kit/v",
    "trials/08-reports/kit/v",
    "docs/Evaluation.md",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
}
TREES = {
    "V": {".lean"},
    "Workloads": {".lean"},
    "examples": {".v", ".vlib", ".in", ".out"},
    # Completed trials serve as regression fixtures for subsequent baselines.
    "trials": {".v", ".vlib", ".pool", ".template", ".py", ".json", ".md", ".sha256", ".txt"},
}
CLI = ".lake/build/bin/v"


def raise_walk_error(error):
    raise error


def input_paths():
    paths = set(REQUIRED)
    for name, suffixes in TREES.items():
        tree = ROOT / name
        if tree.is_symlink():
            raise ValueError(f"input directory is a symlink: {name}")
        if not tree.exists():
            continue
        for parent, directories, files in walk(tree, onerror=raise_walk_error):
            directories[:] = [name for name in directories if not name.startswith(".")]
            for filename in files:
                path = Path(parent) / filename
                if not filename.startswith(".") and path.suffix in suffixes:
                    paths.add(path.relative_to(ROOT).as_posix())
    return paths


def sha256(relative):
    path = ROOT
    for part in Path(relative).parts:
        path = path / part
        if path.is_symlink():
            raise ValueError(f"input passes through a symlink: {relative}")
    if not path.is_file():
        return None
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def snapshot():
    inputs = {}
    for relative in sorted(input_paths()):
        digest = sha256(relative)
        if digest is not None:
            inputs[relative] = digest
    return {"inputs": inputs, "cli_sha256": sha256(CLI)}


def record(file):
    current = snapshot()
    missing = REQUIRED - current["inputs"].keys()
    missing.update(name for name in TREES if not (ROOT / name).is_dir())
    if current["cli_sha256"] is None:
        missing.add(CLI)
    if missing:
        raise ValueError(f"missing baseline inputs: {', '.join(sorted(missing))}")
    with file.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(current, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(f"Recorded {file}")


def verify(file):
    frozen = json.loads(file.read_text(encoding="utf-8"))
    if (not isinstance(frozen, dict) or not isinstance(frozen.get("inputs"), dict)
            or not isinstance(frozen.get("cli_sha256"), str)):
        raise ValueError(f"invalid baseline: {file}")
    current = snapshot()
    old_inputs = frozen["inputs"]
    new_inputs = current["inputs"]
    problems = []
    for path in sorted(old_inputs.keys() | new_inputs.keys()):
        if path not in new_inputs:
            problems.append(f"deleted: {path}")
        elif path not in old_inputs:
            problems.append(f"added: {path}")
        elif old_inputs[path] != new_inputs[path]:
            problems.append(f"changed: {path}")
    if current["cli_sha256"] is None:
        problems.append(f"deleted: {CLI}")
    elif current["cli_sha256"] != frozen["cli_sha256"]:
        problems.append(f"changed: {CLI}")
    if problems:
        raise ValueError("\n".join(problems))
    print(f"Verified {file}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("record", "verify"))
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    try:
        if args.command == "record":
            record(args.file)
        else:
            verify(args.file)
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
