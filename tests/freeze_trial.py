"""Record or check the inputs to a held-out language evaluation."""

import argparse
import hashlib
import json
import sys
from os import walk
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
REQUIRED_FILES = {
    "Main.lean",
    "V.lean",
    "Workloads.lean",
    "Tests.lean",
    "tests/cli.sh",
    "tests/replay.sh",
    "tests/freeze_trial.py",
    "README.md",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
}
# Completed trials and experimental controls are inputs to subsequent evaluations.
INPUT_DIRECTORIES = {
    "V", "Workloads", "TestSuite", "docs", "examples", "experimental", "tests", "trials",
}
CLI = ".lake/build/bin/v"


def raise_walk_error(error):
    raise error


def input_paths():
    paths = set(REQUIRED_FILES)
    for name in INPUT_DIRECTORIES:
        tree = ROOT / name
        if tree.is_symlink():
            raise ValueError(f"input directory is a symlink: {name}")
        if not tree.exists():
            continue
        for parent, directories, files in walk(tree, onerror=raise_walk_error):
            directories[:] = [name for name in directories
                              if not name.startswith(".") and name != "__pycache__"]
            parent = Path(parent)
            for directory in directories:
                path = parent / directory
                if path.is_symlink():
                    raise ValueError(f"input directory is a symlink: {path.relative_to(ROOT)}")
            for filename in files:
                path = parent / filename
                if not filename.startswith(".") and path.suffix not in {".pyc", ".pyo"}:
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


def checker_digest(binary):
    with binary.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def snapshot(binary=None):
    inputs = {}
    for relative in sorted(input_paths()):
        digest = sha256(relative)
        if digest is not None:
            inputs[relative] = digest
    return {"inputs": inputs, "cli_sha256": sha256(CLI) if binary is None else checker_digest(binary)}


def record(file):
    current = snapshot()
    missing = REQUIRED_FILES - current["inputs"].keys()
    missing.update(name for name in INPUT_DIRECTORIES if not (ROOT / name).is_dir())
    if current["cli_sha256"] is None:
        missing.add(CLI)
    if missing:
        raise ValueError(f"missing baseline inputs: {', '.join(sorted(missing))}")
    with file.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(current, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(f"Recorded {file}")


def read_manifest(file):
    frozen = json.loads(file.read_text(encoding="utf-8"))
    if (not isinstance(frozen, dict) or not isinstance(frozen.get("inputs"), dict)
            or not isinstance(frozen.get("cli_sha256"), str)):
        raise ValueError(f"invalid baseline: {file}")
    return frozen


def verify_cli(file, binary):
    """Check an archived executable even after the development tree has moved on."""
    expected = read_manifest(file)["cli_sha256"]
    actual = checker_digest(binary)
    if actual != expected:
        raise ValueError(f"checker digest mismatch: {binary}")
    print(f"Verified checker {actual}")


def verify(file, binary=None):
    frozen = read_manifest(file)
    current = snapshot(binary)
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
        problems.append("saved checker digest mismatch" if binary else f"changed: {CLI}")
    if problems:
        raise ValueError("\n".join(problems))
    print(f"Verified {file}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("record", "verify", "verify-cli"))
    parser.add_argument("file", type=Path)
    parser.add_argument("binary", nargs="?", type=Path, help="saved checker for verify or verify-cli")
    args = parser.parse_args()
    if args.command == "verify-cli" and args.binary is None:
        parser.error("verify-cli requires a binary path")
    if args.command == "record" and args.binary is not None:
        parser.error("record takes only the manifest path")
    try:
        if args.command == "record":
            record(args.file)
        elif args.command == "verify-cli":
            verify_cli(args.file, args.binary)
        else:
            verify(args.file, args.binary)
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
