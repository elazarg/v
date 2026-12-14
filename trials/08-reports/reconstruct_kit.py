"""Recreate and verify the original trial kit from frozen Git blobs."""

import argparse
import hashlib
import json
import shutil
import subprocess
from pathlib import Path


TRIAL = Path(__file__).resolve().parent
REPOSITORY = TRIAL.parents[1]
REVISION = "ed91e08bff2b345e2dc51e7b4e649df0db28ea4f"
OMISSIONS = {
    "Interactions.md": (
        b"## Following a refusal across calls\n",
        b"## Failure, work and estimates\n",
    ),
    "Ownership.md": (
        b"The [ingestion library](../examples/library/ingest.vlib)",
        b"The [array loan](../V/LinearArrayLoan.lean)",
    ),
}


def verify(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"{name} does not match its recorded SHA-256 digest")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--cli", type=Path, help="original V executable for the runnable kit")
    args = parser.parse_args()

    docs = {}
    for line in (TRIAL / "kit.sha256").read_text().splitlines():
        digest, relative = line.split()
        name = Path(relative).name
        data = subprocess.check_output(
            ["git", "show", f"{REVISION}:docs/{name}"], cwd=REPOSITORY,
        )
        if name in OMISSIONS:
            begin, end = OMISSIONS[name]
            start = data.index(begin)
            stop = data.index(end, start)
            data = data[:start] + data[stop:]
        verify(data, digest, relative)
        docs[name] = data

    if args.cli:
        executable_digest = json.loads((TRIAL / "before.json").read_text())["cli_sha256"]
        verify(args.cli.read_bytes(), executable_digest, "V executable")

    kit = args.destination / "kit"
    kit.mkdir(parents=True, exist_ok=True)
    for name, data in docs.items():
        (kit / name).write_bytes(data)
    shutil.copy2(TRIAL / "kit/v", kit / "v")

    if args.cli:
        tool = args.destination / "tool"
        tool.mkdir(exist_ok=True)
        shutil.copy2(TRIAL / "tool/direct.vlib", tool / "direct.vlib")
        shutil.copy2(args.cli, tool / "v")


if __name__ == "__main__":
    main()
