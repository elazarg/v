"""Replay legacy V examples against the current checker. See tests/compare_legacy.sh."""

import argparse
import json
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parents[1]


def execute(binary, directory, *args, reject=False):
    command = [str(arg) for arg in args]
    try:
        result = subprocess.run(
            [binary, *command], cwd=directory, capture_output=True, text=True, timeout=20
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise SystemExit(f"{binary.name} failed to run ({type(exc).__name__})") from None
    if result.returncode != int(reject):
        raise SystemExit(f"{binary.name} {' '.join(command)} exited {result.returncode}, "
                         f"expected {int(reject)}")
    return result.stdout if not reject else result.stderr + result.stdout


def extract(pattern, text):
    match = re.search(pattern, text, flags=re.MULTILINE)
    if not match:
        raise SystemExit(f"Missing expected output matching {pattern!r}")
    return match.group(1)


def compare(binary, directory, expected, *args):
    output = execute(binary, directory, "demo", *args)
    match = re.fullmatch(
        r"grant=(\d+) work=(\d+) cells=(\d+) frames=(\d+) first=(\[[^\]]*\]) second=(\[[^\]]*\])",
        output.strip(),
    )
    if not match:
        raise SystemExit(f"Malformed V output for {args!r}")
    actual = (*map(int, match.groups()[:4]), json.loads(match[5]), json.loads(match[6]))
    if actual != expected:
        raise SystemExit(f"Mismatch for {args!r}\nlegacy {expected!r}\ncurrent {actual!r}")


def codec(old, new, directory, seed, count):
    rng = random.Random(seed)
    maxword = 2**32 - 1
    cases = [(8, [11, 15]), (0, []), (maxword, [0]), (1, [maxword, 0, maxword, 1])]
    cases.extend((rng.getrandbits(32), [rng.getrandbits(32) for _ in range(rng.randrange(33))])
                 for _ in range(count))
    for previous, words in cases:
        pushes = "".join(f"push a {word};\n" for word in words)
        csv = ",".join(map(str, words)) or "-"
        for fn in ("encode", "decode"):
            client = f'''pool steps 2048 cells 128 slots 0 frames 1 {{
  use "codec.vlib";
  draw 2048;
  array a;
  {pushes}
  call {fn}(a, {previous});
  drop a;
}}
'''
            (directory / "codec.v").write_text(client)
            trace = execute(old, directory, "trace", "codec.v")
            line = extract(rf"^(call {fn}\(.*)$", trace)
            # Compare body costs without pool dispatch or the caller's buffer.
            expected = (int(extract(r"reserved=(\d+)", line)), int(extract(r"spent=(\d+)", line)),
                        0, 1, json.loads(extract(r"words=(\[.*?\])", line)), [])
            compare(new, directory, expected, "codec", fn, previous, csv)
    return 2 * len(cases)


def reject_pool(new, directory, args, resource):
    failure = execute(new, directory, "demo", *args, reject=True)
    if not re.search(rf"need [0-9]+ {resource}s?\b", failure) or "first=" in failure or "second=" in failure:
        raise SystemExit(f"Expected a {resource} rejection without output arrays for {args!r}")


def pool(old, new, directory, source, names, grid, *args):
    if source != "booking.v":
        too_small = min(grid) - 1
        reject_pool(new, directory, (*args, too_small), "cell")
        error = execute(old, directory, "trace", source, "--cells", too_small, reject=True)
        if "cell" not in error:
            raise SystemExit(f"Expected a storage rejection in {source} with {too_small} cells")
    for cells in grid:
        command = args if source == "booking.v" else (*args, cells)
        call = (source, "--cells", cells)
        funding = execute(old, directory, "funding", *call)
        grant = int(extract(r"minimum-initial=(\d+)", funding))
        trace = execute(old, directory, "trace", *call, "--draw", grant)
        work = int(extract(r"^total .* work=(\d+)", trace))
        arrays = [json.loads(extract(rf"^drop {name} .* words=(\[.*?\])", trace)) for name in names]
        check = execute(old, directory, "check", *call)
        peak = int(extract(r"peak cells=(\d+)", check))
        frames = int(extract(r"peak cells=.* frames=(\d+)", check))
        expected = (grant, work, peak, frames, *arrays)
        compare(new, directory, expected, *command)
        if source != "booking.v":
            compare(new, directory, expected, *command, grant)
            reject_pool(new, directory, (*command, grant - 1), "step")
            error = execute(old, directory, "trace", *call, "--draw", grant - 1, reject=True)
            if "free steps" not in error:
                raise SystemExit(f"Expected a funding rejection in {source} with {cells} cells")
    return len(grid)


def release_early(directory):
    """Move the decoder drop before both attempts in a temporary copy."""
    original = (directory / "ingest.v").read_text()
    anchor = "  push decode 99;"
    drop = "    drop decode;\n"
    if original.count(anchor) != 1 or original.count(drop) != 2:
        raise SystemExit("Unexpected structure in ingest.v")
    early = original.replace(drop, "").replace(anchor, anchor + "\n  drop decode;")
    (directory / "ingest-early.v").write_text(early)


def comparison_parser(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--v1", type=Path, required=True, help="legacy checker executable")
    parser.add_argument("--v", type=Path, default=HERE / ".lake/build/bin/v")
    parser.add_argument("--library", type=Path, required=True, help="legacy examples/library directory")
    return parser


def main():
    parser = comparison_parser(__doc__)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--cases", type=int, default=16, help="random arrays beyond fixed cases")
    args = parser.parse_args()
    if args.cases < 0:
        parser.error("--cases must be nonnegative")
    old, new = args.v1.resolve(), args.v.resolve()
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder)
        for name in ("codec.vlib", "booking.v", "prepare.vlib", "booking.vlib",
                     "sample-log-pair.v", "ingest.v", "ingest.vlib"):
            shutil.copyfile(args.library / name, d / name)
        transforms = codec(old, new, d, args.seed, args.cases)
        pools = pool(old, new, d, "booking.v", ("a", "b"), [4], "booking")
        for provider, path in (("direct", "sample-log.vlib"), ("buffered", "sample-log-buffered.vlib")):
            shutil.copyfile(args.library / path, d / "sample-log-buffered.vlib")
            smallest = 4 if provider == "direct" else 5
            pools += pool(old, new, d, "sample-log-pair.v", ("log", "scratch"),
                          [*range(smallest, 12), 18], "log", provider)
        release_early(d)
        for name in ("ingest", "ingest-early"):
            pools += pool(old, new, d, name + ".v", ("log", "pending"), [7, 8, 9, 10, 11, 12, 18], name)
    print(f"Matched {transforms} codec calls and {pools} pool configurations (seed {args.seed}).")


if __name__ == "__main__":
    try:
        main()
    except OSError as exc:
        raise SystemExit(f"Cannot open test fixture ({type(exc).__name__})") from None
