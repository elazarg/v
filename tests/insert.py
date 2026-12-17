"""Compare owning insertion with bisect and check the refusal boundary."""

from bisect import insort_right
from itertools import combinations_with_replacement
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke

LIB = ROOT / "lib/insert.vlib"
EXAMPLE = ROOT / "examples/insert.v"
APPEND = ROOT / "examples/lib/append-only.vlib"
MAX = (1 << 32) - 1


def boundary():
    contract = invoke("check", LIB)
    expect("ensures xs.left when xs.spare >= 1", contract)
    expect("ensures xs.left.length >= xs.length + 1", contract)
    expect("ensures xs.left.length <= xs.length + 1", contract)
    expect("ensures xs.left.spare >= xs.spare - 1", contract)
    expect("ensures xs.right.length >= xs.length", contract)
    expect("ensures xs.right.spare >= xs.spare", contract)
    expect("size=2 steps<=47 cells<=7 frames<=2", invoke("price", LIB, "insort_right", 2))
    expect("verified steps=54 cells>=7 frames=2", invoke("check", EXAMPLE))
    goals = ("--drops", "1,4,6", "1")
    expect("at 6 cells", invoke("verify", EXAMPLE, 54, 6, 2, *goals, reject=True))
    expect("need 54 steps", invoke("verify", EXAMPLE, 53, 7, 2, *goals, reject=True))
    expect("need 2 frames", invoke("verify", EXAMPLE, 54, 7, 1, *goals, reject=True))
    refused = invoke("trace", EXAMPLE, 18, 6, 1)
    for part in ("reserve 1 -> refused", "words=[1,6]", "words=[0]", "grant=18 work=18"):
        expect(part, refused)
    # This provider passes the automatic clauses but fails the separate
    # insertion law. Replay the same counterexample in a real pool.
    invoke("check", APPEND, "--against", LIB)
    failure = invoke("relink", EXAMPLE, LIB, APPEND, reject=True)
    expect("at 7 cells", failure)
    expect("observed drops=[[1,6,4],[1]]", failure)


def compare(path, value):
    # Cover every nondecreasing input of length 0..3 over three word values.
    lines = ['use "insert.vlib";', 'pool {']
    expected = []
    for n in range(4):
        for xs in combinations_with_replacement((0, 7, MAX), n):
            lines.append("array a;")
            lines.extend(f"push a {x};" for x in xs)
            lines.append(f"call insort_right(a, {value});")
            lines.append("match a { left {} right {} } drop a;")
            out = list(xs)
            insort_right(out, value)
            expected.append(",".join(map(str, out)))
    path.write_text("\n".join(lines + ["}"]))
    expect("verified", invoke("verify", path, 2000, 16, 2, "--drops", *expected))
    return len(expected)


if __name__ == "__main__":
    boundary()
    with TemporaryDirectory() as tmp:
        shutil.copyfile(LIB, Path(tmp) / LIB.name)
        total = sum(compare(Path(tmp) / "client.v", x) for x in (0, 7, 8, MAX))
    print(f"Checked {total} sorted insertions and charged refusal")
