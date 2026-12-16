"""Exact cell thresholds and profile comparisons, including budget cliffs."""
from pathlib import Path
import random
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke

EX = ROOT / "examples"


def thresholds():
    ingest = EX / "ingest.v2"
    table = invoke("explore", ingest, 7)
    expect("minimum for cells>=7 draw=56 frames=2", table)
    for region, cost in [("7..8", 49), ("9..10", 56), ("11..inf", 46)]:
        expect(f"cells={region} draw={cost}", table)
    expect("minimum cells=11", invoke("require", ingest, 50, 2))
    expect("minimum cells=7", invoke("require", ingest, 56, 2))
    expect("minimum cells=9", invoke("require", ingest, 56, 2, "--drops", 99, "-", "11,23,31"))
    for query in [(56, 1), (45, 2), (56, 2, "98"), (56, 2, "--drops", 99, 42, "11,23")]:
        expect("no sufficient minimum", invoke("require", ingest, *query, reject=True))
    expect("minimum cells=1537", invoke("require", EX / "grow.v2", 2036, 0))
    prepare = EX / "prepare.v2"
    # Freeing a successful ticket can leave a larger block alive during cleanup.
    invoke("run", prepare, 36, 7, 2)
    for k in [8, 9, 10]:
        invoke("run", prepare, 36, k, 2, reject=True)
    expect("minimum cells=11", invoke("require", prepare, 36, 2))
    expect("cells=8..10 need 11 cells", invoke("explore", prepare, 7))


def comparisons():
    buffered, direct = (EX / f"sample-log-{name}.v2" for name in ("buffered", "direct"))
    expect("at 9 cells, left drops=[[41,52],[9]]", invoke("compare", buffered, direct, 7, reject=True))
    # The two profiles cross different boundaries and then agree forever.
    expect("right minimum draw=26", invoke("compare", buffered, direct, 10))
    expect("lacks storage", invoke("compare", buffered, direct, 0, reject=True))
    for path, minimum in [(buffered, 5), (EX / "ingest.v2", 7), (EX / "queue.v2", 20)]:
        expect(f"same drops for cells>={minimum}", invoke("compare", path, path, minimum))


def bookings(tmp):
    rng = random.Random(290)
    path = tmp / "booking.v2"
    # Each query asks to deliver the complete payload. The first growth needs
    # a contiguous new block, even though it retires the old one immediately.
    for i in range(14):
        count, width = rng.randrange(10), rng.randrange(1, 11)
        n = rng.randrange(1, 99)
        data = ",".join(map(str, [0] * count + [n] * width))
        path.write_text(f"""pool {{
          array a; repeat {count} {{ push a 0; }}
          issue a len(a) - {count} + {width} upto 10;
          match a {{ left {{ fill a {n}; }} right {{}} }}
          drop a;
        }}""")
        cap = 1 << (count - 1).bit_length() if count else 0
        need = 1 + cap + cap // 2
        if count + width > cap:
            need = 1 + cap + max(count + width, 2 * cap)
        expect(f"minimum cells={need} ", invoke("require", path, 1000, 0, "--drops", data))
        invoke("verify", path, 1000, need, 0, "--drops", data)
        invoke("verify", path, 1000, need - 1, 0, "--drops", data, reject=True)
    path.write_text("pool {array a; issue a 9 upto 8; match a {left {fill a 8;} right {}} drop a;}")
    expect("minimum cells=1 ", invoke("require", path, 20, 0, "--drops", "-"))
    path.write_text("pool {}")
    expect("minimum cells=0 ", invoke("require", path, 0, 0, "--drops"))


if __name__ == "__main__":
    thresholds()
    comparisons()
    with TemporaryDirectory() as folder:
        bookings(Path(folder))
    print("Exact storage, funding and comparison tests passed.")
