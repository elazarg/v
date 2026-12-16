"""Exercise named ownership, reservation transfer and collections through the CLI."""

import json
from pathlib import Path
import random
import re
import shutil
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke, quote, run

EXAMPLES = ROOT / "examples"
MAX_WORD = 2**32 - 1


def trace(path, cells=128):
    log = invoke("trace", path, 1_000_000, cells, 8)
    drops = []
    for count, cap, words in re.findall(r"^drop length=(\d+) capacity=(\d+) words=(\[.*?\])", log, re.M):
        data = json.loads(words)
        assert int(count) == len(data) <= int(cap), log
        drops.append((int(cap), data))
    return log, drops


def threshold(path, steps, cells, frames, prefix):
    # The entire tail from this budget delivers. One cell less has a counterexample.
    good = invoke("verify", path, steps, cells, frames, prefix)
    expect(f"verified steps={steps} cells>={cells}", good)
    expect(f"first_prefix=[{prefix}]", good)
    bad = invoke("verify", path, steps, cells - 1, frames, prefix, reject=True)
    expect(f"at {cells - 1} cells", bad)
    expect("observed first drop", bad)


def journal():
    path = EXAMPLES / "journal.v2"
    quote(path, 145, 21, 3)
    threshold(path, 109, 13, 3, f"0,5,{MAX_WORD}")
    run(path, 11, 81, 80, 11, 3)
    run(path, 13, 109, 109, 13, 3)
    # Each receipt is the negated prefix sum, including a successful zero.
    records = [0, 5, MAX_WORD]
    receipts = [-sum(records[:i]) & MAX_WORD for i in range(1, 4)]
    for cells in range(3, 15):
        log, dropped = trace(path, cells)
        count = sum(cells >= n for n in (5, 8, 13))
        assert [data for _, data in dropped] == [records[:count], receipts[:count]], log
        if cells == 4:
            # The first receipt reservation was canceled and its spare slot retained.
            assert dropped == [(0, []), (1, [])], log
            assert log.count("refused") == 3, log


def paired_booking():
    path = EXAMPLES / "paired-booking.v2"
    quote(path, 60, 32, 2)
    threshold(path, 35, 7, 2, "7,7,7")
    expect("steps<=13 cells<=11 frames<=1", invoke("price", path, "bookPair", 0))
    for cells, grant, work, peak in [(2, 17, 16, 2), (5, 23, 20, 5), (7, 35, 35, 7)]:
        run(path, cells, grant, work, peak, 2)
    for cells in range(2, 10):
        log, dropped = trace(path, cells)
        if cells < 5:
            assert dropped == [(0, []), (0, [])], log
            assert "reserve 2" not in log
        elif cells < 7:
            assert dropped == [(3, []), (0, [])], log
            assert log.count("reserve 2 -> refused") == 2
        else:
            assert dropped == [(3, [7, 7, 7]), (2, [0, 0])], log
            assert log.count("ready") == 4


def assert_heaps(dropped, values, initial):
    report, low, high = [data for _, data in dropped[-3:]]
    ordered = sorted(values)
    middle = (len(values) + 1) // 2
    assert sorted(low) == ordered[:middle], (low, values)
    assert sorted(high) == ordered[middle:], (high, values)
    for heap, largest in [(low, True), (high, False)]:
        for i, child in enumerate(heap[1:], 1):
            parent = heap[(i - 1) // 2]
            assert (parent >= child if largest else parent <= child), heap
    expected = initial
    if ordered and len(initial) >= 2:
        expected = [ordered[middle - 1], ordered[len(ordered) // 2], *initial[2:]]
    assert report == expected, (report, expected, values)


def median(directory):
    path = EXAMPLES / "median.v2"
    quote(path, 2103, 34, 3)
    run(path, 16, 615, 615, 16, 3)
    run(path, 18, 596, 596, 18, 3)
    values = [8, 2, 17, 5, 11, 7]
    # Initially staging consumes two cells. Retry can only re-offer the final value.
    for cells in range(8, 20):
        log, dropped = trace(path, cells)
        statuses = re.findall(r"^reserve 1 -> (ready|refused)", log, re.M)
        assert len(statuses) == (7 if cells < 18 else 6), log
        accepted = [x for x, state in zip(values, statuses) if state == "ready"]
        if len(statuses) == 7 and statuses[-1] == "ready":
            accepted.append(values[-1])
        assert_heaps(dropped, accepted, [0, 0])
        if cells >= 16:
            assert accepted == values, log
    # Use an independent sorted-list oracle over varied samples, including ties,
    # unsigned extremes, an empty stream and a report that's too short to update.
    (directory / "lib").mkdir()
    shutil.copy(EXAMPLES / "lib/median-heaps.vlib", directory / "lib")
    definitions = path.read_text().split("pool {", 1)[0]
    pool = directory / "median.v2"
    rng = random.Random(4811)
    cases = [([], [12, 34]), ([MAX_WORD], [0, 0]), ([MAX_WORD, MAX_WORD], [1, 2]),
             ([3, 5], [87]), ([3, 5], []), ([8, 5, 1, 9], [3, 4, 5])]
    for n in range(2, 20):
        cases.append(([rng.choice([0, MAX_WORD, rng.getrandbits(32)]) for _ in range(n)], [0, 0]))
    for samples, initial in cases:
        feed = " ".join(f"call sample(feed, {x});" for x in samples)
        prepare = " ".join(f"push report {x};" for x in initial)
        pool.write_text(definitions + f"""pool {{
          array a; array b; pack a b as feed; left feed (array,array);
          array report; {prepare} {feed}
          call summarize(feed, report) as (leftHeap, rightHeap, result);
          drop result; drop leftHeap; drop rightHeap;
        }}""")
        log, dropped = trace(pool)
        assert "refused" not in log
        assert_heaps(dropped, samples, initial)


def dynamic(path):
    path.write_text("""proc copyRun(array dst, array src, word value, saved refusals) {
      reserve dst len(src) upto 3 {
        fill dst value;
      } else {
        set refusals = refusals + 1;
      }
    }
    pool {
      array dst; array src; word misses = 0;
      repeat 4 {
        push src 0;
        call copyRun(dst, src, len(src) * 10, misses);
      }
      push src misses;
      drop dst; drop src; drop misses;
    }""")
    log, dropped = trace(path)
    # The fourth request exceeds the declared upper limit before allocation.
    assert [data for _, data in dropped] == [[10, 20, 20, 30, 30, 30], [0, 0, 0, 0, 1]], log
    assert log.count("ready") == 3, log


def invalid(path):
    failures = [
        ("array a; issue a 1; drop a;", "(pending | array)"),
        ("array a; issue a 1; match a {left {} right {}}", "expected pending"),
        ("array a; issue a 1; match a {left {cancel a; fill a 0;} right {}}", "pending"),
        ("array a; issue a 0; match a {left {cancel a;} right {cancel a;}} drop a;", "pending"),
        ("array a; pack a a as x;", "distinct owners"),
        ("array a; array b; word t=3; pack a b as t;", "'t' is already live"),
        ("array a; array b; pack a b as p; unpack p as x x;", "'x' is already live"),
        ("array a; array b; pack a b as p; push a 1;", "consumed owner 'a'"),
        ("array a; word w=1; reserve a w {fill a 1;} else {}", "need an 'upto'"),
        ("array a; reserve a 1 {} else {}", "pending"),
        ("array a; reserve a 1 {fill a 0;} else {drop a;} drop a;", "different live owners"),
        ("array a; repeat 0 {issue a 1;} drop a;", "(pending | array)"),
        ("array a; left a saved; match a {left {drop a;} right {push a 1;}}", "saved"),
        ("array a; left a writer;", "unknown owner type 'writer'"),
    ]
    programs = [(f"pool {{ {body} }}", msg) for body, msg in failures] + [
        ("proc both(array a,array b) {} pool { array a; call both(a,a); }", "consumed owner 'a'"),
        ("proc f(array a) {} pool { array a; array b; call f(a) as (b); }", "results overlap"),
        ("proc f(array a) {word y=1;} pool {}", "different live owners"),
        ("proc f(array a) {push a outside;} pool {word outside=1; drop outside;}", "unknown word"),
        ("proc f(array a, word v) {pack a v as pair;} pool {}", "save raw words"),
        ("proc f(array a) returns ((array | word) a) {} pool {}", "unknown owner type 'word'"),
    ]
    for code, reason in programs:
        path.write_text(code)
        expect(reason, invoke("check", path, reject=True))
        expect(reason, invoke("run", path, 1_000_000, 256, 20, reject=True))


if __name__ == "__main__":
    journal()
    paired_booking()
    with TemporaryDirectory() as root:
        tmp = Path(root)
        median(tmp)
        dynamic(tmp / "dynamic.v2")
        invalid(tmp / "invalid.v2")
    print("Named ownership, journal, paired booking, median and rejection tests passed.")
