"""Exercise lexical pops, retained backing storage and heap-driven dispatch."""

import heapq
from pathlib import Path
import random
import shutil
from tempfile import TemporaryDirectory

from owners import EXAMPLES, MAX_WORD, trace
from source import expect, invoke, quote, run


def stack(path):
    path.write_text("pool { array a; if pop x = a {} drop a; }")
    # Static pricing covers a nonempty array even though this pool starts empty.
    quote(path, 7, 1, 0)
    run(path, 1, 4, 4, 1, 0)
    path.write_text("""pool {
      array a; push a 0;
      if pop x = a { push a x + 42; }
      drop a;
    }""")
    log, drops = trace(path, 2)
    assert drops == [(1, [42])], log
    # Reusing the single spare slot requires no new backing block.
    run(path, 2, 14, 14, 2, 0)
    path.write_text("""pool {
      array a; array b; word misses = 0;
      push a 1; push a 4294967295; push a 0;
      repeat 5 {
        if pop x = a { push b x; }
        else { set misses = misses + 1; }
      }
      push b misses; drop misses; drop a; drop b;
    }""")
    log, drops = trace(path)
    assert drops == [(4, []), (4, [0, MAX_WORD, 1, 2])], log


def queue(directory):
    path = EXAMPLES / "queue.v2"
    csv = "0,2,2,7,8,9"
    quote(path, 2116, 44, 2)
    run(path, 14, 535, 534, 14, 2)
    run(path, 16, 669, 666, 16, 2)
    run(path, 22, 708, 708, 22, 2)
    claim = invoke("verify", path, 708, 22, 2, "--drops", csv, "-")
    expect("drops=[[0,2,2,7,8,9],[]]", claim)
    expect("at 21 cells", invoke("verify", path, 708, 21, 2, "--drops", csv, "-", reject=True))
    for cells in range(14, 24):
        log, [(cap, done), (heap_cap, remaining)] = trace(path, cells)
        expected = [int(w) for w in csv.split(",")]
        n = 2 if cells < 16 else 4 if cells < 22 else 6
        assert done == expected[:n] and sorted(remaining) == expected[n:], log
        assert heap_cap == 8 and cap == (8 if n == 6 else n), log
        assert log.count("refused") == (0 if n == 6 else 8-n), log

    (directory / "lib").mkdir()
    shutil.copy(EXAMPLES / "lib/median-heaps.vlib", directory / "lib")
    source = path.read_text().split("pool {", 1)[0]
    rng = random.Random(107)
    client = directory / "queue.v2"
    # Interleave insertion with empty and nonempty removal. Compare all
    # extracted deadlines and every remaining member with Python's heap.
    for i in range(16):
        heap, done, commands = [], [], []
        for _ in range(2*i + 1):
            if rng.randrange(5) < 3:
                value = rng.choice([0, MAX_WORD, 42, rng.getrandbits(32)])
                heapq.heappush(heap, value)
                commands.append(f"call enqueue(a, {value});")
            else:
                if heap:
                    done.append(heapq.heappop(heap))
                commands.append("call dispatch(a, b);")
        client.write_text(source + "pool { array a; array b; " + " ".join(commands)
                          + " drop b; drop a; }")
        log, [(_, completed), (_, remaining)] = trace(client)
        assert completed == done and sorted(remaining) == sorted(heap), log
        assert all(remaining[(j-1)//2] <= remaining[j] for j in range(1, len(remaining))), log


def invalid(path):
    cases = [
        ("array a; if pop a = a {} drop a;", "already live"),
        ("array a; if pop x = a {} else { push a x; } drop a;", "unknown word 'x'"),
        ("array a; if pop x = a {} push a x; drop a;", "unknown word 'x'"),
        ("array a; if pop x = a { drop a; } else {}", "different live owners"),
        ("word a = 1; if pop x = a {} drop a;", "saved"),
        ("array a; if pop x = a { drop x; } drop a;", "word"),
        ("array a; reserve a 1 { if pop x = a {} cancel a; } else {} drop a;", "pending"),
        ("array a; for x in a upto 1 { if pop y = a {} } drop a;", "consumed owner 'a'"),
    ]
    for code, reason in cases:
        path.write_text("pool { " + code + " }")
        expect(reason, invoke("check", path, reject=True))
        expect(reason, invoke("run", path, 1000, 100, 10, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        stack(directory / "stack.v2")
        queue(directory)
        invalid(directory / "bad.v2")
    print("Stack pop, priority queue and lexical ownership tests passed.")
