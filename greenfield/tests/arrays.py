"""Compare generated V and V2 loan clients with independent word-array models."""

import argparse
import json
from pathlib import Path
import random
import re
import shutil
import tempfile

from differential import HERE, ROOT, execute

MASK = 2**32 - 1
BUDGET = (1_000_000, 4096, 5)


def array(name, words):
    return f"array {name}; " + "".join(f"push {name} {x}; " for x in words)


def drops(trace):
    return [json.loads(xs) for xs in re.findall(r"^drop .*?words=(\[[^\]]*\])", trace, re.M)]


class Clients:
    def __init__(self, options, directory):
        self.old, self.new = options.v1.resolve(), options.v2.resolve()
        self.directory = directory
        self.count = 0
        self.kernels = {}
        for name in ["codec", "selection-sort", "distance", "heap", "descent", "segmented-delta"]:
            shutil.copyfile(options.library / f"{name}.vlib", directory / f"{name}.vlib")
            if name == "segmented-delta":
                shutil.copyfile(HERE / "examples/lib/segmented-delta.vlib", directory / "encoder.vlib")
                self.kernels[name] = 'use "encoder.vlib";\n'
            elif name != "descent":
                example = (HERE / "examples" / f"{name}.v2").read_text()
                self.kernels[name] = example.split("pool {", 1)[0]

    def compare(self, library, legacy, current, expected, *, returns=False):
        # A legacy pool reports word results on the call line. V2 writes them
        # into a dedicated first drop so the test observes the same values.
        steps, cells, frames = BUDGET
        source = f'''pool steps {steps} cells {cells} slots 0 frames {frames} {{
  use "{library}.vlib";
  draw {steps};
  {legacy}
}}'''
        (self.directory / "old.v").write_text(source)
        (self.directory / "new.v2").write_text(self.kernels[library] + f"pool {{ {current} }}")
        original = execute(self.old, self.directory, "trace", "old.v")
        prior = drops(original)
        if returns:
            results = re.findall(r"^call .*?result=(\d+)", original, re.M)
            prior.insert(0, list(map(int, results)))
        actual = drops(execute(self.new, self.directory, "trace", "new.v2", *BUDGET))
        if prior != expected or actual != expected:
            raise SystemExit(f"{library} mismatch for {current}\n"
                             f"expected {expected}\nlegacy {prior}\nV2 {actual}")
        self.count += 1

    def reject(self, src, diagnostic):
        (self.directory / "bad.v2").write_text(src)
        msg = execute(self.new, self.directory, "check", "bad.v2", reject=True)
        if diagnostic not in msg:
            raise SystemExit(f"missing diagnostic {diagnostic!r} in {msg!r}")


def codec(clients, words, previous):
    def encode(xs, seed):
        return [(x-y) & MASK for x, y in zip(xs, [seed, *xs])]

    decoded = []
    acc = previous
    for x in words:
        acc = (acc+x) & MASK
        decoded.append(acc)
    source = f'''{array("a", words)} call encode(a, {previous}); drop a;
                 {array("b", words)} call decode(b, {previous}); drop b;
                 {array("c", words)} call encodeTwice(c); drop c;
                 {array("d", words)} call encodeTwice(d); call decodeTwice(d); drop d;'''
    clients.compare("codec", source, source,
                    [encode(words, previous), decoded, encode(encode(words, 0), 0), words])


def distance(clients, text, pattern, row, substring):
    init = array("text", text) + array("pattern", pattern) + array("row", row)
    call = f"call editDistance(row, text, pattern, {substring})"
    cleanup = "drop row; drop text; drop pattern;"
    old = f"{init} {call}; {cleanup}"
    new = f"{init} word r = 0; {call} into r; array answer; push answer r; " \
          f"drop r; drop answer; {cleanup}"

    if len(row) <= len(pattern):
        result, output = MASK, row
    else:
        previous = list(range(len(pattern) + 1))
        best = previous[-1]
        for i, x in enumerate(text, 1):
            current = [0 if substring else i]
            for j, y in enumerate(pattern, 1):
                current.append(min(previous[j] + 1, current[-1] + 1, previous[j-1] + (x != y)))
            previous = current
            best = min(best, current[-1])
        result = best if substring else previous[-1]
        output = previous + row[len(previous):]
    clients.compare("distance", old, new, [[result], output, text, pattern], returns=True)


def heap(clients, words, k):
    src = array("samples", words)
    old = f'''{src} array low; call nsmallest(low, samples, {k}); drop low;
              array high; call nlargest(high, samples, {k}); drop high; drop samples;'''
    new = f'''{src} {array("low", [MASK]*k)} call smallest(low, samples); drop low;
              {array("high", [0]*k)} call largest(high, samples); drop high; drop samples;'''
    clients.compare("heap", old, new, [sorted(words)[:k], sorted(words, reverse=True)[:k], words])


def segmented(clients, words, resets):
    # Stop with a live cursor, finish exactly, or resume after completion.
    old = new = array("data", words)
    old += "let job = call startSegmentedDelta(data); "
    new += "call start(data) as (job); "
    expected = list(words)
    for i, reset in enumerate(resets):
        old += f"let job = call advanceSegmentedDelta(job, {reset}); "
        new += f"call advance(job, {reset}); "
        if i < len(words) and i > 0 and not reset:
            expected[i] = (words[i] - words[i - 1]) & MASK
    old += "let data = call finishSegmentedDelta(job); drop data;"
    new += "call finish(job) as (data); drop data;"
    clients.compare("segmented-delta", old, new, [expected])


def invalid(clients):
    clients.reject(clients.kernels["codec"].replace("9*n + 1", "9*n"), "n=0")
    for source, diagnostic in [
        ("if index i = 0 in a { store b[i] 0; }", "read-only"),
        ("if index i = 0 in a { load b[i] into x; }", "checked index"),
        ("let i = 0; store a[i] 1;", "checked index"),
        ("if index i = 0 in a { set i = 1; }", "mutable word"),
        ("repeat len(a) { set x = unknown; }", "unknown word"),
        ("descend i in a { next i; }", "checked edge"),
        ("for el in a { if index i = 0 in a {} }", "lent"),
        ("next;", "requires a loop"),
        ("break;", "requires a loop"),
    ]:
        clients.reject(f"fn bad(mut array a, array b, word x) steps infer {{ {source} }}", diagnostic)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--v1", type=Path, default=ROOT / ".lake/build/bin/v")
    parser.add_argument("--v2", type=Path, default=HERE / ".lake/build/bin/v2")
    parser.add_argument("--library", type=Path, default=ROOT / "examples/library")
    parser.add_argument("--seed", type=int, default=194)
    parser.add_argument("--cases", type=int, default=12)
    args = parser.parse_args()
    if args.cases < 0:
        parser.error("--cases must be nonnegative")
    rng = random.Random(args.seed)
    with tempfile.TemporaryDirectory() as tmp:
        clients = Clients(args, Path(tmp))
        cases = [[], [MASK], [0, 1, MASK, 0, 1], [8, 2, 8, 4, 12, 3, 1, 8]]
        for _ in range(args.cases):
            cases.append([rng.choice([0, MASK, rng.getrandbits(32)]) for _ in range(rng.randrange(19))])
        for i, words in enumerate(cases):
            codec(clients, words, rng.getrandbits(32))
            steps = [len(words)//2, len(words), len(words)+2][i % 3]
            segmented(clients, words, [int((j + i) % 4 == 0) for j in range(steps)])
            source = array("a", words) + "call selectionSort(a); drop a;"
            clients.compare("selection-sort", source, source, [sorted(words)])
            heap(clients, words, len(words) if i == 1 else rng.randrange(len(words)+1))
            text = [x % 5 for x in words]
            pattern = [rng.randrange(5) for _ in range(0 if i == 0 else rng.randrange(9))]
            row = [rng.getrandbits(32) for _ in range(len(pattern) + i % 4)]
            distance(clients, text, pattern, row, i % 2)
        invalid(clients)
        print(f"Matched {clients.count} array pools with V and Python, rejected 10 invalid sources "
              f"(seed {args.seed}).")


if __name__ == "__main__":
    main()
