"""Check the shipped V libraries together, including their public prices and data."""

from pathlib import Path
import re
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke


# At n = 4 (three bits). Stream prices are (one pass, maximum width).
# Owning procedures publish (steps, extra cells, frames) at size 4.
PRICES = {
    "codec": dict(encode=37, decode=29, encodeTwice=78, decodeTwice=62),
    "distance": dict(editDistance=695),
    "forest": dict(forest_init=13, forest_find=101, forest_union=264, forest_connected=238),
    "framing": dict(stuffFrame=(49, 10)),
    "gather": dict(gather=(37, 4)),
    "heap": dict(smallest=899, largest=899, leaf_path_sum=46),
    "insert": dict(insort_right=(71, 11, 2)),
    "matrix": dict(multiplySquare=659),
    "merge": dict(mergeSorted=(57, 8)),
    "search": dict(bisect_left=18, bisect_right=18, closed_interval_count=53,
                   contains_key=48, has_exactly=62),
    "selection-sort": dict(selectionSort=519),
    "stack": dict(asStack=(5, 8, 1), stackItems=(5, 8, 1),
                  stackPush=(11, 11, 1), stackPop=(12, 8, 1)),
}


def interfaces(root):
    # Public views must distinguish incompatible declarations without
    # describing the representation of an exported owner.
    src = root / "api.vlib"
    ref = root / "ref.vlib"
    ref.write_text("proc inspect(array a) {}")
    src.write_text("proc inspect(saved a) {}")
    for command in ("check", "interface"):
        expect("inspect(array a) returns (array a)", invoke(command, ref))
        expect("inspect(saved a) returns (saved a)", invoke(command, src))
    failure = invoke("check", src, "--against", ref, reject=True)
    expect("required proc inspect(array a)", failure)
    expect("provided proc inspect(saved a)", failure)
    src.write_text("""export Box, take, echo, pick, send;
        linear Box = (saved, array) measure count = second.length;
        fn secret(word arg) returns word steps infer { return arg; }
        fn echo(word x) returns word steps infer ensures result == x { return x; }
        fn pick(mut array a, array b, word k) returns word steps infer { return secret(k); }
        stream send(mut array dst, array src, word x) steps infer { emit dst x; }
        proc take(Box b) returns ((Box | Box) b)
            ensures b.left.count == b.count { left b Box; }
    """)
    api = invoke("interface", src)
    for row in ("linear Box measure count", "fn echo(word x) returns word",
                "result==x", "fn pick(mut array a, array b, word k) returns word",
                "stream send(mut array dst, array src, word x)", "pass_steps=", "width=",
                "proc take(Box b) returns ((Box | Box) b)", "ensures b.left.count <= b.count"):
        expect(row, api)
    assert all(part not in api for part in ("secret", "saved", "second.length"))
    ref.write_text('use "api.vlib";')
    assert invoke("interface", ref) == api
    drain = invoke("interface", ROOT / "examples/lib/drain.vlib")
    expect("linear Drain measure remaining resume takeLast cancel stop", drain)
    expect("proc takeLast(Drain job) returns (((saved, Drain) | array) job)", drain)
    expect("ensures job.left when job.remaining >= 1", drain)
    ref.write_text('use "api.vlib"; pool {}')
    expect("expected a library", invoke("interface", ref, reject=True))


def check_prices(library):
    # Import everything into a single namespace, catching ambiguous exports.
    modules = sorted(path.stem for path in (ROOT / "lib").glob("*.vlib"))
    assert modules == sorted(PRICES), modules
    library.write_text("".join(f'use "lib/{name}.vlib";\n' for name in modules))
    names = {line.split()[1] for line in invoke("check", library).splitlines()
             if line.startswith(("loan ", "stream ", "proc "))}
    assert names == set().union(*PRICES.values()), names
    for exports in PRICES.values():
        for name, price in exports.items():
            got = invoke("price", library, name, 4)
            if isinstance(price, tuple) and len(price) == 3:
                got = got.splitlines()[0]
                steps, cells, frames = price
                expected = f"proc {name} size=4 steps<={steps} cells<={cells} frames<={frames}"
            elif isinstance(price, tuple):
                expected = f"stream {name} n=4 pass_steps={price[0]} width={price[1]}"
            else:
                expected = f"loan {name} n=4 steps={price}"
            assert got == expected, (got, expected)


def client(path, body, *drops):
    path.write_text('use "all.vlib";\npool {\n' + body + '\n}\n')
    estimate = invoke("check", path)
    budget = re.search(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", estimate)
    assert budget, estimate
    observations = [",".join(map(str, words)) or "-" for words in drops]
    expect("verified", invoke("verify", path, *budget.groups(), "--drops", *observations))


def programs(path):
    client(path, """
        array a; push a 0; push a 4294967295; push a 1;
        call encode(a, 4294967295);
        drop a;
        array b; push b 1; push b 4294967295; push b 2;
        call decode(b, 4294967295);
        call encodeTwice(b); call decodeTwice(b); drop b;
    """, [1, 4294967295, 2], [0, 4294967295, 1])

    client(path, """
        array a; push a 5; push a 2; push a 5; push a 4;
        call selectionSort(a);
        word i = 0; array answers;
        call bisect_left(a, 5) into i; push answers i;
        call bisect_right(a, 5) into i; push answers i;
        call closed_interval_count(a, 4, 5) into i; push answers i;
        call closed_interval_count(a, 5, 4) into i; push answers i;
        call contains_key(a, 3) into i; push answers i;
        call has_exactly(a, 5, 2) into i; push answers i;
        array empty;
        call bisect_left(empty, 0) into i; push answers i;
        drop i; drop answers; drop a; drop empty;
    """, [2, 4, 3, 0, 0, 1, 0], [2, 4, 5, 5], [])

    client(path, """
        array dst; repeat 4 { push dst 99; } push dst 17;
        array a; push a 1; push a 2; push a 3; push a 4;
        call multiplySquare(dst, a, a, 2); drop dst;
        array partial; repeat 4 { push partial 99; }
        array b; push b 7; push b 8; push b 9;
        call multiplySquare(partial, a, b, 2);
        drop partial; drop b; drop a;
    """, [7, 10, 15, 22, 17], [25, 99, 57, 99], [7, 8, 9], [1, 2, 3, 4])

    client(path, """
        array row; repeat 3 { push row 99; }
        array text; push text 9; push text 7; push text 1;
        array pattern; push pattern 7; push pattern 1;
        array answers; word d = 0;
        call editDistance(row, text, pattern, 0) into d; push answers d;
        call editDistance(row, text, pattern, 1) into d; push answers d;
        call editDistance(row, pattern, text, 0) into d; push answers d;
        drop answers; drop d; drop row; drop text; drop pattern;
    """, [1, 0, 4294967295], [0, 1, 0], [9, 7, 1], [7, 1])

    client(path, """
        array tree; repeat 3 { push tree 0; }
        array answers; word r = 0;
        call forest_init(tree);
        call forest_union(tree, 1, 0) into r; push answers r;
        call forest_union(tree, 0, 1) into r; push answers r;
        call forest_find(tree, 0) into r; push answers r;
        call forest_find(tree, 3) into r; push answers r;
        call forest_connected(tree, 0, 2) into r; push answers r;
        drop r; drop answers; drop tree;
    """, [1, 0, 1, 4294967295, 0], [1, 2147483649, 2147483648])

    client(path, """
        array data; push data 1; push data 7; push data 7; push data 4;
        array low; repeat 2 { push low 4294967295; }
        array high; repeat 2 { push high 0; }
        call smallest(low, data); call largest(high, data);
        word sum = 0; call leaf_path_sum(data) into sum;
        push data sum; drop sum; drop low; drop high; drop data;
    """, [1, 4], [7, 7], [1, 7, 7, 4, 12])

    client(path, """
        array a; push a 0; push a 4;
        array b; push b 1; push b 4;
        array keys; push keys 2; push keys 4; push keys 0;
        array merged; array picked; array frame; push frame 7;
        array answers; word n = 0;
        call mergeSorted(merged, a, b) upto 4 {} else { push answers 99; }
        call gather(picked, merged, keys) into n upto 3 { push answers n; } else {}
        call stuffFrame(frame, picked) into n upto 4 {} else { push answers 42; }
        call stuffFrame(frame, picked) into n upto 5 { push answers n; } else {}
        drop n; drop answers; drop frame; drop picked; drop merged; drop keys; drop b; drop a;
    """, [1, 42, 2], [7, 4, 0, 0, 0, 1], [4, 0], [0, 1, 4, 4], [2, 4, 0], [1, 4], [0, 4])


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "lib").symlink_to(ROOT / "lib", target_is_directory=True)
        interfaces(root)
        check_prices(root / "all.vlib")
        programs(root / "client.v")
        demo = root / "find.v"
        demo.write_text((ROOT / "lib/README.md").read_text().split("```v\n")[1].split("```")[0])
        expect("verified", invoke("verify", demo, 189, 8, 1, "--drops", "1,7,7", "1"))
    print("Library imports, prices and complete drop histories passed.")
