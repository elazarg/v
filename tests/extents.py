"""Compare checked owner bounds with concrete array operations."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from source import expect, invoke


def write_proc(path, signature, body, clauses):
    claims = " ".join("ensures " + clause for clause in clauses)
    path.write_text(f"{signature} {claims} {{ {body} }}")


def promises(path, signature, body, valid, invalid):
    try:
        write_proc(path, signature, body, valid)
        invoke("check", path)
        for clause in invalid:
            write_proc(path, signature, body, [clause])
            expect("cannot prove ensures " + clause, invoke("check", path, reject=True))
    except AssertionError as err:
        raise AssertionError(path.read_text()) from err


def simulate(ops, length, spare):
    capacity = length + spare
    for op in ops:
        if op == "+":
            if length == capacity:
                capacity = max(1, 2 * capacity)
            length += 1
        elif length:
            length -= 1
    return length, capacity - length


def shift(key, n):
    return f"{key} + {n}" if n > 0 else f"{key} - {-n}" if n < 0 else key


def history(path, ops, body):
    # One more than the longest possible debit witnesses a positive remainder.
    states = [(a, simulate(ops, *a)) for a in product(range(len(ops) + 2), repeat=2)]
    valid, invalid = [], []
    for i, key in enumerate(("a.length", "a.spare")):
        floor = min(out[i] for _, out in states)
        least = min(out[i] - src[i] for src, out in states)
        for clauses, extra in [(valid, 0), (invalid, 1)]:
            clauses.extend([f"{key} >= {floor + extra}", f"{key} >= {shift(key, least + extra)}"])
        # A push can grow capacity. For length and trim-only spare, test the
        # tightest ceiling. Zero outputs impose no constraint on a natural RHS.
        if key == "a.length" or "+" not in ops:
            most = max(out[i] - src[i] for src, out in states if out[i])
            valid.append(f"{key} <= {shift(key, most)}")
            invalid.append(f"{key} <= {shift(key, most - 1)}")
    promises(path, "proc f(array a)", body, valid, invalid)


def histories(path):
    # Includes both project review N3 cases, +- and ++-.
    for n in range(5):
        for ops in product("+-", repeat=n):
            body = " ".join(f"push a {i};" if op == "+" else "trim a;"
                            for i, op in enumerate(ops, 1))
            history(path, ops, body)
    history(path, "", "repeat 0 { push a 1; }")
    history(path, "++++++++--", """
        repeat 2 { repeat 3 { push a 0; } }
        repeat 2 { push a 1; }
        repeat 2 { trim a; }
    """)
    promises(path, "proc step(array a, word bit)",
             "repeat 2 { if bit { push a 1; } else { trim a; } }",
             ["a.length >= a.length - 2", "a.spare >= a.spare - 2", "a.length <= a.length + 2"],
             ["a.length >= a.length - 1", "a.spare >= a.spare - 1", "a.length <= a.length + 1"])


def reservations(path):
    signature = "proc attempt(array a) returns ((array | array) a)"
    refusal = ["a.right.contents == a.contents", "a.right.length >= a.length", "a.right.length <= a.length",
               "a.right.spare >= a.spare", "a.right.spare <= a.spare"]
    promises(path, signature, """
        issue a 2;
        match a { left { fill a 9; left a array; } right { right a array; } }
    """, refusal + ["a.left when a.spare >= 2", "a.left.length >= a.length + 2",
                    "a.left.length <= a.length + 2", "a.left.spare >= a.spare - 2"],
        ["a.left when a.spare >= 1", "a.left.length >= a.length + 3",
         "a.left.length <= a.length + 1", "a.left.spare >= a.spare - 1",
         "a.left.spare <= a.spare", "a.right.length >= a.length + 1"])

    claim = "export claim; proc claim(array a, word n) returns ((pending | array) a)"
    issue = "issue a n upto 3;"
    base = refusal + ["a.left.contents == a.contents", "a.left.length >= a.length", "a.left.length <= a.length",
                      "a.left.spare >= a.spare", "a.left.spare >= n", "a.left.width >= n"]
    ceilings = ["a.left.width <= n", "a.left.width <= 3"]
    promises(path, claim, issue, base + ceilings,
             ["a.left.width >= n + 1", "a.left.width <= n - 1", "a.left.width <= 2",
              "a.left.spare <= a.spare", "a.left when a.spare >= 3"])

    grow = "proc grow(array a, word n)"
    valid = ["a.length >= a.length", "a.length <= a.length + 3", "a.spare >= a.spare - 3"]
    invalid = ["a.length >= a.length + 1", "a.length <= a.length + 2", "a.spare >= a.spare - 2"]
    promises(path, grow, "reserve a n upto 3 { fill a 9; } else {}", valid, invalid)

    # The same bounds must follow from a separately imported ticket. Hiding
    # the ceiling leaves a width lower bound, which cannot pay for a fill.
    provider = path.with_name("ticket.vlib")
    client = 'use "ticket.vlib"; ' + grow
    commit = "call claim(a, n); match a { left { fill a 9; } right {} }"
    write_proc(provider, claim, issue, base + ceilings)
    promises(path, client, commit, valid, invalid)
    write_proc(provider, claim, issue, base)
    promises(path, client, commit, ["a.length >= a.length"],
             ["a.length <= a.length + 3", "a.spare >= a.spare - 3"])

    # A dynamic ticket may have zero width. Closing it always preserves
    # the initialized prefix, but only cancellation exposes the entire width.
    close = "proc close(pending a) returns (array a)"
    promises(path, close, "fill a 3;", ["a.length >= a.length", "a.length >= a.width"],
             ["a.contents == a.contents", "a.length >= a.length + 1", "a.length <= a.length", "a.spare >= a.width"])
    promises(path, close, "cancel a;",
             ["a.length >= a.length", "a.length <= a.length", "a.spare >= a.width",
              "a.spare >= a.spare", "a.spare <= a.spare", "a.contents == a.contents"],
             ["a.length >= a.length + 1", "a.length <= a.length - 1", "a.spare >= a.width + 1"])


def independent_inputs(path):
    # Cancellation guarantees both the requested width and the old room.
    # Check both after spending one slot, through a separately imported call.
    provider = path.with_name("space.vlib")
    first, second = "a.left.spare >= n", "a.left.spare >= a.spare"
    space = "export space; proc space(array a, word n) returns ((array | array) a)"
    body = """
      issue a n upto 8;
      match a {
        left { cancel a; left a array; }
        right { right a array; }
      }
    """
    client = """use "space.vlib";
    proc spend(array a, word n) returns ((array | array) a)
        ensures a.left.spare >= n - 1
        ensures a.left.spare >= a.spare - 1 {
      call space(a, n);
      match a {
        left { push a 9; left a array; }
        right { right a array; }
      }
    }"""
    path.write_text(client)
    for order in [(first, second), (second, first)]:
        write_proc(provider, space, body, order)
        invoke("check", path)
        write_proc(provider, space, body, [order[0]])
        expect("cannot prove ensures " + order[1] + " - 1", invoke("check", path, reject=True))


def independent_products(path):
    bit = "linear Bit = (array | array);"
    path.with_name("bit.vlib").write_text(bit)
    # Seven choices fit the 128 alternatives. The eighth used to erase
    # the array's facts only when the array was inside the widened product.
    fields = [f"Bit b{i}" for i in range(8)]
    for count in (7, 8):
        bits = ", ".join(fields[:count])
        for params in (f"array a, {bits}", f"{bits}, array a"):
            write_proc(path, f'use "bit.vlib"; proc keep({params})', "",
                       ["a.length == a.length", "a.spare == a.spare"])
            invoke("check", path)

    # Both arms must still be considered when the defining module opens a Bit.
    promises(path, f"{bit} proc step({', '.join(fields)}, array a)", """
        open b0;
        match b0 { left { push a 0; } right {} }
        left b0 array;
        seal b0 as Bit;
    """, ["a.length >= a.length", "a.length <= a.length + 1"],
         ["a.length <= a.length", "a.length >= a.length + 1"])

    # Each half of the private product has 16 alternatives and one public
    # observation. Both observations must survive entry and call summaries.
    provider = path.with_name("book.vlib")
    book = """
        export Book, keep;
        linear Bit = (array | array);
        linear Pair = (Bit, Bit);
        linear Four = (Pair, Pair);
        linear Row = (array, Four) measure count = first.length;
        linear Book = (Row, Row) measure front = first.count measure back = second.count;
        proc keep(Book b)
    """
    same = ["b.front == b.front", "b.back == b.back"]
    write_proc(provider, book, "", same)
    client = 'use "book.vlib"; proc forward(Book b)'
    promises(path, client, "call keep(b);", same, ["b.front >= b.back", "b.front <= b.back"])
    write_proc(provider, book, "", same[:1])
    write_proc(path, client, "call keep(b);", ["b.back <= b.back"])
    missing = invoke("check", path, reject=True)
    expect("cannot prove ensures b.back <= b.back", missing)
    expect("no upper bound is available on this exit", missing)
    expect("input alternatives merged at the shape limit", missing)


def borrowed(path):
    same = ["a.spare >= a.spare", "a.spare <= a.spare",
            "a.length >= a.length", "a.length <= a.length"]
    promises(path, "proc readOnly(array a, saved s)", """
        for x in a upto 3 { set s = x; }
        if read x = a[2] { set s = x; }
    """, same + ["a.contents == a.contents"], [])
    promises(path, """
        fn inc(mut array a) steps infer { for x in a { set x = x + 1; } }
        proc visit(array a, saved s)
    """, """
        for x in a upto 3 { set s = x; }
        if read x = a[2] { set s = x; }
        call inc(a);
    """, same, ["a.length >= a.length + 1", "a.spare >= a.spare + 1",
                "a.length <= a.length - 1", "a.spare <= a.spare - 1", "a.contents == a.contents"])
    promises(path, """
        stream copy(mut array dst, array src) steps infer {
          for x in src { emit dst x; }
        }
        proc append(array a, array b)
    """, "call copy(b, a) upto 3 {} else {}",
        same + ["b.length >= b.length", "b.length <= b.length + 3", "b.spare >= b.spare - 3"],
        ["b.length >= b.length + 1", "b.length <= b.length + 2", "b.spare >= b.spare - 2"])
    promises(path, """
        stream copy(mut array dst, array src) steps infer {
          for x in src { emit dst x; }
        }
        proc attempt(array a, array b) returns (array a, (array | array) b)
    """, "call copy(b, a) upto 3 { left b array; } else { right b array; }",
        ["a.contents == a.contents", "b.right.contents == b.contents"],
        ["b.left.contents == b.contents", "b.right.contents == a.contents"])


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "extents.vlib"
        histories(path)
        reservations(path)
        independent_inputs(path)
        independent_products(path)
        borrowed(path)
    print("Checked owner bounds for 33 histories, reservations, products, visits, loans and streams")
