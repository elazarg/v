"""Review regressions G2 and G11, including dynamic helper preflight."""

from pathlib import Path
from tempfile import TemporaryDirectory

from source import expect, invoke


def helper(body, steps="infer"):
    return f"""
fn spin(word a) returns word steps {steps} {{
  let x = a;
  {body}
  return x;
}}
"""


def pool(expr, steps, word):
    return f"""
pool steps {steps} cells 2 frames 0 delivers ([{word}]) {{
  array out;
  push out {expr};
  drop out;
}}
"""


def loops(path):
    # Very large syntactic limits should not result in any visits past a break.
    cases = [
        ("repeat 10000000 { break; }", 12, 12, 1),
        ("repeat 0 { break; }", 11, 11, 1),
        ("repeat 1000000000 { if x {break;} else {break;} }", 14, 14, 1),
        ("repeat 1000000000 { if x {break;} }", 3000000011, 14, 1),
        ("repeat 1000000000 { set x = x + 1; if x == 4 {break;} next; }",
         6000000011, 29, 4),
        ("repeat 3 { repeat 1000000000 { break; } set x = x + 1; }", 35, 35, 4),
        ("if x { return x; } repeat 1000000000 { set x = x + 1; }", 5000000013, 11, 1),
    ]
    for body, estimate, work, result in cases:
        path.write_text(helper(body) + pool("spin(1)", 20 if work == 12 else work, result))
        check = invoke("check", path)
        expect(f"steps<={estimate} cells<=2 frames<=0", check)
        expect(f"stable_from=2 drops=[[{result}]]", check)
        expect(f"grant={work} work={work} cells=2 frames=0", invoke("run", path))
        invoke("run", path, work - 1, 2, 0, reject=True)

    # `next` may bypass the terminal break and must leave future visits priced.
    body = "repeat 3 { set x = x + 1; if x < 4 { next; } break; }"
    path.write_text(helper(body) + pool("spin(1)", 38, 4))
    expect("grant=38 work=38", invoke("run", path))
    path.write_text(helper("repeat 1000000000 { break; }", "at_most 7"))
    expect("steps=7", invoke("check", path))
    path.write_text(helper("repeat 1000000000 { break; }", "at_most 6"))
    invoke("check", path, reject=True)


def preflight(path):
    # A single step budget flows across the complete expression tree. Calling
    # a helper through an argument, both arms of select, a guard or an edit
    # must not fall back to evaluating the full billion visits.
    base = helper("repeat 1000000000 { if x { break; } next; }")
    wrappers = """
fn pair(word x, word y) returns word steps infer { return x + y; }
fn guard(word x) returns word steps infer { if spin(x) {return 1;} return 0; }
fn edit(word x) returns word steps infer { let y = spin(x); return y; }
fn nested(word x) returns word steps infer { repeat 1000000000 { repeat 1000000000 {} } return x; }
"""
    for expr in ["spin(0)", "pair(0, spin(0))", "spin(spin(0))", "select(1, 7, spin(0))",
                 "1 + spin(0)", "guard(0)", "edit(0)", "nested(1)"]:
        path.write_text(base + wrappers + pool(expr, 20, 0))
        expect("word evaluation exceeds", invoke("check", path, reject=True))
    path.write_text(base + wrappers + pool("pair(spin(1), spin(2))", 28, 3))
    expect("grant=28 work=28", invoke("run", path))
    path.write_text(base + wrappers + pool("pair(spin(1), spin(2))", 22, 3))
    expect("word evaluation exceeds", invoke("check", path, reject=True))


def contract(claim, body):
    return f"fn f(word x, word y) returns word steps infer ensures result {claim} {{return {body};}}"


def formulas(root):
    old = root / "old.vlib"
    new = root / "new.vlib"
    for first, other in [
        ("x == y", "y == x"), ("x != y", "y != x"), ("x == 0", "0 == x"),
        ("min(x,15)", "min(15,x)"), ("max(x,y)", "max(y,x)"),
        ("x & y", "y & x"), ("x | y", "y | x"), ("x ^ y", "y ^ x"),
        ("x", "x + 0"), ("x", "0 + x"), ("x", "x - 0"), ("x", "1 * x"),
        ("x", "x / 1"), ("x", "x % 0"), ("x", "x >> 0"),
        ("x", "0 ^ x"), ("x", "min(x,x)"), ("0", "x % x"),
    ]:
        # The body comparison and the published replacement check both
        # have to recognize the same identity.
        old.write_text(contract("== " + first, other))
        new.write_text(contract("== " + other, first))
        expect("checked signatures", invoke("check", new, "--against", old))
    for claim, body in [("x - y", "y - x"), ("x < y", "y < x"), ("x", "x + 1"),
                        ("x / y", "y / x"), ("x", "x % 1"), ("x", "x >> 1")]:
        new.write_text(contract("== " + claim, body))
        expect("exact result unproved", invoke("check", new, reject=True))


def ranges(path):
    for expr, bound in [
        ("x & 0xff", 255), ("0xff & x", 255), ("x % 8", 7),
        ("x % 1", 0), ("min(x,3) % 8", 3), ("x >> 24", 255),
        ("x >> 32", 0), ("x >> 0xffffffff", 0), ("x / 2147483648", 1),
        ("x / 0", 0), ("max(x % 8, y & 3)", 7),
    ]:
        path.write_text(contract(f"<= {bound}", expr))
        expect(f"result<={bound}", invoke("check", path))
        if bound:
            path.write_text(contract(f"<= {bound - 1}", expr))
            expect("result bound", invoke("check", path, reject=True))
    # An upper bound on the divisor is insufficient when it can be zero.
    for expr in ["x % 0", "x % min(y,8)", "x % (y & 7)"]:
        path.write_text(contract("<= 7", expr))
        expect("result bound", invoke("check", path, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        loops(directory / "repeat.v2")
        preflight(directory / "metered.v2")
        formulas(directory)
        ranges(directory / "ranges.vlib")
    print("Checked early scalar exits, metered arguments, exact results and word ranges")
