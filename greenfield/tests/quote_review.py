"""Check local direct and amortized prices against the G8 review case."""

from pathlib import Path
import re
from tempfile import TemporaryDirectory

from source import expect, invoke, quote, run


KERNEL = """
fn sq(mut array a) steps infer {
  for i in 0 .. len(a) { for j in 0 .. len(a) {} }
}
"""
SMALL = "array a; push a 1; push a 2; call sq(a); drop a;"
LARGE = "array big; repeat 1000 { push big 0; } drop big;"


def check(path, body, steps, cells, frames):
    path.write_text(KERNEL + "pool { " + body + " }")
    estimate = invoke("check", path, steps, cells, frames)
    static = tuple(map(int, re.findall(r"<=(\d+)", estimate)))
    concrete = invoke("funding", path, cells)
    draw, work, peak, depth = map(int, re.findall(r"=(\d+)", concrete))
    assert len(static) == 3 and all(a <= b for a, b in zip((draw, peak, depth), static)), (
        estimate, concrete
    )
    expect(f"grant={draw} work={work} cells={peak} frames={depth}",
           invoke("run", path, steps, cells, frames))
    return static


def g8(path):
    check(path, SMALL, 19, 4, 1)
    quote(path, 19, 4, 1)
    check(path, LARGE, 6002, 3001, 0)
    quote(path, 6002, 3001, 0)
    # A future resize cannot increase an earlier kernel's price. Reversing
    # these two closed phases must also forget the released buffer's length.
    for body, expected_cells in [(SMALL + LARGE, 3003), (LARGE + SMALL, 3004)]:
        steps, cells, frames = check(path, body, 10000, 4096, 5)
        assert (steps, cells, frames) == (6021, expected_cells, 1)
        run(path, 4096, 4055, 4055, 1537, 1)
    # A loop hidden behind an untaken branch must still be funded.
    check(path, f"if 0 {{ {LARGE} }} else {{ {SMALL} }}", 6004, 3001, 1)
    quote(path, 6004, 3001, 1)
    run(path, 4096, 21, 21, 4, 1)


def ownership(path):
    # Dropping only one component leaves all sibling lengths and potential live.
    # Underestimating that length would make the quadratic call unaffordable.
    branch = """array a; repeat 12 { push a 0; }
      array gone; word flag = 1;
      if flag { drop gone; } else { drop gone; }
      drop flag;
      call sq(a); drop a;"""
    check(path, branch, 500, 128, 2)
    # Keep a pending owner's promised slots live across an unrelated release.
    check(path, """array a; array spare; reserve a 12 {
      drop spare; fill a 9; array spare;
    } else {} drop spare; call sq(a); drop a;""", 500, 128, 2)
    # No whole-program budget may mix an amortized loop with unaccounted
    # input potential. The first push in the loop finds a full backing block.
    check(path, """array a; repeat 64 { push a 1; }
      repeat 8 { push a 0; } drop a;""", 500, 256, 0)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "g8.v2"
        g8(file)
        ownership(file)
    print("Local price composition, released owners and G8 budgets passed.")
