"""Paired readers, adapted from the LAS Duet experiment."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke


LIB = ROOT / "examples/lib"
DUET = LIB / "duet.vlib"
SOURCE = DUET.read_text()


def contracts(root):
    primed = root / "primed.vlib"
    primed.write_text((LIB / primed.name).read_text())
    duet = root / DUET.name
    duet.write_text(SOURCE)
    expect("ensures job.left\n", invoke("check", primed))
    for field in ("left.first", "right.second"):
        # Either completion regains a possible length when its upper bound
        # is relaxed to one. Keep the implementation and caller identical.
        clause = f"job.right.{field}.length <= "
        duet.write_text(SOURCE.replace(clause + "0", clause + "1"))
        invoke("check", DUET, "--against", duet)
        expect("cannot prove ensures job.left", invoke("check", primed, reject=True))
    duet.write_text(SOURCE)


def turns(k):
    if k == 0:
        return "cancel(job) as (a,b);"
    return """
    resume(job);
    match job {
      left {
        unpack job as pair job;
        unpack pair as x y;
        push seen x; push seen y;
        drop x; drop y;
        """ + turns(k-1) + """
      }
      right { match job { left {} right {} } unpack job as a b; }
    }"""


def executions(root):
    case = root / "case.v"
    for i, j, k in product(range(4), range(4), range(5)):
        a, b = [10, 0, 12][:i], [31, 32, 4294967295][:j]
        n = min(i, j, k)
        seen = [word for pair in list(zip(reversed(a), reversed(b)))[:k] for word in pair]
        loads = "".join(f"push {name} {v}; " for name, xs in [('a', a), ('b', b)] for v in xs)
        case.write_text(f'''use "duet.vlib";
pool steps 500 cells 40 frames 2 delivers ({a[:i-n]}, {b[:j-n]}, {seen}) {{
  array a; array b; array seen;
  {loads}
  call startPair(a,b) as (job);
  {turns(k)}
  drop a; drop b; drop seen;
}}''')
        expect("verified steps=", invoke("check", case))

    # A size-preserving replacement can lose the unmatched word.
    broken = root / "lost.vlib"
    broken.write_text(SOURCE.replace("push a x;", "push a 0;"))
    invoke("check", broken, "--against", DUET)
    client = ROOT / "examples/duet.v"
    invoke("portable", client)
    expect("drops=[[10],[],[20,30]]", invoke("check", client))
    expect("observed drops=[[0],[],[20,30]]",
           invoke("relink", client, DUET, broken, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "drain.vlib").write_text((LIB / "drain.vlib").read_text())
        contracts(root)
        executions(root)
    print("Duet contract, 80 cancellation and completion cases, and replacement checks passed")
