"""Regressions from the project review. Each CLI invocation has a deadline."""

from pathlib import Path
from tempfile import TemporaryDirectory

from source import expect, invoke


def chain(depth):
    procs = ["proc f0(array a) { push a 1; }"]
    for i in range(depth):
        procs.append(f"proc f{i+1}(array a) {{ call f{i}(a); call f{i}(a); }}")
    procs.append(f"pool steps 400000 cells 131073 frames 17 {{ array a; call f{depth}(a); drop a; }}")
    return "\n".join(procs)


with TemporaryDirectory() as tmp:
    path = Path(tmp) / "pool.v2"

    # N1. A compact call graph can cause quadratic list copying. The
    # smaller case still verifies. Bound checker work on the larger one.
    path.write_text(chain(12))
    expect("verified steps=400000", invoke("check", path))
    path.write_text(chain(16))
    expect("inconclusive: checker work limit reached", invoke("check", path, reject=True))

    # N2. The cold branch is too expensive to evaluate. Check the printed
    # budget, including as a source claim, on the path that skips it.
    cold = """fn k(mut array a, word go) steps infer {
  if go { for i in 0 .. len(a) { for j in 0 .. len(a) {} } }
}
pool { array a; repeat 600 { push a 1; } call k(a, 0); drop a; }
"""
    path.write_text(cold)
    expect("steps<=364807 cells<=1801 frames<=1", invoke("check", path))
    expect("grant=2840 work=2840 cells=1537 frames=1", invoke("run", path, 364807, 1801, 1))
    expect("minimum draw=2840 work=2840 cells=1537 frames=1", invoke("funding", path, 1801))
    path.write_text(cold.replace("pool {", "pool steps 364807 cells 1801 frames 1 {"))
    expect("verified steps=364807", invoke("check", path))
    path.write_text(cold.replace("call k(a, 0);", "repeat 30 { call k(a, 0); }"))
    expect("minimum draw=2986", invoke("funding", path, 1801))
    path.write_text(cold.replace("call k(a, 0)", "call k(a, 1)"))
    expect("inconclusive", invoke("run", path, 364807, 1801, 1, reject=True))

    # N4. A client can recover T from U by calling back. A nominal seal
    # must not hide the returned live handle from cancellation checking.
    lib = Path(tmp) / "wrap.vlib"
    lib.write_text("""export T, U, start, r, c, back;
linear T = array resume r cancel c;
linear U = T;
proc start(array a) returns (T a) { seal a as T; }
proc r(T t) returns (array t) { open t; }
proc c(T t) returns (U t) { seal t as U; }
proc back(U t) returns (T t) { open t; }
""")
    expect("cancel procedure 'c' cannot return 'T'", invoke("check", lib, reject=True))

    # N5. Group adjacent storage failures while keeping the precise boundary.
    path.write_text("""pool {
  array a; repeat 600 { push a 1; }
  array b; reserve b 1 { fill b 2; } else {}
  drop a; drop b;
}""")
    header, denied, admitted = invoke("explore", path, 0).splitlines()
    assert denied == "cells=0..1536 need 1537 cells", denied
    assert admitted.startswith("cells=1537..inf draw=2843 "), admitted

print("Project review regressions passed")
