"""Check source parsing, ownership and both ways of admitting the same program."""

from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / ".lake/build/bin/v"


def invoke(*args, reject=False):
    result = subprocess.run([CLI, *map(str, args)], capture_output=True, text=True, timeout=10)
    if result.returncode != int(reject):
        raise AssertionError(
            f"unexpected exit {result.returncode} for {args}: {result.stdout}{result.stderr}"
        )
    if reject and result.stdout:
        raise AssertionError(f"failed command leaked output for {args}: {result.stdout}")
    return (result.stderr if reject else result.stdout).strip()


def expanded(library, copy):
    """Expand the numeric equalities and preserve sequence assertions."""
    code = library.read_text()
    public = set(line.strip() for line in invoke("interface", library).splitlines())

    def expand(match):
        if match[0].strip() in public:
            return match[0]
        return f"{match[1]} >= {match[2]}\n{match[1]} <= {match[2]}"

    text = re.sub(r"^( *ensures [\w.]+) == ([^\n{]+?)(?= *\{?$)",
                  expand, code, flags=re.MULTILINE)
    assert text != code
    copy.write_text(text)
    invoke("check", library, "--against", copy)
    invoke("check", copy, "--against", library)
    return text


def expect(part, text):
    if part not in text:
        raise AssertionError(f"expected {part!r} within {text!r}")


def quote(path, steps, cells, frames):
    bound = f"steps<={steps} cells<={cells} frames<={frames}"
    expect(bound, invoke("check", path))
    expect(bound, invoke("check", path, steps, cells, frames))
    for i in range(3):
        budget = [steps, cells, frames]
        if budget[i] > 0:
            budget[i] -= 1
            expect(bound, invoke("check", path, *budget, reject=True))


def run(path, cells, grant, work, peak, frames):
    expected = f"grant={grant} work={work} cells={peak} frames={frames}"
    expect(expected, invoke("run", path, grant, cells, frames))
    if grant > 0:
        invoke("run", path, grant - 1, cells, frames, reject=True)
    if frames > 0:
        invoke("run", path, grant, cells, frames - 1, reject=True)


def examples():
    grow = ROOT / "examples/grow.v"
    quote(grow, 4002, 3001, 0)
    run(grow, 1537, 2036, 2036, 1537, 0)
    invoke("run", grow, 4002, 1536, 0, reject=True)

    booking = ROOT / "examples/booking.v"
    quote(booking, 52, 17, 3)
    run(booking, 4, 34, 34, 4, 3)
    run(booking, 8, 43, 43, 8, 3)
    invoke("run", booking, 64, 2, 3, reject=True)

    retry = ROOT / "examples/retry.v"
    quote(retry, 46, 34, 1)
    run(retry, 2, 16, 14, 2, 1)
    run(retry, 4, 19, 16, 4, 1)
    run(retry, 7, 23, 17, 7, 1)
    run(retry, 16, 24, 24, 16, 1)

    saved = ROOT / "examples/saved.v"
    quote(saved, 9, 4, 1)
    run(saved, 2, 7, 7, 2, 1)
    run(saved, 4, 9, 9, 4, 1)


def sample_log():
    # Same submitted program and pool. Only the two width-specialized calls differ.
    direct = ROOT / "examples/sample-log-direct.v"
    buffered = ROOT / "examples/sample-log-buffered.v"
    if direct.read_text().split("fn submit", 1)[1] != buffered.read_text().split("fn submit", 1)[1]:
        raise AssertionError("sample-log clients should be identical")
    quote(direct, 37, 21, 2)
    quote(buffered, 45, 22, 2)
    invoke("run", buffered, 37, 4, 2, reject=True)
    for name, path, ranges in [
        ("direct", direct, [(range(4, 6), 23, 4), (range(6, 9), 25, 6), ([9, 10, 11, 18], 26, 9)]),
        ("buffered", buffered, [(range(5, 7), 31, 5), (range(7, 10), 33, 7), ([10, 11, 18], 30, 10)]),
    ]:
        for budgets, grant, peak in ranges:
            for cells in budgets:
                run(path, cells, grant, grant, peak, 2)
                source = invoke("run", path, grant, cells, 2)
                model = invoke("demo", "log", name, cells, grant)
                expect(source + " first=", model)


def fixtures(path):
    # testLen takes the first arm. Static admission must still cover the other one.
    path.write_text("""fn main() {
        new; push 4294967295; trim; testLen 0;
        match { left { drop; } right { tick 90; drop; } }
    }""")
    quote(path, 99, 2, 0)
    run(path, 2, 9, 9, 2, 0)

    path.write_text("""fn main() {
        new; reserve 3;
        match { left { cancel; tick 2; } right {} }
        drop;
    }""")
    # A successful cancel releases three credits immediately.
    run(path, 4, 6, 6, 4, 0)
    run(path, 1, 6, 4, 1, 0)

    path.write_text("""fn main() {
        new; unit; unit; assoc; second { ununit; } swap; first { new; }
        left buffer;
        match {
            left { first { drop; } second { drop; } ununit; }
            right { drop; }
        }
    }""")
    run(path, 2, 4, 4, 2, 0)
    path.write_bytes(b"// ok\rfn grow(buffer) { push 3; }\r\n"
                     b"fn main() { new; repeat 4 { call grow; } drop; }")
    run(path, 7, 16, 16, 7, 1)


def failures(path):
    path.write_bytes(b"fn main() {}\n//\xff")
    expect("UTF-8", invoke("check", path, reject=True))
    path.write_text("fn main() {}".ljust(65536))
    quote(path, 0, 0, 0)
    cases = [
        ("fn main() { new; }", "main leaves buffer"),
        ("fn main() { save 3; }", "main leaves saved"),
        ("fn main() { new; drop; drop; }", "needs buffer, found unit"),
        ("fn main() { new; reserve 1; drop; }", "needs buffer, found (pending | buffer)"),
        ("fn main() { new; reserve 0; match { left {} right { drop; } } }",
         "branches return pending and unit"),
        ("fn main() { new; testLen 0; match { left { drop; } right { fill 1; } } }",
         "needs pending, found buffer"),
        ("fn main() { new; repeat 0 { drop; } drop; }", "loop must restore buffer"),
        ("fn main() { repeat 0 { call missing; } }", "unknown function"),
        ("fn main() { call later; } fn later() {}", "unknown function"),
        ("fn main() {} fn main() {}", "duplicate declaration"),
        ("fn a() {}", "missing main"),
        ("fn main() { new;\npush 4294967296; drop; }", "line 2"),
        ("fn main() { new; reserve 4097; }", "4096 requested words"),
        ("fn main() { repeat 2147483647 {} }", "2048 operations"),
        ("fn main() { " + "repeat 1 { " * 33 + "} " * 34, "nested too deeply"),
        (" " * 65537, "65536 bytes"),
    ]
    path.write_text("fn main() { tick " + "1" * 65000 + "; }")
    error = invoke("check", path, reject=True)
    expect("unsigned 32-bit", error)
    if len(error) > len(str(path)) + 256:
        raise AssertionError("oversized literal leaked into diagnostic")
    # An unexecuted loop still contains a body that the static checker visits.
    chain = ["fn f0() {}"] + [
        f"fn f{i}() {{ repeat 0 {{ call f{i-1}; call f{i-1}; }} }}" for i in range(1, 32)
    ]
    cases.append(("\n".join([*chain, "fn main() { call f31; }"]), "2048 operations"))
    for source, reason in cases:
        path.write_text(source)
        expect(reason, invoke("check", path, reject=True))
        expect(reason, invoke("run", path, 1024, 1024, 8, reject=True))


if __name__ == "__main__":
    examples()
    sample_log()
    with TemporaryDirectory() as directory:
        program = Path(directory) / "test.v"
        fixtures(program)
        failures(program)
    print("Source ownership, static admission and concrete gate checks passed.")
