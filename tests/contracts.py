"""Probe the CLI's public guarantees and the data seen at the drop boundary."""

from pathlib import Path
import re
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke


def log_guarantee():
    invoke("demo", "guarantee", "log", 4, reject=True)
    for n in (5, 6, 7, 8, 9, 10, 11, 18, 10**10):
        sufficient = 33 if n < 10 else 30
        allowed = "[0,1,4]" if n < 7 else "[1,4]" if n < 10 else "[4]"
        offer = invoke("demo", "guarantee", "log", n)
        expect(f"sufficient draw={sufficient} cells={n} frames=2", offer)
        expect(f"copies of 52 before cleanup belong to {allowed}", offer)
        for provider, extra in (("direct", 0), ("buffered", 1)):
            count = 4 if n >= 9 + extra else 1 if n >= 6 + extra else 0
            words = "[41" + ",52" * count + "]"
            scratch = "[]" if count == 4 else "[9]"
            result = invoke("demo", "log", provider, n, sufficient)
            expect(f"first={words} second={scratch}", result)
            file = ROOT / f"examples/sample-log-{provider}.v"
            trace = invoke("trace", file, sufficient, n, 2)
            drops = re.findall(r"^drop .*? words=(.*)$", trace, flags=re.MULTILINE)
            if drops != [words, scratch]:
                raise AssertionError(trace)
            if count == 4:
                expect("reserve 4 -> ready", trace)
            else:
                retry = "ready" if count else "refused"
                gap = 9 + extra - n
                expect(f"reserve 4 -> refused (short by {gap})\nreserve 1 -> {retry}", trace)


def ingest():
    invoke("demo", "guarantee", "ingest", 6, reject=True)
    for n, grant in ((7, 48), (8, 48), (9, 55), (10, 55), (11, 46), (12, 46), (10**10, 46)):
        offer = invoke("demo", "guarantee", "ingest", n)
        expect(f"minimum draw={grant} cells={n} frames=3", offer)
        expect("still pending" if n < 9 else "delivered", offer)
        expect(f"grant={grant} ", invoke("demo", "ingest", n, grant))
        expect("steps", invoke("demo", "ingest", n, grant - 1, reject=True))
    invoke("demo", "ingest", 9, 50, reject=True)
    expect("first=[11,23,31] second=[]", invoke("demo", "ingest-early", 9, 46))


def behavior(path):
    # A concrete price equality cannot establish equality of the delivered data.
    source = (ROOT / "examples/sample-log-direct.v").read_text()
    baseline = ROOT / "examples/sample-log-direct.v"
    path.write_text(source.replace("fill 52;", "fill 0;"))
    if invoke("check", path) != invoke("check", baseline):
        raise AssertionError("changing a literal unexpectedly changed the static quote")
    expect("words=[41,0,0,0,0]", invoke("trace", path, 26, 10, 2))
    expect("words=[41,52,52,52,52]", invoke("trace", baseline, 26, 10, 2))
    expect("observed first drop [41,0,0,0,0]",
           invoke("verify", path, 26, 10, 2, "41,52", reject=True))
    error = invoke("trace", path, 25, 10, 2, reject=True)
    expect("step", error)
    if "words=" in error:
        raise AssertionError("failed admission exposed data")


def verify(path):
    for provider, stable in (("direct", 9), ("buffered", 10)):
        file = ROOT / f"examples/sample-log-{provider}.v"
        result = invoke("verify", file, 33, 7, 2, "41,52")
        expect(f"cells>=7 frames=2 stable_from={stable} first_prefix=[41,52]", result)
        expect("stable_from=10", invoke("verify", file, 30, 10, 2, "41,52,52,52,52"))
        expect("frame", invoke("verify", file, 33, 7, 1, reject=True))

    file = ROOT / "examples/sample-log-buffered.v"
    expect("at 6 cells, expected", invoke("verify", file, 33, 6, 2, "41,52", reject=True))
    # The endpoints fit. A successful retry in the middle costs more.
    for n in (5, 6, 10):
        invoke("run", file, 31, n, 2)
    expect("at 7 cells, need", invoke("verify", file, 31, 5, 2, reject=True))
    # A single jump must cover a range much larger than the probe allowance.
    path.write_text("fn main() { new; reserve 4096; match { left { cancel; } right {} } drop; }")
    expect("stable_from=4097", invoke("verify", path, 4100, 1, 0, "-"))
    path.write_text("fn main() {}")
    expect("stable_from=0", invoke("verify", path, 0, 0, 0))
    expect("no drop", invoke("verify", path, 0, 0, 0, "-", reject=True))
    invoke("verify", path, 0, 0, 0, "4294967296", reject=True)


def codec():
    expect("first=[]", invoke("demo", "codec", "encode", 0, "-"))
    expect("first=[1,4294967295]", invoke("demo", "codec", "encode", 4294967295, "0,4294967295"))
    for arg in ("-1", "4294967296", "1_0", "0x12", "8,", "1,,2", ",".join(["1"]*4097)):
        invoke("demo", "codec", "encode", 0, arg, reject=True)


if __name__ == "__main__":
    log_guarantee()
    ingest()
    codec()
    with TemporaryDirectory() as directory:
        behavior(Path(directory) / "wrong.v")
        verify(Path(directory) / "verify.v")
    print("Public contracts, trace data, universal checks and funding boundaries passed.")
