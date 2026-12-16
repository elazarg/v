"""Prove source-level log deliveries and replay them across provider changes."""

import json
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke, run


LOG = ROOT / "examples" / "log"
FULL = LOG / "client.v2"
COMPACT = LOG / "compact.v2"
BUFFERED = LOG / "buffered.vlib"
DIRECT = LOG / "direct.vlib"
INGEST = ROOT / "examples" / "ingest.v2"


def trace(path, cells, steps, peak, expected, reservations):
    text = invoke("trace", path, steps, cells, 2)
    delivered = [json.loads(words) for words in re.findall(r"^drop .* words=(\[.*?\])", text, re.M)]
    assert delivered == expected, text
    events = re.findall(r"^reserve (\d+) -> (ready|refused)", text, re.M)
    assert [(int(width), status) for width, status in events] == reservations, text
    expect(f"grant={steps} work={steps} cells={peak} frames=2", text)
    return text


def source_log(path, staging):
    # Independent space model. The two live one-word arrays cost four cells.
    # A growing request needs the entire new backing array before retiring the old one.
    base = 4 + staging
    for cells in range(base, 12):
        copies = 4 if cells >= base + 5 else 1 if cells >= base + 2 else 0
        if copies == 4:
            expected = [(4, "ready")]
            steps = 31 + 3 * staging
        else:
            expected = [(4, "refused"), (1, "ready" if copies else "refused")]
            steps = 32 + 6 * staging + 3 * copies
        peak = base + (1 + copies if copies else 0)
        trace(path, cells, steps, peak, [[41] + [52] * copies, [] if copies == 4 else [9]], expected)
    run(path, base + 5, 31 + 3 * staging, 31 + 3 * staging, base + 5, 2)


def relink():
    # Only submit.vlib imports the provider. Its callers see just submitSamples.
    expect("verified steps=34 cells>=10 frames=2 stable_from=10 drops=[[41,52,52,52,52],[]]",
           invoke("check", FULL))
    expect("steps=41 cells>=7 frames=2 stable_from=10 first_prefix=[41,52]",
           invoke("verify", FULL, 41, 7, 2, "41,52"))
    expect("observed drops=[[41,52],[9]]",
           invoke("verify", FULL, 41, 9, 2, "--drops", "41,52,52,52,52", "-", reject=True))
    expect("verified steps=50 cells>=7 frames=2 stable_from=10 drops=[[41,52],[]]",
           invoke("verify", COMPACT))
    expect("observed drops=[[41],[]]",
           invoke("verify", COMPACT, 50, 6, 2, "--drops", "41,52", "-", reject=True))
    # A price that succeeds at the minimum size can fail later.
    trace(COMPACT, 7, 48, 7, [[41, 52], []], [(4, "refused"), (1, "ready")])
    trace(COMPACT, 10, 50, 10, [[41, 52], []], [(4, "ready")])
    expect("at 10 cells, need", invoke("verify", COMPACT, 49, 7, 2, "--drops", "41,52", "-",
                                      reject=True))

    for provider in [DIRECT, LOG / "always-full.vlib", LOG / "wrong-word.vlib"]:
        expect("checked 1 procedure", invoke("check", provider, "--against", BUFFERED))
    expect("cannot prove procedure", invoke("check", BUFFERED, "--against", DIRECT, reject=True))
    expect("steps=34 cells>=10 frames=2 stable_from=10 drops=[[41,52,52,52,52],[]]",
           invoke("relink", FULL, BUFFERED, DIRECT))
    expect("steps=50 cells>=7 frames=2 stable_from=9 drops=[[41,52],[]]",
           invoke("relink", COMPACT, BUFFERED, DIRECT))
    for client, bad, first, observed in [
        (FULL, "always-full", 10, "[[41],[9]]"),
        (FULL, "wrong-word", 10, "[[41,208,208,208,208],[]]"),
        (COMPACT, "always-full", 7, "[[41],[]]"),
        # Multiplying by one passes the minimum-size retry. At nine cells the
        # direct provider has enough space to corrupt all four copies.
        (COMPACT, "wrong-word", 9, "[[41,208],[]]"),
    ]:
        reason = invoke("relink", client, BUFFERED, LOG / f"{bad}.vlib", reject=True)
        expect(f"relinked client: at {first} cells", reason)
        expect("observed drops=" + observed, reason)


def ingest(directory):
    expected = [[99], [], [11, 23, 31]]
    expect("verified steps=56 cells>=9 frames=2 stable_from=11 drops=[[99],[],[11,23,31]]",
           invoke("check", INGEST))
    expect("at 8 cells, expected drops=[[99],[],[11,23,31]], observed drops=[[99],[42],[11,23]]",
           invoke("verify", INGEST, 56, 8, 2, "--drops", 99, "-", "11,23,31", reject=True))
    for cells in range(7, 14):
        # The decoder occupies two cells until the first attempt has finished.
        # A heartbeat neither reserves nor appends.
        accepted = cells >= 9
        first_try = cells >= 11
        steps = 46 if first_try else 56 if accepted else 49
        peak = 11 if first_try else 9 if accepted else 7
        requests = [] if first_try else [(1, "refused")]
        requests.append((1, "ready" if accepted else "refused"))
        trace(INGEST, cells, steps, peak, expected if accepted else [[99], [42], [11, 23]], requests)
        run(INGEST, cells, steps, steps, peak, 2)
    for cells in (8, 11):
        invoke("run", INGEST, 50, cells, 2)
    for cells in (9, 10):
        invoke("run", INGEST, 50, cells, 2, reject=True)

    # Retire the decoder before the first attempt in a private source copy.
    # The exact drops stay fixed, and the nine-cell proof now costs ten steps less.
    early = directory / "early.v2"
    call = "  call submitReading(log, pending, 31);"
    release = "  drop decode;"
    text = INGEST.read_text()
    assert text.count(call + "\n" + release) == 1
    text = text.replace(call + "\n" + release, release + "\n" + call)
    early.write_text(text.replace("pool steps 56", "pool steps 46"))
    expect("verified steps=46 cells>=9 frames=2 stable_from=9 drops=[[99],[],[11,23,31]]",
           invoke("check", early))
    out = trace(early, 9, 46, 9, expected, [(1, "ready")])
    assert out.index("words=[99]") < out.index("reserve 1"), out


def main():
    relink()
    source_log(FULL, 1)
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        # Trace the alternative provider below the full-delivery threshold.
        # The program and submitter stay byte-for-byte identical.
        copy = directory / "log"
        shutil.copytree(LOG, copy)
        shutil.copyfile(DIRECT, copy / BUFFERED.name)
        source_log(copy / FULL.name, 0)
        ingest(directory)
    print("named log and ingest tests passed")


if __name__ == "__main__":
    main()
