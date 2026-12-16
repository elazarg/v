"""End-to-end checks for named scopes, opaque owners and delivery promises."""
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke

EX = ROOT / "examples"
REC = EX / "lib/record.vlib"
FAST = EX / "lib/record-compact.vlib"
CLIENT = EX / "telemetry.v2"


def programs():
    # Exercise both inferred budgets. The linked header can be tighter
    # than a portable quote, so supply ample limits to inspect that quote.
    for path in sorted(EX.rglob("*.v2")):
        for mode, args in (("check", ()), ("portable", (10**15, 10**15, 10**6))):
            estimate = invoke(mode, path, *args)
            budget = re.search(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", estimate)
            assert budget, (path, estimate)
            if mode == "portable":
                invoke(mode, path, *budget.groups())
            invoke("run", path, *budget.groups())

    words = invoke("trace", EX / "words.v2", 143, 5, 0)
    expect("words=[13,15]", words)
    expect("grant=143", words)
    expect("steps=73", invoke("price", EX / "codec.v2", "encode", 8))
    frame = EX / "framing.v2"
    outputs = ("--drops", "42,0,0,7,0,1", "42,0,7,3")
    expect("stable_from=13", invoke("verify", frame, 101, 13, 1, *outputs))
    expect("observed drops=[[],[42,0,7,99]]", invoke("verify", frame, 101, 12, 1, *outputs, reject=True))
    expect("expected drops=", invoke("verify", frame, 101, 13, 1, *outputs[:2], reject=True))
    expect("verified", invoke("verify", EX / "journal.v2", 109, 13, 3, "--drops",
                              "0,5,4294967295", "0,4294967291,4294967292"))
    transfer = EX / "transfer.v2"
    expect("stable_from=9", invoke("verify", transfer, 25, 6, 2, "41,52"))
    for cells, grant in [(5, 20), (6, 23), (9, 25)]:
        expect(f"minimum draw={grant}", invoke("funding", transfer, cells))


def scopes(folder):
    path = folder / "scope.v2"
    path.write_text("""pool steps 100 cells 16 frames 0 delivers ([14,16,8], [7,8]) {
        array a; push a 7; push a 8; array b;
        for x in a upto 5 { push b x+x; }
        if read w = a[2] { push b w; }
        else { if read w = a[1] { push b w; } }
        drop b; drop a;
    }""")
    expect("drops=[[14,16,8],[7,8]]", invoke("verify", path))
    path.write_text("pool steps 1 cells 0 slots 0 frames 0 delivers () { draw 0; }")
    expect("verified steps=0", invoke("check", path))
    expect("drops=[]", invoke("verify", path, 0, 0, 0, "--drops"))
    for src, part in [
        ("pool {array a; for x in a upto 0 {push a x;} drop a;}", "consumed owner"),
        ("pool {array a; for x in a upto 1 {drop a;} drop a;}", "consumed owner"),
        ("pool {array a; if read x = a[0] {} push a x; drop a;}", "unknown word"),
        ("pool steps 2 cells 1 frames 0 {draw 3;}", "draw exceeds"),
        ("pool steps 0 cells 2 frames 0 {array a; drop a;}", "at 2 cells"),
        ("pool steps 10 cells 1 frames 0 delivers () {array a; drop a;}", "observed drops=[[]]"),
        ("pool steps 10 cells 1 frames 0 delivers ([4294967296]) {}", "32-bit word"),
    ]:
        path.write_text(src)
        expect(part, invoke("check", path, reject=True))


def replacement(folder):
    original = CLIENT.read_bytes()
    expect("verified steps=71", invoke("check", CLIENT))
    expect("grant=71", invoke("trace", CLIENT))
    expect("draw=71", invoke("funding", CLIENT))
    expect("size=8 steps<=18 cells<=19 frames<=2", invoke("price", REC, "record", 8))
    expect("1 procedure", invoke("check", FAST, "--against", REC))
    expect("cannot prove procedure", invoke("check", REC, "--against", FAST, reject=True))
    success = invoke("relink", CLIENT, REC, FAST)
    expect("frames<=1", success)
    expect("drops=[[4,0,8,15],[4,8,15],[4,0]]", success)
    expect("not an import", invoke("relink", CLIENT, FAST, REC, reject=True))
    expect("client itself", invoke("relink", CLIENT, CLIENT, REC, reject=True))

    bad = folder / "no-op.vlib"
    bad.write_text("proc record(array dst, saved misses, word sample) {}")
    expect("1 procedure", invoke("check", bad, "--against", REC))
    expect("observed drops=[[4,0,8,15],[],[0,0]]", invoke("relink", CLIENT, REC, bad, reject=True))
    assert CLIENT.read_bytes() == original

    (folder / "base").write_text(REC.read_text())
    for name in ["a", "b"]:
        (folder / name).write_text('use "base"; export record;')
    client = folder / "client"
    client.write_text(original.decode().replace('use "lib/record.vlib";', 'use "a"; use "b";'))
    expect("verified", invoke("relink", client, folder / "base", FAST))
    client.write_text('use "base"; pool {call store();}')
    expect("unknown array function", invoke("check", client, reject=True))


def contracts(folder):
    path = folder / "limit"
    for clause, smaller in [("s + 10", "s + 9"), ("2*s + 3", "2*s + 2"),
                            ("frames 2", "frames 1"), ("growth 1", "growth 0")]:
        path.write_text(REC.read_text().replace(clause, smaller))
        expect("cannot prove budget", invoke("check", path, reject=True))
    path.write_text(REC.read_text().replace("s + 10", "s + (2*n + 20)"))
    expect("steps<=46", invoke("price", path, "record", 8))
    invoke("check", REC, "--against", path)
    invoke("check", path, "--against", REC, reject=True)
    # Emitting the destination's entry spare count forces the two passes
    # to agree even when reserving the output doubles its capacity.
    path.write_text("""stream emitSpare(mut array a, word value) steps infer {emit a value;}
      pool {
        array a; push a 5;
        call emitSpare(a, a.spare) upto 1 {} else {}
        drop a;
      }""")
    expect("drops=[[5,0]]", invoke("verify", path, 16, 4, 1, "--drops", "5,0"))


def tickets(folder):
    ticket = EX / "lib/ticket.vlib"
    expect("linear Ticket", invoke("check", ticket))
    expect("stable_from=7", invoke("verify", EX / "ticket.v2", 18, 5, 2, "41,52"))
    (folder / "order").write_text(ticket.read_text())
    path = folder / "client"
    for src, reason in [
        ('use "order"; proc forge(pending x) returns (Ticket x) {seal x as Ticket;}', "cannot seal"),
        ('use "order"; proc reveal(Ticket x) {open x;}', "cannot open"),
        ('use "order"; linear Ticket = array;', "duplicate owner type"),
        ('export forge; linear Note = saved; proc forge(Note n) {}', "export the owner types"),
        ('linear A = saved; linear B = saved; proc cast(A n) returns (B n) {}', "has type A"),
        ('linear A = array; pool {array x; seal x as A; drop x;}', "has type A"),
    ]:
        path.write_text(src)
        expect(reason, invoke("check", path, reject=True))
    path.write_text("linear Ticket = array;")
    expect("incompatible owner type", invoke("check", path, "--against", ticket, reject=True))


if __name__ == "__main__":
    programs()
    with TemporaryDirectory() as directory:
        for test in [scopes, replacement, contracts, tickets]:
            test(Path(directory))
    print("Named examples, delivery, relinking and private owner tests passed.")
