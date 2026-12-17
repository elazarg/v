"""Check coroutine protocols, progress and observable results."""

from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, expanded, invoke


DRAIN = ROOT / "examples/lib/drain.vlib"
CLIENT = (ROOT / "examples/lib/drain-two.vlib").read_text()


def contracts(root):
    client = root / "two.vlib"
    client.write_text(CLIENT)
    provider = root / "drain.vlib"
    original = expanded(DRAIN, provider)
    interface = invoke("check", client)
    expect("ensures seen.left when job.length >= 2", interface)
    expect("ensures seen.right when job.length <= 1", interface)
    expect("ensures job.length <= job.length - 2", interface)

    # Weaken one public clause while leaving all executable code intact.
    successor = "job.left.second.remaining"
    for strong, weak, lost in [
        ("data.remaining >= data.length", "data.remaining >= data.length - 1",
         "seen.left when job.length >= 2"),
        ("data.remaining <= data.length", "data.remaining <= data.length + 1",
         "seen.right when job.length <= 1"),
        ("job.right when job.remaining <= 0", None, "seen.right when job.remaining <= 1"),
        (f"{successor} >= job.remaining - 1", f"{successor} >= job.remaining - 2",
         "seen.left when job.remaining >= 2"),
        (f"{successor} <= job.remaining - 1", f"{successor} <= job.remaining",
         "seen.right when job.remaining <= 1"),
        ("job.right.length >= job.remaining", "job.right.length >= 0",
         "job.length >= job.remaining - 2"),
        ("job.right.length <= 0", "job.right.length <= 1",
         "job.length <= job.remaining - 2"),
        ("job.length >= job.remaining", "job.length >= job.remaining - 1",
         "job.length >= job.remaining - 2"),
        ("job.length <= job.remaining", "job.length <= job.remaining + 1",
         "job.length <= job.remaining - 2"),
    ]:
        provider.write_text(original.replace("ensures " + strong, "ensures " + weak if weak else ""))
        invoke("check", DRAIN, "--against", provider)
        expect("does not preserve ensures", invoke("check", provider, "--against", DRAIN, reject=True))
        expect("cannot prove ensures " + lost, invoke("check", client, reject=True))

    # The weaker tag fails interface comparison, but an early completion
    # would still need a positive length at most zero. Relax that ceiling
    # too and the second turn can finish with one word remaining.
    weaker = original.replace("job.left when job.remaining >= 1", "job.left when job.remaining >= 2")
    provider.write_text(weaker)
    invoke("check", DRAIN, "--against", provider)
    expect("does not preserve ensures", invoke("check", provider, "--against", DRAIN, reject=True))
    invoke("check", client)
    provider.write_text(weaker.replace("job.right.length <= 0", "job.right.length <= 1"))
    expect("cannot prove ensures seen.left when job.remaining >= 2", invoke("check", client, reject=True))

    # Restoring a popped word stalls at positive depth. Yielding a dummy
    # word forever at depth zero satisfies even the exact length clauses.
    for faulty, needed in [
        (original.replace("word value = item;", "push job item; word value = item;"),
         f"{successor} <= job.remaining - 1"),
        (original.replace("right job (saved, Drain);",
                          "word zero = 0; seal job as Drain; pack zero job as job; left job array;"),
         "job.right when job.remaining <= 0"),
    ]:
        provider.write_text(faulty)
        expect("cannot prove ensures " + needed, invoke("check", provider, reject=True))
        provider.write_text(faulty.replace("ensures " + needed, ""))
        invoke("check", provider)

    provider.write_text(original)
    for copies, op in [(0, ">="), (2, "<=")]:
        client.write_text(CLIENT.replace("push seen second;", "push seen second;" * copies))
        expect(f"cannot prove ensures seen.left.length {op}", invoke("check", client, reject=True))
    client.write_text(CLIENT)


def check_words(root, data, reject=False):
    client = root / "run.v"
    pushes = "".join(f"push data {x}; " for x in data)
    client.write_text(f"""use "two.vlib";
pool {{
  array data; {pushes}
  array seen; push seen 7;
  call drainTwo(data, seen);
  array enough;
  match seen {{ left {{ push enough 1; }} right {{ push enough 0; }} }}
  drop enough; drop seen; drop data;
}}""")
    expected = [[int(len(data) >= 2)], [7] + data[::-1][:2], data[:-2]]
    drops = [",".join(map(str, xs)) or "-" for xs in expected]
    invoke("portable", client, 100, 40, 3)
    return invoke("verify", client, 100, 40, 3, "--drops", *drops, reject=reject)


def results(root):
    # Include a preexisting output and both word extremes at the threshold.
    for data in [[], [0], [0, 4294967295], [8, 3, 9]]:
        check_words(root, data)

    # Returning zeros still preserves the protocol and every length promise.
    provider = root / "drain.vlib"
    provider.write_text(DRAIN.read_text().replace("word value = item;", "word value = 0;"))
    invoke("check", provider, "--against", DRAIN)
    invoke("check", root / "two.vlib")
    expect("observed drops=[[1],[7,0,0],[8]]", check_words(root, [8, 3, 9], reject=True))


def stalled_encoder():
    original = ROOT / "examples/lib/segmented-delta.vlib"
    stalled = ROOT / "examples/lib/stalled-encoder.vlib"
    client = ROOT / "examples/segmented-delta.v"
    invoke("check", stalled, "--against", original)
    expect("drops=[[4294967294,5,17,4]]", invoke("check", client))
    expect("observed drops=[[4294967294,3,17,21]]",
           invoke("relink", client, original, stalled, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        root = Path(directory)
        contracts(root)
        results(root)
    stalled_encoder()
    print("Drain progress, successor bounds, cancellation and stalled encoder checked")
