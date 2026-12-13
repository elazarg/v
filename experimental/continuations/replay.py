"""Probe the compiled ticket library. Run manually from the V checkout."""
from pathlib import Path
from shutil import copyfile
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests"))
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, invoke, require


def run(folder, grow, before, after, count):
    program = folder / "probe.v"
    program.write_text(f"""pool steps 100 cells 9 slots 0 frames 2 {{
  use "experiment.vlib";
  draw 100;
  array a;
  push a 9;
  array b;
  push b 2;
  let {grow} = call prepare({grow});
  {before}
  let t = call begin(a, {count});
  let a = call retry(t, 8);
  {after}
  drop a;
  drop b;
}}
""")
    cli = ROOT / ".lake/build/bin/v"
    invoke(cli, "check", program)
    lines = invoke(cli, "trace", program).splitlines()
    _, prepared = trace_event(lines, "call prepare(")
    require(fields(prepared) == dict(work=11, host=0, free=83, held=0, cells=5,
                                     during=6, slots=0, burned=0), prepared)
    event, _ = trace_event(lines, "call begin(")
    held = fields(event)["held"]
    require(held in (0, count + 1), event)
    ready = held == count + 1
    a, _ = trace_event(lines, "drop a ")
    b, final = trace_event(lines, "drop b ")
    require(array_words(a) == [9] + ([8] * count if ready else []), a)
    require(array_words(b) == [2] and fields(b)["capacity"] == (2 if grow == "b" else 1), b)
    require(fields(final)["held"] == fields(final)["cells"] == 0, final)
    return ready


def main():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name in ("tickets.vlib", "exchange.vlib"):
            copyfile(LIBRARY / name, folder / name)
        (folder / "experiment.vlib").write_text("""use "exchange.vlib";
own fn prepare(array) returns array {
  call begin(1);
  match { Ready { call abort(); } Refused {} }
}
""")
        for case, before, after in [
            ("direct", "", ""),
            ("live", "array scratch;", "drop scratch;"),
            ("released", "array scratch; drop scratch;", ""),
        ]:
            for grow in ("b", "a"):
                outcomes = [run(folder, grow, before, after, n) for n in range(5)]
                limit = (1 if grow == "a" else 2) if case == "live" else 3
                require(outcomes == [n <= limit for n in range(5)], (case, grow, outcomes))
                print(f"{case:8}  prepared {grow}  ready for 0..{limit}")


if __name__ == "__main__":
    main()
