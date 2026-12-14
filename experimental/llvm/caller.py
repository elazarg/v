"""Recheck the same caller and funding gate after a provider changes."""

from pathlib import Path
from shutil import copyfile


def check_caller(invoke, cli, source, fold):
    here = Path(__file__).resolve().parent
    baseline = fold.parent / "baseline"
    baseline.mkdir()
    # Give the original expression its actual inferred budget. The caller
    # must fail on its own grant, independently of the source's rejection.
    (baseline / "optimized.vlib").write_text(source.read_text().replace("at_most 4", "infer"))
    for directory in (baseline, fold):
        for file in ("stamp.vlib", "client.v"):
            copyfile(here / file, directory / file)
    invoke(cli, "check", baseline / "client.v", reject="grant: cannot prove 15 ≤ 13")
    client = fold / "client.v"
    summary = invoke(cli, "check", client)
    trace = invoke(cli, "trace", client)
    if "verified grant <= 13" not in summary or "pool work<=17" not in summary:
        raise RuntimeError(summary)
    if "need=13 spent=13" not in trace or "words=[5]" not in trace or "free=0 work=17" not in trace:
        raise RuntimeError(trace)

    # Defer one extra credit, leaving the entry gate one credit short.
    # All 17 credits are still available over the life of the pool.
    short = fold / "short.v"
    short.write_text(client.read_text().replace("draw 16;", "draw 15;")
                     .replace("draw 1;", "draw 2;"))
    invoke(cli, "check", short, reject="need 13 free steps, only 12 guaranteed")
    print("Caller grant 15 -> 13. Pool fits 17 steps and rejects a one-credit entry deficit.")
