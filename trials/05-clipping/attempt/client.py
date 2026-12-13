"""Render a sensor-clipping pool for the trial harness."""

from pathlib import Path

_TEMPLATE = Path(__file__).with_name("client.v.in")


def render(inputs):
    samples = inputs["samples"]
    n = len(samples)
    steps = 2 * (77 * n * n + 113 * n + 8) + 96 * n + 160
    cells = 2 * n + 2 * ((n + 1) // 2) + 32
    loader = "".join(f"  push clipped {sample};\n" for sample in samples)
    return (
        _TEMPLATE.read_text(encoding="utf-8")
        .replace("@STEPS@", str(steps))
        .replace("@CELLS@", str(cells))
        .replace("@TAIL@", str(inputs["tail"]))
        .replace("@LOADER@", loader.rstrip("\n"))
    )
