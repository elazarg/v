"""Render the latency review as a V pool."""

from pathlib import Path
from string import Template


def render(inputs):
    latencies = inputs["latencies"]
    n = len(latencies)
    shortlist_grant = 77 * n * n + 113 * n + 7
    steps = shortlist_grant + 512 * n + 1024
    loader = "".join(f"  push latencies {latency};\n" for latency in latencies)
    template = Template(Path(__file__).with_name("review.v.in").read_text())
    return template.substitute(
        steps=steps,
        cells=6 * n + 32,
        loader=loader,
        target=inputs["target"],
        minimum=inputs["minimum"],
    )
