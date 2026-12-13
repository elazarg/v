from pathlib import Path

TEMPLATE = Path(__file__).with_name("audit.v.template").read_text()


def _render(inputs: dict, count: int) -> str:
    weights = inputs["weights"]
    n = len(weights)
    k = inputs["k"]
    maximum_output = min(count, n)
    grant = 77 * n * n + 113 * n + 7
    steps = 2 * (grant + 1) + 800 * (n + 1)
    cells = n + 7 + min(inputs["free_cells"], 2 * maximum_output)
    over_limit, total_excess = inputs["initial_report"]

    bindings = {
        "STEPS": steps,
        "CELLS": cells,
        "WEIGHTS": "\n".join(f"      emit weights {word};" for word in weights),
        "OVER": over_limit,
        "TOTAL": total_excess,
        "K": k,
        "SIZE": n.bit_length(),
        "SIZE_LOW": n & 0xFFFFFFFF,
        "SIZE_HIGH": n >> 32,
        "COUNT": count,
        "TOLERANCE": inputs["tolerance"],
    }
    pool = TEMPLATE
    for name, value in bindings.items():
        pool = pool.replace(f"@{name}@", str(value))
    return pool


def render(inputs: dict) -> str:
    return _render(inputs, inputs["k"])

