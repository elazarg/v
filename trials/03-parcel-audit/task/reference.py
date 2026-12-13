"""Generate deterministic fixture inputs and independently computed outcomes."""

import json
import random
from pathlib import Path

MAX_WORD = (1 << 32) - 1
VERSION = "parcel-weight-audit-v1"


def expected(weights, k, tolerance, free_cells, initial_report):
    # The sorted ranks define disjoint pairs by indexing from both ends.
    # Python's unbounded integers compute the full mathematical sum.
    pair_count = min(k, len(weights) // 2)
    if free_cells < 2 * pair_count:
        return {"status": "refused", "report": initial_report}

    ordered = sorted(weights)
    excesses = [
        max(0, heavy - light - tolerance)
        for light, heavy in zip(ordered[:pair_count], reversed(ordered))
    ]
    return {
        "status": "ok",
        "report": [
            sum(excess > 0 for excess in excesses),
            min(MAX_WORD, sum(excesses)),
        ],
    }


def fixture(name, weights, k, tolerance, free_cells, initial_report):
    return {
        "name": name,
        "input": {
            "weights": weights,
            "k": k,
            "tolerance": tolerance,
            "free_cells": free_cells,
            "initial_report": initial_report,
        },
        "expected": expected(weights, k, tolerance, free_cells, initial_report),
    }


def main():
    randomizer = random.Random(51077)
    random_weights = [randomizer.randrange(15_000) for _ in range(41)]
    cases = [
        fixture("empty_batch", [], MAX_WORD, 0, 0, [4, 21]),
        fixture("one_parcel", [MAX_WORD], 2, 0, 0, [44, MAX_WORD]),
        fixture("disabled_audit", [27, 4, 60, 15], 0, 0, 0, [2, 6]),
        fixture("first_call_refuses", [8, 15, 27, 13, 11], 2, 4, 1, [5, 800]),
        fixture("second_call_refuses", [6, 25, 6, 20, 8, 7], 2, 10, 3, [9, 11]),
        fixture("odd_batch_clamped", [50, 9, 50, 6, 30], MAX_WORD, 15, 4, [7, 33]),
        fixture("duplicated_ranks", [22, 11, 11, 27, 3, 3, 27, 11], 4, 8, 8, [2, 3]),
        fixture("exactly_at_tolerance", [12, 7, 17, 2, 10, 13], 3, 6, 20, [0, 0]),
        fixture("largest_width_accepted", [MAX_WORD, 0], 1, MAX_WORD, 2, [1, 999]),
        fixture("sum_at_word_limit", [0, MAX_WORD - 1, 1, 0], 2, 0, 4, [17, 5]),
        fixture("sum_above_word_limit", [MAX_WORD, 0, 0, 12, MAX_WORD, 9], 3, 1, 9, [6, 8]),
        fixture("larger_unsorted_batch", random_weights, 13, 5500, 31, [4, 0]),
    ]
    output = {"version": VERSION, "cases": cases}
    destination = Path(__file__).with_name("hidden.json")
    destination.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
