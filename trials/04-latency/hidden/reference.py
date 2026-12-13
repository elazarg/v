"""Generate the deterministic fixtures for Trial 04."""
import json
from pathlib import Path


MAX_WORD = 4294967295


def reference(latencies, target, minimum):
    if not latencies or target == 0:
        return {"cutoff": 0, "flagged_indices": []}

    rank = min(target, len(latencies))
    ranked_value = sorted(latencies, reverse=True)[rank - 1]
    cutoff = max(minimum, ranked_value)
    return {
        "cutoff": cutoff,
        "flagged_indices": [
            index for index, latency in enumerate(latencies) if latency >= cutoff
        ],
    }


def case(case_id, latencies, target, minimum):
    n = len(latencies)
    inputs = {"latencies": latencies, "target": target, "minimum": minimum}
    return {
        "id": case_id,
        "inputs": inputs,
        "outputs": reference(**inputs),
        "steps": 77 * n * n + 113 * n + 7 + 512 * n + 1024,
        "cells": 6 * n + 32,
        "frames": 16,
    }


def fixtures():
    return [
        case("empty-zero-target", [], 0, 0),
        case("empty-positive-target", [], 4, 99),
        case("zero-target", [0, 10, 10], 0, 1),
        case("singleton-included", [42], 1, 42),
        case("singleton-excluded", [42], 1, 43),
        case("all-zero", [0, 0, 0, 0], 1, 0),
        case("all-equal-below-floor", [8, 8, 8, 8], 3, 9),
        case("ties-across-rank", [7, 31, 3, 31, 44, 31], 3, 2),
        case("same-size-different-data", [31, 7, 3, 7, 44, 7], 3, 2),
        case("higher-minimum", [28, 97, 43, 12, 95, 40, 33], 5, 95),
        case("target-equals-length", [89, 0, 34, 1], 4, 0),
        case("target-exceeds-length", [3, 20, 6, 66], 9, 6),
        case("maximum-at-cutoff", [MAX_WORD, 1, MAX_WORD - 1, MAX_WORD], 3, MAX_WORD),
        case("maximum-target", [MAX_WORD, 0, 1, MAX_WORD - 1], MAX_WORD, 1),
        case("maximum-floor-without-match", [1, MAX_WORD - 1, 2], 2, MAX_WORD),
        case("long-window", [(i * 37 + i // 3) % 29 for i in range(64)], 20, 13),
        case("long-all-selected", [i % 2 for i in range(64)], 64, 0),
        case("long-reversed", list(range(63, -1, -1)), 1, 0),
    ]


if __name__ == "__main__":
    path = Path(__file__).with_name("cases.json")
    path.write_text(json.dumps(fixtures(), indent=2) + "\n")
