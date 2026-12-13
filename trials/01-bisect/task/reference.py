#!/usr/bin/env python3
"""Generate deterministic reference cases using the pinned CPython library."""

import bisect
import json
import random
import sys

VERSION = (3, 14, 4)
MAX_WORD = 2**32 - 1
HIGH_BIT = 2**31


def insort_right(sorted_words, word):
    result = sorted_words.copy()
    bisect.insort_right(result, word)
    return result


def closed_interval_count(sorted_words, lower, upper):
    return bisect.bisect_right(sorted_words, upper) - bisect.bisect_left(
        sorted_words, lower
    )


def insert_batch(sorted_words, incoming):
    result = sorted_words.copy()
    for word in incoming:
        bisect.insort_right(result, word)
    return result


def case(operation, *args):
    return {
        "operation": operation.__name__,
        "args": args,
        "expected": operation(*args),
    }


def generate_cases():
    cases = []
    search_operations = (bisect.bisect_left, bisect.bisect_right, insort_right)
    rng = random.Random(147128)
    arrays = [
        [],
        [0],
        [MAX_WORD],
        [0, 0, 0, 0],
        [41, 41, 41, 41, 41, 41, 41],
        [MAX_WORD] * 8,
        [0, 0, 1, 1, HIGH_BIT - 1, HIGH_BIT, HIGH_BIT, MAX_WORD, MAX_WORD],
        list(range(3, 31, 2)),
        sorted(rng.randrange(24) for _ in range(31)),
        sorted(rng.getrandbits(32) for _ in range(32)),
        sorted(rng.getrandbits(32) for _ in range(47)),
    ]
    for words in arrays:
        probes = {0, MAX_WORD, HIGH_BIT - 1, HIGH_BIT, HIGH_BIT + 1}
        if words:
            middle = words[len(words) // 2]
            probes.update(
                (words[0], words[-1], middle, max(0, middle - 1), min(MAX_WORD, middle + 1))
            )
        for word in sorted(probes):
            cases.extend(case(operation, words, word) for operation in search_operations)

        intervals = [(0, MAX_WORD), (0, 0), (MAX_WORD, MAX_WORD), (HIGH_BIT - 1, HIGH_BIT)]
        if words:
            intervals.extend(
                [(words[0], words[-1]), (words[len(words) // 2],) * 2, (2, 6)]
            )
        cases.extend(
            case(closed_interval_count, words, lower, upper)
            for lower, upper in dict.fromkeys(intervals)
        )

        batches = [
            [],
            [MAX_WORD, 0, HIGH_BIT, HIGH_BIT - 1, 0, MAX_WORD],
            [rng.randrange(24) for _ in range(13)],
            [rng.getrandbits(32) for _ in range(17)],
        ]
        cases.extend(case(insert_batch, words, incoming) for incoming in batches)
    return cases


if __name__ == "__main__":
    if sys.implementation.name != "cpython" or sys.version_info[:3] != VERSION:
        raise SystemExit("The reference generator requires CPython 3.14.4.")
    json.dump(generate_cases(), sys.stdout, indent=2)
    print()
