"""Generate the benchmark answers using heapq from Python 3.14.4."""

import heapq
import json
import random
import sys

MAX_WORD = (1 << 32) - 1


def cheapest_quotes(k, first, second):
    first_shortlist = heapq.nsmallest(k, first)
    second_shortlist = heapq.nsmallest(k, second)
    return list(heapq.merge(first_shortlist, second_shortlist))[:k]


OPERATIONS = {
    "nsmallest": heapq.nsmallest,
    "nlargest": heapq.nlargest,
    "merge": lambda left, right: list(heapq.merge(left, right)),
    "cheapest_quotes": cheapest_quotes,
    "highest_readings": heapq.nlargest,
}


def cases():
    boundaries = [0, 1, (1 << 31) - 1, 1 << 31, MAX_WORD - 1, MAX_WORD]
    for operation in ("nsmallest", "nlargest", "highest_readings"):
        for args in (
            (0, []),
            (MAX_WORD, []),
            (0, boundaries),
            (1, [MAX_WORD]),
            (MAX_WORD, [0]),
            (1, boundaries[::-1]),
            (3, boundaries),
            (len(boundaries), boundaries[::-1]),
            (MAX_WORD, boundaries[::-1]),
            (64, [MAX_WORD] * 128),
            (127, list(range(128))),
            (127, list(range(127, -1, -1))),
        ):
            yield operation, args

    for left, right in (
        ([], []),
        ([], boundaries),
        (boundaries, []),
        ([0], [MAX_WORD]),
        ([MAX_WORD], [0]),
        ([0, MAX_WORD], [0, MAX_WORD]),
        ([3] * 64, [3] * 64),
        (list(range(0, 128, 2)), list(range(1, 128, 2))),
        ([10, 20], [0, 1, 2, 3]),
        ([0, 1, 2, 3], [10, 20]),
    ):
        yield "merge", (left, right)

    for args in (
        (0, boundaries, boundaries[::-1]),
        (1, [], []),
        (1, [MAX_WORD, 1], [0]),
        (2, [], [MAX_WORD, 0, 2]),
        (2, [MAX_WORD, 0, 2], []),
        (3, [4, 3, 2, 1], [8, 6, 5]),
        (5, [0, 1, 2, 3], [0, 0, 1, 2]),
        (MAX_WORD, boundaries, boundaries[::-1]),
        (128, [0] * 128, [MAX_WORD] * 128),
    ):
        yield "cheapest_quotes", args

    rng = random.Random(174582)

    def words():
        length = rng.choice([0, 1, 2, 7, 32, 63, 64, 127, 128, rng.randrange(129)])
        mode = rng.randrange(4)
        if mode == 0:
            return [rng.choice(boundaries) for _ in range(length)]
        if mode == 1:
            return [rng.randrange(16) for _ in range(length)]
        if mode == 2:
            return [rng.getrandbits(32) for _ in range(length)]
        return sorted(
            (rng.getrandbits(32) for _ in range(length)),
            reverse=rng.choice([False, True]),
        )

    for operation in OPERATIONS:
        for _ in range(30):
            first = words()
            if operation == "merge":
                yield operation, (sorted(first), sorted(words()[:128 - len(first)]))
            elif operation == "cheapest_quotes":
                second = words()
                length = len(first) + len(second)
                k = rng.choice([0, 1, length // 2, length, length + 1, MAX_WORD])
                yield operation, (min(k, 128) if length > 128 else k, first, second)
            else:
                length = len(first)
                k = rng.choice([0, 1, length // 2, length, length + 1, MAX_WORD])
                yield operation, (k, first)


if __name__ == "__main__":
    assert sys.version_info[:3] == (3, 14, 4), sys.version
    print(json.dumps([
        {"operation": operation, "args": args, "expected": OPERATIONS[operation](*args)}
        for operation, args in cases()
    ], separators=(",", ":")))
