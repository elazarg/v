"""Emit the sealed stock transfer cases and their expected receipts."""
import json

MAX = (1 << 32) - 1


def pair(left, right, spare=(0, 0)):
    return {
        "left": left,
        "right": right,
        "capacities": [len(left) + spare[0], len(right) + spare[1]],
    }


def move(sku, amount, reverse=0, handle=0):
    return {"pair": handle, "sku": sku, "amount": amount, "reverse": reverse}


def evaluate(name, pairs, moves):
    buffers = [[p["left"][:], p["right"][:]] for p in pairs]
    exits = []
    for cmd in moves:
        left, right = buffers[cmd["pair"]]
        i, qty = cmd["sku"], cmd["amount"]
        src, dst = (right, left) if cmd["reverse"] else (left, right)
        if i >= len(src) or i >= len(dst):
            exits.append("Missing")
        elif qty > src[i]:
            exits.append("Insufficient")
        elif dst[i] + qty > MAX:
            exits.append("Overflow")
        else:
            src[i] -= qty
            dst[i] += qty
            exits.append("Moved")
    return {
        "name": name,
        "pairs": pairs,
        "moves": moves,
        "expected": {
            "exits": exits,
            "pairs": [
                {"left": left, "right": right, "capacities": p["capacities"]}
                for p, (left, right) in zip(pairs, buffers)
            ],
        },
    }


def cases():
    single = [
        ("unused-buffers", pair([1, 2], [6], (4, 0)), []),
        ("empty-buffers", pair([], []), [move(0, 0), move(MAX, MAX, MAX)]),
        ("empty-left", pair([], [7], (6, 4)), [move(0, 1, 1), move(0, 0)]),
        ("empty-right", pair([9], [], (0, 2)), [move(0, 1), move(0, 1, 1)]),
        ("edge-of-shorter", pair([7, 8, 9], [1, 2], (0, 3)),
         [move(2, 1), move(1, 3), move(2, 0, 1), move(0, 1)]),
        ("other-shorter", pair([4], [0, 6, 8], (3, 0)),
         [move(2, 7, 1), move(1, 1), move(0, 4), move(0, 4, 7)]),
        ("settles-in-both-directions", pair([9, 2], [1, 4]),
         [move(0, 5), move(1, 3, 1), move(0, 4, 1), move(1, 2)]),
        ("drains-and-refills", pair([13], [0]),
         [move(0, 13), move(0, 1), move(0, 13, 1), move(0, 1, 1)]),
        ("unsigned-full-word", pair([MAX], [0]),
         [move(0, MAX), move(0, MAX), move(0, MAX, MAX)]),
        ("unsigned-amount", pair([1], [1]),
         [move(0, 1 << 31), move(0, MAX, 1), move(0, 1)]),
        ("unsigned-index", pair([4, 5], [6, 7], (2, 3)),
         [move(1 << 31, 1), move(MAX, 1, 1), move(1, 5)]),
        ("sum-exactly-max", pair([94], [MAX - 90]),
         [move(0, 90), move(0, 1), move(0, 1, 1), move(0, 1)]),
        ("reverse-overflow", pair([MAX - 2], [20]),
         [move(0, 3, 1), move(0, 2, 1), move(0, 4), move(0, 4, 1)]),
        ("refusal-priority", pair([2], [MAX - 1]),
         [move(0, 3), move(0, 2), move(1, 4), move(0, 1)]),
        ("zero-on-extremes", pair([0, MAX, MAX], [MAX, 0, MAX]),
         [move(0, 0), move(1, 0, 1), move(2, 0), move(2, 1)]),
        ("direction-is-not-parity", pair([2], [12]),
         [move(0, 6, 2), move(0, 6, 0), move(0, 4, 1 << 31)]),
        ("distinct-unmodified-slots", pair([3, 8, 17, 25], [55, 100, 1, 0], (3, 8)),
         [move(1, 17, 1), move(3, 19), move(1, 26), move(2, 15)]),
        ("late-slot", pair([3 * i for i in range(73)], [i + 10 for i in range(73)]),
         [move(72, 121), move(31, 31, 1), move(73, 1), move(72, 12, 1)]),
        ("spare-is-not-stock", pair([8, MAX], [7], (12, 15)),
         [move(1, MAX), move(7, 0, 1), move(0, 5, 1)]),
        ("after-overflow", pair([18], [MAX]),
         [move(0, 1), move(0, 10, 1), move(0, 11), move(0, 10)]),
        ("zero-and-reverse-insufficient", pair([10, 20], [0, 2]),
         [move(0, 0, 1), move(0, 1, 1), move(1, 3, 1), move(1, 2, 1)]),
    ]
    for name, buffers, moves in single:
        yield evaluate(name, [buffers], moves)

    yield evaluate(
        "independent-updates", [pair([8], [1]), pair([8], [1])],
        [move(0, 7), move(0, 7, handle=1), move(0, 3, 1), move(0, 2, 1, 1)],
    )
    yield evaluate(
        "interleaved-refusals", [pair([MAX], [9]), pair([8, 99], [2], (2, 4))],
        [move(0, 3, 1), move(1, 3, handle=1), move(0, 3), move(0, 5, handle=1),
         move(0, 2, 1), move(0, 10, 1, 1)],
    )
    yield evaluate(
        "three-pair-rotation", [pair([7, 0], [0, MAX]), pair([], [8]), pair([1], [3])],
        [move(0, 7), move(0, 0, handle=1), move(0, 3, MAX, 2), move(1, 7, 1),
         move(0, 4, handle=2), move(0, 4, 1), move(0, 1, 1, 1)],
    )
    yield evaluate(
        "different-capacities", [pair([0, 4], [6, 1], (2, 0)), pair([2], [0, 7], (0, 8))],
        [move(0, 5, 1), move(1, 0, 1, 1), move(1, 1), move(0, 2, handle=1),
         move(0, 5), move(0, 1, 1, 1)],
    )


if __name__ == "__main__":
    print(json.dumps(list(cases()), indent=2))
