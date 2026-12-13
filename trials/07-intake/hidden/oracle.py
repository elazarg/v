"""Independent reference for cases.json.

The root object has "schema": 1 and a "cases" array. Each case gives an "id",
"pool_cells", "initial" (primary and overflow word arrays in that order), and
"calls" (owning function name plus its scalar "args" in signature order).
Create initial arrays by pushing left to right. Apply each call to the previous
output arrays in order. Compare "expected.initial" right after initialization
and "expected.after_calls" after each call. Each observation has "arrays",
"capacities", "used_cells", and "free_cells". The "expected.after_drop" ledger
describes dropping both final arrays. It has the two ledger fields only.

Run: python3 hidden/oracle.py hidden/cases.json
"""
from dataclasses import dataclass, field
import json
from pathlib import Path
import sys

PENDING = 4294967295
DEFERRED = 4294967294
PARCEL_MODULUS = 2147483648


@dataclass
class Queue:
    data: list[int] = field(default_factory=list)
    capacity: int = 0


class Depot:
    def __init__(self, pool_cells, initial):
        self.total = pool_cells
        self.queues = [Queue(), Queue()]
        assert self.free_cells >= 0
        assert len(initial) == 2
        for queue, words in zip(self.queues, initial):
            for word in words:
                assert 0 <= word < PENDING
                if len(queue.data) == queue.capacity:
                    assert self.acquire(queue, max(1, 2 * queue.capacity))
                queue.data.append(word)

    @property
    def used_cells(self):
        return 2 + sum(queue.capacity for queue in self.queues)

    @property
    def free_cells(self):
        return self.total - self.used_cells

    def acquire(self, queue, slots):
        if slots > self.free_cells:
            return False
        queue.capacity = slots
        return True

    def reserve(self, queue, width):
        required = len(queue.data) + width
        return required <= queue.capacity or self.acquire(
            queue, max(2 * queue.capacity, required)
        )

    def stage_batch(self, first, target, minimum):
        assert 0 <= first < PARCEL_MODULUS
        assert 0 <= minimum <= target <= 4096
        primary, overflow = self.queues
        assert all(PENDING not in queue.data for queue in self.queues)
        attempts = [(primary, max(2, target)), (overflow, max(2, minimum))]
        if attempts[1][1] < attempts[0][1]:
            attempts.append((primary, attempts[1][1]))
        for queue, width in attempts:
            if self.reserve(queue, width):
                queue.data.extend((first, PENDING))
                break

    def finish_batch(self, actual):
        assert 0 <= actual <= 4096
        for source, peer in [self.queues, self.queues[::-1]]:
            if source.data and source.data[-1] == PENDING:
                break
        else:
            return
        first = source.data[-2]
        del source.data[-2:]
        if actual == 0:
            return
        if self.reserve(source, actual):
            source.data.extend(
                (first + offset) % PARCEL_MODULUS for offset in range(actual)
            )
        elif self.reserve(peer, 3):
            peer.data.extend((DEFERRED, first, actual))

    def observation(self):
        return {
            "arrays": [queue.data.copy() for queue in self.queues],
            "capacities": [queue.capacity for queue in self.queues],
            "used_cells": self.used_cells,
            "free_cells": self.free_cells,
        }


def reference(case):
    depot = Depot(case["pool_cells"], case["initial"])
    initial = depot.observation()
    operations = {"stageBatch": depot.stage_batch, "finishBatch": depot.finish_batch}
    after_calls = []
    for call in case["calls"]:
        operations[call["name"]](*call["args"])
        after_calls.append(depot.observation())
    return {
        "initial": initial,
        "after_calls": after_calls,
        "after_drop": {"used_cells": 0, "free_cells": depot.total},
    }


def main():
    pack = json.loads(Path(sys.argv[1]).read_text())
    assert pack["schema"] == 1
    ids = []
    for case in pack["cases"]:
        assert reference(case) == case["expected"], case["id"]
        ids.append(case["id"])
    assert len(ids) == len(set(ids))
    print(f"Verified {len(ids)} fixtures")


if __name__ == "__main__":
    main()
