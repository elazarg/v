"""Compute the two returned layouts from a fixed pool and deterministic setup."""

import json
from pathlib import Path


CASES = [
    ("all_heartbeats", 2, [], [], (0, 0, 0)),
    ("empty_admission_blocked", 2, [], [], (10, 101, 199)),
    ("admission_block_preserves_spare_history", 8, [1, 2, 3], [9], (4, 101, 199)),
    ("both_grow", 4, [], [], (10, 101, 199)),
    ("history_and_loss_growth_blocked", 5, [7], [], (8, 41, 42)),
    ("history_growth_at_exact_threshold", 6, [7], [], (8, 41, 42)),
    ("loss_uses_spare_audit_cell", 18, [1, 2, 3, 4], [9, 8, 7, 6, 5], (5, 101, 199)),
    ("loss_grows_audit_after_history_failure", 10, [1, 2, 3, 4], [], (5, 101, 199)),
    ("reception_spends_history_headroom", 9, [7, 8], [9], (12, 101, 199)),
    ("disabled_reception_allows_history", 9, [7, 8], [9], (12, 0, 199)),
    ("heartbeat_sample_records_receipt", 4, [7], [], (0, 101, 199)),
    ("disabled_loss_preserves_receipt", 5, [7], [], (8, 101, 0)),
    ("existing_contents_and_spare_history", 11, [1, 2, 3], [8, 9], (4, 0, 199)),
    ("zero_and_high_bit_words", 10, [0, 4294967295, 0], [2147483648], (2147483649, 4294967295, 9)),
    ("same_word_in_distinct_arrays", 4, [], [], (22, 22, 22)),
    ("empty_history_failure_and_heartbeat_loss", 3, [], [], (30, 31, 0)),
    ("disabled_receipt_and_empty_history_failure", 2, [], [], (30, 0, 31)),
    ("audit_receipt_then_loss_uses_growth_and_spare", 18, list(range(8)), [91, 92], (13, 101, 199)),
]


def run_case(name, pool_cells, initial_history, initial_audit, words):
    owners = {}

    def free_cells():
        return pool_cells - len(owners) - sum(cap for _, cap in owners.values())

    def push(owner, word):
        data, cap = owners[owner]
        if len(data) == cap:
            needed = max(1, cap * 2)
            if free_cells() < needed:
                return False
            cap = needed
        owners[owner] = (data + [word], cap)
        return True

    for owner, initial in (("history", initial_history), ("audit", initial_audit)):
        assert free_cells() >= 1, (name, owner, "header")
        owners[owner] = ([], 0)
        for word in initial:
            assert push(owner, word), (name, owner, "setup", word)

    free_after_setup = free_cells()
    trace = []

    def reading(owner, word):
        ok = word == 0 or push(owner, word)
        trace.append({"array": owner, "word": word, "exit": "ok" if ok else "full"})
        return ok

    sample, received, dropped = words
    if reading("audit", received) and not reading("history", sample):
        reading("audit", dropped)

    return {
        "name": name,
        "pool_cells": pool_cells,
        "initial": {"history": initial_history, "audit": initial_audit},
        "free_cells_after_setup": free_after_setup,
        "words": {"sample": sample, "received": received, "dropped": dropped},
        "expected": {owner: {"contents": data, "capacity": cap} for owner, (data, cap) in owners.items()},
        "trace": trace,
    }


if __name__ == "__main__":
    output_path = Path(__file__).with_name("cases.json")
    document = {"version": 1, "function": "recordReport", "cases": [run_case(*case) for case in CASES]}
    output_path.write_text(json.dumps(document, indent=2) + "\n")
