#!/usr/bin/env python3
"""Replay the weighted histogram sample and 156 reference cases."""

import argparse
import json
from pathlib import Path
import random
import re
import subprocess
import tempfile


TRIAL_DIR = Path(__file__).resolve().parent
WORD_MAX = 2**32 - 1
CALL_RECEIPT = re.compile(
    r"result=(?P<count>\d+) reserved=(?P<reserved>\d+) spent=(?P<spent>\d+) "
    r"returned=(?P<returned>\d+) length=(?P<length>\d+) capacity=\d+ "
    r"words=(?P<totals>\[.*?\]) \| work=(?P<work>\d+)"
)
READER_DROP = re.compile(
    r"^drop ((?:ids|amounts)\d+) length=\d+ capacity=\d+ words=(\[.*?\])",
    re.MULTILINE,
)


def trace(compiler, pool):
    result = subprocess.run(
        [compiler, "trace", pool],
        cwd=TRIAL_DIR,
        check=True,
        text=True,
        stdout=subprocess.PIPE,
    )
    return result.stdout


def check_calls(output, expectations):
    calls = [line for line in output.splitlines() if line.startswith("call ")]
    assert len(calls) == len(expectations), (len(calls), len(expectations))
    work = []
    for line, (expected_count, expected_totals, size) in zip(calls, expectations):
        receipt = CALL_RECEIPT.search(line)
        assert receipt, line
        assert int(receipt["count"]) == expected_count, line
        assert json.loads(receipt["totals"]) == expected_totals, line
        assert int(receipt["length"]) == len(expected_totals), line
        assert int(receipt["reserved"]) == 35 * size + 14, line
        assert int(receipt["spent"]) + int(receipt["returned"]) == int(
            receipt["reserved"]
        ), line
        call_work = int(receipt["work"])
        assert call_work == int(receipt["spent"]) + 1, line
        assert call_work <= 60 * size + 24, line
        work.append(call_work)
    return work


def check_sample(compiler):
    expectations = [
        (4, [WORD_MAX, 11, 13, 12], 15),
        (1, [WORD_MAX, 11, 13, 13], 7),
        (0, [WORD_MAX, 11, 13, 13], 5),
    ]
    output = trace(compiler, "histogram.v")
    work = check_calls(output, expectations)
    assert work == [173, 50, 18], work
    assert output.splitlines()[-1] == "total host=0 free=721 work=303 burned=0"
    print("Sample passed with 303 steps of pool work")


def reference(totals, ids, amounts):
    expected = totals.copy()
    accepted = 0
    for bucket, increment in zip(ids, amounts):
        if bucket < len(totals):
            expected[bucket] = min(WORD_MAX, expected[bucket] + increment)
            accepted += 1
    return accepted, expected


def reference_cases():
    rng = random.Random(1031)
    cases = [
        ([], [], [], False),
        ([0], [], [3], False),
        ([], [0, 1], [0, 5], False),
        ([WORD_MAX], [0, 0], [0, WORD_MAX], False),
        ([0, 1], [1, 1, 1], [WORD_MAX - 1, 1, 2], False),
        ([0, 0, 0], [0, 1, 2, 3], None, True),
    ]
    for _ in range(150):
        size = rng.randrange(12)
        totals = [
            rng.choice([0, 1, WORD_MAX, WORD_MAX - 1, rng.randrange(WORD_MAX + 1)])
            for _ in range(size)
        ]
        ids = [
            rng.choice([0, WORD_MAX, rng.randrange(size + 2)])
            for _ in range(rng.randrange(23))
        ]
        amounts = [
            rng.choice([0, 1, WORD_MAX, WORD_MAX - 1, rng.randrange(WORD_MAX + 1)])
            for _ in range(rng.randrange(23))
        ]
        alias = rng.randrange(6) == 0
        cases.append((totals, ids, None if alias else amounts, alias))
    return cases


def check_reference_cases(compiler):
    cases = reference_cases()
    program = [
        "pool steps 2000000 cells 128 slots 0 frames 1 {",
        'use "histogram.vlib";',
        "draw 2000000;",
    ]
    expectations = []
    reader_values = {}
    for case_number, (totals, ids, amounts, alias) in enumerate(cases):
        totals_name = f"totals{case_number}"
        ids_name = f"ids{case_number}"
        amounts_name = ids_name if alias else f"amounts{case_number}"
        amounts = ids if alias else amounts
        values = {totals_name: totals, ids_name: ids, amounts_name: amounts}
        for name, words in values.items():
            program.append(f"array {name};")
            program.extend(f"push {name} {word};" for word in words)

        program.append(f"call weightedHistogram({totals_name}, {ids_name}, {amounts_name});")
        program.extend(f"drop {name};" for name in values)
        reader_values[ids_name] = ids
        reader_values[amounts_name] = amounts
        size = len(totals) + len(ids) + len(amounts)
        expectations.append((*reference(totals, ids, amounts), size))
    program.append("}")

    with tempfile.NamedTemporaryFile(
        mode="w", dir=TRIAL_DIR, suffix=".v", encoding="utf-8"
    ) as pool:
        pool.write("\n".join(program) + "\n")
        pool.flush()
        output = trace(compiler, pool.name)

    check_calls(output, expectations)
    drops = {name: json.loads(words) for name, words in READER_DROP.findall(output)}
    assert drops.keys() == reader_values.keys()
    for name, words in drops.items():
        assert words == reader_values[name], name
    aliases = sum(alias for _, _, _, alias in cases)
    print(f"{len(cases)} reference cases passed, including {aliases} aliased-reader cases")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, help="path to the built V executable")
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    check_sample(compiler)
    check_reference_cases(compiler)


if __name__ == "__main__":
    main()
