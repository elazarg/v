import random
import re
import subprocess
from pathlib import Path

from client import render
from derived_count import render_derived_count

V = str(Path(__file__).resolve().parents[3] / ".lake/build/bin/v")
MAX = (1 << 32) - 1
POOL = Path("verification.v")


def run(inputs, renderer):
    POOL.write_text(renderer(inputs))
    trace = subprocess.run([V, "trace", str(POOL)], capture_output=True, text=True)
    if trace.returncode:
        raise RuntimeError(trace.stderr)
    calls = re.findall(r"^call (smallest|largest)\([^)]+\) -> (ok|full)", trace.stdout, re.M)
    report = [int(word) for word in re.findall(r"^read report [01] -> (\d+)", trace.stdout, re.M)]
    audit = trace.stdout.split("call audit_clear_empty_report", 1)[1].split("read report 0", 1)[0]
    setup_cells = len(inputs["weights"]) + 4
    peak_cells = max(map(int, re.findall(r" cells=(\d+)", audit)))
    pair_limit = min(inputs["k"], len(inputs["weights"]) // 2)
    if pair_limit == 0:
        assert not calls and peak_cells == setup_cells, trace.stdout
    else:
        selected_cells = sum(
            int(capacity) for capacity in re.findall(
                r"^call (?:smallest|largest)\([^)]+\) -> ok .*? capacity=(\d+)",
                audit,
                re.M,
            )
        )
        assert peak_cells == setup_cells + 3 + selected_cells, trace.stdout
    own_work = sum(
        int(amount)
        for line in audit.splitlines()
        if not line.startswith(("call smallest(", "call largest("))
        for amount in re.findall(r"\| work=(\d+)", line)
    )
    assert own_work <= 750 * (pair_limit + 1), trace.stdout
    status = "refused" if any(result == "full" for _, result in calls) else "ok"
    return status, report, calls


def reference(inputs, selector_count):
    sorted_weights = sorted(inputs["weights"])
    p = min(len(sorted_weights) // 2, inputs["k"])
    r = min(len(sorted_weights), selector_count)
    if p == 0:
        return "ok", [0, 0], []
    free = inputs["free_cells"]
    if free < r:
        return "refused", inputs["initial_report"], [("smallest", "full")]
    if free < 2 * r:
        return "refused", inputs["initial_report"], [("smallest", "ok"), ("largest", "full")]
    excesses = [
        max(0, sorted_weights[-1 - i] - sorted_weights[i] - inputs["tolerance"])
        for i in range(p)
    ]
    return "ok", [sum(x > 0 for x in excesses), min(MAX, sum(excesses))], [
        ("smallest", "ok"), ("largest", "ok"),
    ]


def main():
    rng = random.Random(187)
    cases = [
        dict(weights=[30, 4, 18, 4, 10, 21, 12], k=3, tolerance=10, free_cells=f, initial_report=[91, 42])
        for f in (0, 2, 3, 5, 6, 20)
    ]
    cases += [
        dict(weights=weights, k=k, tolerance=t, free_cells=f, initial_report=[MAX, 429])
        for weights in ([], [7], [0, MAX], [MAX, 0, MAX, 0], [3, 3, 3, 3], [0, MAX, 0, MAX, 0])
        for k, t, f in [(0, 0, 0), (1, 0, 2), (2, 1, 4), (MAX, MAX, 8), (MAX, 0, 0)]
    ]
    for _ in range(50):
        n = rng.randint(0, 20)
        cases.append(dict(
            weights=[rng.choice((0, 1, 2390, MAX, rng.randint(0, MAX))) for _ in range(n)],
            k=rng.choice([rng.randint(0, n + 1), MAX]),
            tolerance=rng.choice([0, 1, MAX, rng.randint(0, MAX)]),
            free_cells=rng.randint(0, 2 * n + 5),
            initial_report=[rng.randint(0, MAX), rng.randint(0, MAX)],
        ))
    exact_strict = 0
    first_failure = None
    for inputs in cases:
        p = min(len(inputs["weights"]) // 2, inputs["k"])
        expected = reference(inputs, p)
        strict = run(inputs, render)
        derived = run(inputs, render_derived_count)
        assert strict == reference(inputs, inputs["k"]), (inputs, strict)
        assert derived == expected, (inputs, derived, expected)
        if strict == expected:
            exact_strict += 1
        elif first_failure is None:
            first_failure = inputs, strict, expected
    print(f"{len(cases)} derived matches, {exact_strict} strict matches (including call sequence)")
    print(f"First strict mismatch: {first_failure}")


if __name__ == "__main__":
    main()
