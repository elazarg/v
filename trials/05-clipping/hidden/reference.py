import json
from itertools import groupby


MAX_WORD = 2**32 - 1
MAX_SIZE = 64


def reference(inputs):
    samples = inputs["samples"]
    length = len(samples)
    assert 0 <= length <= MAX_SIZE
    assert all(type(value) is int and 0 <= value <= MAX_WORD for value in samples)
    assert type(inputs["tail"]) is int and 0 <= inputs["tail"] <= MAX_WORD

    lower = upper = 0
    if samples:
        ordered = sorted(samples)
        rank = min(max(1, inputs["tail"]), (length + 1) // 2)
        lower = ordered[rank - 1]
        upper = ordered[-rank]

    clipped = [max(lower, min(upper, value)) for value in samples]
    run_start, run_length = length, 0
    for changed, group in groupby(
        enumerate(zip(samples, clipped)), key=lambda pair: pair[1][0] != pair[1][1]
    ):
        indices = [index for index, _ in group]
        if changed and len(indices) > run_length:
            run_start, run_length = indices[0], len(indices)

    return dict(
        clipped=clipped,
        lower=lower,
        upper=upper,
        run_start=run_start,
        run_length=run_length,
    )


def inputs_by_case():
    max_word = MAX_WORD
    return [
        ("empty_zero", [], 0),
        ("empty_max_tail", [], max_word),
        ("singleton_max_reading", [max_word], max_word),
        ("pair_reversed", [max_word, 0], max_word),
        ("constant_six", [17] * 6, 6),
        ("zero_rank_six", [17, 0, max_word, 5, 9, 11], 0),
        ("many_duplicates_at_bounds", [0, 2, 2, 5, 8, 8, 10], 3),
        ("duplicates_set_same_bound", [4, 7, 7, 7, 7, 7, 9], 3),
        ("last_run_wins", [0, 4, 3, 5, 0, 9, 10], 3),
        ("first_run_wins_tie", [0, 11, 5, 0, 11, 5, 5], 3),
        ("adjacent_opposite_tails", [0, max_word, 0, max_word, 44, 46, 45, 44, 46], 5),
        ("equal_bound_across_odd_stream", [99, 7, 65, 5, 69, 100, 0], max_word),
        ("even_bounds_stay_distinct", [55, 11, 33, 44, 22, 66], 99),
        ("only_upper_clips", [3, 3, 20, 3, 3, 4, 50, 40], 4),
        ("only_lower_clips", [10, 31, 60, 60, 60, 47, 60, 60], 4),
        ("near_word_limits", [max_word, 0, 1, max_word - 1, 2, max_word - 2, 0, max_word], 3),
        ("rank_at_small_cap", [16, 15, 14, 13, 12, 11, 10, 9, 8], 5),
        ("max_size_tail_one", list(range(63, -1, -1)), 1),
        ("max_size_rank_capped", [((index * 73 + 31) % 59) for index in range(MAX_SIZE)], max_word),
        ("max_size_boundary_blocks", [0] * 15 + [max_word] * 15 + [21] * 34, 32),
        ("max_size_mixed_words", [((index * 1103515245 + 12345) & max_word) for index in range(MAX_SIZE)], 23),
        ("max_size_duplicate_bounds", [0, 10, 10, max_word, 30, 30, 30, 10] * 8, 12),
    ]


def cases():
    for case_id, samples, tail in inputs_by_case():
        inputs = dict(samples=samples, tail=tail)
        length = len(samples)
        yield dict(
            id=case_id,
            inputs=inputs,
            outputs=reference(inputs),
            steps=2 * (77 * length**2 + 113 * length + 8) + 96 * length + 160,
            cells=2 * length + 2 * ((length + 1) // 2) + 32,
            frames=8,
        )


if __name__ == "__main__":
    print(json.dumps(list(cases()), indent=2))
