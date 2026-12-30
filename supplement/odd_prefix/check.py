#!/usr/bin/env python3
"""Reproduce the odd-prefix search and the boundary certificate."""
import json


def step(value):
    return (3 * value + 1) // 2 if value % 2 else value // 2


def iterate(value, steps):
    for _ in range(steps):
        value = step(value)
    return value


def odd_prefix_length(value):
    length = 0
    while value % 2:
        length += 1
        value = step(value)
    return length


def inverse_sources(reference, prefix_length, budget):
    """Return smaller starts with a meeting in the prefix at the given budget."""
    if reference < 1 or not 0 <= prefix_length <= odd_prefix_length(reference):
        raise ValueError("Expected a positive reference with the stated odd prefix")
    if budget < 0:
        raise ValueError("Expected a nonnegative budget")

    cut = min(prefix_length, max(0, 3 * budget - 6) // 2)
    odd_limit = cut + budget
    clock_limit = cut + 2 * budget
    states = {(iterate(reference, cut), 0)}
    sources = set()
    for clock in range(clock_limit):
        sources.update(value for value, _ in states if value < reference)
        if clock + 1 == clock_limit:
            break
        next_states = set()
        for value, odd_steps in states:
            next_states.add((2 * value, odd_steps))
            if odd_steps < odd_limit and value % 3 == 2:
                next_states.add(((2 * value - 1) // 3, odd_steps + 1))
        states = next_states
    return sources


def forward_sources(reference, prefix_length, budget):
    """Independently check each smaller start at the original prefix points."""
    reference_clocks = {}
    value = reference
    for reference_time in range(prefix_length + 1):
        reference_clocks[value] = reference_time
        value = step(value)
    sources = set()
    for start in range(1, reference):
        value = start
        odd_steps = 0
        while odd_steps <= prefix_length + budget:
            reference_time = reference_clocks.get(value)
            if reference_time is not None and odd_steps <= reference_time + budget:
                sources.add(start)
                break
            odd_steps += value % 2
            value = step(value)
    return sources


def check_prefix_search():
    cases = successes = 0
    for reference in range(1, 257):
        full = odd_prefix_length(reference)
        for length in sorted({0, full // 2, full}):
            for budget in range(8):
                actual = inverse_sources(reference, length, budget)
                expected = forward_sources(reference, length, budget)
                if actual != expected:
                    raise AssertionError((reference, length, budget, actual, expected))
                cases += 1
                successes += bool(actual)
    if (cases, successes) != (3584, 1368):
        raise AssertionError((cases, successes))
    if inverse_sources(31, 5, 1) or 27 not in inverse_sources(31, 5, 2):
        raise AssertionError("The reference example did not reproduce")
    return {"cases": cases, "with_solution": successes, "without_solution": cases - successes}


def check_boundary():
    reference = 524287
    rejection_clock = 20
    target = iterate(reference, rejection_clock)
    if target != 581130733:
        raise AssertionError(target)

    total_steps = crossings = longest = 0
    for index in range(reference // 3, reference // 2):
        value = 3 * index + 2
        if not (2 * index + 1 < reference <= value):
            raise AssertionError(index)
        for steps in range(171):
            if value == target:
                raise AssertionError((index, steps, target))
            if value < reference:
                break
            value = step(value)
        else:
            raise AssertionError(("no return by time 170", index))
        crossings += 1
        total_steps += steps
        longest = max(longest, steps)
    if (crossings, total_steps, longest) != (87381, 359466, 170):
        raise AssertionError((crossings, total_steps, longest))

    smaller_start, incoming_clock, reference_clock = 459759, 43, 21
    common_value = iterate(smaller_start, incoming_clock)
    if not (0 < smaller_start < reference
            and common_value == iterate(reference, reference_clock) == 871696100):
        raise AssertionError("The stated meeting did not reproduce")
    return {
        "reference": reference,
        "last_excluded_reference_clock": rejection_clock,
        "excluded_target": target,
        "first_reference_clock": reference_clock,
        "smaller_start": smaller_start,
        "incoming_clock": incoming_clock,
        "common_value": common_value,
        "crossings_checked": crossings,
        "total_return_steps": total_steps,
        "longest_return": longest,
    }


if __name__ == "__main__":
    print(json.dumps({"prefix_search": check_prefix_search(), "boundary": check_boundary()}, indent=2))
