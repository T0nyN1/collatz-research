#!/usr/bin/env python3
"""Check the arbitrary-prefix bound and the affine 14-step, 9-odd certificate."""
import json

from check import iterate, step


def prefix_points(reference, length):
    points = {}
    value = reference
    odd_count = 0
    for _ in range(length + 1):
        # On a repeated value, a later reference clock can allow more odd steps.
        points[value] = odd_count
        odd_count += value % 2
        value = step(value)
    return points


def direct_sources(reference, length, budget):
    """Compare against all points of the prefix for each smaller start."""
    points = prefix_points(reference, length)
    odd_limit = max(points.values()) + budget
    sources = set()
    for start in range(1, reference):
        value, paid = start, 0
        while paid <= odd_limit:
            target_count = points.get(value)
            if target_count is not None and paid <= target_count + budget:
                sources.add(start)
                break
            paid += value % 2
            value = step(value)
    return sources


def end_sources(reference, length, budget):
    """Read the inverse tree at the last reference point within the new bound."""
    value, odd_count = reference, 0
    for _ in range(length):
        odd_count += value % 2
        value = step(value)
    clock_limit = odd_count + 2 * budget + 2 * (length - odd_count)
    odd_limit = odd_count + budget
    states = {(value, 0)}
    sources = set()
    for depth in range(clock_limit):
        for target, paid in states:
            if target < reference:
                sources.add(target)
        if depth + 1 == clock_limit:
            break
        next_states = set()
        for target, paid in states:
            next_states.add((2 * target, paid))
            if paid < odd_limit and target % 3 == 2:
                next_states.add(((2 * target - 1) // 3, paid + 1))
        states = next_states
    return sources


def check_general_prefix():
    checked = 0
    for reference in range(1, 65):
        for length in range(9):
            for budget in range(4):
                forward = direct_sources(reference, length, budget)
                reverse = end_sources(reference, length, budget)
                if forward != reverse:
                    raise AssertionError((reference, length, budget, forward, reverse))
                checked += 1
    return checked


def check_affine_tree():
    base, scale = 6382, 19683
    layers = [[(base, scale, 8)]]
    for depth in range(13):
        next_layer = []
        for intercept, slope, remaining_odds in layers[-1]:
            if intercept < base or slope < scale or slope % 3:
                raise AssertionError((depth, intercept, slope))
            next_layer.append((2 * intercept, 2 * slope, remaining_odds))
            if intercept % 3 == 2:
                if remaining_odds < 1:
                    raise AssertionError(("odd predecessor with exhausted budget", depth))
                next_layer.append(((2 * intercept - 1) // 3, 2 * slope // 3, remaining_odds - 1))
        layers.append(next_layer)

    for intercept, slope, remaining_odds in layers[-1]:
        if not (
            intercept >= base
            and slope >= scale
            and 2**remaining_odds * (intercept + 1) >= 3**remaining_odds * (base + 1)
            and 2**remaining_odds * slope >= 3**remaining_odds * scale
        ):
            raise AssertionError((intercept, slope, remaining_odds))

    path = [iterate(5311, t) for t in range(15)]
    if path[-1] != base or sum(value % 2 for value in path[:-1]) != 9:
        raise AssertionError(path)
    node_count = sum(map(len, layers))
    if (node_count, len(layers[-1])) != (256, 69):
        raise AssertionError((node_count, len(layers[-1])))
    return {"nodes": node_count, "leaves": len(layers[-1]), "reference_path": path}


if __name__ == "__main__":
    print(json.dumps({"general_prefix_cases": check_general_prefix(),
                      "affine_certificate": check_affine_tree()}, indent=2))
