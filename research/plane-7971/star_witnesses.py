"""Two monotone output wires for the order-three plane in L-meta-7971."""

from collections import Counter
from itertools import combinations
import json


ORDER = 13
DIFFERENCES = (0, 1, 3, 9)
LINES = [{(line + offset) % ORDER for offset in DIFFERENCES} for line in range(ORDER)]
EDGES = {(point, line) for line, points in enumerate(LINES) for point in points}


def matching(edges):
    """An explicit collection of edges with different points and different lines."""
    by_point = [[line for line in range(ORDER) if (point, line) in edges]
                for point in range(ORDER)]
    partner = {}

    def augment(point, visited):
        for line in by_point[point]:
            if line in visited:
                continue
            visited.add(line)
            if line not in partner or augment(partner[line], visited):
                partner[line] = point
                return True
        return False

    for point in range(ORDER):
        augment(point, set())
    return sorted((point, line) for line, point in partner.items())


def exception_rectangles():
    # Two different points are together on just one line. Any nonempty
    # complete rectangle of incidences therefore has a singleton side.
    for line, points in enumerate(LINES):
        for size in range(1, len(points) + 1):
            for subset in combinations(sorted(points), size):
                yield subset, (line,)
    for point in range(ORDER):
        incident = [line for line in range(ORDER) if point in LINES[line]]
        for size in range(2, len(incident) + 1):
            for subset in combinations(incident, size):
                yield (point,), subset


def price_family():
    counts = Counter()
    for points, lines in exception_rectangles():
        covered = {(p, l) for p in points for l in lines}
        remaining = EDGES - covered
        matched = matching(remaining)
        # Each star needs a distinct matching edge at most. A cover attaining
        # this lower bound is all nonisolated points or all nonisolated lines.
        cover_count = min(len({p for p, _ in remaining}), len({l for _, l in remaining}))
        if len(matched) != cover_count:
            raise ValueError("The proposed matching and cover give different costs")
        common = len(remaining) + cover_count - 1
        cost = common + len(points) - 1 + len(lines) - 1 + 2
        counts[(len(covered), cost)] += 1
    return [{"omitted_incidences": omitted, "gates": cost, "choices": n}
            for (omitted, cost), n in sorted(counts.items())]


def make_circuit():
    gates = []

    def gate(op, left, right):
        gates.append([op, left, right])
        return 2 * ORDER + len(gates) - 1

    def disjoin(wires):
        first, *rest = wires
        for wire in rest:
            first = gate("or", first, wire)
        return first

    other_lines = []
    for line in range(1, ORDER):
        point_disjunction = disjoin(sorted(LINES[line]))
        other_lines.append(gate("and", point_disjunction, ORDER + line))
    common = disjoin(other_lines)
    special_points = disjoin(sorted(LINES[0]))
    outputs = [gate("or", common, special_points), gate("or", common, ORDER)]
    return gates, outputs


def wire_values(gates, outputs, support):
    wires = [bool(support & (1 << i)) for i in range(2 * ORDER)]
    for op, left, right in gates:
        wires.append(wires[left] and wires[right] if op == "and" else wires[left] or wires[right])
    return tuple(wires[i] for i in outputs)


def geometry(support):
    points = {p for p in range(ORDER) if support & (1 << p)}
    lines = {l for l in range(ORDER) if support & (1 << (ORDER + l))}
    if any(points & LINES[l] for l in lines) or len(lines) > 3:
        return False
    return (all(len(points & line) <= 2 for line in LINES) and
            all(sum(p in LINES[l] for l in lines) <= 2 for p in range(ORDER)))


def witness_profile(gates, outputs):
    small = [sum(1 << i for i in support) for size in (0, 1, 2)
             for support in combinations(range(2 * ORDER), size)]
    free = [support for support in small if geometry(support)]
    values = {s: wire_values(gates, outputs, s) for s in small}
    accepting = [[s for s in free if values[s][w]] for w in range(2)]
    incidences_covered = sum(values[(1 << p) | (1 << (ORDER + l))] == (True, True)
                             for p, l in EDGES)
    # Any selected incidence in either small set persists in its union. Thus
    # only individually free small sets can figure in the rejection hypothesis.
    violations = sum(geometry(a | b) for a in accepting[0] for b in accepting[1])
    return {
        "incident_pairs_accepted_by_both": incidences_covered,
        "individually_free_small_supports": len(free),
        "free_small_supports_accepted_per_output": [len(a) for a in accepting],
        "forbidden_joint_acceptances": violations,
        "free_singleton_witnesses": [1, 1 << ORDER],
    }


if __name__ == "__main__":
    gates, outputs = make_circuit()
    core_edges = {(p, l) for p, l in EDGES if l != 0}
    print(json.dumps({
        "output_wires": outputs,
        "gate_count": len(gates),
        "gates": gates,
        "witness_profile": witness_profile(gates, outputs),
        "matching_after_removing_line_0": matching(core_edges),
        "star_constructions": price_family(),
    }, indent=2))
