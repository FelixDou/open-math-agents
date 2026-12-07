"""Exact block comparison for nearest-neighbour site percolation on Z^3."""

import itertools
import json
import sys
from fractions import Fraction
from math import comb

import numpy as np


SITES = list(itertools.product(range(3), repeat=3))
FACES = [
    [i for i, point in enumerate(SITES) if point[axis] == side]
    for axis in range(3) for side in (0, 2)
]
CUBE = (1 << 27) - 1
FACE = (1 << 9) - 1
FACE_BITS = [sum(1 << i for i in face) for face in FACES]
RATE_BITS = 18
RATE_UNIT = 1 << RATE_BITS
MASS_UNIT = 1 << 49

# Default minimum component size 3. Keys are least masks under square symmetry.
MIN_SIZE = {
    6: (1,),
    5: (2, 3, 10, 11, 17),
    4: (5, 7, 13, 14, 15, 18, 19, 21, 23, 26, 27, 29, 30, 31, 42,
        43, 45, 47, 59, 61, 63, 79, 95),
}
CHAIN = tuple(map(Fraction, (
    "0.5", "0.464", "0.45", "0.443", "0.439", "0.4375", "0.4368",
    "0.4364", "0.43625",
)))
LOWER = Fraction("0.25226")


def permute_bits(mask, permutation):
    return sum(((mask >> i) & 1) << j for i, j in enumerate(permutation))


def square_symmetries():
    """Action on the entry face and on the five remaining face directions."""
    entries = list(itertools.product(range(3), repeat=2))
    exits = [(1, 1), (0, 1), (2, 1), (1, 0), (1, 2)]
    group = []
    for swap, flip_y, flip_z in itertools.product(range(2), repeat=3):
        def transform(point):
            y, z = reversed(point) if swap else point
            return (2 - y if flip_y else y, 2 - z if flip_z else z)

        tables = []
        for points in (entries, exits):
            permutation = [points.index(transform(point)) for point in points]
            tables.append(np.array([permute_bits(m, permutation)
                                    for m in range(1 << len(points))]))
        group.append(tuple(tables))
    return group


def plane_pairs(group):
    """First two x-planes modulo D4, with each pair's orbit size."""
    action = np.array([face for face, _ in group])
    pairs = []
    for first in range(512):
        if action[:, first].min() != first:
            continue
        stabilizer = action[action[:, first] == first]
        for second in np.flatnonzero(stabilizer.min(axis=0) == np.arange(512)):
            fixed = np.count_nonzero(stabilizer[:, second] == second)
            pairs.append((first | (int(second) << 9), 8 // fixed))
    assert sum(weight for _, weight in pairs) == 512**2
    return np.array(pairs, dtype=np.uint32)


def largest_unique(configurations):
    remaining = configurations.copy()
    best = np.zeros_like(remaining)
    best_size = np.zeros(len(remaining), dtype=np.uint8)
    while np.any(remaining):
        component = remaining & (-remaining)
        while True:
            grown = component.copy()
            for axis, shift in enumerate((9, 3, 1)):
                grown |= (component & (CUBE ^ FACE_BITS[2*axis+1])) << shift
                grown |= (component & (CUBE ^ FACE_BITS[2*axis])) >> shift
            grown &= remaining
            if np.array_equal(grown, component):
                break
            component = grown
        remaining ^= component
        size = np.bitwise_count(component)
        best = np.where(size > best_size, component, np.where(size == best_size, 0, best))
        best_size = np.maximum(size, best_size)
    return best


def face_trace(component, face):
    return sum(((component >> i) & 1) << j for j, i in enumerate(face))


def enumerate_blocks(group):
    # Size buckets 0,1,2,3 mean sizes 3,4,5,>=6.
    census = np.zeros((4, 512, 28), dtype=np.int64)
    totals = np.zeros(28, dtype=np.int64)
    batches = []
    pairs = plane_pairs(group)
    last = np.arange(512, dtype=np.uint32) << 18
    for start in range(0, len(pairs), 128):
        lower_planes, weights = pairs[start:start+128].T
        configurations = (lower_planes[:, None] | last).ravel()
        orbit = np.repeat(weights, 512).astype(np.uint8)
        occupied = np.bitwise_count(configurations)
        np.add.at(totals, occupied, orbit)
        component = largest_unique(configurations)
        size = np.bitwise_count(component)
        keep = size >= 3
        component, occupied, orbit = component[keep], occupied[keep], orbit[keep]
        bucket = np.minimum(size[keep], 6).astype(np.int32) - 3
        entry = (component & FACE).astype(np.int32)
        np.add.at(census, (bucket, entry, occupied), orbit)

        # Sort once so every later grouped sum uses integer reductions on contiguous runs.
        key = 512 * bucket + entry
        order = key.argsort()
        key = key[order]
        starts = np.flatnonzero(np.r_[True, key[1:] != key[:-1]])
        exits = [face_trace(component[order], face).astype(np.uint16) for face in FACES[1:]]
        batches.append((key[starts], starts, occupied[order], orbit[order], exits))
    assert totals.tolist() == [comb(27, k) for k in range(28)]
    expanded = sum(census[:, face, :] for face, _ in group)
    assert np.all(expanded % 8 == 0)
    return expanded // 8, batches


def hit_totals(table):
    """Sum entries of size >= threshold whose face trace intersects each offered mask."""
    subsets = table[::-1].cumsum(axis=0)[::-1].copy()
    for bit in range(9):
        step = 1 << bit
        view = subsets.reshape(4, -1, 2, step, *subsets.shape[2:])
        view[:, :, 1] += view[:, :, 0]
    return subsets[:, FACE:FACE+1] - subsets[:, FACE ^ np.arange(512)]


def increasing_events():
    # Slice at the last bit. The false slice must be a subset of the true slice.
    events = [0, 1]
    for dimension in range(5):
        events = [low | (high << (1 << dimension))
                  for low in events for high in events if low & high == low]
    events = [e for e in events if e not in (0, (1 << 32) - 1)]
    assert len(set(events)) == 7579
    return np.array([[(e >> x) & 1 for x in range(32)] for e in events], dtype=np.int64)


def lower_joint(batches, rates, mass):
    histogram = np.zeros((4 * 512, 32), dtype=np.int64)
    for keys, starts, occupied, orbit, exits in batches:
        chances = [rates[trace] for trace in exits]

        def split(face, pattern, weight):
            if face == 5:
                histogram[keys, pattern] += np.add.reduceat(weight, starts)
                return
            product = weight * chances[face]
            # Floor both daughter masses. Each leaf bounds its exact atom from below.
            failure = weight - ((product + RATE_UNIT - 1) >> RATE_BITS)
            split(face + 1, pattern, failure)
            split(face + 1, pattern | (1 << face), product >> RATE_BITS)

        split(0, 0, mass[occupied, orbit])
    return histogram.reshape(4, 512, 32)


def verify_link(p, q, census, batches, group, representatives, bucket, events):
    denominator = p.denominator**27
    weights = [p.numerator**k * (p.denominator-p.numerator)**(27-k) for k in range(28)]
    hits = hit_totals(census @ np.asarray(weights, dtype=object))
    hit = hits[bucket, np.arange(512)]
    assert hit[0] == 0 and all(h > 0 for h in hit[1:])
    assert hit[FACE] * q.denominator >= q.numerator * denominator

    rates = np.array(hit * RATE_UNIT // denominator, dtype=np.int64)
    mass = np.array([[m * w * MASS_UNIT // denominator for m in range(9)]
                     for w in weights], dtype=np.int64)
    assert int(mass.max()) * RATE_UNIT + RATE_UNIT < 2**63
    lower = lower_joint(batches, rates, mass)
    joint = hit_totals(sum(lower[:, a, :][:, :, b] for a, b in group))
    product_weights = [q.numerator**x.bit_count() * (q.denominator-q.numerator)**(5-x.bit_count())
                       for x in range(32)]
    targets = events @ np.asarray(product_weights, dtype=object)
    q_den = q.denominator**5
    margin = None
    for u in representatives:
        atom_masses = joint[bucket[u], u]
        assert 0 <= int(atom_masses.sum()) <= 8 * MASS_UNIT
        left = (events @ atom_masses).astype(object) * (denominator * q_den)
        common = 8 * MASS_UNIT * int(hit[u])
        difference = int((left - targets * common).min())
        if difference < 0:
            raise ValueError(f"Domination failed at p={p}, q={q}, incoming mask {u}")
        slack = Fraction(difference, common * q_den)
        margin = slack if margin is None else min(margin, slack)
    print(f"p={p}, q={q}, every nontrivial conditional margin >= "
          f"{int(margin * 10**6)}/1000000", file=sys.stderr, flush=True)


def main():
    a, b = LOWER.as_integer_ratio()
    assert b**b * 2000**a > a**a * (b-a)**(b-a) * 18767**a
    group = square_symmetries()
    least = np.min([face for face, _ in group], axis=0)
    representatives = np.unique(least[1:])
    assert len(representatives) == 101
    bucket = np.zeros(512, dtype=np.intp)
    for size, masks in MIN_SIZE.items():
        bucket[np.isin(least, masks)] = size - 3
    census, batches = enumerate_blocks(group)
    events = increasing_events()
    for q, p in zip(CHAIN, CHAIN[1:]):
        verify_link(p, q, census, batches, group, representatives, bucket, events)
    print(json.dumps({"interval": [str(LOWER), str(CHAIN[-1])]}))


if __name__ == "__main__":
    main()
