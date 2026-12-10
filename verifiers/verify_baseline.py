#!/usr/bin/env python3
"""Exact certificates for Hamilton decompositions of finite abelian Cayley graphs."""
import os
os.environ["OMP_NUM_THREADS"] = "1"

import base64
import itertools
import math
import re
import sys
import zlib
from collections import Counter
from pathlib import Path


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def invariant_factors(order, previous=1):
    """All divisibility chains greater than one with the indicated product."""
    if order == 1:
        yield ()
        return
    for d in range(max(2, previous), order + 1):
        if order % d == 0 and d % previous == 0:
            for tail in invariant_factors(order // d, d):
                yield (d,) + tail


class Group:
    def __init__(self, moduli):
        self.moduli = moduli
        self.n = math.prod(moduli)
        self.strides = tuple(math.prod(moduli[:i]) for i in range(len(moduli)))
        digits = [tuple(v // s % d for s, d in zip(self.strides, moduli))
                  for v in range(self.n)]
        self.digits = digits
        self.add = [[sum(((a + b) % d) * s for a, b, d, s
                         in zip(row, col, moduli, self.strides))
                     for col in digits] for row in digits]
        self.neg = tuple(row.index(0) for row in self.add)
        self.directions = tuple(v for v in range(1, self.n) if v <= self.neg[v])
        self.singles = tuple(v for v in self.directions if v == self.neg[v])
        self.pairs = tuple(v for v in self.directions if v != self.neg[v])

    def connected(self, moves):
        seen = {0}
        queue = [0]
        for x in queue:
            for s in moves:
                y = self.add[x][s]
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        return len(queue) == self.n

    def edges(self, moves):
        connection = set(moves).union(self.neg[s] for s in moves)
        return sorted((v, self.add[v][s]) for v in range(self.n)
                      for s in connection if v < self.add[v][s])

    def automorphisms(self):
        """Images of direction pairs under explicit invertible coordinate maps."""
        maps = set()
        for j, (d, stride) in enumerate(zip(self.moduli, self.strides)):
            units = {1}
            for u in range(2, d):
                if math.gcd(u, d) != 1 or u in units:
                    continue
                new = {v for v in units}
                for v in units:
                    w = v * u % d
                    while w not in new:
                        new.add(w)
                        w = w * u % d
                units = new
                image = [v + stride * ((u * row[j]) % d - row[j])
                         for v, row in enumerate(self.digits)]
                maps.add(tuple(min(w, self.neg[w]) for w in image))
            for i, source_order in enumerate(self.moduli):
                if i == j:
                    continue
                shift = d // math.gcd(d, source_order)
                image = [v + stride * ((row[j] + shift * row[i]) % d - row[j])
                         for v, row in enumerate(self.digits)]
                maps.add(tuple(min(w, self.neg[w]) for w in image))
        return tuple(sorted(maps))

    def ordinary_orbits(self, degree=6):
        maps = self.automorphisms()
        seen = set()
        for single_count in range(degree % 2, degree + 1, 2):
            if single_count > len(self.singles):
                continue
            pair_count = (degree - single_count) // 2
            if single_count + pair_count < len(self.moduli):
                continue
            if pair_count == 0 and self.moduli[-1] != 2:
                continue
            for i_set in itertools.combinations(self.singles, single_count):
                for p_set in itertools.combinations(self.pairs, pair_count):
                    moves = tuple(sorted(i_set + p_set))
                    if moves in seen:
                        continue
                    seen.add(moves)
                    queue = [moves]
                    for state in queue:
                        for perm in maps:
                            image = tuple(sorted(perm[s] for s in state))
                            if image not in seen:
                                seen.add(image)
                                queue.append(image)
                    if self.connected(moves):
                        yield moves, len(queue)


def relations(columns):
    sums = [0]
    for v in columns:
        sums.extend([x ^ v for x in sums])
    return tuple(j for j, v in enumerate(sums) if v == 0)


def binary_orbits(rank):
    """Six distinct spanning vectors modulo basis change and column permutation."""
    n = 1 << rank
    basis = tuple(1 << i for i in range(rank))
    extras = [x for x in range(1, n) if x not in basis]
    adjacent = [tuple(v ^ (3 << i) if ((v >> i) ^ (v >> (i + 1))) & 1 else v
                      for v in range(64)) for i in range(5)]
    gl_order = math.prod(n - (1 << j) for j in range(rank))
    seen = set()
    for extra in itertools.combinations(extras, 6 - rank):
        columns = basis + extra
        kernel = relations(columns)
        if kernel in seen:
            continue
        queue = [kernel]
        seen.add(kernel)
        for code in queue:
            for perm in adjacent:
                image = tuple(sorted(perm[s] for s in code))
                if image not in seen:
                    seen.add(image)
                    queue.append(image)
        stabilizer, rem = divmod(math.factorial(6), len(queue))
        require(rem == 0 and gl_order % stabilizer == 0, "binary orbit size")
        yield tuple(sorted(columns)), gl_order // stabilizer


def census_groups(limit):
    for n in range(7, limit + 1):
        for moduli in invariant_factors(n):
            group = Group(moduli)
            if moduli[-1] == 2:
                reps = binary_orbits(len(moduli))
            else:
                reps = group.ordinary_orbits()
            yield group, reps


def bundle_edges(group, moves, twist, layers):
    """(tail, head, seam) records, sorted by unordered endpoints."""
    base = group.edges(moves)
    width = group.n
    records = []
    for r in range(layers):
        start = r * width
        records.extend((start + x, start + y, False) for x, y in base)
        for x in range(width):
            y = start + width + x if r + 1 < layers else group.add[x][twist]
            records.append((start + x, y, True))
    return sorted(records, key=lambda e: (min(e[0], e[1]), max(e[0], e[1])))


def bundle_cases(limit):
    for n in range(5, limit + 1):
        for moduli in invariant_factors(n):
            group = Group(moduli)
            for moves, _ in group.ordinary_orbits(4):
                for twist in range(n):
                    for layers in ((3, 4) if twist == 0 else (2, 3)):
                        yield group, moves, twist, layers


def elementary_circulant_result(order, jumps):
    """True when one of the cited sufficient criteria applies (gcd of jumps = 1)."""
    if order % 2:
        return True
    indices = tuple(math.gcd(order, d) for d in jumps)
    if 1 in indices:
        return True
    for i, index in enumerate(indices):
        b, c = indices[:i] + indices[i + 1:]
        if index == 2 and math.gcd(b, c) == 1:
            return True
        if index >= 4 and (2 * b) % index and (2 * c) % index:
            return True
    return False


def jump_cases(bound):
    for jumps in itertools.combinations(range(1, bound + 1), 3):
        if math.gcd(math.gcd(*jumps[:2]), jumps[2]) != 1:
            continue
        period = 2
        for d in jumps:
            period = period * d // math.gcd(period, d)
        for n in range(2 * jumps[2] + 1, 2 * jumps[2] + period + 1):
            if not elementary_circulant_result(n, jumps):
                yield jumps, n, period


def jump_edges(n, jumps):
    records = []
    for x in range(n):
        for colour, d in enumerate(jumps):
            y = (x + d) % n
            records.append((min(x, y), max(x, y), colour, x + d >= n))
    return sorted(records)


class CertificateReader:
    """Five edge colours per byte, least significant trit first."""
    def __init__(self, encoded):
        self.data = zlib.decompress(base64.b85decode(encoded))
        self.offset = 0

    def read(self, count):
        length = (count + 4) // 5
        end = self.offset + length
        require(end <= len(self.data), "certificate stream ended early")
        digits = []
        for byte in self.data[self.offset:end]:
            require(byte < 243, "invalid packed ternary byte")
            for _ in range(5):
                byte, colour = divmod(byte, 3)
                digits.append(colour)
        self.offset = end
        require(not any(digits[count:]), "nonzero certificate padding")
        return digits[:count]

    def finish(self):
        require(self.offset == len(self.data), "unused certificates")


def edge(x, y):
    return (x, y) if x < y else (y, x)


def check_decomposition(n, expected, edges, colours, factors=3):
    require(len(edges) == len(colours) == factors * n, "edge or colour count")
    actual = set(edges)
    require(len(actual) == len(edges) and actual == expected, "edge inventory")
    neighbours = [[[] for _ in range(n)] for _ in range(factors)]
    for (x, y), colour in zip(edges, colours):
        require(0 <= x < y < n and 0 <= colour < factors, "bad edge or colour")
        neighbours[colour][x].append(y)
        neighbours[colour][y].append(x)
    used = set()
    for rows in neighbours:
        require(all(len(row) == 2 for row in rows), "colour is not two-regular")
        seen = set()
        x, previous = 0, -1
        for _ in range(n):
            require(x not in seen, "short monochromatic cycle")
            seen.add(x)
            a, b = rows[x]
            y = b if a == previous else a
            pair = edge(x, y)
            require(pair not in used, "repeated cycle edge")
            used.add(pair)
            previous, x = x, y
        require(x == 0 and len(seen) == n, "cycle fails to close or span")
    require(used == expected, "cycles do not cover the Cayley graph")


def cayley_edge_set(group, moves):
    """Add every positive move at every vertex, then forget orientation."""
    return {edge(x, group.add[x][s]) for x in range(group.n) for s in moves}


def independent_counts(group):
    """Inclusion-exclusion on all kernels of prime-order characters."""
    order = group.n
    full = (1 << order) - 1
    terms = {full: 1}
    for p in range(2, order + 1):
        if order % p or any(p % d == 0 for d in range(2, math.isqrt(p) + 1)):
            continue
        active = [j for j, d in enumerate(group.moduli) if d % p == 0]
        for coeffs in itertools.product(range(p), repeat=len(active)):
            if next((c for c in coeffs if c), 0) != 1:
                continue
            kernel = sum(1 << x for x, row in enumerate(group.digits)
                         if sum(row[j] * c for j, c in zip(active, coeffs)) % p == 0)
            new = Counter(terms)
            for subset, weight in terms.items():
                new[subset & kernel] -= weight
            terms = {key: w for key, w in new.items() if w}
    counts = Counter()
    involutions = sum(1 << x for x in group.singles)
    for subset, weight in terms.items():
        singles = bin(subset & involutions).count("1")
        pairs = (bin(subset).count("1") - 1 - singles) // 2
        for k in (0, 2, 4, 6):
            counts[k] += weight * math.comb(singles, k) * math.comb(pairs, (6 - k) // 2)
    return counts


def subgroup(group, moves):
    reached = {0}
    queue = [0]
    for x in queue:
        for s in moves:
            y = group.add[x][s]
            if y not in reached:
                reached.add(y)
                queue.append(y)
    return reached


def check_two_involutions(group, moves):
    i, j = [x for x in moves if group.neg[x] == x]
    a, b = [x for x in moves if group.neg[x] != x]
    h = subgroup(group, (a, b))
    index = group.n // len(h)
    require(index in (1, 2, 4), "two-involution quotient index")
    outside = int(i not in h) + int(j not in h)
    u = group.add[i][j]
    if index == 4:
        require(not (h & {i, j, u}), "Cartesian intersection")
    if index == 2 and outside == 2:
        rho = [group.add[x][i if x in h else j] for x in range(group.n)]
        require(len(set(rho)) == group.n, "rotation is not bijective")
        for x, y in enumerate(rho):
            require(rho[y] == group.add[x][u] and rho[rho[rho[y]]] == x,
                    "square rotation order")
            require({y, rho[rho[y]]} == {group.add[x][i], group.add[x][j]},
                    "old involution edges differ from rotation edges")
            for s in (a, b):
                require(rho[group.add[x][s]] == group.add[y][s], "commutation")
    return index, outside


def check_three_switches(group, moves):
    a, b, c = moves
    common = subgroup(group, (a,)) & subgroup(group, (b,))
    signs = [(x, y) for x in (a, group.neg[a]) for y in (b, group.neg[b])
             if group.add[c][group.neg[group.add[x][y]]] in common]
    require(len(signs) == 1, "index-three quotient coordinates")
    a, b = signs[0]
    directions = (a, b, c)
    colouring = {e: colour for colour, s in enumerate(directions)
                 for e in group.edges((s,))}
    specs = ((0, 0, 0, 1), (0, 2, 0, 2), (2, 1, 1, 2))
    for px, py, i, j in specs:
        origin = 0
        for s in (a,) * px + (b,) * py:
            origin = group.add[origin][s]
        v = group.add[origin][directions[i]]
        w = group.add[origin][directions[j]]
        z = group.add[v][directions[j]]
        for e, old, new in ((edge(origin, v), i, j), (edge(w, z), i, j),
                            (edge(origin, w), j, i), (edge(v, z), j, i)):
            require(colouring[e] == old, "square uses a previously recoloured edge")
            colouring[e] = new
    edges = sorted(colouring)
    check_decomposition(group.n, cayley_edge_set(group, moves), edges, [colouring[e] for e in edges])


def check_odd_index_switches(group, a, b, c, h):
    """Alternate b and c squares along the two a-cycles."""
    zero_side = [0]
    x = a
    while x:
        zero_side.append(x)
        x = group.add[x][a]
    q = len(zero_side)
    coordinates = {x: k for k, x in enumerate(zero_side)}
    require(2 * q == group.n and h >= 3 and h % 2 == 1 and q % h == 0,
            "index-two switching hypotheses")
    shifts = [(s, coordinates[group.add[s][group.neg[b]]]) for s in (c, group.neg[c])]
    choices = [s for s, shift in shifts if shift % h == 0 and min(shift, q - shift) >= 2*h]
    require(bool(choices), "no separated odd-sheet blocks")
    c = choices[0]
    directions = (a, b, c)
    colouring = {e: j for j, s in enumerate(directions) for e in group.edges((s,))}
    for t in range(2*h - 1):
        j = 1 + t % 2
        d = directions[j]
        x, y = zero_side[t:t + 2]
        z, w = group.add[y][d], group.add[x][d]
        for side, old, new in ((edge(x, y), 0, j), (edge(w, z), 0, j),
                               (edge(x, w), j, 0), (edge(y, z), j, 0)):
            require(colouring[side] == old, "odd-index square edge collision")
            colouring[side] = new
    edges = sorted(colouring)
    check_decomposition(group.n, cayley_edge_set(group, directions), edges,
                        [colouring[e] for e in edges])


def check_nested_switches(group, a, b, c, h):
    """Indices (2,h,2h). Join all small intervals to the final large interval."""
    q = group.n // 2
    even = [0]
    for _ in range(1, q):
        even.append(group.add[even[-1]][a])
    require(len(set(even)) == q and group.add[even[-1]][a] == 0, "even sheet")
    d = even.index(c)
    if 2 * d > q:
        c, d = group.neg[c], q - d
    require(h >= 3 and h % 2 == 1 and 0 < d <= q // 2
            and d % h == 0 and q // h >= 7, "nested index hypotheses")
    directions = (a, b, c)
    colouring = {e: j for j, s in enumerate(directions) for e in group.edges((s,))}
    squares = []
    reserved = set()

    def sides(x, i, j):
        y, w = group.add[x][directions[i]], group.add[x][directions[j]]
        z = group.add[y][directions[j]]
        return ((edge(x, y), i, j), (edge(w, z), i, j),
                (edge(x, w), j, i), (edge(y, z), j, i))

    for i in range(h - 1):
        u = 2*i + 1
        c_origin = (u - d) % q if u < h else u
        for pos, other in ((2*i, 1), (c_origin, 2)):
            square = sides(even[pos], 0, other)
            require(all(e not in reserved for e, _, _ in square), "initial square collision")
            squares.append(square)
            reserved.update(e for e, _, _ in square)
    for layer in range(h):
        for x in even[layer::h]:
            square = sides(x, 1, 2)
            if all(e not in reserved for e, _, _ in square):
                squares.append(square)
                reserved.update(e for e, _, _ in square)
                break
        else:
            raise RuntimeError("no available b,c square in layer")
    for square in squares:
        for e, old, new in square:
            require(colouring[e] == old, "nested square edge colour")
            colouring[e] = new
    edges = sorted(colouring)
    check_decomposition(group.n, cayley_edge_set(group, directions), edges,
                        [colouring[e] for e in edges])


def check_odd_double_cover(group, moves, edges, colours):
    n = group.n
    extended, lifted = [], []
    for (x, y), colour in zip(edges, colours):
        extended.extend((edge(x, n + y), edge(y, n + x)))
        lifted.extend((colour, colour))
    directed = set(moves).union(group.neg[s] for s in moves)
    expected = {(x, n + group.add[x][s]) for x in range(n) for s in directed}
    check_decomposition(2 * n, expected, extended, lifted)


def verify_index_two_arithmetic():
    residual = Counter()
    for n in range(8, 501, 2):
        possible = [d for d in range(1, n // 3 + 1) if n % d == 0]
        for b, c in itertools.combinations_with_replacement(possible, 2):
            h = math.gcd(b, c)
            if math.gcd(h, 2) != 1 or elementary_circulant_result(n, (2, b, c)):
                continue
            require(h >= 3 and b == h and c in (h, 2 * h),
                    "unexpected residual cyclic index pattern")
            residual[c // h] += 1
    require(set(residual) == {1, 2}, "missing index pattern in arithmetic test")
    print("Index-two divisor patterns through order 500:", sum(residual.values()),
          "residual patterns, all classified")


class CyclicSwitches:
    def __init__(self, n, moves):
        self.n = n
        self.moves = moves
        self.reserved = set()
        self.squares = []

    def take(self, x, i, k):
        n, moves = self.n, self.moves
        y, w = (x + moves[i]) % n, (x + moves[k]) % n
        z = (y + moves[k]) % n
        square = ((edge(x, y), i, k), (edge(w, z), i, k),
                  (edge(x, w), k, i), (edge(y, z), k, i))
        if any(side in self.reserved for side, _, _ in square):
            return False
        require(len({side for side, _, _ in square}) == 4, "degenerate cyclic square")
        self.reserved.update(side for side, _, _ in square)
        self.squares.append(square)
        return True

    def finish(self):
        n, moves = self.n, self.moves
        colouring = {edge(x, (x + s) % n): i for i, s in enumerate(moves) for x in range(n)}
        for square in self.squares:
            for side, old, new in square:
                require(colouring[side] == old, "cyclic recolouring collision")
                colouring[side] = new
        edges = sorted(colouring)
        expected = {edge(x, (x - s) % n) for s in moves for x in range(n)}
        check_decomposition(n, expected, edges, [colouring[side] for side in edges])


def check_index_three_circulant(n, a, b, c):
    """Construct and replay all three residual index-three patterns."""
    h, j = math.gcd(n, b), math.gcd(n, c)
    require(math.gcd(n, a) == 3 and h <= j, "index-three input order")
    nested = j == 2 * h
    exceptional = (h, j) == (4, 6)
    require(exceptional or (h >= 4 and (h == j or nested) and h % 3),
            "unclassified index-three input")
    if exceptional:
        if a % 4 != 1:
            a = -a
        if b % 3 != 1:
            b = -b
    elif (c - b) % 3:
        c = -c
    moves = (a, b, c)
    switches = CyclicSwitches(n, moves)
    take = switches.take
    if exceptional:
        require(n >= 36, "order below exceptional construction threshold")
        for x in (0, 1):
            require(take(x, 0, 1), "exceptional initial square collision")
        for residue in (0, 1):
            require(any(take(z, 1, 2) for z in range(residue, n, 6)),
                    "no exceptional b,c square")
        for residue in (0, 1, 2):
            require(any(take(z, 0, 2) for z in range(residue, n, 3)),
                    "no exceptional a,c square")
    else:
        require(n // 3 >= 2 * h, "short three-sheet ring")
        cuts = sorted(i if i % 2 == 0 else h + i for i in range(h - 1))
        for t in cuts:
            require(take((t * a) % n, 0, 1), "three-sheet first cut")
            require(take((b + (t + 1) * a) % n, 0, 2), "three-sheet second cut")
        if nested:
            require(n // h >= 9, "short nested three-sheet fibre")
            for residue in range(h):
                require(any(take(z, 1, 2) for z in range(residue, n, h)),
                        "no nested three-sheet b,c square")
    switches.finish()


def verify_index_three_circulants():
    patterns, replays = Counter(), Counter()
    for n in range(12, 501, 6):
        divisors = [d for d in range(3, n // 3 + 1) if n % d == 0]
        for h, j in itertools.combinations_with_replacement(divisors, 2):
            if math.gcd(3, math.gcd(h, j)) != 1 or elementary_circulant_result(n, (3, h, j)):
                continue
            if (h, j) == (4, 6):
                key = "exceptional"
            else:
                require(h >= 4 and h % 3 and j in (h, 2*h), "index-three divisor pattern")
                key = "equal" if h == j else "nested"
            patterns[key] += 1
            if n > 96:
                continue
            choices = [[s for s in range(1, (n + 1) // 2) if math.gcd(n, s) == d]
                       for d in (3, h, j)]
            for a, b, c in itertools.product(*choices):
                if h == j and b >= c:
                    continue
                if (key == "exceptional" and n < 36) or (key != "exceptional" and n // h <= 16):
                    continue
                check_index_three_circulant(n, a, b, c)
                replays[key] += 1
    for n in (120, 240, 420, 660, 1260):
        check_index_three_circulant(n, 3, 4, 6)
        replays["exceptional"] += 1
    for h in (4, 5, 7, 8, 11, 16, 25, 31):
        for ell in (8, 10):
            n = 3 * h * ell
            check_index_three_circulant(n, 3, h, 7 * h)
            check_index_three_circulant(n, 3, h, 2*h)
            replays["equal"] += 1
            replays["nested"] += 1
    require(set(patterns) == set(replays) == {"equal", "nested", "exceptional"},
            "missing index-three cases")
    print("Index-three divisor patterns through order 500:", sum(patterns.values()),
          "residual patterns; exact construction replays", sorted(replays.items()))


def check_four_sheet_circulant(n, a, b, c):
    h = math.gcd(n, b)
    length = n // h
    require(h >= 5 and h % 2 == 1 and math.gcd(n, a) == 4
            and math.gcd(n, c) == 2 * h and length % 4 == 0 and length >= 8,
            "four-sheet hypotheses")
    b_inverse = pow(b // h, -1, length)
    shift = ((c // h) * b_inverse) % length
    delta = min(shift, length - shift)
    c = (-delta * b) % n
    sheet_unit = pow(b, -1, 4)
    switches = CyclicSwitches(n, (a, b, c))
    cuts = [[] for _ in range(h)]

    def record_b_cut(x):
        for origin in (x, (x + a) % n):
            residue = origin % h
            position = ((origin - residue) // h) * b_inverse % length
            cuts[residue].append(position)

    for i in range(h - 1):
        t = 2 * i
        x = (t * a) % n
        require(switches.take(x, 0, 1), "four-sheet first cut")
        record_b_cut(x)
        require(switches.take((b + (t + 1)*a) % n, 0, 2), "four-sheet second cut")
    missing = (2 * (h - 1)) % h
    for k in range(length // 4):
        x = (2*b + (missing + k*h)*a) % n
        if switches.take(x, 0, 1):
            record_b_cut(x)
            break
    else:
        raise RuntimeError("no cut attaching the fourth sheet")

    for residue, positions in enumerate(cuts):
        require(len(positions) == 2, "expected two b cuts in each coset")
        first, last = positions
        gap = (last - first) % length
        if 2 * gap < length:
            first, gap = last, length - gap
        for k in range(first + delta + 1, first + gap):
            x = (residue + k*b) % n
            if (x * sheet_unit) % 4 in (2, 3) and switches.take(x, 1, 2):
                break
        else:
            raise RuntimeError("no available interior pair in a long b interval")
    switches.finish()


def verify_all_circulant_reduction():
    arithmetic, replays = 0, 0
    for n in range(12, 1025, 2):
        divisors = [d for d in range(4, n // 3 + 1) if n % d == 0]
        for ds in itertools.combinations_with_replacement(divisors, 3):
            if math.gcd(math.gcd(ds[0], ds[1]), ds[2]) != 1 or elementary_circulant_result(n, ds):
                continue
            a, h, j = ds
            require(a == 4 and h >= 5 and h % 2 and j == 2*h, "unclassified cyclic gcd triple")
            arithmetic += 1
            if n > 144:
                continue
            choices = [[s for s in range(1, (n + 1) // 2) if math.gcd(n, s) == d]
                       for d in ds]
            for steps in itertools.product(*choices):
                check_four_sheet_circulant(n, *steps)
                replays += 1
    for h in (5, 7, 9, 11, 17, 25):
        for width in (2, 3, 4, 5, 6, 7, 8, 10, 12):
            n = 4 * h * width
            for step in range(1, 2 * width):
                if math.gcd(step, 2 * width) == 1:
                    check_four_sheet_circulant(n, 4, h, 2*h*step)
                    replays += 1
    print("All indices at least four: divisor classification through order 1024,",
          arithmetic, "residual patterns;", replays, "four-sheet construction replays")


def check_three_abelian_sheets(group, a, b, c, h, nested):
    n, add = group.n, group.add
    ring = [0]
    while add[ring[-1]][a] != 0:
        ring.append(add[ring[-1]][a])
    first = set(ring)
    require(len(ring)*3 == n and len(ring) >= 2*h and b not in first and c not in first,
            "abelian three-sheet input")
    if add[c][group.neg[b]] not in first:
        c = group.neg[c]
    require(add[c][group.neg[b]] in first, "sheet orientation")
    moves = (a, b, c)
    colouring = {e: i for i, s in enumerate(moves) for e in group.edges((s,))}
    reserved = set()

    def take(x, i, j):
        y, w = add[x][moves[i]], add[x][moves[j]]
        z = add[y][moves[j]]
        square = ((edge(x, y), i, j), (edge(w, z), i, j),
                  (edge(x, w), j, i), (edge(y, z), j, i))
        if any(e in reserved for e, _, _ in square):
            return False
        for e, old, new in square:
            require(colouring[e] == old, "abelian three-sheet edge colour")
            colouring[e] = new
            reserved.add(e)
        return True

    for i in range(h - 1):
        t = i if i % 2 == 0 else i + h
        require(take(ring[t], 0, 1) and take(add[b][ring[t + 1]], 0, 2),
                "abelian three-sheet initial cuts")
    if nested:
        H = sorted(subgroup(group, (b,)))
        require(c in H and len(H) > 16, "abelian nested fibre")
        for j in range(h):
            require(any(take(add[ring[j]][x], 1, 2) for x in H), "abelian nested square")
    edges = sorted(colouring)
    check_decomposition(n, cayley_edge_set(group, moves), edges, [colouring[e] for e in edges])


def verify_abelian_three_sheets():
    replays = Counter()
    for q in (3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 36, 54, 90):
        group = Group((3, q))
        outside = [s for s in group.pairs if s % 3 != 0]
        cyclic = {s: subgroup(group, (s,)) for s in outside}
        local = Counter()
        for b, c in itertools.combinations(outside, 2):
            if len(cyclic[b]) < len(cyclic[c]):
                b, c = c, b
            size = len(cyclic[b])
            if size == len(cyclic[c]) and size >= 6:
                key = "same subgroup" if cyclic[b] == cyclic[c] else "distinct equal orders"
            elif size == 2*len(cyclic[c]) and cyclic[c] <= cyclic[b] and size > 16:
                key = "nested"
            else:
                continue
            if q > 24 and local[key] >= 12:
                continue
            check_three_abelian_sheets(group, 3, b, c, group.n // size, key == "nested")
            local[key] += 1
        replays.update(local)
    require(set(replays) == {"same subgroup", "distinct equal orders", "nested"},
            "missing noncyclic three-sheet examples")
    print("Three-sheet constructions on noncyclic groups:", sorted(replays.items()))


def coset_order(group, H, x):
    cur = 0
    for step in range(1, group.n + 1):
        cur = group.add[cur][x]
        if cur in H:
            return step
    raise RuntimeError("coset order failed to close")


def verify_census():
    reader = CertificateReader(CENSUS_DATA)
    reps, labels, index_types = Counter(), Counter(), Counter()
    spectra = {}
    group_count = 0
    switch_replays = 0
    odd_index_replays = 0
    nested_replays = 0
    double_covers = 0
    quotient_checks = 0
    cor12_checks = 0
    for group, entries in census_groups(64):
        group_count += 1
        local = Counter()
        cyclic = {s: frozenset(subgroup(group, (s,))) for s in group.pairs}
        index_three = {s: H for s, H in cyclic.items() if 3 * len(H) == group.n}
        for moves, copies in entries:
            k = sum(x == group.neg[x] for x in moves)
            edges = group.edges(moves)
            require(group.connected(moves), "disconnected representative")
            colours = reader.read(3 * group.n)
            check_decomposition(group.n, cayley_edge_set(group, moves), edges, colours)
            if group.n % 2:
                check_odd_double_cover(group, moves, edges, colours)
                double_covers += 1
            reps[k] += 1
            local[k] += copies
            if k == 0 and len(group.moduli) == 1:
                indices = [math.gcd(group.n, s) for s in moves]
                if 2 in indices:
                    ix = indices.index(2)
                    b, c = moves[:ix] + moves[ix + 1:]
                    h = math.gcd(b, group.n)
                    if h >= 3 and h % 2 and math.gcd(c, group.n) == h:
                        check_odd_index_switches(group, moves[ix], b, c, h)
                        odd_index_replays += 1
                    odd_step, even_step = sorted((b, c), key=lambda t: math.gcd(group.n, t))
                    h = math.gcd(group.n, odd_step)
                    if h >= 3 and h % 2 and math.gcd(group.n, even_step) == 2*h:
                        a = moves[ix]
                        if group.n // (2*h) >= 7:
                            check_nested_switches(group, a, odd_step, even_step, h)
                            nested_replays += 1
            if k == 0 and all(s in index_three for s in moves):
                if len({index_three[s] for s in moves}) == 3:
                    check_three_switches(group, moves)
                    switch_replays += 1
            if k == 0 and all(any(group.add[u][u] in cyclic[s] for u in moves if u != s)
                              for s in moves):
                require(any(group.n // len(cyclic[s]) in (1, 2, 4) for s in moves),
                        "missing cyclic subgroup of index at most four")
                quotient_checks += 1
            if k == 0 and group.n % 2 == 0 and len(group.moduli) > 1:
                covered_w14 = any(
                    group.n // len(cyclic[s]) >= 4
                    and all(group.add[u][u] not in cyclic[s] for u in moves if u != s)
                    for s in moves
                )
                covered_p10 = any(
                    group.n // len(cyclic[s]) == 3
                    and all(u not in cyclic[s] for u in moves if u != s)
                    for s in moves
                )
                if not covered_w14 and not covered_p10:
                    ok_cor12 = False
                    for s in moves:
                        H = cyclic[s]
                        idx = group.n // len(H)
                        if idx not in (2, 4):
                            continue
                        others = [u for u in moves if u != s]
                        ords = sorted(coset_order(group, H, u) for u in others)
                        if idx == 2:
                            ok_cor12 = True
                            break
                        if ords == [2, 4]:
                            ok_cor12 = True
                            break
                        if ords == [2, 2] and group.add[others[0]][group.neg[others[1]]] not in H:
                            ok_cor12 = True
                            break
                    require(ok_cor12, "Corollary 12 quotient structure failed")
                    cor12_checks += 1
            if k == 2:
                index_types[check_two_involutions(group, moves)] += 1
            if k == 6:
                signature = tuple(sorted(sum(1 if bin(v & s).count("1") % 2 == 0
                                             else -1 for s in moves)
                                         for v in range(group.n)))
                bucket = spectra.setdefault(group.n, set())
                require(signature not in bucket, "binary representatives are cospectral")
                bucket.add(signature)
        counts = independent_counts(group)
        require(all(local[k] == counts[k] for k in (0, 2, 4, 6)),
                "independent connection-set count disagrees in %s" % (group.moduli,))
        labels.update(local)
    reader.finish()
    require({n: len(v) for n, v in spectra.items()} == {8: 1, 16: 4, 32: 4, 64: 1},
            "binary isomorphism class counts")
    print("Orders 7..64:", group_count, "group types;", sum(reps.values()),
          "representatives;", sum(labels.values()), "connected connection sets")
    for k in (0, 2, 4, 6):
        print("  involutions", k, "representatives", reps[k], "connection sets", labels[k])
    print("Two-involution (index, generators outside H):", sorted(index_types.items()))
    for m in (27, 30, 42, 60, 78):
        group = Group((3, m))
        check_three_switches(group, (3, 4, 5))
    print("Three-square constructions:", switch_replays, "census representatives and 5 larger tests")
    for h in (3, 5, 7, 9, 13, 21, 31):
        for width in (4, 5, 7):
            group = Group((2 * h * width,))
            check_odd_index_switches(group, 2, h, 3 * h, h)
    print("Odd-index square constructions:", odd_index_replays,
          "census representatives and 21 additional choices")
    check_odd_index_switches(Group((222,)), 2, 3, 57, 3)
    for h in (3, 5, 7, 9, 13):
        for width in (7, 11, 13):
            group = Group((2*h*width,))
            for j in (1, 2, (width - 1) // 2):
                check_nested_switches(group, 2, 3*h, 2*j*h, h)
    print("Nested-index square constructions:", nested_replays,
          "census representatives and 45 additional choices")
    print("All-involution graph classes by rank 3,4,5,6: 1,4,4,1")
    print("Bipartite double covers of odd-order census representatives:", double_covers)
    print("Census triples satisfying every doubled-generator obstruction:", quotient_checks)
    print("Corollary 12 exact residual quotient checks (outside odd, cyclic, W14, Prop 10):", cor12_checks)


def bundle_graph(group, moves, t, m):
    """Cayley adjacency in the normal form x + r*c, computed in both signs."""
    width = group.n
    steps = set(moves).union(group.neg[s] for s in moves)
    result = set()
    for r in range(m):
        for x in range(width):
            v = r * width + x
            for s in steps:
                result.add(edge(v, r * width + group.add[x][s]))
            forward = (r + 1) * width + x if r < m - 1 else group.add[x][t]
            back = (r - 1) * width + x if r else (m - 1) * width + group.add[x][group.neg[t]]
            result.add(edge(v, forward))
            result.add(edge(v, back))
    return result


def unpack_layers(group, t, m, records, colours):
    w = group.n
    insides = [dict() for _ in range(m)]
    outgoing = [[-1] * w for _ in range(m)]
    for (a, b, seam), c in zip(records, colours):
        r, x = divmod(a, w)
        if seam:
            outgoing[r][x] = c
        else:
            insides[r][(x, b % w)] = c
    left = [outgoing[-1][group.add[x][group.neg[t]]] for x in range(w)]
    return insides, outgoing, left


def check_crossing_paths(width, inside, left, right):
    for colour in range(3):
        rows = [[] for _ in range(width)]
        for (x, y), c in inside.items():
            if c == colour:
                rows[x].append(y)
                rows[y].append(x)
        seen = set()
        for x in range(width):
            require(len(rows[x]) + (left[x] == colour) + (right[x] == colour) == 2,
                    "path boundary degree")
            if x in seen:
                continue
            queue = [x]
            seen.add(x)
            for v in queue:
                for y in rows[v]:
                    if y not in seen:
                        seen.add(y)
                        queue.append(y)
            require(sum(left[v] == colour for v in queue) == 1
                    and sum(right[v] == colour for v in queue) == 1,
                    "a component fails to cross the layer")


def check_expansion(group, moves, t, insides, outgoing, left, copies):
    rows = [insides[0]] * (1 + 2 * copies) + insides[1:]
    ports = [outgoing[0]] + [left, outgoing[0]] * copies + outgoing[1:]
    m, w = len(rows), group.n
    edges, colours = [], []
    for r, inside in enumerate(rows):
        for (x, y), colour in inside.items():
            edges.append((r * w + x, r * w + y))
            colours.append(colour)
        for x, colour in enumerate(ports[r]):
            y = (r + 1) * w + x if r < m - 1 else group.add[x][t]
            edges.append(edge(r * w + x, y))
            colours.append(colour)
    check_decomposition(w * m, bundle_graph(group, moves, t, m), edges, colours)


def verify_bundles():
    reader = CertificateReader(BUNDLE_DATA)
    fibres = set()
    count, long_replays = 0, 0
    for group, moves, t, m in bundle_cases(16):
        fibres.add((group.moduli, moves))
        rec = bundle_edges(group, moves, t, m)
        colours = reader.read(3 * group.n * m)
        check_decomposition(group.n * m, bundle_graph(group, moves, t, m),
                            [edge(a, b) for a, b, _ in rec], colours)
        insides, outgoing, left = unpack_layers(group, t, m, rec, colours)
        for r in range(m):
            check_crossing_paths(group.n, insides[r],
                                 outgoing[r - 1] if r else left, outgoing[r])
        for pairs in (1, 2):
            check_expansion(group, moves, t, insides, outgoing, left, pairs)
        if len(moves) == 4:
            check_expansion(group, moves, t, insides, outgoing, left, 47)
            long_replays += 1
        count += 1
    reader.finish()
    print("Quartic fibres of orders 5..16:", len(fibres), "representatives;", count,
          "transverse seeds;", 2 * count, "short expansions;", long_replays, "long expansions")


def check_jump_expansion(n, jumps, records, colours, increment):
    require(increment > 0 and all(increment % d == 0 for d in jumps), "jump period")
    edges, out = [], []
    for (a, b, j, crosses), c in zip(records, colours):
        if not crosses:
            edges.append((a, b))
            out.append(c)
            continue
        require(c == j, "wrong colour at the jump cut")
        d = jumps[j]
        route = [b] + list(range(n + a, n + increment, d)) + [a]
        require(b + d == n + a, "misindexed crossing edge")
        for x, y in zip(route, route[1:]):
            edges.append(edge(x, y))
            out.append(c)
    N = n + increment
    expected = {edge(x, (x + d) % N) for d in jumps for x in range(N)}
    check_decomposition(N, expected, edges, out, len(jumps))


def verify_jumps():
    reader = CertificateReader(JUMP_DATA)
    total_primitive = sum(
        1 for jumps in itertools.combinations(range(1, JUMP_BOUND + 1), 3)
        if math.gcd(math.gcd(jumps[0], jumps[1]), jumps[2]) == 1
    )
    triples = set()
    count = 0
    for jumps, n, p in jump_cases(JUMP_BOUND):
        if (jumps, n) in SHIFT_ONE_PERIOD:
            n += p
        rec = jump_edges(n, jumps)
        colours = reader.read(3 * n)
        expected = {edge(x, (x - d) % n) for d in jumps for x in range(n)}
        check_decomposition(n, expected, [(a, b) for a, b, _, _ in rec], colours)
        check_jump_expansion(n, jumps, rec, colours, p)
        triples.add(jumps)
        count += 1
    reader.finish()
    print("Circulants through jump", str(JUMP_BOUND) + ":", total_primitive,
          "primitive triples;", len(triples), "with surviving residues;", count,
          "residue seeds and one full-period expansion per seed")


def perm_sign(perm):
    n = len(perm)
    seen = [False] * n
    cycles = 0
    for i in range(n):
        if not seen[i]:
            cycles += 1
            x = i
            while not seen[x]:
                seen[x] = True
                x = perm[x]
    return -1 if (n - cycles) % 2 else 1


def verify_obstructions():
    for moduli in ((3, 4), (3, 4, 4)):
        g = Group(moduli)
        edges = cayley_edge_set(g, g.strides)
        neighbours = [set() for _ in range(g.n)]
        for x, y in edges:
            neighbours[x].add(y)
            neighbours[y].add(x)
        triangles = sum(1 for x, y in edges for z in neighbours[x] & neighbours[y] if y < z)
        require(triangles == g.n // 3 and 3 * triangles < len(edges)
                and len(edges) % 3 == 0, "prescribed triangle obstruction")
    # A quartic factor on each horizontal layer, and an order-four third direction.
    g = Group((4, 4, 4))
    require(len(subgroup(g, g.strides[:2])) == 16
            and len(subgroup(g, g.strides[2:])) == 4, "disconnected straight lifts")
    left = [0, 3, 5, 6]
    right = [1, 2, 4, 7]
    matchings = [p for p in itertools.permutations(right)
                 if all((x ^ y) in (1, 2, 4) for x, y in zip(left, p))]
    partitions = 0
    for triple in itertools.combinations(matchings, 3):
        if any(len({m[i] for m in triple}) < 3 for i in range(4)):
            continue
        partitions += 1
        lengths = []
        for m, p in itertools.combinations(triple, 2):
            i, visits = 0, set()
            while i not in visits:
                visits.add(i)
                i = m.index(p[i])
            lengths.append(len(visits))
        require(min(lengths) < 4, "unexpected Hamilton decomposition of doubled cube")
    require(partitions > 0, "missing cube matching partitions")
    # Concrete replays of Proposition 14(2) switch-parity invariant on Z_2^2 x Z_{2p}.
    for prime in (3, 5, 11):
        g = Group((2, 2, 2 * prime))
        a = 4 * 1
        b = 1 + 4 * 3
        c = 2 + 4 * 5
        moves = (a, b, c)
        require(g.connected(moves), "rank-3 residual example disconnected")
        chis = (
            lambda d: (d[0] + d[1]) % 2,
            lambda d: (d[0] + d[2]) % 2,
            lambda d: (d[1] + d[2]) % 2,
        )
        perms = []
        for i, s in enumerate(moves):
            for j, t in enumerate(moves):
                require(chis[i](g.digits[t]) == (0 if i == j else 1), "rank-3 character basis")
            perm = [g.add[x][s] if chis[i](g.digits[x]) == 0 else g.add[x][g.neg[s]]
                    for x in range(g.n)]
            require(perm_sign(perm) == 1, "initial cycle permutation sign")
            perms.append(perm)
        for i, j in itertools.combinations(range(3), 2):
            s, t = moves[i], moves[j]
            for x in range(g.n):
                u = x if chis[i](g.digits[x]) == 0 else g.add[x][t]
                v_pos = g.add[u][s]
                w_opp = g.add[v_pos][t]
                z_opp = g.add[u][t]
                require(perms[i][u] == v_pos and perms[i][w_opp] == z_opp,
                        "switch arcs not oppositely oriented")
                if x < 8:
                    swapped = list(perms[i])
                    swapped[u], swapped[w_opp] = z_opp, v_pos
                    require(perm_sign(swapped) == -1, "single switch sign flip")
    print("Prescribed-length counterexamples, disconnected lifts, doubled cube, and Z_2^2 x Z_{2p} switch parity checked")


def verify_extra():
    reader = CertificateReader(EXTRA_DATA)
    for moduli, moves in EXTRA_CASES:
        group = Group(moduli)
        require(group.connected(moves), "disconnected stress example")
        check_decomposition(group.n, cayley_edge_set(group, moves), group.edges(moves),
                            reader.read(3 * group.n))
    reader.finish()
    require(all(((n,), tuple(jumps)) in EXTRA_CASES for jumps, n in SHIFT_ONE_PERIOD),
            "missing exceptional-order certificate")
    print("Additional direct decompositions:", len(EXTRA_CASES))


def verify_fixed_jump_examples():
    specs = {3: ((2, 3, 9), 18), 4: ((2, 3, 9, 15), 90)}
    covered = {3: set(), 4: set()}
    for factors, n, packed in FIXED_JUMP_EXAMPLES:
        jumps, period = specs[factors]
        records = jump_edges(n, jumps)
        colours = []
        for _ in records:
            packed, c = divmod(packed, factors)
            colours.append(c)
        require(packed == 0 and n not in covered[factors], "fixed-jump certificate")
        covered[factors].add(n)
        expected = {edge(x, (x - d) % n) for x in range(n) for d in jumps}
        check_decomposition(n, expected, [(a, b) for a, b, _, _ in records], colours, factors)
        for increment in (period, 3 * period):
            check_jump_expansion(n, jumps, records, colours, increment)
    require(covered == {3: {24, 30, 36}, 4: set(range(36, 121, 6))},
            "missing fixed-jump residue")
    print("Fixed jumps: 3 sextic and 15 octic seeds, each replayed at two larger orders")


FIXED_JUMP_EXAMPLES = (
    (3, 24, 0xa67e842535d5b0f9bcf7ed0e8ab8),
    (3, 30, 0xc890cdbbf4dec3eeac8b3b57f0fcf0a7a14),
    (3, 36, 0x13445882cbd38a190741605914b0e068d23a3c60520),
    (4, 36, 0x111218e49254e063271b9bc353c764fa74be43a1c4ad9ef86f22f86f46f91bb41bd81bb4),
    (4, 42, 0x2111131b92852893e797478f61e580ed88b725bfe4c5be4c5b1ef1adb2f92c26f82c1ef15b061be41b1b),
    (4, 48, 0xc42361589816126a1b510e1b47603f236b17a38377b763a347c3e4c67d4d9fe0da2e46c92f92cb6db6f85be01be11bb1),
    (4, 54, 0x44215129a049e173e72b87077b987b0f4b892e24736e44e56f626c444dcd283739f87e8e5329f5ad8ecdaf86c86f46e0db341bc91bc6),
    (4, 60, 0x11182ce592671c17670faf27a10604b93c3d9b4ad272f099419e78fa45c859b21c8ec607250b6ef9729f835bf86f62f0adc6f06f1af45bd81be41bd8),
    (4, 66, 0x1111112492c96183e78f938787863785a36391bb13b13a7983621b970f437b5b21d98e618f4f4b9327648a93d1c37d2d0be5d0ef92f4aed2f92f92f91be41be41be4),
    (4, 72, 0x191111a01261a49b47870b67872347b72337876b939353939f672093269cb78637b3e7878093142c6ba593908e67472db8c7d9f0be4f47c4f92f26f26f86f86c86f85b631be41be4),
    (4, 78, 0x1d111168921b2c931093986f939f6783a079b31a358353a773613b90ac4987853fb747634b45c81b8607b786f627b6c1b396d3132607e31fa5cd387ec768e92f92e12f92e1ef92f91be41bb41bb4),
    (4, 84, 0x11211d349909e262978363875063906f62f0a3609f9363635b4b434b4a7393525393636b9393939392d31b931b8787878317c77bc7c38786978682878793e4da3e4ed36ced2ed2f62f92f92f52f91be41bd81be4),
    (4, 90, 0x1111d66386192d2f93a31b8097c89c4b947d60e4eced2b9366c122251c1f78ead70591f93f21eb272209bf1e320b66f5338549bf51b949e18d402daf2a1c46c67f25e3c3c6e4be4d93b4d62db2f52cb6f82ce6e45be41be41b6c),
    (4, 96, 0x211111189605219363a393a393a39f639b43635b6b4b43474b1b484b184bbb9bb7431b4b63274f63276353639063509f936390afa09f9f93974b43874b539780638494b780b787939393e4f93e8f93e4f92f92f92f52f92f92f61be41be41be4),
    (4, 102, 0x119141219078c29397d39387a7278687adad060d8f271b1ee31b0793b525219d8f1f4b852f858f963b7b847b8b8a37043a4f147271ef18d1a7889dc5813a6db1b2127394f7b3872785809da5b3918787e2c47e1c9f79f86f82cc6f86f1af92f91be41be41be4),
    (4, 108, 0x111dd121828a649393935064886d2f93a7e78707274be12b831707996b674380cb97e7db09cb8790e1e31b531b916a4bb075cb1ba74b131adb2b13811b1b11e31b53639361f3a3a3639397635343b3676213b395a393e1f87e1f8771f86f82de2c96f92f92db1be41be41be4),
    (4, 114, 0xd1111124924924909b909f9393939313931b93939393939b93a393939b93134b1b93631b936b1bd34b93274b12336b1763932763639263139237639373a3936f97a36363936367226327627063246f276f635b43234b275b93636393d4c93c6c6fc6f92f92f92f92f12f92f19be41be41be4),
    (4, 120, 0x21112338b6461691636b3b43191b690a35ca37274b712b1b613bc76f6bc313c6e4f3609529416cbcb9ca4f5ec6798cc67b1b901a04bd2d39ca36c5a4f3924b2de0f90de5c962384a463b79c19349dd32d1c8db4b8919c799ba43521e722fd39713dbd2f9324f93c6c9ae12f92c9ef92f92ed1bc41be41b36),
)


def verify_displayed_tex(tex_path):
    """Parse and independently verify all 37 hexadecimal certificates displayed in the TeX manuscript."""
    src = Path(tex_path).read_text(encoding="utf-8")

    def table_rows(marker):
        require(marker in src, "missing TeX table marker: " + marker)
        block = src.split(marker, 1)[1].split(r"\end{tabular}", 1)[0]
        return [line.split("&") for line in block.splitlines() if r"\hex{" in line]

    def ints(text):
        return tuple(int(tok) for tok in re.findall(r"\d+", text))

    def hex_val(text):
        chunks = re.findall(r"\\hex\{([0-9a-fA-F]+)\}", text)
        require(bool(chunks), "missing hexadecimal field in TeX table")
        return int("".join(chunks), 16)

    def unpack_ternary(packed, count):
        colours = []
        for _ in range(count):
            packed, c = divmod(packed, 3)
            colours.append(c)
        require(packed == 0, "excess ternary digits in displayed certificate")
        return colours

    # Table 2: 24 transverse four-involution certificates
    twists = {(1, 2, 3, 4): (0, 1, 4, 5),
              (1, 2, 4, 7): (0, 1, 3),
              (1, 2, 4, 8): (0, 1, 3, 7, 15)}
    want2 = {(U, t, m) for U, ts in twists.items() for t in ts
             for m in ((3, 4) if t == 0 else (2, 3))}
    seen2 = []
    for us, ts, ms, even_field, odd_field in table_rows(r"\label{tab:fourinv}"):
        U, t = ints(us), ints(ts)[0]
        w = 1 << max(U).bit_length()
        for m, field in ((ints(ms)[0], even_field), (3, odd_field)):
            edges_set = {edge(layer * w + x, layer * w + (x ^ s))
                         for layer in range(m) for x in range(w) for s in U}
            for layer in range(m):
                for x in range(w):
                    y = (layer + 1) * w + x if layer + 1 < m else (x ^ t)
                    edges_set.add(edge(layer * w + x, y))
            edges = sorted(edges_set)
            colours = unpack_ternary(hex_val(field), 3 * w * m)
            check_decomposition(w * m, edges_set, edges, colours)
            col_map = dict(zip(edges, colours))
            inside = {(x, y): c for (x, y), c in col_map.items() if x < w and y < w}
            left = [col_map[edge(x, (m - 1) * w + (x ^ t))] for x in range(w)]
            right = [col_map[edge(x, w + x)] for x in range(w)]
            check_crossing_paths(w, inside, left, right)
            seen2.append((U, t, m))
    require(len(seen2) == 24 and set(seen2) == want2, "displayed Table 2 coverage")

    # Table 3: 10 six-involution certificates
    seen3 = set()
    for rs, us, _, field in table_rows(r"\label{tab:sixinv}"):
        rank, U = ints(rs)[0], ints(us)
        n = 1 << rank
        require((rank, U) not in seen3, "duplicate Table 3 row")
        seen3.add((rank, U))
        edges_set = {edge(x, x ^ s) for x in range(n) for s in U}
        edges = sorted(edges_set)
        colours = unpack_ternary(hex_val(field), 3 * n)
        check_decomposition(n, edges_set, edges, colours)
    require(Counter(r for r, _ in seen3) == {3: 1, 4: 4, 5: 4, 6: 1}, "displayed Table 3 coverage")

    # Section 5: 3 cut-compatible certificates for D = (2, 3, 9)
    orders = []
    D = (2, 3, 9)
    for ns, field in table_rows("Cut-compatible ternary certificate (hexadecimal)"):
        n = ints(ns)[0]
        records = jump_edges(n, D)
        edges = [(a, b) for a, b, _, _ in records]
        expected = {edge(x, (x + d) % n) for x in range(n) for d in D}
        colours = unpack_ternary(hex_val(field), 3 * n)
        check_decomposition(n, expected, edges, colours)
        check_jump_expansion(n, D, records, colours, 18)
        orders.append(n)
    require(sorted(orders) == [24, 30, 36], "displayed cut-seed coverage")
    print("Displayed TeX certificates verified directly from manuscript: 24 transverse, 10 binary, 3 cut-compatible (37 total)")


def main():
    tex_arg = None
    if len(sys.argv) == 3 and sys.argv[1] == "--tex":
        tex_arg = Path(sys.argv[2])
    elif len(sys.argv) != 1:
        raise RuntimeError("usage: verify_baseline.py [--tex MANUSCRIPT.tex]")
    else:
        sibling = Path(__file__).resolve().parent.parent / "alspach_six_regular_abelian_cayley.tex"
        if sibling.is_file():
            tex_arg = sibling
    verify_census()
    verify_index_two_arithmetic()
    verify_index_three_circulants()
    verify_all_circulant_reduction()
    verify_abelian_three_sheets()
    verify_bundles()
    verify_jumps()
    verify_extra()
    verify_fixed_jump_examples()
    verify_obstructions()
    if tex_arg is not None:
        verify_displayed_tex(tex_arg)
    print("PASS")
# Embedded witnesses in the enumeration order defined above.

JUMP_BOUND = 20
SHIFT_ONE_PERIOD = (((7, 14, 16), 42), ((8, 9, 16), 48), ((8, 15, 16), 48), ((9, 16, 18), 54), ((9, 18, 20), 54))
EXTRA_CASES = (
    ((42,), (7, 14, 16)),
    ((48,), (8, 9, 16)),
    ((48,), (8, 15, 16)),
    ((54,), (9, 16, 18)),
    ((54,), (9, 18, 20)),
    ((222,), (2, 3, 57)),
    ((22, 22), (1, 11, 22, 253)),
    ((2, 122), (1, 2, 14, 122)),
)

CENSUS_DATA = (
    b"c-m~Y>t7OR9{(+vS!p5}qD>wEwG9;za7*w22$-junGEsJh{#dPMrEeGw;d0YCLki<=8>%3##0Ic9>7{f0S`^6NY<ocj$m5T)a?ET"
    b"_x$cBzbE&T>*4i!UEkOD^ZvZA7-9|%FgKma_sg!EK8q_z2W98{e@DP__eYj@ToQcP?TejprO3VM!W+9ccVsgLhh|iiwsa-W<Ckq?"
    b"?gtMCk<8OC^AC;#Xc1o~TxE56?F+>*I)~5;N}wkxx;nf}v`gtpyXgRGtu(bZKm@d7(AmsPJ7Bv8-Fb1C0@##mMQgPVFST{lO<nT`"
    b"+JuEFlNA9#9^^v<TU&sVbnd8#rU!^dmYxyYhvPe><hYnUOo}YcAxaw4ldZ9$yoc<^WW^5M7|hF&09c;+sdL=yI6zKX1;^~&x$F~A"
    b"zrAVSyaV&)d0dn5$^(WMDHYzr*4K)Fwh=55A?>RM6cckAkN0Um&YEW02s_u#D3P=lBKkpb2(x@xZ24GsIqlsEd+pAw9ZJ4cP*CS="
    b"zBB#xC$lL(W@o3ciOVy`vhorS+lN$GDX!T@dR|b0D`n(@VtSUXP(ID~{a#edN9ZVh)&lBM!F&-dFdgr{UV`w^cEMUXj%572Pqoex"
    b"Vz<my36E;25{_s3=se$-UM4WI7`nIDpv)<FO?$3I3xsYP5`_5{Im`e-6nWezQ0$q-(EocMYR71FoM>$lo{$78Ev_d=)4Pt(?qJT~"
    b"+1^F=&~htfWb~CxEC6LE2%%DIrA`j2ABo+$JU>9rIWApYOy1PEiuQeqH=5__(KER7P_yBB%*F9l-x^=%_NJlKcbru1tDBpdMjzDj"
    b"{J~o4mJ7VBxVUs=j!I1Ja4zMuAoylPf_*o7VlQCt9j=>n?B?(bkV<MD@NjOwh5M8@s~SVkZI3<;*p_psa0z3XbPO@ShP1;ki}k^H"
    b"2siF}X8t{_&;NbVKGHlD4K;M+2jXfNGQD>E<Yiy(fFV%jyj0>iO5(20`D`G$pa7bq#qY&1ykN~2<H>0y=DmAt@`W->M@kZR&TaYX"
    b"J8Km*{9_?1bdVWLhoLrBCW0C%;7G}MluPY1n$=QK*xPxFcvM1g2?(!_$i~kCHR*dq@*+NA=m#%U+nj8;)@neH0;tGlneTrhQ+{3p"
    b"==`(5(YaDdrxAePhE@JO<f%JC00gIZD~NN<3{E-Fxz+=>>Ii=9jtlU_@E$8ehA^qqPzcLtW5#JVDd)(f_<-~&6uUT!iN_`}Gje$J"
    b"8CU0DEucWP$6pN=m!o<2l32qGsGU)d=B5j4ISWOI;dd7iMc8949A}n5K}2HBCeQ}_;dSOQSyUS%D5K)~PAO<K%SAuSJ$T$A3`Euo"
    b"B*71zXQ_T@yPXw98y5x9qBHalw$pACizV-yQTtM8DiiZr8$=Drd7~UBq)7NBZ=(uYS_|Wrl_SN!f+fmUQm3}@BK|~Ha8}(8J-%+H"
    b"u_LM5H5@(Ok}bL*PYdNxW6WxUn2ewV?mz-9L^gII=4?5rc-Q|xzXXZ72c*>rd~x^t&F9;sKyl(6=f7_MnEJL+Z_4zhOFa{3WU0jf"
    b"UKeOMENH%t-01->RxItuoK~*B!8pBKxEaU!De|1D66Ir5E(~<r`i|qJU_j3HOfQyip@pTBj<UuB(_3K)ux`;uUxAdY4}VoN$ZY&="
    b"3~M}5P}An8bIVWkMw%`7hP5*%Y{y;_1h{iEhs>0h@sn7W*fOQolUiyG(h%8VMZ10G)n1|a)f^Qu29v|UGSZ{U9-&MzwDg&L@%hWb"
    b"A(MqSG^#U2Z5$i>{aQgpOvSLV-QE6co&>WzZLN-}v+lz4W#E&V91UkYUyog`LV0*Q!O6RZn3&n6Q81Bit&*m)93-|4#?Z*?hfP_e"
    b"pM!+TgJybi-2D@iNF0SNc_FEvO9j<H7qiEv?1V$qcHQHQlQH0>PvmMn=KdQh5|xNi6oa4U@cp(sO+%a?MwVpxTZ9MOPUB?FRdetv"
    b"!;?oPok=%3N5Bkp$q%%SIn7-ld%+blzj;%Jx#Yqima;v!IyQ$xi&RxlJO26aS27<N=8Ze@eru%nFD(U)xP+O8k3j?RF<tACgE=s$"
    b";AL}maBll@`1H&{<5Qm>Pq)un6P}3cYI<4L$@9siop{+o<kGbGDn8Ol8++4|s@OlL!5IPqb|wt7P&(oD{V(dHa^ZvJEYG>J_vp%E"
    b"9fF#)FxhD7zC|}0VHy|wM2|qUT)TQhgh;TmY7d9?21VF^zByLkxre$cW5iT!CpiDixJn(m$t*|G)WQ;EcQ%_c{WX4PS>l%FUG0M|"
    b"?fD(R0^{(l-~H!=K>7w>q9A?wHS#?gL^_kOIUAy^$H|spU<NehI{03oOuvxl^qF12AX*^78NLVd4)0mXy*r@0)Tbm_68U)LpeeH_"
    b"G`PbC=Cgoy^%^hVG$)rBM|1pK@fl*vTt_fD`TO@k%1-dsgNv00@_e=F_+npjUBi{fF>(qQ4bs#o)S*xQatt#{S0B^)a}$e?Z`9Zm"
    b"W6eNf3vGlR43^WAq_2H)U~Jed{Sex8>Tj)3Xu`z13H~WIm#+P12%eTF!DjKp9{hXhmm|D!cmj-TDxh##pZzeoaJGM2zmKl;;f{aK"
    b"Oy6Edzb*d+V(I>AQJzLcMaUqY**L2|uG1e}yxyc(G`@zMDxUiBr|WmubWd6p(IL8c_oo}`%vzZ~ShC`U%(%vt1b2o^rrU%nuK<;B"
    b"uccpN<6SJ>&;Zmp4*X8*!?7|)w@u=;Uz-?i+I4)rdTQ))sn_7OCnfqrf+e%0hr{)9ve2K-ty5ajX>ePo7jk{x+^!vVWe!njSU|`2"
    b"tSH6N{*$9dPlkKJ+xmkAfeQ*$@w80{=y}ugAUk0&(k({DoCc!6?762gwmIybWIYyOm|2dq!zFvK{~eI~H?KLWN6%y!@g0OlNggn+"
    b"I<1Ac6F-3Y(11n&1e7)Pkk2{Gr+J~W8>otki>uzIQ6`_MP&7b&KYa#YmlK1pK0RIuR2x&$L6VY5Tmq{34}f~_-3+_Z)2Q#RuRiN#"
    b"Ef1`b8X;k}1BQqT<n5#+7+a&*<|aR9hgXiZS%;G8QPi+TYCKkxknN`??Ga1&hJTpJAta70OM^44wc^)h%(zTjZD&}%;P)!zASQ|G"
    b"imzB~=a^!K&?|^gOekp?${f!sjjtl@bI{s_z~v}Q*PfZm5_4h9GdFcd4qC5IZ;V7j!NjG;er_YQUH|xh4PWHYnxsjLtXulI{}EVD"
    b"oTQY3)3X|KCW?dZ{{q6}F#VHBV-CT&%zKycfm;Rw0ny>l{y})jL~zsM=hqvBd0h~5ZF#T_Rw*M2h<Eb|Tgq4A460;jHi+__=Y#j0"
    b"qw^@GH*|?pTbxMECiM(6fr3ThqFp>Z?VCezO^<qGd1;9X2P-6DcuaeR?3)sdcB!=5o@Ka3yX){0D$Og^pU$~o31xF%U-q&l3?3GC"
    b"{K6?>e$2d1JBpZ%H8?I7Ka46L5ZSCpg-R9K5%sxFHw3m_g?ejuCZ{c!=S2r$tS#2IchAUyu^R2<Ww>q(m%Z>_ZXR23A4@>MGuML*"
    b"-vII1)ky`j3Btfya@X1la8%XXT1eN$XJ9Cf@~ghQ<%gSaU)g7Av)YZm1vJ2Hb02+F)3Zm@RnD5DHb`hp`+q6KmuOb+jU4aBjx-W9"
    b"5>8&pGExe=d=-PaFN+^jJSTn$tOu8RVZhkHVR_#i3}4B%L4dfG#mXVqX;CS1r{6YsM7s6O!ZVYskk@N60pwn-br1KyCS)3})4&ag"
    b"f@1-xV`9p5^}`#eRY?8vQISGVN-?|72T)(3{}c!}B=;=h<#-+?TUY*;?_JCm@<??PRmb$@6-|Z5;-o(f?9MmUJNaJ>^*jNj44cGf"
    b"Uw8=HyQKMm=3_CQx_sK_xt|E{ds6%vz5!@x$;Vs7$>EJR=dWXdv_Qd~V|P-x1>hg`W9FlBinaKaRcetWHO=Lzk4Y<Tt+O_rX7M26"
    b"`JTf&1&$}yWfKG2vkyVzm?PLi4==G=!%E2ytoeP(S4G+0d=<bCn&!M5N?HNL!RmOJ#56nJcbJb}_Yr5|(|IB;tijB9NYVk-wFOvN"
    b"SPi5tdSdtSecxe6)PcE@=)gc;KdXftAt6LDRQ~CymyqGMfLQOq0=9o^DB-mk_KPL>A6}t>?C@;dGhGciAA54$*EJ*SjjvvvkAD?r"
    b"wU!>Cm+3BZ;2d>HikU5!dF{#TvU0A;iv4%OU3=q4Gi@P+mx|4zxpdpj-=7@SW{4NUP5SDTf!K`gI$&|+x@m7G+5tB+az_k+MjT<5"
    b"FF_RLOkqUR#Xv48$5hEMvItPPZr5;hU^;DQ&+{#9<WWaa%7r6_<eI1)vdXx>R@`@@{ODjTgp1jbN{J*%<1pT*waJ(Sr!Kue!Tzfj"
    b"mvbzDnq=eZjq8_uOIJ{`BfR<rRQ7ef+OqVxG&>cD1<ih}gIKz4F>6(RAG|9?i};GO<FiD*+1Z;1#44<V=ZuvyNJh#MUvjLrE!I}H"
    b"^j3Spq1HbO^p=;gzsrhk)Qg^wU<9o1U@RzUymO``vE-*5T`PbajQ6J#-?6Mvc2D)yW0S$XN~;DOh%lXqiEH%5<`e3NEwa`}U$HUB"
    b";$zst3Y6V-y#5m-7~i;eRE25PnuDHq;cBPmPjns4G#U3$4q9wCJ1FJ5*kkOn9{!(oMRzTxh!2TJ9klR_pby#;FT<y*EGA&ExwpLP"
    b"apu6|h6TDa1psZ?YjsFQnPEQ<8@2Xhc&k4cxdCH`vnya-w~w;pZNa3;`i1L`JZ{HjpUjj2m$66qx4w{xe~5#R)~+J`d&!JxWNR(W"
    b"ia%n{HqoL8J;|~e%*W3y-dL&dhNsi|Q<V^Prqp_b*LSI09C>Xc_^RUdL_H8iJTq^NY+sq6bH&pvZ!{CNWLY3>Vl_FL^k#1p1i?rR"
    b"*8kXG4h0@Kk2u!UWjpi}tj`KRg8Ugktv?CPomoHp7WddFsXG#2cH;@<GgQ6bKc3$H<Ym&=N)utEl%A!4w+g2(tCv5RTEzbD5F@>t"
    b"S_Y(-tu`n0D(rRn^~VrSZ!pPZXdWZi<H|#Q`3rzGL&7B!X}JsZ;{~JFYhQQLnS}nt>Km)Pm7DA-Ah#4&+AmM5iJQczOuquHcvS2l"
    b"lR>5ismD8p0h}kw{Z^JX-t&$zJ=+R!B_$@&libzV=8A+`flnjI#&Fq?(9D)<+@rFinb*J->$aAGExbCO5)3e#8up^5<`+Xe4Yde|"
    b"j}Ati)m!@KXxO^9f;k`ioF>$EM-5%FA{bKyKmfRNXw=AKB1DXjV>lmU%i+!6XC#%{`A?8Yhfk=ScNmVDX9htJ`^p(W>sWnRS6R(P"
    b"`j=9_Qmt?17}-9QGOT|f{yQZFb952gwmm@X5i`N)y2BV0L)1^ID47ltP5x~`aY@yv@FZ~OhB4#K(L3j|%GYYJncGWOf4C^0Q`M$Y"
    b"Vu&WF_R3B9s~cR>YCkqE3Y&a?#G2beUR3Nvs*Fp$pPrX3*6bmM+U@+G%4Y=V`9X`Szb;6PU?Un?k=+|1MW0W##JQZ4kB0}$8z*v="
    b"fnE9km>>)nm?IJ~B_a<yKJ|Y7ZaBv{c7_M}WxjRw3#t;sN<ow=v|RRZW{JdBYc&<Hb~pmu`AJu0plTP#NE36{A5^2bvN=sk`xcXF"
    b"YORJXUw==Mq08Dv8z<-3V7MM-!`WEGz>4!$oHAo<1T!UwNcwW6Sd3c+DXZ%bm-EJ(o%PS6B-y2!6<AOka#{-Ay5&0GZHTsvGt5J|"
    b"EOmGjZ%|Oy^PqpKfyAN3{%<D0s?g=`bvLEa1DV7P!23e!dQIdRlJe=@ZHeY22~1f?x0Wr%#nfjI7sVF^j_mETBHh)4d;<z^-EM$n"
    b"a=NZRb=`0VR9v_tdO85oH{EbV7D#;Gg=XHq5`_=Z<p;~sXmO=i^nAbK4{~ps{3O})mx-HMrO%er@Yz8F75&VIH`dt+af82oEh<0K"
    b"ZOY+Xx-ay97f&}$maZL@=7!!hCo6*=27ItbSVn=es9qZNFZ%6FX=u$WC-RiE0_D6mMZ$KVU16aKtYd-e+aw105x`P^;)8U!27-w0"
    b"irP(f`8O`7@INhH1#9>dFIkw=f6w}Lp!9g92)d7CmrX}K{?IN;BJ1Zh!Cdjn)|hX9b;b8w$<zH?7o=Bq<vqQlvF=s<J^#&QK>!vR"
    b")utc(hFIH|B=pp8AF=K6phA{DM`GWLX$WlyLKJP3#SI%y3^wj0T-4dU2e0km`aj0XAY5lnu42^J-T@0{Zu9N&nx?5yx9F%**)|^{"
    b"7K->4TRhZD?;t7<q;bV>JY;=`Xp(NtLgqvQTK{3RS#_vOSpt7|l#)mwwG9l8c06YOvHbX*H)eV?4!mSsJo9k#+TM1{i8ZB2)+}OI"
    b"V^Ld0h(EsYu_bB70~6x0G^(`aSHHiVc3Ycs2EZ2eYV&_i+=8To?R!d*W(>VsCIE+L?wo_P(xb;?F%t>g-<TbB<{+pnttnqjS9UZv"
    b">UzDAnP=wMRQ+OOS@|q<_#o(t^vGI^q)XbW9mxo`@qbFOAK^w+VCc9bi99{}=O?y@{(#X6O2H<5X;T<bzPNsZOa+9}!x`I$oG~Kt"
    b"Sv10sI{+A-mAOAXBXCO_LY%*!jpzp~S1VHLC%^rWwm6!cD|&U#%P@3pbHR~Us@6$#km5`mkg39vIR>@9IH`$)#!>gZ>XTmIns9?m"
    b"RnOOwv)_pkK<T)<FtMMJTRz!hQS4~~0A`zVqCuOopGK=`BxQJzUYymv3rHxl_bcw+{pW@%D3G|MC$gTQJl6(8$9fle!+^b(L<|+i"
    b"?2``H+C7hLQNT&&avXe@vnYGYiPOqwB7ua&vUZK#DtRP5A#=3y>b+#hGN}8+IB6~P$3eHWTnME0XVQ_njLhYL#o+5`>{9?#DV&Vz"
    b"Qv{4Qq77Cksvc-=p&{=|va2!m(Ai7$z58C<rDTL{bMelU64m&ah8+ZK<4H(%ji&=a#+}n}Z&`tRE_`*+>s!UC&qkg8yHXY~g)lf+"
    b"UO_n7Yfr*55zYiJlXb?`At0iSsFmUFtICtWL4N+AZ&TZq5;Jd|;^;31Xh=B*sfKp(oBy>7_ex_=0coz;<@+CJTGQ%&<y-#!{Rpst"
    b"V-nXS2e{wE+1v(m{uM8~cB^!FvH`N~lhdNeX3K!pePudsU=!(d&-)<RNQ~TzVKG|cJF~8PW;1S>&#yB8<wnqQt&_8#j8>C5y5~kf"
    b"3X@^h?GC03$knRTk>tO75eYf*3k|9pxhco7&pmZ-0q!@QdAU{$d$z!2B{80~0I2<e*a=&t?8G>{??~SpIRHIxtyQR234$Tj=@MAU"
    b"LofB*)JqUTe7Epzf~ID(CK(um-Q%s-_F3ViW<QgP^a>z~pO>`FL(sCwHYu~KyBQEeE)O2aav0`AV(-R3%J%bOt|L_}^vj8a3kzF8"
    b"=bwB7*n42jE5L%NYffWl6n?N6sH0sUvX*N#pU?XC?LIz<#Umx}>wMq>156<IMR!8b&;q5N^brLX^LMy+zMH!E&To&@*~UD)0iOG)"
    b"44o8xz3k&=327((XqfwI9RA|UU;7pVm}Dwh&^>WYhRdF(TbMav28Et1c#^kjC~VFA9{y`71T#HbaOd}E$RMD}DSlG7K+*R^w?$@u"
    b"Zl)wW!^M|;2Eiy>FDaq!$DcXTPiyQnM9W{n5#y+-n_J&97s!q1+2=jS7(2Iwy>MmgsddBouYcc<2^MVsxk+0F8dWJ>I$aR02D2;("
    b"c^FhZw@BL;8_H8Y9>K_-1Un6y=mN8?$2l>dA22D$AR01#V`}bv@UefKECyAww>gb*FVj-;*x~duN^+K&nV><vx<AV(`R%fj#_<ac"
    b"MN!v=p-PAVzVy_vX{e1s)Qr>^_xG-2b88~EFn^?hOcR84L#8_$!x@Z?Sa@ERZL&72ma7nvs;mh9vKPv8#b}bp!|6xja(!2Ne#(@8"
    b"7s|;^o=4w_oSqA(x(|P<Odt*_YZoY(xJQ9o9M<;XTw$ho8ZwPDg`JB-3zf{=22t1~XKL&&t)}1FAUIY2LtQE`lc_2}G-g&i%sff#"
    b"v8K!<R&Fq)eE8%m@;ru^|H#Q9gE@7Co$t2p6j<Y`F)77g5{5aJ?ap}O_7Y<KTgLiTY7%~8o_Xwkbv8dfadVE;?V=i2@-;29Ynb07"
    b"Sx{s)+jA1L3aivm1CKnl)pJx!($k58G}|y^X#&T0u(HMi;#3#yYf877)NIOxFg=6tPAnvp$?!bSzFFn@V*by#vr~!7;p2|#w<cb8"
    b"eeJ`=+R0f|t&H3?stBFD!w?*P^@xHC+Z+`vu=<X8^k{zTesuXIe+<^sjmrAASecuTmi73bLDq*OuxwOvAol7fEP<8v0L~p4?b_!&"
    b"ESroSn`#QYTK`vK0xjMi^zAemOYuEuJPeC58e&J(PieW#tH_@4xRQdL*^Fw81hi2{wP#*O#6eOi_>ch<VRduyb`neQ<u^aYp%sFP"
    b"IpN&rG^9w|cqTSK2R2x=v9>0fW%Z7S72@62Xrfa))k9Y>IwJi<Lb>R%AGYA;DrN-FeKgXe^K(!mXV8ILN>4hN`2kdRTL_aabC6DC"
    b"y>Q@I(E$@AdvrZSo{gr?ynEvknJ-7csLHdh0dhum`ja9LqGUm^<~%MR`}g@2ip*0@4T%IH>nosv%jxR)g21unzI?M1K7Ny0`lid8"
    b"jFf5aA@gLHP>YQfe(M`YQ0(ftH}3g@n2LD0sz;uN_bn!(`jU$_5H~|3uQap;O=313(q3GtqM^JINcvDas0n8#DzxOjW_T~o|CxVA"
    b"<icMT@1@nrrj2_(4^FPZ8DBQXfC(fv!z0x^)2G{cmz?$!<wLPBQd9F7qV9LzW8-pqR)_xP0(10TTD@F24CxS~QV|KlS{8ULEf_gC"
    b"ee7S@|L63;8IsGDR?i-+{@0OZP7C1}du}F!zqYtc^(epcTOc(eoJa&AQ{K`Fs<eO>c$oc+MN8YvO86F@Kv;nPvWL3vLjdcVEgo$F"
    b"!<@)?`;YE1f7zlsUvvYTx+DxFxdr>yWEYHRb2lal0%unaFSSP7E_9db10KB@wN(|3pS+YxS%t9Hjq~SO|Ct-X&!&LJ@6dfVd&2+2"
    b"$DYNG`E~Uy>ceT5F#;SzH7%_z(1RW=Ub-Jab0X3DVD$5>(%RH^7Gn9Q1RuSdf3ck%cv*e3;=;1r`6e0|0L_HU<`$=#{0~nYz@Y3-"
    b"ps6hPf`z$~wu^(FU)-j!E#6GBDrJ2ZiL#%b7xbEqd@-PP3}IF#<;2JjY$Hh}wX!W>rcFV`{A&>@yPj44cJ>61bF7%HzzJ&FeCQ&v"
    b"5ZW=!nge$8*D)oD1c|zMDqV9YnNtiT-&_rlpGHxilc&z2w>fdE-q6?)F#L*iJ9wI}f2Yu~CXb?9jIDpe8C?qNpVRqoUEU`kVVxGt"
    b"d*Z16TGy1UHfwLM`M`J9kd)7(LwIQwC@Y@b_nj|Fa*t(F9G{Ml==}iqd>e8HC<&}#g}tB=<&gJb(+$ea!K13`{Pf+)(a^J95Ng$5"
    b"AKm=YmkxrG$RxqQF4NLg*m@5T=c}f*lzArSS&zFi+w-z2W$WJLC1k)j<V&-Hvu{EHeyw{45X@boi*wWpaz3$Sy@q67^UcJUy|i9y"
    b"joPxksu&6SC#wnQ8u8dlVOG{N<>ygs?bTWR(S56UB|J6o%6;0|S6jEtRfFE7wthV9Pq&P{trt5dLt{L?9o_T@w21s*2K8z%pj5aG"
    b"^PzZb-NF9{m_dDE?c{}l+5m90h5PjO-s2zQb+R{gm|w5cdqU=U&v4PLn)1xpoV1$Wyag!9LHqmFVb#T$Kk3n&)y~=_B=%2MCDR>A"
    b"B3bOV_MwKPM4>l~{;v}*xp+Ob7mu`M-mhlo5uf>*_@A_Q%&aQ|;z1KG)3oQzL?L1L(7*h55u;_wriV%FO7jq(ouqX3$ZtPwz0gxE"
    b"+y2OS5h6Cj*r!N3hhwF(V@~qfIdSs`$U#r!oB0cwqbb&xX}8}ho2xW56k!+i?4`9>#(QIE(b!Td-PyNWHS=L?y)J6q_1hd9MTKqE"
    b"mFz*Sr94)yDZV7FU-mkwJf@KnHmzEwHO<r%_39^nDT>^qw1rzNDUNIq)%S8K%e|&yV%M*C7#8a>Axcvr*%K)&Q#waGrpKj`1>&C1"
    b"@cxXF=_tp~iiw{pdui!rwr>|m{HjFPjF;&N2VeAzc$(7gZjDL2yRIBLycxQGgR&|eVmPLnZJ0s&T~x6ePL`lL=kzf$Uiqo}t>^b>"
    b"J>scgbZ=enIUh3~QNr=a{Jy^o)#}jWoQ|!O@5!0Phv0u+)t%ViGl+BE+6sqBjDO9SZ5|QmoER{>Ujw+`hMd1LbbVpFy(4GMxg9c)"
    b"7rRC5(Z&1G&nMiY51|r>p?5S;ZbsdOe#PH19^qVgWL}5QDmSqFLejsU@6Q;BEuhF$r)67y3o}h)BKLbK;2KDe^yAsgmbazqQ5x$R"
    b";o~p|E0GZ=n^4!`ulzoo&GBKAl?olvgT@hbc^^&BpMHNPT$r=D#IC&UC)>(l=T#MGE0Whbk(Bt=wAWV;Z*B!8khA{Qp*C{5K%@K7"
    b"A%nR2KWL4SxQG<Olwqv-b)J5qWxF#!<76mHAl++?u5jgB>Klnc{QAPdU7Rg=c4y$DRQ&Q)Nu@JB`tmUistFcRG1pxk^1k1|*(qP5"
    b"H8wVz@cu+=#6V(t)~$;jxoUT-|I`X5`;{O3pKGv}kBJNIMwdxQS+fRc(>Dng=Tt0uF?5uzQul-RAO=@QOy_hEDpHg*x-%RB#&pHz"
    b"qFHa2nHH8hyF70i2jMY9%gFNuajn1IuCCyNzzO+L_mlZDm2ofgnLxfaw{DH@oi850AP3<X3HKn9I^2>F<z6}a@x*T53`qzkl8aUg"
    b"SIbQ0ieFC=v@t!BeR?2*+T3SMvq*BIzK#2MJ=NMEn`ucz&h62}ui@&c%5&VZjp}7;uXGxuQm9kw7MtH13UAlnP<7=Yz}IpS#FE6h"
    b"FfLmlm@DhsPRkuQ6P$VL;`6$Laz=3Oc59&yErVv2O6>ZRvy{8s(i`KmIj)ff<!)r-T6KXvJ~a5x1#V@9@61r%f4y<1*OG*XMP`jb"
    b"&jcH!BL<>9#rBOG`lqmW^T||?VyFBk<W|kxwQ?9aT~dDl8Bc--Kdf{*QCdZ=+Zc$5crunBP%&5duau1<?4n{i^IiWFj%o7U8}exF"
    b"yf~*n^2-KXjOL)<5dBuoW8s;#MCw6yVZ)$=pX?aFd7<1wj@;313OmEUOFUDWCVLI(ms>(z+S4|^I(aEAE;X<nd6%mhSa8HI4wL;("
    b"CJOchcaS>eTULg)bVy})W*^rb#8YH(DC4GBX75t89<okfTLo=vQF9%W5x;J}iyRbVYg+$3)-fT&@$p7VKG@Q;9Q3*vVnBmS=+z{F"
    b"L~nf!YB3rZ)yY`RKl%mxkUmQOaJ|D(TzZ-(LZi>43sQbOKA52PdlcA^$<aI%&^8<QyLqhQ5UE}Mxb5mAlA2)YFk;HhMT^35*-lDJ"
    b"S$xYwae-TVGqqEgc}Fzsi65Ci9L04Lnlxdy#)l2JCi2nKaa1XCxxe#^|8NYX@DGRmFIwJMM(XCw*uEkhgnA-$-T1&+ov1uDa4&5z"
    b"bF^cw+}y1w4_sJOsD-mNmvyoCt?II2&O=7j{SRLF+989n6ZP(TQnKFDDK$368|KKvpw+dy&7$eTjPkaq+gxxkonyJ$HaoXDS@7Ma"
    b";gz6Hl797BG#cA=^{MVfa{Ac?z=Lett%7l-#~qEFbWbFs!s{QIW;%g6<p|o{#zEfI5ZMcMxJ9}gre2Gg%6uDJ$2gxk?#MIqw|ipn"
    b"-56D6$bEbB;h)BP^v}|rBNlz=rw`07D2yd3PFB#sl-m`idWI6@$AVprAY422$ac%tePU&xNH`d%t^ZYw;^ha+N2skh9CiH8c(?&l"
    b"XBKKpeS~%O$R97yxZ}$|DxYTZLkPt_-FPKjluY-(GOO72G4LDS4jikDTO_MHhl&;?mwk82zh*}c1YmFM?A|^_`n=YBN3Rt)d=4rh"
    b"u8EvlH7+pBM!XAR++#sq``&wF8IWhMqf*erE1HCx)>2wAkUHX^@t=w5t9c?F#xFpt84BgC+eohb_!qk;US(JDe}g3y_>ETNkNN)6"
    b"vVDA`RKlSAdUs?F!s@ENQGdvzl#cwDbT<gzbok~}ut%G9$id9cQC*G1Q3<BU?aivccf*j^q?me|mnqON@Z1-t<a@0}^3xfdyLp1C"
    b"=kAgj6W~nGM2_i#<{gTJq9ba0SepZFK=`0WK+gPU2%!gJXpl|N(jOg{9yG^+otsv7RMY0EgUs*segP_2O|^7gTkr#95&UTX#xU6x"
    b"f~8C>jZb>Fd}#=-Y?(oKEUSVHA#hU7t?7D6q%-Ij60a`|ep>AeA#65GZg3FS*jK@S$-O`isXfs5<9(bd<t-BwF_lK(UkNI%^eioR"
    b"8Npe3HN0KLe-w2nFK~L&lfaYRZK?)8P10-rAE4r3M|K)DgB6uQEDx?hP{e|dVZrz`T^maa(R{l3%+66q35X0Z-3n`&SW1M8<tGaU"
    b"AH31Lv>bKen)${5D!YzYl_v7@Gn=0JlYs7_o|>?q?|v0(x#VzcUWC^##sLG-g6-B|ipcX9D;1W4agGS@0jOoee0@L(V*c&~2v4oV"
    b"r)Yiy&~jpD@XY}kwL1(8vE%#MC(00D3Mozw$gy)JvE3H4&Rqukkq9iGxR$&9?y&_=_&N*EA1XgAeGD++TKyw$WqIUM{l~N4SL}Q$"
    b"uJb~!U(495nNFJeeARNRBSx93{Tf)iOl@NrYtwSA*qdC{cO4fSH2`wmHeF9J!Dk&$_s-{tW(^}&ua23GIfYyT<1~d>B1L`=ON(E5"
    b"vHH@6tAv=!xOEf?^{N2gC8c>4d(`~|Q(z4)_Q@siyy7qhY5>S-QT5rTv(u~&bs4@4kAHiz2WZLjWG~!m|NWE=&iCn>CGQEY0lRzX"
    b"OH7}-`r_{8CmO{*kMoub7%WOnkE?`K(3e6@PeX5#@%2)#$?{t2Y}kE$%F@t_j*749=|rhl_dA70k@CURf4u`H?v_DBPl^DRW}Ct#"
    b"xUAes0m&sCwmUu{9LQTpIXV03e(PvEbk-vuS)B4O2U5Dqs3{I)wGCA@Q8<OtW1F%7s4V<BvRpP%jE-JeqlS4}|MnI@0xv9e51gv+"
    b">#%ON0N!z7=^I|<Yco67Iz?2PA?Q<2LUH${LW5UuVp84*>6p9LIOD#9I5zn{pdF}x2YMS3w7Z#bX>76Xu!qHbl?jkqz~u6eXCvEQ"
    b"W!|bZInY1%w|dnk^3go_4vEjg`IBBfjT;td0CQB2uraiwtgfyDw+OM#j?dr#m|pilH*x{KTF{SacK`g;1iIsu1KHu24aU(b2C9pB"
    b"<?RRod)|xQjK$T`o6GC{=;C>@Ft_o#5Qwz&of<U3uN^Y`SpNl)zAtbN0fh3C=uhdBXZvvZIl)q{W2$HuU@4pqU%)Oe?`pE1Z=XL|"
    b"OrAjibm6IT)#5Bd^(vhB-g%=K!6pNE*xsaSWAkT%)=BO#7C~vTSm1W~5-4arj)WY)b*1>3`37CB0aSWOavthS(9ikPoKcmoIKvzU"
    b"h^YvlN52*)&N2tL0-K}*aKxck=(R5w4QaPTp$)o)Te%#rhQ$TuRMTi{b9GRK&{n^Gfu<$S*8@88eyzDZ$l=@Xj7;rc^s%utSm0pG"
    b"Y4^S(De+cuFX$W&FVJY)04f$t;9O1{XHf}*gYI)8eYe1ioPIUsMWRpX#X}0eV=tlgx2PH*yz-Z_fU&7zM|p&A=rhi08llrm(Kad="
    b")jc)ABeu9JsP^5zVj_Wax{j^Ko_}0ih{)8Gia^VI>Ougw{H6wlcNOa4w8SR9H9sbo2%JUlWdDrWzTlp#{RM7MqhxnDyat2u{WaUK"
    b"&8G?JfxV?E^4eviS8G#YoF@Mw^<}jEbsFIj_<Hgtuu;E1nmtlF={L<1-NNaFZuCnp>FP}RHuC{&0oNhX^(Vdb?)}+oc;yR3O(LEo"
    b"SwMw3)WtvG%Z>p|$q6yEO`hkhEX$E(S)tFhBmuF)uXR2BfpWn&ty9Xx+uq3^>w(DL_Vu%(<;9Eq-zKY}Z&$<7e*xHLQgqJ<1~I+~"
    b"Ruenr^yLa>yi^$d=u_147Xe)&(C;M0{h}!<z__AdwbI_cY?eG=<U^-XDp)DNozKq3+gTwGK))$3^pIj!rNaPhI6C9RGt`Ho=QFle"
    b"l{oY*UIB<>HP=8hqb;LsVKp{%IhPXl3}|Z>bO$d)Dv@Z_t?7T?=BE4$4iKYv3~JNaGb0W5mRQG))?a2%0hwE*CaC}VgQC6XW&i!N"
    b"%ZrZP^Wv5Yudx~jePVMmF156=V0hUUz?nTdT~O(#QiR8W(_*hgOw$(t1@NMJw50|xet%s%sYU{ywQK^J&^VB_p;#!-zqh8WG5;$x"
    b"yU1(Vze3D#DaxjE=jPWIC~_!j5-@mk`gPjm^*<RFex}OW!?-dK=cUL<0P7#aA0;t!<Ntzr)Jji#?G;0Q&<c4U-%xKkHMyu!$gaJr"
    b"2h#OC*y29xUf>QYL*~7qHC}B5j1I2npq`ZE;bekj`d<QacY_uI7VX-0rM~nNq`LIjKN2H<g+p8bbvCJD*c!evd!n;(Xisi0WbOb>"
    b"`gkm_Jo(piRS%Q8t8LQg9T&jxW=z<6n|0~DL?;5N8rrk7vw_-!H+1u@*ZQwM-to9+#PSQ}fq*#e8fN?AN^^PgJb(8Fclq|yeE=S^"
    b"Ud^~pv+lNowheL)q;p{ppwoshY0z(JYOeK=5EnJr+_VB5*nw$GpG<+jEotrqty)<UaWsHhxG@CvxyIO9ANzdAlH4tAj0T35Q}Pw<"
    b"+(g**M|Y0)N-HYh27q|VWwYFZ#(~c!8Yvq+=-^7Ym%})6j|X2!i(Rbtv|d<({1Ko8DyDhrVxwI+>U<NMe@|?yCNBbK6L~$wYd3{N"
    b"#L`-awV+-;mkEf&`2BFP_$PTJwQm;bIvL7)`VsK|$6Z%8B`mQ%FOf1G_4|+dQnKdyzE|})@4VhP3sJ3>BQKbfs)!5a0BdZ_hsR=`"
    b"3`3mchZ+u_`>B0^)a_fs5JSt{_~|=C%D38B9=Q)tS+BMqKVa<PrF$}M=<MpqXs?$8q!Pss^yxECS~3No9v#di@~UKGo}Oz8BkSiE"
    b"(sWf@NJ0FcY#K`zKk4-S@u!c$c71T^Z*_1efE%&HrYYmAh9N@62hKK$j|~MnW>#-slD`CG^euKXhwC+ppi-~uh3JFh_tzbmPf0zn"
    b";cw&Ch9|vbQHjPQ@3(zk6vS&9%9sbATuLt$EcVW6eCcN8Q14pgd+l|02p&jlL0BkDduY1_yveQwQB?9|06fv(8kD|XGSYj^F3_)w"
    b"F1iQ+C*_Rqa#D-t`=JbERmm^5*2yG*P3XU;zP0mP=@rzS?3ZR{IJp2Qh{_1u9w~W<l1;M0?*10Y+K>VxMT^_)x08I>KI(qH2h!vJ"
    b"F9kqDn0y)9@ii5$d^-Kbd++wwqD`;SC+T}sB6Iru;}B}fcN@H4lsCKvvRbwr9dn&QGEGb=WsPtU6XI1|P=k3EsRdc)dPnGMP`1;>"
    b"0gjrxFdpxJCjO~>9ba4-1kvIY05l<R`EGLlYH5gQLt724c&x1T63XjXC}UsE;<?w_jxy+8NcSMHKE6ERf{n6OvV9`s#B{kO@*^Bb"
    b"XbV3Re0PHXb=PI2if4z(Y!X2CN}(>pFY{xO2U##`FQ9K0DuI7~DHYqh5c(1$m0Oi$cql`B<3-wvjbk}An|{Ha>?BFK=VnkYz=DBQ"
    b"_LdBHCKt2NSM@hu{mT^#(3|M~gFdz?ROas3T+Z!~f2{WdmgARt-xVLV^a+Ttr|DJ-=h0UH!ZZwlau3e0+?>#VIC-o-`^q<7Ot4B?"
    b"u+4iN{L1nLR-Om_Q}Y3hb_yi%hF?`yN6d@tu-vm`Ll*$AU*vHG1<k|%952QxeQf?&p8>d1NhvjrogIJQcJ%or+t}*S1wc&w;_{AM"
    b"D<5%%{EwF{KKia5<t0z6xVAN4fNa7ua<&eYe$04*7hz#UelitB-MAfZ=`F;q71TNb(pAjJJysfcX-eX()GL<HV<v$N*$@iP<lxKi"
    b"Gi+(Ykk^F8FTEn`t>OoI$gqP4A~f@yf8<u00Gk7Y3*i;KPdW4a;@|fDZa3rjz{tVPItw==^1(UqHjPKCB_3eB&;++I_J&A+G*b(l"
    b"mA=%ji*R6hw>_SJh9BP^W?yT`jx6_i_6#7at<9Llqa5zDPa`yk+vc7{i<g==n44Xei=U}MU;oC6Nqv1O0l*zF#kY-(<ht=OwrN+P"
    b"+&jnZH9Cmkj)Bnz<>#7Hh`r6GS4A+uW~ME0X>Tdc!bwHXe5^d5>)+vpq2|&S)e|fJ3-KwlJkmz-hSZCe@Fch#8Rc>Fxm8B-y0Gj;"
    b"5YPb0s4lDPD(s>p)gn>@U+dv20BuDfj6f9dag=W1O|WDI&87jJR`^)6C8I2s>qvM)n#KzheqKGswYgqJSCpU)6d2vNJ;zz2{htnH"
    b"WZ?5YoMn7CYZ1<_9)BH^hDdK#+59%neyU|o*IgaP+Wq1}4I|5qQxu8G<ZrK+uxz~L5J~`ZDt(*N3%7pz3TiIC^ENm`SLByTIw%<0"
    b"FM_N{*A9zP@Dt~y&Xi1X7wJ{*$vko!=^dQ45Kq_}p<`>ad7v&2k_w1*8OwQ$RC@siwe<j}8yl#X&s=|UQa5{Ma}z|>kD=u-oXGsQ"
    b"sbOq;+;(M)1OhFHR(-r`b0ezIApJ+><34q`InbTd<~$FoC<WeC6!>3WQG~R6NIH<1_(DQ4e{Jc_e)RakT0^zjFL(hWxFFPaAZXi_"
    b"G~3Ugt_fN$=FD{U4^r+mOoTlE>9`Lr!nc)h&X#Q~#gbB|@x6y>IrR&vMN@EuBHNNz8QI~}!4*a7)JTQ-b^KYqtA~Q?gfT#~8^4uC"
    b"R-1!=8St&`ZJMhlm-cgZF=qa+s7Yv~31+R6Np3Hjb%)*<gX83~5c&oj07qNQ?R|b+QHmep{#}?lrji(>TWl;N4!C+EM?*Vg-sHHt"
    b"w_~Xt*^~3do0Q4Gn&g-#&mXB^2b2C<)#?bYs}iY4Ud+J{RG-2sejws<g2DdpgJw&}y7&Z-ZK^Yj4OvS_9aCK4&Th1$SV_~;02uU<"
    b"FB(2zU_DQLbXH<~$r^f|(K5W3#87Fc9I`OFId(b_cRhFf*!Q~Qfjcv85zp+bv`gPVD%m-;*rt8&U!OnP^KKV7U($O)J6hb;tM<7X"
    b"I-5F{EyVl~)^<JP-B9U?_^B7TNXN){VCh=1XIo0f65Sm)q2EB032islP35O!p%*er{hG=HyZZONbs!F%lj8iT^tKdTy(=rlaU-+H"
    b"OSDqtnkr3yHg(?FS~>g6d@FcPFt{+2<M@ylo4>tlkC=aYYWOb!^?PGaf{nIIfQ)}~67RP6f3Y4%neM^O(ibC0sl@N!PM*2n&@2vh"
    b"8P~dNB!uG5j7?6GOOX}vkrf<jqG^XBBm~BXS88(J_l%McBjf_6_yI)1ZnzR*xST*oKroM=Av6(FFSB8?#vt3O_;TUPN^%764DLah"
    b"PP0SsA?cFdw=IqFNQj>Z`nnC{8jl;J<=-T_NPX4|>sPb&$~XpeP=b~P=7dg{>TPR0%!%6Ng_B@QYw_-1A3QUj%ipMNP5=j}gb^N="
    b"#`W8%i|iPK^HO(s{sUWe_xy=jCQ-k*uUf4wocTo=)T2i#_OsKd<JzmK*URcZJd9vR%nqWdL~;hf#&VE^BJD+`^uDho0jH2om8u$R"
    b"ozbbI)t(?XncUbtKV60$%)%E{p{`;%ds!`s;VGs|ZqsA}0s)U;5|=W;ujk;zVoUNhb8co6#>#tzA0>SwWD`#>_fIOPCv!|Qx{CcH"
    b"vKp-)(-1<8E$phU&Yy2pRHHLM4|>2$m$Q0C`e-BN1X33)R*@+KMb09gQHcrtlD5*kRAxdpZKmOM>ObPRegO-0t%?iL#pEps*)mQj"
    b"ZmdGb$uJV1m96h_>wEFlpyO?&%ekEt%xb*4`IQ!B@extOKE>uAfNZrsDjx3EWk*scZlHRj?CJ{I5GJttipuz`n4R)S@v~*=%*LB<"
    b"V?<llquMxdWh?saNy-n+|8Zk((sV*u<`G9e+s=`$fBWC)>Bm@fQp;A(a3p|KpgI6d*DMDwE8;U^-1ti`XWU-0MVxOHcjP^c?SYi+"
    b";Eq%<)j3D@_=)}o8#`<ns+ZmP<w$NU7a9Q+%-G!Wyy>2yraee|!P12S!t|W)nk@mXq+Y6tClft$V!YZMnb_bJ%<aYG1bX5!Pv$aQ"
    b"GtVqEBns*67*fVL`mxzBaD|^Jv~Szq@L5j)b|XQNTcXE2y6D>MfjO;5=u2R4iFn0zi6qw=j79i*bked^I2?IQC!MKqGQ+Oa=`Pjb"
    b"N2VD|AqI;#x~L1&Z8kuvY{FAZf0V8z*-DQ2;FH#?>yl#`S=2DXeYEX5dirgVk6Q?_9XaG1mn1XL707*<>X3WqsAVL5>yu1ci)S=H"
    b"(u6O|{nVKlAM>B_Akqg+Dm=wK`>|Pvws!m*Aa1MXiL(7&3-g$f&u|mM@B|6*QS{+>LF%Ff=^vcqFL`I)X5x##^J(o_vS@Bz4&1wD"
    b"&jJ&A6B?~S54-}1DZ%3rsQ!<wygGF0F6$t&D(h&9d{GLv36hFEQYFE5agY>;eR8BSvUfWNn?#Y{CLiOI1?_K_Yazb0&f0xY?Zrl7"
    b"ol~6kb-fx6#;A{#Pc*?!N-?RgJ}ZZwZ^N#A_*%B<GdK`DWw00Zkfu=qp_=kI9U_tf4BWBuX6{2am`2rJjq0zjtA=Lo_-^xwy~0~@"
    b"xRIArqZoNE;oJNQu(vsV;-x<6Jk)Gb&4b$N1o867tH<!!m+I=_jMzb+k3|!<2I(Kf^&37e;f-;zJ9EiedqwjZ9q4MN4DgRmrUa(r"
    b"OsC{M*dOx~AuGF<>I<#j$b|%4S!u_OEJ|D*V<EnE*&u5^1{F7fVj&%m3vAjByY_19Gy5loPjy#y*~*QNb#LwtZD=3!5|M+vRv+7%"
    b"bbXr?x#DalQ_Tvk{6<!t_?W9KS1ck*ZLexOQu9>j3Bn(O9A2m_TXbTJb=3bi*XWa%kN-YH7{B5@%n?+;PJ++c@qInFBN<sD;#xIu"
    b"lb%niQFZXHsNSAky)_as-JQI9#DL2)i`Y>yFYubFgv+wRshp$tk4Oaz&88Go!v?6g#A;(*3db#3jt-LeTx@~lQv{?G_4_x!zE0XB"
    b"1Or?nf_2=$aM}wF1;M}j`S>`_+vaP)_1hq(q`?Szb->}QyNQTded@ir`O?_`gtWp+$nRr3z0QUoI^qGivBY>&%98%trJpalIl59w"
    b"?jre5lkRt28XHfe+j^qA!<y{*J250*XlxV}S}@pyGr})E=orDgY*<qPk#UuYqfIbQoyhrDS*G5QRQ`L3mkoq9<_B=^&CH{jI}h~Y"
    b"7x6MEprA<Civ%xO$MXGpN`LACZ4fs{eduf3^5$}sJ2rsX%gu9R05w}5eCFz@JJ#k0G=-vfnZi*11cwxK_&Cx;MACvd78>k1<m)nh"
    b"q-Jc1m(j%>ObKL0tkVWmG2>_ESxx0feY4%}p7}G;ZPz4mf{>`<;l5jv)4rPYZtKZZ=By$5AenzrY3<5fO#;~U%4!L{B{?Fo*%jQ{"
    b"OXEiJJAjL;ELgC7W=wN0s;hR}@d?+EngkGg8adham_1v}p6tZEFgw}C6V2cu65Gwg`I&Kwu|z&$gS20{*`{HLU@i@+$uBWst+o3a"
    b";t`8<Wepje<#uw+#^BPcIieJw7Z=9{m+qAz6R#E9TUAeoV|fGgO$5l2!#cx{i&{p+(7R~^FRXsk?V5m3H@PWJY+kA<#%zbYhXuCa"
    b"2I|7vTG<sX+oc7S9g-fn#Z**V5kL4TFLvGb6B!<RyHyCky`0=JqAggj(m7e=sZE=f7DvSm^egMRXBS$o^v}^gJ)b3xS6xCU{C2G`"
    b"iTT6j=+p-@HYo!-Y72V+@BOs&hQ~}pFkcM>C$KXDHOpity<o9Kp0jx&Fn1B|E9VM=(H=X?NkYr%mu%q}HOw-@wzCEPi8DPQfjyHN"
    b"&%_U!s^wt^dj9BE%XkcZP>FM1>}2?F{jhfpv3`Uw9_7ireE(V1SGokU^RJ07^Fej7`_|~(Lu7yFRMhx4Z@<6#?9*9wE!kyFO3`W4"
    b"7e@ELzP!<#Kwj-ms^ehT0a>D>=PPVcRhO{shS{!})<<FZ)+Bgjr+lwtII0}ki~cSIdgt;>VapE8c1KukCbR^fUt@;K-fCQHvbm(G"
    b"AA$tpyDAXz;c~Dscx?Git*)@%vwIc?+K22m-EMyN<NDX4%F}DEP|`~DZ>V8+te)8T-A??P%bo^3xxjm)!hBpJ>+87BCuFn;T`wn_"
    b"9!*W%jMqnZfbULDD`3Qi7ug(Ja%p&hQ_U;g{@>!cwKMH05QAG{-`D3ARGQZ*wND%5;Ven)hTm`ZHA<X#g)=1IP=`5B(OXab$jopC"
    b"a_5a}_L}^yv21~?{;AY?!rubk-!5HlOvB|~vl#Es^-w2IKrV}Kzm3ZyRuslL%vg*AVw<22C&>8d0xG0ue`Xzdfb>O)LA~_#Z!FEH"
    b"f5=`*qjTJuZ6oKhuRSHFZ{&<V7AN9q;Tj8>?I|mI{CQ*<ot)tQ{5NB_ySy~2%Q!IWu^TTQDgEk@pUZi;=g#4<mwQfK88|#2dd_9D"
    b"t$$?!SbI9l>XvUGmEqw{Pkua=xiz_{i!Zn-@bHL4cTqRgHivzJfwq|KbHkwnj#^P<Pr$nD298!Utq88@Nn_oMO5|Ts21v4%VY`Z-"
    b"dgfw2E@jvkW#okcW^pzS&R#G66!Wmudpe@K2?^qFZ<~*oCmbe(-uFw-A!czkvo<AfeSb%*MeWQ6`M3k=R=3bv8ZaK!`?8<=!GAlJ"
    b"Br`&~;RnInCQdJ1sV68RD~4iaAwB+04Uj41bS8d2`~RimZTynH*Z*;~%rX<m6z$|4D4kFNL1&1jpkRpBSs7y50!0KZn?UP))`q$?"
    b"6#<o|rlNILN+u{^islsMM(IR}cP&M7f@NE)ZNI<ZXS+LX>&xQ}>h-){x7YQ4y|3$f@-QKs&{<oQUgCPBt~dJZ{5(O)&p98d1DRiP"
    b"4$NJc7jssa7v{PAnh0-QnibyL@%d3Qq-c_-ydzuhTwgCYr!`Xcod@gdIsGS~M0O;A2N!ValPW4!5<?k77Yg6_J~mC{gk-Mw+t)Yn"
    b"XESMK_nCkQZ<w)aqkC=xlZCV!v&7-~{I;=chs&t_70z;gX(W1F+Og`^2_FXA!dQ)}b1%ew8GdsFrF}3699X8;7S}gc&94*eVlSO3"
    b"q97$I)4B(i*jAsJ2c02q{S^=8bK#J5^gp_yi~e&ba`NZ^&UCI}pt~fDotCweVZ6>PCZ?$IXThmMaht;KjrJ*@p1buL5@xljPR+H-"
    b"u|;v_jLcP{NBQ07K`L26&83~jSMe7{tzpE9;`N|0a6PCnV*<t6Jl9^~6MB_ad1N{I4zKb^z|i@@tEGTy=1?&Pa;FJ?U3IVdHgFq@"
    b"U)r#NALxq_1AG?RHsAOj9E!&HRP_^;vNkoewQJjk`Sctldk&7iyi4Yb#zQ#yX)Oe(-_&ek)l1(Cy%WCrsI&M@3#+Hn^eoP-czx{y"
    b"G>t9Z4zFvL;+Zk#eX56XZ7PhEn0~=M++FpwJ_Z*41c0CEz-E&QiBlt#2Znv#I!0Qr+)KhZyr*L6)G$z#fys;mCaZ1_t|r>J<y*~n"
    b"H^-~OFJpG%{iZX+O&smD{U<+JEW8&n{cU)heZzaZUxn_*WGR0yiCQ7605DBi4ej|p-kNcHvZ}q7Tu9o@csQiIF^zI~ns?NZ$_tn*"
    b"V2(*XAit0XX7TW2HI{&!V${Jr0MzvG#F9Mt>x1ITqx#d|fnjEG6Mob;uj1MK3*RhbuKQ!-ZJ2laxma%G)uVZt$@M?lJfr>Lcc;pG"
    b"cH~G721-<eZae{Fuw8s>Fkcs1^k5%LS|=gR)yj79s}N#;`KPL*_~Kw+5;q<DC95$owR^0OH{UC|+mh12b+`K7?Bk|CsNX?=+KrdI"
    b"bI|*$dli21O33x$3{+?n9sUCy!{#!<Bkf@U&<H~oy14kX-rQT@b+tOuei&PQYo}V1n`YZs2P~fomGmB`32>hQo4#|Cgn}iCNfFvi"
    b"%^SsbdO)Cqd+XQy5_>a(9wt2**FMNH**&Wdecrc(zVG5t-|7s_7nJ1lb3J;8BNitTbDy2xXG_`dQ9W-!VPbMS1hq_wVJNwZ46seb"
    b"Mmg-k?c;Cadv8yj`sspy>(fv6kpQJCC`N0|hLPT6Z#@wh>HmFN?j=RF_^!V$FOZGnQh(_26XEN@lhb~vhT6yx?vaTHwH7}`fAKx<"
    b">&nq{I|<T`dBG-3(|&&3=v#a+;)v*Q18oQVdejtbnRk@N8D-hiKH8Zm4xZZsn&%k9G)q0Fjtz|W#ve=V@;EiLVR08cCKUF{v}WJx"
    b"(>b$DU_$knW7c;MxZJlSemyEf6a6TOxg;?R;&)3uz1K4w?a0ffmaqf=!Gc2o((|RD;#l{7XE8TEZm`UaZRS9FhTN{;S9#xTH;298"
    b"P+-Lr`L*F9fMQlA=%2*j+%0YegufVnm3SU;LpcC(u;!=to!z%T51q8wTNl{9{sp7M>&7esod)rL<YlwAhE5bVrdEDy_o|!Mj_z_q"
    b"Ku+z9%r3$bVaabMUwWFZafy-OueCuNKHf+pkk;b7a8mpV)(v~H)c9s|AlnrJ^~SB+gIdW`h*apB^Hv(|Q-8?zx;-5&DE-Ac@xc{t"
    b"4rC3{R~M^V^vWrZdRS_yaPA%I(=sB4NViftHZ`toF{|Br9{&MnEY5h!uMvJ{@JjaJ4n8)*z!YYSUM_x+Ct;X-!SS>7n{H--`i$Ww"
    b"({A7?_Zlxp%xN#|FF62^PFKZMQKiTvi6qZ)|6)t`RbTb0FFVTE57*oIG~p1dYn(6DMqLir+@^jMM8uHtZL?NF{fTt(f-fzmr46uZ"
    b"$Sx)$gq<F-B7HoIhLg=rCP{qwVUZT%6zqpMv9450>`~<&x%AV=08l+3r*fj}gC<<p>GB(KIL+6)Kd<xj#s%Q(v%fY9=^#yYqioxE"
    b"aJI2@8`s&SXZ;7u+Zn<fxW`st*$<D|Vzv#9v`xa;)fVdBp+^sfPNl7|UVP<n<)q*Q{K6BR_oajyGNI^^Eqm<j(9X!HDQan&4Th0k"
    b"CC~4>Ooih)m}p;uG_A+vyB=^noJpz*96VKg(iHHK$HXYHt$q}rVwew6EQMa2tUPI+J?;TMA4^MoNPc=KWR5^asT>6{l=(?_D@Nh$"
    b"OL28RWGYcG<$Q+0hhdus8x#_eBw30>RUr{3K+wah<i0|tkCe5$7$cIkAsbXdRFM<6oSS+o$7d26urM*tkqX?A_?S=pN39yKMd&Vg"
    b";qhygLGD_;qimC$edyKGii@K+cCA*8!%9NwMhV#G__g)*GfxVv^*3Bs`|tM<eHQHXAW;1b;J%Lf1fC~x%^U5GaPKk_>{VLf$&V-R"
    b"|7e5=b_H1O6}1}yUu26+Iq9;%flq!QY9(2_nDSI2V60ql)wh`y<1r~A!DE(=ZX;X6tNf+v#OlEP^`IhQgz<Ju4ahG<Dpu~v7zBPW"
    b"Rgp%4Sty6ZeswAjVo~OLTT|6U<%jlsI-dTDC)=y4^GH4YxK9FH`!Mp^M`Va3H9oz5U2k(IR-aDASKOa?u!{tZwe|$3Meb`|-&JKH"
    b"bVEz2@&hr@n>*RUYSkEqd2yetZJ=YlxY4`vP9z-pC^eZK1wU51V}7H1cp(9io`SSHgrnQ*fhi&C?E#X$hVa2J`)~$k{-KpKfo)$$"
    b"07tSxIXz6#W)UhnGLU_Bblew05=C|N`J(%iVnZcs2j#4$ql?0({95t`)9#jWhc@wf_rpZxR7AcAPLE&a>=ZS)wS;zEz_yB+ptje+"
    b"{z$nD_$FnC3W)D4aO{dWqKcBF_*Lax-Pm-Uu#N2YD;(?TePlz0<epz*ek0E?en_dlyGzvP7`x;v<43__&z_7eBPzW`fG69u^(!%q"
    b"S;kj4VX0aBTLmDZ?0f^+l~Z0(ew3&F`E(qj%d}mDM+m<YD%{9DX(1LoB=n2T@U>&xA2)_R#6lT6{r2|=kLxy+G;dDpG_!FIIGj<*"
    b"^jVMK(~B{n1RcXv4%zpH+MBYx?CrU}&<4pXn|n2Ws014$2&i>>&(FqrI(%bu#Z{ql&scr@-5F$C&Zpv{5Kzxto94h!e+v{tpMyvR"
    b"98HMoG1e2=B;%OBs>fwe(Y%&Rw^b0b0pkG{HXzUrLf^ck?+&8^lL3m>dPG{?iABiE@^GD$_N{fKAW<ozFUJ?j_UfYBP(@!ONETtf"
    b"*J2%$y8<BTYIh@flcV9!T7oip8~ZNhnEDXy2@e{<^w?9gjF<kNm-hEm1uU+&9JXeZk8cwJYBgmmDpWwzER><#$R3Nh&~eWP%6#5u"
    b"6t8}A7~J$tUp!-H^U>ZtPxeL<3i!)$1IinW<z8%aB}mJ)-$DZw9l}gCqrYGgaLMMA%#X=9{8C@D9gbG2xW`VuY%*<|NL{YhKv~y%"
    b"Q9Jq{pEC`Gtkq*W44b)LfsU!1k|Dx&IWKF!_ak4qa^UBrFNR8XPp@)K=v_ncbuaP(4XyDZg{+HE^r1Vf7vmsz+rq5+)M0?UD$>;A"
    b"tbZ)X`ZqTrd1p?OP>D;0M4ojssnGYTv4eL$)>ZF<$NJS?vrh_V&69ff8)f(Ea?!`Mer+Q$f_TJQ+m$3#KNtseRDHPcss^Mm)htNn"
    b"_MQ?vz8|hv3~@0j^7dIDMZ<J|tb1ZcYVPpvD<w4Tfh+eX%XTY)d!YHV(!0@3;#y2;Nm51QqDAW(B3&;p(O&LDxkvwp8R__bn*&Cx"
    b"+DW(`^(fSxz>XWO@@U<Cyqng{u;BtMbpE7oA?(PT{*zzEdgMoGBVHbTxC;i8rtu7x@zkXqtoZ0ui`A1doaimn7Kdf}NCO{TJeKI)"
    b"H1xy4%Tn165N(vxkM*%&L={P&zm#<&8XbztjvY8)e6492o;hGYsO^1Ts@Sm56ZgAr-5hww;;u2^C5yk5w0jlxX6B^WoigIr&{uYA"
    b"F{%CDaDC#JM0T+A0>}pfE^NrXHe@$aPqd_in_IA~wp6;0-;wj8Bde8j-OzTpZtnDD5MTHtd<QHC7|m(ynx6Fe4%>M;Amn~-#h}%n"
    b"hM#+G8*lfw+DaF=K11`IkpWVmSMNxlb2UEc=LJTAm2khvzb|?*+SMIDbtgh7E+ZP!fc2e?357=@*!`$|lkASkVJpNL%s4NmJU;)k"
    b"A-UimqMdk}Vg{WF($`J;P#0ANbGi40?FxXhe%%o7KpUTAW7%V8DmbSjV{&M20g|wWJ@QTEK&&TZZE7i8`6?cn=bLB7)NAjxy31T+"
    b"9xAJSXY-ED^Ra%@*Sis-OmSf6^ne<8oYehQ<tQ8K$@c<-@5V!F+Zumf2(kD{==t{q9iHUX0;yEhP=7dKwRWm8^IAwt+YolU*t*JG"
    b"Y=bMxllqP;X)Wu;n%s~?|NH{$LPEUX@`Wh2ngkIO7G6#gGk3@g0|3<>Me1t=oi)rWO#5Ovn~~sGD)&1Qfol7FePWt-`|P&|yI&3p"
    b"K>#@r(Mlj<IqGy;B?`)adAS8!N!~|f<O9mN(v7GiJR2r&?$tSFT>Kj_hau(gk|c_9V)I&PF8Q2)v+d<GH~L(0d`whpBSAfN3${}&"
    b"uoYffS`85B?NL|98Mxvm4sr%|G8Wx(PMHL5bheZB9N|qG)=%lKmT7A#fy2i9ZI<;%=jJj-Fky3jQ%%W+#Sd=okRWz1LvV`6Nzt)%"
    b"4g9uq{=vQf>Mre;d%zcozC#hZ;yv7*Tgl18eUpeO(b!&*fa|R*0nRjbsEPw#*J4A&%gGks7-D~RWK#7xePP9TSGN$Ka-;Tg>^@lj"
    b"_#-cQUFxWz7iZ(NhkeQaHW%l)YT&}*1PaB_ZBi(X2=igQhpI8ahD{RcmzXPBF*24g0zSR2s6X_XpKLv4|9SJ(J`$vHSf=o1P6Z<G"
    b"ph2~nHeV<*1qb4LMyd+IFFvMd2xoT~ijyN?6<vTj9#wAK74>8Cja6r^o4U9tYOa11gSvBGb1s8Aeq6s#R2HD4DOv>-Nh7MEA18&0"
    b"Jg;DH*?;o!b58T6bg2zk(Y7S<8fFSuHHL-V+VTe8q&Az4f%i4tZN`QC<Nuq9Itvb1O)|eY8k3TA{aj>wLixrC$*lqWK0oLB05~VV"
    b"{~oE9bc^0jeH?D+yyF2npE=Pn;;>+A`P8bFp2m`p)u73pW|jfYt#L>oysS9~;6)}~+?xURAZLi_VSG^Zy%9fW)$}P5ElKd*oCgpZ"
    b"a+f!rQQHt53PTSns_O>7bS>Oz>6hzXL@jE^`A|mC&Q9E?PvgDX!IAw20SXF3&v7fX3Xyx+H?F|0Jbz=7-8x+ozdRt%$rosWkiax{"
    b"G|abu5E6U@u@Ge*C6mra>MEQ&_aH;u@#j_hA;}BlnaizSAlP;5-s(_~E)Rq$sHEUg&7;uh8r4cf>D6Rq(Qxq&rqc$*C9_94S<dxG"
    b"<Ly%&Fi3RX4$c53wa<*otP8g;b+0P$*K8Ge7(h!>F$n@aqc@#2&$QgumC3A6r&ryEfL%4om9YKlPEVijjJAvuGmU9!+iEjWb6!5_"
    b"(lTA8J;C|$34}>h+3S<vSgO>B?YB;8Gm5<jE4vXY7+B<A%-X%5SrmDH{MyZ8HKanCZ~;?W;+cccBg#vmL&+PR_?o$C62;?(f6jWK"
    b"qaKdqor%|cL6>VXDE;R3fmu=>IA%KZ>yJT5m7-XV?r!2VZhm?D!<c}Us3+$^4-*st|JvQuL`IB4-t2NO1Ieauph7~7Ya``HP28|s"
    b"B2uQvIN?&*dhYN)8&dC28LYKsO5^EQBO$Xp0+2I!!kXh~{o&5lAVjoh)976UB-UTHj%wXaTKa(PNUFn~g676wZHgS*OHC!p;?gfP"
    b"8miRTmyibu0gmLeF94t-q&^JpFW1d%Y>EU0?jLpCEiK<Kt`)($=4&DIIHQPnyL)B<mo)jU%XG<w8zK7Sx>1#Zl~2O@hY*q%=ePAT"
    b"@Dz`Xpf}qWlSI_mrCv@hE{5SgPlq34<j)?)ipq_`<4}Qk>o#0*oi^_~w5chh4|_JmPL0cW|1dsAid+y!I#0ivJ)^7_tcC9_Zp+l{"
    b"9&3fUTPVP=@3K^6QL+{W`|gCKG&byN;A_{4Zp{Wu1Kl7u;((f-j$~C}JNv|bSM`7nlra)0e|_+ApD>blpUeha=EGfNT<9gHX{Vis"
    b"-xKq_00OQK^xJ<3>`Gzaos%0`#GH*Js|@hDj)!9=viNR^5NbYMy7DmLfqWgYK0PImsZ{&Lx_}f-#9}sd!zgEc#je1UBkC=vB&1s}"
    b"DQq)DD082xTe)0lU~_fa&Pjcq8_)^IvIm!AK2M-%vd%UQ&wM`>nk;n*7^yKITqLa2Vw-yBgngg$F+G%Wom*lCR(Fj+E}yM4YrHa("
    b"KN%Ai?ms^1O1iTL6jIEBhOf!!_{4Gj2snBX!*z@7i{Rc(_KTC1Ir9@P-|xv(5g{R$+(f4b)$n<^JLE{0A(+Cjhw(YB${|<uX_LB0"
    b"=IcQYzOF^w@0S-A-(;cKuFHOfi$-o#2K0*Ox5**g&B0({+C;w#JvId!xLIl6WmW%E40fVMxDV1bO4mHT(6*U+s%$m^KR~M6_D#I8"
    b"38sd+AtB*cA;`qwScxsE@UzTmztm9Y>pYifv%VoOu`Kha(^y)?t!6{=rk8Ne+ZA!QT()-L7Ag6Oy0u&8r_(~{OWPM+)Sc>ch^n*>"
    b"vXy%~I`om{NE4YE`oM+Qq({oGM|rJ;-RIfzr%-Qz$p$CE1zDRBQ@>X;N6J5o6NfMQjEdo?Aul&t2MZVY@wXXbV~v&;8vO%(17{s5"
    b"a|s}2)h$I7C%u^YYVNED@XCq(1`@2wjqWr?M^!u}lvd0!1r0Q?ForlW0&-Q4#1Dq8)>-N#ug`ar9V#C_xyKspMzXDQ^J0EDFfjD8"
    b"KZ=iO@2?SgrJ7vpB82M}`X~{4;TrNA*i+(WFf06Kwwv|of*O@bAEYT>v$qehr2U23%)S)2I>ktafopx5BE|{NrYz~{Pkk7@MmJFH"
    b"2m&oboits3{LJrK+r`3X7e$Q;Zj+HXQj*=vUcBo5u^pB}7>$ku-M;3644&ig2w!ycL1DdU;iz@DlGb%g=tkA?N-G*Na2>T?<z#;P"
    b"rKpEsbh@i+yZ=<*Xa;@kLd7$WR8k}2?5lIbsI8<_%E>KZxc5tnxfQ8vr|&G>(|}44E{ahOmb`%d!bBL}_FcHyU(HIXoV)A-K}s{p"
    b"&%5QGw@@8#W<I)Y?al}P?CF~7>kup+wZd?x{HhB!8&@>5)XMYs-6X_GaW|r5&kaT`HTAyCLu1@~lNs%n2n=ynv7)3VLRQnmdjq4s"
    b"B6Q19hl{SqFFgX;O5op8fRY~jp8eN}%pyL@jjEazh`=DJSiq)gTToX2db0vG=pw}iC`bbZ*Uw$$`aC(HT8JV~DDRKDD(f*cb${me"
    b"C+-?QGf~!`xS<YSa?g;c!(NMgNHMd%heX*<2){k+yMj|`@W!rLI0L$r%nDq)usK$q)%=uW#Z`WQn-S-kbuh7Ld)MuD^Th6mmr?t9"
    b"lN5_U8j=_gf1M7Lkk=*T3u%)DiR7C>iA?>_Jj*+Br3hy{vo=2U)9JB5GYqm`RN~c&2~}QW3mV9R9F6{TX3wlHIg(XCXg%2wqFVH#"
    b"As@CyJ=P{}G$xUW(K?5Dg07|CXfxDWSv4_&hTKetySeX?8bW3<Z=cN>Gtk-(jKV1!sVZ+;Y}n;}#r4pK$u%Pl>qsr6gHTyxCy0C#"
    b"C(qW!oYxs9hyQzcRe1B_T)`NV!UR=RF+2Lq7w-E}NWfy6$vS%wS`0AEpbNX33*piBc|$mv<qX6WYbnXe78}r^+nNd4w`lVeD`z8z"
    b"*~(6rMU^UBv11}OptH8E{3L%gr>Re?i`Tm+AK6pVTZ#1iQ4=N|>x(ElOrL8HO#$aeMdPBLzz=^x4NdRt(_iuzAqFRnP#i5K0oA2x"
    b"30sBU8%X%##;phmKIrP<<X8gc%rRdE$G|6`X?5tv`{s7<FAp0ej4ZHBg+Yi0tLS@AH2X^zL_uQ-`kDynY8_!*syI^Vgs*&*|6@=d"
    b"a`ZrcUq&*qsHFCFQEb21yD(|SIP^KLaNER@@)pMdB#wPl-#lJ8!(}R}ayBm=Ci2XavY$|m2+ns7&XMHT!FeZ6F-zivnVN3uZB34X"
    b")oO~nlCerOhLW_?L5RCOj_RMnDDnfgSrTfMA%m|Ux`FgU)9C=;?<N}^M{5^|nt$eGgvJbtlQQtNGuJJ7mI6!+EtZ$V1=rPhXP%2h"
    b"%4`lU4$jZMsXak9)~7DtV&?}Wl_y#$#J)!dbY;V$OIgRBeE}c?ALfS^6VcdS9)LHOeXCRSue^_v#L)6J>xs2Qcx*&J*5mGCkiFpA"
    b"05xxpO~p3+)P$lu2S90g;yh^QtJ?lLx(-vQ{+v}0nvKa-HC*)nZbVP_InC}sh&p;B{8)R<{cXb7q1vEU`MA2e;NPPXbpRpsB@$RS"
    b"h$yN;-YGW@1&>`@4dFvE%d}0`fObwiZTsc_ggOL$($Qp9_)m9?xtrb<gr^dQJbvI_emgxoD4*=z!Fi$nVqZ>fNjcY}98((bQ*Dum"
    b"@S2qljO!vKg7*~im7tkKeo|}l>Q4MWCHD0==>)hZtvi61ec7Jse&wqx%H{$o4qX4iO}}~KMA6-e_Ry{f$*b|*DE{)5IZx;~Jb>9D"
    b"i5|Z;uMGl2o~#j`v3Ml6g{OYz?&VIyBr+oN5Y7K0Kl4=(x`!gUjquY|T+If0H!+!@AqzMC+U%aCw$cWCzCfS?<G6CE)<YVU2S<B5"
    b"t(4K#5b=PCl?~&EY#t>nhzK3qp3LiNl!Rz~-y>mPi7rbbeIuWF$`@Agef_;dB9T*Kf<Z_j>jox#Gs|W_ssoHj0bOa6s#yB?LV_)N"
    b"h@{)f8P>wsr$E)WQ951$X@H_G>n`bjqMcyiqb-TcK1dRqKop>Krc&L9pB^=4LRL-Oxb4^HW8kS!xufcIKGjsgS<R+>eI^g!U{H{d"
    b"!V2dIDNB1wobkHFmwO!1NxU$5V+Y9>Y!a}PBhy%hp)7PT{3!I%%^xbg_;7A$(NV^-`9P!qeOM#vR*PRq)iH{dso{YmQ^?N_U%#Z)"
    b"i3*XG;fBzJVD*5rWm>%lc^62w48@}n5)i4Vzz^IqONtO`Dc#si5lS*XQmww<-v8h<ewEUu?isQgx6}Uf3CrwHj)0=FZx$tN2uliP"
    b"q!qD#^u>Zpwi+{6z4z45nm}}R(Nj{n*sp~Q-Xn3-q{YK_|BLZWxHTL9yryE&pV7kx+<9_gijA+^VVO<^g`3I+9Zk~I!{}T76F^dP"
    b";^=v391_Hgi6|I=im>jvgQjQoP$3Z}Y-k3<N=qhId*miU@odLr12;*6MI@T_;gG`X{eAhVM;Vip?u^2|>l-(xl^09#0X_D<$CIIX"
    b"d<}q|O8(&^R;*w0aG59Q6xe<z<!S3VJ->zQ87X>PbJJ%u3{speN?<-0PaA?O=6%f-210?gx;TM2Jy%p%5s5Yc$|3V{ugYONNJIWt"
    b"xr9=0Wk+@YQR@u4f!;780LPWy+FjoQCbnWpQ4USL))qC|BeXOYdUm-yLZ^{Q0ANo$Ymgq)f$x0;#;%?Xx$^WCYAE3RoF<pgZ-ldH"
    b"`$lU?==~Xfct~hlE2^dhsAxrn>V54;zi7l>-&AM{eH_>$jDm7i9otUKW~}!1V?VRKJjqW=mP7NgL(gqB>`@}uTrUWlE0={2<H-&S"
    b"_uSPeBW-G3ocn_4Ug=}!emxWtU=<eThv3qqap1I?Rm3Hxvcl&|Jh0esj_rh(Ud=uQO7*=Pz0Qp{nkcQI7FL~A)MphXN&3}jX250q"
    b";Pl&nu<9mTcTkKh{9i7J>sxv8U&Y3tU*u!PGf1QMUF27JvFR@j@_v^)|J+Y*kn3dHgp?8!;jXF!bTk63IN%z8edr9z{WtwTjUANx"
    b"M?YKdcShZkn}y=0W5qo4HI~O0QQxx2k6HM5CU)P>DsgzE{38%dg6^X*@2&;4AYvuVQPhtA_2c|)-H_a0`nM&Tn-JJS)HmF~PK6IH"
    b"zPc}Qkpcdb{;y*P<^Fj-&R^G^_p4l)f}s;HJZ?PJO!Rs(?6s4(=zqpA$=FF=UElcYHcRgyw!fAC%>X_j+hKe`75psHZrP<W$ZpS2"
    b"nkS<~7D&P`{rqVY-d@0<?Z3(Y+>ck#c5e_O2JnzjVDS+dg@>OM;2~S`YSQohINu#R&+CtV{$zmMEjdhT5d_?=FNY|n&UD<_EZ4Kh"
    b"iHiMLcihZuaU3Kyy>;)EjeS-j@pZUrx<|78fBpZ@_(5;`u?Wz0<)L5K^NB!-xgWWD1`#`m9cpxWSO3?sbAQqQv)uHnxwhoVvG8fj"
    b"d=zSy+3v?t65>dOEkhc8>sxy{9Dny`7kEjnHAP#d^<F`_zZ@zOduBZ3fDP(xzv%zX(}P?{<K~X&*CD>l74I2l1~db=x=TbKl6w56"
    b"|0j>$nv%;Oa>}3l)<q^r1%VAH1DtW67|7e;LkYSF6Lo0&|MdSb+FSo|sbj{(uhPx;&-3aEgUR`d^rAwx_xjq7clCeWpkMsWr4TYv"
    b"ly(-NO1}aJ9T}Nt26kQBksEu<T`f^K20&EGlKhL?#scRAOKsJjMQDFr@852DPnX~1f8Gd)r^|fX!g|~4&<Xhb%7Ks=Bf`#+e~I~r"
    b"#sdOkW3qCD)`AK)kzJ)qp9sHXx-)jcofSLPH#cHi80Utv+Z%8L=cwQLDAt<(=>LBn@%D!Cbg`_rmpjXenyCu-*pwMQhDaR34q<n@"
    b"2<)pwuS{)aomwbAlgR35sWkZgP;|~+rUu6Q;Z|Okt3Sfz+{=JGlBF8&ZVTC-S67}nLg9>@K!m%K7uTn}<^a`+`}ywBCJZm>c^~ML"
    b"Z#i)>v#0HIii0g1VCGIDsR>hF71nZpqC8PwdfOd%h;u!P^YgZhJ2XT!H`_Zxzp(_UmUd&Pq9kp?qI(EGG<sG|GoNA77{fO$S?<s8"
    b"i-!__*p5&-M;sQodwX|`2WQYefxX(os?5c2>lZ2YD>2Dv3C}#2gaEi#s}g4XXBv0pCp}8C&df!qLoGYRqm!&6a7)*Y%Z2V4eQ7{o"
    b"JXwP+HeI>XwXLcM|B@xuZ+F2IrDrf36e&JsNJ8C3vMt;`G%}mY-XY&g{TjKdJ05b$<2)1_e|X{Sv*F8Uc9bHYC$V*rA$Egjhr5P-"
    b"HSh>yC~WeIt7v+?K7FK@rYJ7e)y*Rw9iKvYBHHflY`1N_l3v)fwsy>5o%(=?7$XWg|9{)5Ax?@zJupj*e^oF!sBO|5ud6e925+~t"
    b"l~+`lJIXuCQL1_ed?dU<oluzI;v$dlJ(X6_^dcc1|6&hFeW@e-a{%)=(rvl{7>vWMENJfyl=MS4!&#0L>f`ot7s_*+?WyB=_X;Wb"
    b"`O|haOT_V!GA<Cd$pq~EMcQ?Bcv?i56Lu#4rhMcuWoNWIeyZ=f*XS%46oFC;@f50gGdZQA`i>jrQPcn!sqfGx@@kswcV2y*e<l_l"
    b"eAI1~(+Ky5ijF?Q)|$JX#{Xv-o@_aJsCXMos#0D@ZAHV7yce^aAvZ{8(({5DA9qD8oRH1tunb{yGklT955nZsn>RzFT~?nyUl+#%"
    b"(MMBqyur$}kwyv3C!$!i%_8V{yAc%?zy5%$>eWMA+u*|X$}~)JvS|_Bq#&pW0Omr`&8=gkoz|qsfZ9iJ_&BKugH0AW$(X^tz$dN0"
    b"-H-3Qwr-7WTm96ko)Pk()pg*OBle>6LO?vRV)sDgs#}l9tlN8>41dz6xXa*gBAP$n$E@5{w_VFDX8oLe@Mcnd)ciyeJ`}t;BI0X8"
    b"-PNn)YfNq%MlbOckMMOT%e%VySZj+|-C2M$Lb4v+28noTpmz2piy`*xIR7t<MiHSD#vn1ODL_JJ)BU`bD806bn=TUA)MZ%MApM6k"
    b"vzKsq*>sZ_HyY;9Xu9*qhh#U<71F$C)-zGOLCI5K=;!z|ekH#0X~@f2MkYk&Pn`<>wlThgziW}YVbgRMnpu;d%P}Xf9A$3wP)(#j"
    b"7=L7zClvu-pBOGKod8`K0`OKL&w3SOXK%>|C{HVvbE(d;YMfDj$Ime7mDHO1pJ{$}FjR(S*A`nRt&D`IfuSetth(zi|6+A$8ofO`"
    b"<Q-=nJ_;*J`{G`Asz_0t)M8_F>-@$>6HA%KRu-}0QrL%GyKC+FI$$)?to|gk&nLFumh%$ac0Bau!2?&Q`CfGmtgZ=zgH?DLdU@#N"
    b"C1R)<*WM-y(Pdnp{VF9!o>p5HVhKGSe7VCFt>2eAZ%||a=NbE%EhyaFHF;B*f7-G_zz2&OZ5(h+v6*Y;E`7XD)Nc#keRAxlk#JFH"
    b"z$pni-X7C(Ktz+!Wa~r!eTF^ob1#K70-zM#E<pP!3D*sAljVgGR}5upla`SgCCYNnDt3MrDa~QSW;>F`6=kA)+-guJ8ml_=y&@!^"
    b"GY{bo!mNQ+jTrRCe1Xn+pbItJZ;gA&qH-=38fd0^K+$Sjf8o-#@DYNOL;OTIZ0(2RzXg_ies73hD^LA6J*vE*1l5K!j^%sm&LPH9"
    b"`DDqh)(yH!DrVv|aH(MkQgqNcIjoBcF?kl}0h&h<u^B#BPJq$LTHGmUni(nXNfjOb%;_&^S0EQ*K~;wN<;mv-4j+E@*+$t?VPRQ&"
    b"AM*7%=5>>C7aQ}5Aboaqc>y|eYvfYGz(zsjRpR*<C$n_3{xX(xei@Np61_=%(1*|Y1RUl-8={OWe%AGQaqdsE=X)U%n@lE*vR&9$"
    b";k&po1p`rwFV7buF5%*N8~sHUYjWMu;=3zh_>9{5>0QzWPPhoiY{SjSSRJ}3NbBo)781ChDal9~^~F8-%y8Q@ITKJy^h1W|IU5C-"
    b"%1PWXihUdP*~uq?Xnb((j~kOB@ym6sFG@wrzX9VB>jCLynBku0tl~Q<01>!Tu$<!^Bb%+Iv613NE21QCQV;*v1|TqB>RvRcMAOd7"
    b"mxn|ri;EC^!^}S<Xe2V;@$+f?bfaasC=D?#d^A)CIaG+K(1(O7zvFosmuljgy4bVkZO(SgEud&5qnKkA%x`=UqI-h<Ou2*_&r?QM"
    b"CBenJ=`T0oQP=%vH#}3b438J2EOU1Chmz{W6IsP`1bH`AZ_JZmRyo5q4*9>9z?`*Oyl>-p`S(vE<VQcrH!yS>$<q`(T0U8;PkK!="
    b"$<kujySE~X@Qy~R%HTCP%&r($j<%1>oD)=K3^gRY{c;;QS`tzXqYY^;`J`sb`%!J&buqg5Fg@q^$I9sMg%jn?I|D?iLi^#5kLC+w"
    b"vEF>niE0et?AVlCws#<OuxsCK@l^VkdHkfre?BIL?uX|sioz2auVyLpLBdyNfUFTyW<tHJsS7QQ0N<p_Lo97o9{k;UZUZ7<4~Ye}"
    b"hUphS`}Sn+&a=n;GV`$ed-p*9MM$+pG47&Jr|L}Qby*`RiHj{bp;SrICseBgV0(z8^K1G&Vz}K0j(`i&CcH%|B{&t7y^u0b*R?s%"
    b"nd|TG7Fd1J2AEO<NaN@To6)xRL#5N^@#B{!C8yJf$F<CUR`=9vMYCXtzmCZI5f%7CmUNTFyPff6_DT%HDJ+8~AQ0jw`G~#9_7i&h"
    b"7j?9=FOH7R6qR=S3zM8_9iG%GfTZ`o_x&Iw!dy_uaJ6`ek=N^O3(Rk<dsKxnu)-TgK>jZc;9$qDC-qlPKns>5hJ%cXD}Wry(s4iU"
    b";~>C;DrE?FcXMhZUKk(|)mC#7YcKWVlfL!TZ~N}y?nqdsFgZOXG_y&aJS!NAuV0ajIL?8a@$G#Y@hD4@RZYJusg&sX42o9KfZ0|+"
    b"Sd6kVJ3i>~*kqN2)T=h<YdxlFV2i8X?30T_3c)DT75wskE#fTO(6$&?p714wsoD&Byz0Y~1wNo??wv9AgEXn__q6(PYL_+yGGETO"
    b"9N{EPXbBR(Vo9**o+6Snq@M_Vvc3G|kBvy}I+^eZdn^B3OO0BKw-$xM-`K)N56%v?JlQk<lo`@y8WBplch|W`aj43<()NVbb`Qv4"
    b"`E=SvjSXQoXag%eihM8qYuX+h_=qCCe>v`oVYTw`JXey}3mBQem}RB2nH~qgRiCZVuJ*m|kFUL2Fn^NDBFx)#u3c*d(Klt0tO5uo"
    b"K31jc^M29Z=Tr$~SvTp0>ko)c&?Y<^c?C&9Y@TqkpfM9r!N}}@&rm?La(kxlgVY=2Ow1^P{>@B4ZS2QHxIDg{0@?Qk-qImNp1WOi"
    b"NiN#<Sp$yy<NPFYkX{b3-_V2ordaA#gCVHm$1I<ewpM~%j8A54y1$@kM(GcOLMWl}Y%>;28!8e?5^fyQ&Df~e&887uJZg5WH7T`w"
    b"S%dD^&Jexk>O<oKu1o~103*4dkAj#*9HzF(_jnm}UNhN2cp`rZ5ci&Or}7K(8_QmwsD4JC+Kg7$0>BUYZT{(xR_`T0)?Rxy)aivA"
    b"7}K%jAoRk-<<s5d2_1WI5;%u~)uk#WL$n{c>+uoOr-+G~r}4%4=iTRO%{AKDy!q7d`Z@~SWOoepPJ#KmFI6TO>S`CQ2`>*R(N<`1"
    b"U~*x210zElmm%xNO*ze#6~_*YDI;y;CsZhPQ-QzVu!I#FNzjA-+wrRAS?d3hr-#Uo#+&90wTe=B;g5Zd$NN9I<Mk2^(m47GpCk`y"
    b"35#VuXg%T+oFPj)`ew7>z_cEJC7Zpt?qQF(KT@amqKUF+qPos&r9q=hLg1mh7fUW<W=YJ_WgQ|$%Su$Ww-HKMih|dI?J=MeX>47L"
    b"F~*9hs5q(V14}{~X^Y8)buxVvPnt6=NWNQ?ZNb-)>TTo>s;ru#>i9M+H^^|oU=U7c!t+&Fyl)q~{i_`Kx3CE3Cu&a(kkr!=pg=Cr"
    b"**@^}02KC#(s-}+!~(TpXaG*A$RyI@99khubX5}d*$07%$$5(nEv0#KYm6V(6fJL`&!SWMD_3yW(x}U-^~MHLxRM82vR%L(E8=qE"
    b"u8_k^9vq1YWkqI&(t%BL&&ClGdWAvwF=u$Z`Rb+pwS}WG{oWNr{rV<dM=^P!O&-4-E<T5h9FGuiGB$=DURXLB!R(#CRUJz4?RCtF"
    b"u<?=`NyL=N;$htFYlPzMpWcuRCvB9m!%9x9t&U8@^qyLePP8+Ff7*+x?%;9)Xcg(Fu3!d}Dp8YTeRZ3ZC*@bE!F@H<NB~YffE20A"
    b"?v#tNod`bR#xx3VnTP2OX4a;{S8D7}=P?gI+6q@uo8v`F<es_qKu`=FT}20D=%3%aB(A$;V69E|X7~zVX;z^U!Y0CaF}UnsQp<S>"
    b"dG&3=AyOlLzqT?xgeWK%6OG(Z^y6L$>WbD;%Fe#|A3RHuWido81MIJ=FQOyV$#xA&#3GaKBhI#H6AUR(_cz@PRnVZ24YXJK6BDN)"
    b"xK>=tul?J%-oK52dlVJ2l`$6<X}L<o`LRp?*aGe_Cw|PGd(#6VVH8JF_@NlSEn=8%IcLnI87bwlKvfplJ3qTOL|8R_P-QZgOKluH"
    b"k2Tt&Oi&7)4*Ln6^L65h7j|LT6PDAnZBi1%Kv~+Rh9oCUtBKgoMjTD$M}W>Y6>7!r%*X!Qy0cEb&ETm>QjhK*`R;nWFHM)^+uLt#"
    b"#kDTBF8*2H-mcF5RlkLsm%pj?6m4)|#{Ldp<D1jFt1>lV_?-BRq}GIg=iE#D5=riEwg4xGNoB0Twzv7k-|9uiAWw*VrG9gPCB(Z!"
    b"x{{}2+`o+?^I|q8$A8mz{-uuRDO*oDl62EZ3S@d-r(7Jx(PxAezLB>bzw5tSIe=^>_TEZs#?CVg=bYEgvmsxj>;?MoJulGsc-eZp"
    b"gHmLgql`^C&*1f(WW6>wG#Be*5$8%5u}rQ-RX?*4l#f_bBZoP!-GIey(`Ji132`MU*|2eD#DBUWfU(~&82-O;e=p4aQV;QzHJY6i"
    b"w#odf{M+QMbLdz3pY@%;)$2UT5bwdsP4y`$edWl<ySuvC6LvME!kZzS8vucOZ<9W1@aD&{kxx)@X}#rJr%+xb0Lbe-Oh<_5=_0Qu"
    b"TZU{@my5(d0*@p=$|5fvtM5Lrrpc9=;=5{ZHL#%9sQ8R!hvcLw6(Pi$DxpuP2&22h%JfypM-AM|cEyCHdSCY{w)e+yHKc`sm2TNx"
    b"tCht7R@&9=&1&SYzMC8L2?BgKUNa%-?yNItBd9=)nA#xfDWe^sf`CAvM+e4BUK^!Fmc3QCwx(WxGe2En?@ju&Byzf)(54iw>wK4{"
    b"sl+0PY_cSY<R{wa7s%URzShTD@Hufs;xvo5#<kgGF(xND=I)EOVw@2X_;!CjL3OQ9-aV5Zk#3azV?dg)oB0imX+`&3N;Zu@7sFnh"
    b"X_zJy@hr{dyKviwvBP)%gV99WDC3s)iTS-RqvH9b`VThi)w`?bN$ZyWr%gDFvi^RPV9-aDKIMBJy{a47N~2%+m&5vJ&Vbg0WG7Hm"
    b"pbQmlI)f+<$LjKG8)mRlq>lRInAkd|XDUjjl8_ICu`heQkUed2F?_rz_~fQl%oS|3p*2%x7ShCm={b1O8T@c4Q?4NS1^5*jl6;HP"
    b"Zhf&8+~OyErCaxxwmllkkAkfZ_+dU*CQV@QJj#rD7CCGYHV6UU_Ha8#%alMS5+h#L-W$!Dn}N@ji&h2%@DjOmYr(LF{>W9VG9fp?"
    b"Y7+~p1d*z#a=2>BOgIa%J=@xcguFlI@9e}3uDm^la({8ScAIT|-SHf8*jOp;W#KhGcw@BvAFPy?d4rHsP;NB9>xWqj*(yY*2h>Ji"
    b"OrU|mAUtVL?K3svRB9~sy7Htt-1vQK%7&OnXlt~;^3lv9Tdh%|f7iu1?rcMUzNL?MYWC1p#y7(+Jli^D(na*-pBc}Mz72vFRMaKF"
    b";<-<qRM3%Ja%d5L&GITED$=_{;DqUQ)8x<Z;paaPZD$K_+CJeYHL=qOp>ddAXG~Ws<&$n0^6D!T^Fufq42AN}U3Ri~Wl5f6C>)||"
    b"ZtB>-Zn1-M3Q0iVSpZr&TKgcuogDJxv;X$yzWHsv?fxdGtoZQ?xc&6DpntmNK4<A0`ba>(fOvV}r<~$=kfm^J4>~C(^Y?nlpDUC>"
    b"F8%p1v^=L!5}FyII{xu7p|VVK^d)R}kkJ-}PM<+5(S%dRiCJ6WDhp|A95v=z<`e2U*ySm1CgeG}Se2vo4%}JBuE&!MLfg|BDgP2`"
    b"aAocwn-AmnW0|4X_Cw^#NaRRj6Kjx!I<zfD+{;SsVXo0eHM8?aJFzPaZ}o{vP%?hRKkM<A;uq6mo7EWolvL|*FiieS-JhIj0rEt%"
    b"2hxXS8#U;;4Pug{)cPUo+cO2vIfq1dl!7bCqXqiG)9gX`MP-amM90Iv+3TL7X@!$%$kpXmI2|R^HV?0zgL)3+NfWG+!uUZHCd+Aa"
    b"%#!t!cG<Cr$$Xx0>GX8+>OB$zB^IcYz42$Y%R5FtGL3Ym8~jrG=gRf?x%TR$N}@=BVwk#)Dg1Lo$SzfFoxYj=dkXWZS;2>@zOF~_"
    b"v=qc>Wr_c*JH5Np+gxOHr6$?o7*IMf*VTybrs6E8@$4YhB@YDTap7D5kTFaAc<cGq*I_^mNq#&oTi>$!Rs)g($NUC>HOjVnS#0wC"
    b"U<AA0579AWk2#l#;C9cu4<f!xj^d?kSZ4)%erUPidQ_)JyBug^3h+Chc;$UZVIW(%1@+2NvV<C!M};<7_Wu`IcNks8Ql{eYUF-D1"
    b"ruey)_^t~(4nm-n*^80=eWC`z<lR$Bv+S6tscYdwWE#-0$30JlU8$GnsBG%V!=I(u$v@O%DkE5)7m#~0L-SDu_6!bvSr`{B1oO~o"
    b"qgEa+AU@3toP);HI0nGP+!uL7MEDP-?ThiKQPMemT0uQH({?nT|4sM#A%diLMtTNEtL5pU)3W49J$OIwoA^8D-{cZ0nc>oDPPx#2"
    b"@6ox2DRCoZq*|W%oYNPil=mE=ozkiHr?fSi=QOLtFKX#WnUuQ1L;BNv>3VVWy$o6i2%Mu;%gc5|LzzE+hKpx*WH?a!Q<4TJRs(oM"
    b"|LsQoOv}kgvR^E>py_c9FaLBJFn945$)Q{4SPzpxem&`=J^O)vL(#~^D3v+_lUFj8XgUJ}mCuK!+HA9G9=4b++;@%j8WGvP@NBXo"
    b"6~ynyjHeW$O9)BMjl3nsJ>fq_zeHnKk1jkNQ0AAa?CNO_Guqv{K9ZK(-wRZd_6%!M{NsB@v7prMo$cV5PgNQQ$#AYCBcN%cTc;|#"
    b"+TE+*S*Vcl(FofHDzi<X2WMhI-kB5*x4=PA`3+o38T#e<vh{kpy87$q`Uaxx|2{cC0?3RDp8L{rlxP%2@$49$I?P!)C!omvdZUk}"
    b"oVly7R~KAocpQEtf(cu2y<l}QN)let?Q!h*2<w!l2w$_531rh~n_EHG^}bO_eIruwy`l*)^YgulTEAkwSkF1=AMKy3B$Wf2uN~{i"
    b"KJY`i&a#oeP67b={wl=WrNW7g4c0?n&CcLrCp#foFZ(dna;&Ba0P1q`D(F7@;>XUu@)neljX@2QS6+nnK3TtTKf^{1l>`#XtCAe~"
    b"S&<b95F+^7)}nzVZFXI8M!gCe0tYE2-4SeV%culL&23_3tZ75b=CJI9I)y3dx}0m@Bgc5Ib!mc6I#GkUoJW%hAy>aT#P^{Ur%_@!"
    b"q}Rlz#spT~=$V80?CGV(<sQf#1mMQYl*{gghcAOu#PIefRC_Yu@pKQqw?g?*&UFcwidq&8+h%-*+HF&YcxZkVCilYZ>c<y{4GE!-"
    b">t3qq)Vq%wb((eAdSY25!!m2WA4tufWU98#fxoe3Z?A3dCx*9<i1#zYth`?V)8CrpZhJ2`ycH#GdoMY>70CS#{AB{~0L6a}Pu~Gd"
    b"f8v?n1^yJEz6&_tW$gY0P~M@M{|prWG4x*n(;sBsUx7c^=Dz~Y-^16x0hHf(zF&a%TFUj8$oBt1;lIxyLB9j<CF|eM*8dSb|Ji`="
    b"0Po@J-%r@T1H5a%KLLNC=GPs6-S?pP0DmUu-_Op!pB*-`exq;y?$j>t=ZEpRe-OTZ^<9_uF~n~t_Fjtk?ZjN(<#yk7QJ24yzQ6j_"
    b"Ujftae)Tutcfb0Le|--z{(eH(81#Nd_$@X5KPvZq9Qa?|A?Po_Z_EFcz5WZZwUE4bf%ovye*o`p<69#6UEud^4Ej6p$E5xM{<8W!"
    b"mv@18zXkCw@a|Ub{xk6V)ZPy9C*Xfgw*3Y8;|SOSaEzqKeG_cFQR_zlMW;o@6n!7RK~*!`-K68sp~PP*Dawhif_RPa`1Z$vpw5fK"
    b"E`$bVWUe!@c)FGuD?xCuk9?)vio2v!32vIu($A@Ng+!e!>X88}twmXWn(;F3ZJu)#F8W_=_g|HAP2oFV_;!M7kt4aLKGw*Hi_Es1"
    b"@s4rzXYj_|kwz9a*M%@RVL$b(eWd2*xxtHR_>iYlRN_sK;6r#fD%xL>6wQ-2-Khn?L^T^~)ic6;qvmdc8>PBWzpdF$KYrkGR9Q>k"
    b"txQea&PT!cD+aexaLnYHIf$+vrS`#16p7T#wSf-?Nuv@sY6WIO$bzVn5nRz7CVnebGL)~)-Wim*5ljfuWnG$kyRNOppX{9~^rM?E"
    b"8mwg<E+I&VUyg~i+*Vohs`5ysg3wL|0!iW?u&Z_aYO>kLEqzUxVC+0Q$H8XIYC_>qaI=f@{33-Bt0az1rTP!n`|0`}(I?%5D-1&}"
    b"ek(DA)U#smRPT(}*P@cifHf+`)-$SLxV6|OGXCeU9TfeR%We<O4Pv_VN`jD|HngD_X)E#QG%an`W)pUY0GrUR8q9Q~`wvZhDX|43"
    b"RA!pdhu=SR{RH{)rfd7Ug)7kI3*;>j;V4j-=v(cu9r$_MBa~a6->R0j#3F9_mr<r{-w?uhTD*hg#&auV_!>RRa+(2aaxE-K;{2Tc"
    b"!IgXZg@htEDn5pm^rGmad-9hbUU3FA;z%Bg=Yqd|e%s}3nC?z9*$ZC$VpN==bJyEn7$Gj!r$r5wn_f=d?IL))ET}}$iX(5o>2|Zm"
    b"g(_WlfSIO2`7PiDkpdwfJ0Ud`HS2(Kw-#*=j-H>!tWpXYFyrec@o2J<r9=&dx>(j7O}}i-bzRag-(-?*edb;GFxU;I94J{nd999r"
    b"pg~+#wbD7B%udSeDgU0~LInX8_S$ixyfz9T-^%invtJ}%ZCY&AyQQM;Fd=Mxll?@U{r)L_y2k6m&B?F8kN9r$>rGA~n=hs0e_M_j"
    b"`IzqLe!XRaghH%~g%ulC`D&b^-1WS@`Sh?uvTq@zg7WYKf?Lb1V}|f{ZuurDW$;Ou8hT;ttidu9+}c)wd~+=V=-wVU7$~cnmiZ5n"
    b"78&T?-LAict(BrX2$3Ng_j?sWs_`jvwRS7nbImm`eOnT~3><TYQ=?ukk<XsCdb;%1>NArbhx=#}8)MJB2*n}T;Z8OsFQCGuN^o_$"
    b"zqC(0ScK0*EE=OsmeURDnKRFJyM=&g5XCDIVuN|OM|nk!Xv^>Guzd9WS*MGkIy>UDC6#$D^^q_w6t$-Qa7}$i+A{aO+ixYC!IgG3"
    b"v-yuA$wki#t`=>vKma?_OoZRm`ew)0)1~?)B+kPId#BCY%F3Nz7nJ+9O>&)?&$poL3|P^V^|<uxzV`fdR}DPivMW=LOk>1v_WRe@"
    b"<vm?(93vE^f4c3864UI`+XDuJMF;TrBuhzso%pR&ce+U5diiCL>$~GPJ27u-yY!%6#;LvALz-+ko~M&w20=wfL@}WLe(gtL2VS_4"
    b"d+fipSt2?+XTP!|-WF^xD=xS$XUrOcGf`s)%CetzU52!TA~y&(ENzg3ZY`Mlb$F@1oA$#)@x@!z*SbhSVnj~Dl*u*6FD5FY)K3N("
    b"#a~P}@4aI5?dUJ6yE2>Z+S`+EEmC$Gk~r6sgGvJD%k4&A9v!r>!}YySwqK6rEgwz(1xb@5Soj!WAA*WEiWZx;xxM$H_ckJRkzhO8"
    b"9MKiGgnF5&j~cchbS7BZ7zWy;8(F~yd3R9W1XbXa&-==R>5W{%CYx8QeczMv*Vxm=BB-dSF#G9iXE6`4<#5%O-4qFC((sP=JVbws"
    b"K3!->7=YyGSnx|v3jkjXdRSJVLvomv_Tz8uL-dl{+wUN*YY@LXww0ClZ&#G4@H!UJFmj+#BuAMoHHALS{)b2{&loN=yMOZY8aBQO"
    b"Zw*Zj8BG?l@5c-04v~so;zxZ)kFE}loKK=W89H<ONd*95n=y8m{nxGb$R1>71_%Bak%i)Y(A;QG^-R-qy4QGa$Q}q9<JIwadr=SV"
    b"9-h&E!!-T*Q*eZ_!DVCq&K^^CkL?hKkI4D4BCpz4%B=l3{R5HPs!bdgOY<9iu&ZHW5)t1tc*F){vd8oTZdLS({^1Ou`^G`v`}zay"
    b"eW%zM(d_N{pa0K|d1RoE4bB|f+lr+M)qYFoA6q}ptI8?A?*ao&%~oaelxJ8xqm;>oB^yx{3BxVJKe+|0V)2i?aIX@XzU)MJrgEZ>"
    b"D+_+M(0a*Lnlu8;t1w^9esUhUgDuYg{|S2=w<NReeH=BjF%wJ$ZPEnOCR9MdDMb@VFhuK|#t>5{Pz1!R1e@kelh8~}fQX7GO|+Le"
    b"lW!>m7@{?y0xC_KXy&BIG=f<(otn>l|AHUdd+GUcadC0E-22(je)e8_t#z+^;gEJxqji|p0JnjO3|iYv>@4`H74nGn?@wu14cd9v"
    b"diYZ}EKYIJ79+P;X?7D(5C>~0f>&&syzw{>pjJJ^l&Xhr%TYJ2#ZM-xI#Fj;$^5#OFgMB^jbpR5q{lH9D~oj%n6EjX;yuz(QwqR>"
    b"X~Z^jvE>@!?2xcq(S8yeIqCJp?dXWVTSYa(Jc5Fxf$O=4PqssT%}1=$4nb*6d;kR0I``0F7AcV3Jr~2J-JO*#jS;uG%Nu~|n;Eef"
    b"H;F7Nme81gHe%<G6f<rZ-2?#GNUg22bB=k%#1s9x6Mk4&pc;`I+F%5^b$}qjV4ANVtv`m9)1MNUV_;2vKRG@2!Y#5~HNOx94i==<"
    b"0Ie~L57>V2oyV+t=BT^*w&h;M<PB>S?&pKy3lEZFWe3;m<Tp=#wY+*CKb)JH+rwQ#X_lcN*O$-;0FpmYSRxpIJb%yUGw3cU7rA%_"
    b"VqoQ6O>lpw%@UNdq+Lw0(ok0$`aPfOP`uL|QC}?t{)rpZCCS#y`03vb0FY61UP^{yv|?z#Sq>v=@Ul^enP~iizSJ9O!|ZZzX?6t~"
    b"t1+`Qr*lI?qX3dL5NJbs?@Y#@ij+ValGsFqQBO2X86%eTflD$M48A5x36%Ax1kvyfCm2&xW9~>=RH)q+2*KLPL-~egCG!u~NLHHZ"
    b"w|}|iw9?e`72P8h>SxXR0SY6XcILN&<3ebQoB5&RaiPU-n22q@R$l>;>iM_L8wX|X5pJZyOqm27I@EbR;pwq*Bl%&-DQ8#C`UfL!"
    b"#ez7y?S`Y_pqwr4kKGfXh0lIDsqh9r2aJw}w%G$A5OFyT`A0&`C2LF6Ek0`h#J>RblMgWlJ{B_&6ZxH{=|z@o-wo;xNc8T`<#VA0"
    b";?lo*m%@f9(0&|KEMs8*(SNx$4>u_s4uR8ZP1X%M;n8gZmgiAreZYGrEKA<LoY4HrxTRz$<{Jp-EY8Ynx&LYQ5f}XX=lYghVo0>R"
    b"w#A-M0&H!yw?N9DZ;r0~v37Xy1<#PgbX&3lv>*_U1Ol~*Qf?xoK=bKtE90*o_jj)IoT-_8d7*(NTUpyuBrF#WbDB_Ca+q08w&<mJ"
    b"Sk*sIUVnFN6mIwIvQqqV*}nduw<VVV=8^;gUg`Ly7YQUyF*kQ^c8!76z0ch}GJG(bI#e-Q(Oku=`^&U#omK^%;r3&$0O~884#!B7"
    b"RWTw=4e!L8=?LkWbeBH~a5DyyRP7)}AXhRD&)NJ3xtwszAw6^-H@h?f63$WE*CkKG&Fyhn`uTmx1Cd?sXaHvz&ELw2A85Z`m5qC_"
    b"tt0X#liYV_xA2yGp7FLczR)o^getsLe6p|M-2dS!qi(Bqm;k;72TMS?mgsWebz6JI&_=(Go#q$G7dHIju98=G?G|5X>AfMS9??|f"
    b"^q-a%Q#y`i>j31rz-u57gAT7*+DM9&Y7NU1Z~pRcKL9HYmjMgw3u4q%2>W!>{(06X?)HD9rW*ic7(_eFQeLXcN@o-dPimfKO;^Z9"
    b"!+~CIIWUnq_fl~nB04e^GL)tGdAOo$S2oe|jeB!Nw4dP2;d?P-z*0+-Y<N9CFW$B{ZE`KZG7y-)I~<$nXUvw46B%`gofjTeq`ugH"
    b")cr_XqF-F#CR}Y?{B6Fls`4Has}%-{6I<O!E8>~45C}5vS|T}CX$(K$E)<X6GM8<3Q}Yg1gGKgW7(-PU&o1mkPh(8mHXWO#y64bh"
    b"HCdUI;);rrMC+t2DVH<_gN#%R4ZDLNIlk3U5QqlG&{Ie>&<15~%v1H`?|-<z4plC_+FN@m`p!ieG525pI_a`0wxczO4(|4<DiK$1"
    b"s*r2?Rm(@G`+RGvERAu4hMz`tZym6SzjKaP%v(c=1h=sAVt=+ZZwPTn^OLa~4v#-w$KBX|R$1j9SzgR!SO_ZY5K}tfZ!vAh^Ox3+"
    b"GRYl%_I4Dn2+DQV=`99vA>OUv?B!;PsPKYYm>&iO^puSQU00=Q5VB&|<(bm@sRnoWk)Quvf!|)26Wl5kw+pzDJn=0A)?5U22U+$S"
    b"5WUK-8v4F4@vm^(%z@c1t?G<9%+1Efb1AJ}n0dzkeNsTHhMt-=nD=}`=BwONV;D&Bq%5_tsw{v8oZ@dJ4C3ST;TNmjgn=-r8V|p$"
    b"g*iHDz`JE~TCkjjNx7EnE=d!~G?4^FtW|PYh~{wlH1pma-DYSHAgn)bL8N~|hzL^OYe^jd#v%GH)4vn7<K4nCSqa(-g;YFJRVbQw"
    b"=<AW5*LU27-dhB4>i=n!Je@qJ^Wal2!KrD~q$ZZ5Mn2i*PN_}5Z`eFNUYfLb<d@FJ5K~HjT&vRa{GV<EX#{Rp(M*e)#T^VgQxN|}"
    b"zxL|2f)N(nO#)d&6<z(TUv8f6!FL|@k=D)cDo{=yj|SwhlX@L25uJCUEc?IalsVwh=x%1}=D+?AFvD2y7o6I^&{%K*hdPxPGmkcy"
    b"TY8NmtXl^{I=lO6=&o3P`{s$e9$F$sK-T7`bLIhOe5#YDMVPKGs=N?bmh#(Z%7}?&G5=NLK5Al-P&>Gy*i+&Z9<AkuJQbET`4_4G"
    b"nR~}>)B0Z*4l4J|Hf$Z1VUx?DtnZ>{4*lWd*6#?F#-(n*siTFA6zcBA{^Q&A!td7ZsM_n!vIs5x{#r<Hi-EH5EUOyRb5N9pfEg~h"
    b"%My%9r0=heb&?u;@<n&+u1>;ei8)nAAGpKIi)H({GA*-1a7x*0mM9JRco^aLo~wXSO6{y_wpGd>8mUtR3p&YWeTMM?6Y2rbBsOTO"
    b"OuTBYlt0?FyODM)#dwmaEJXVPazt&F7=Cnpkh#70`gO(5*#WX;gQmBJ4CtV7zaXJ7RU(IhR()3aZM>;IJNsS&-46gSM|1aMMEol5"
    b"6=oMxx8E#GjuEHHiZ$-s6xgqK`c?2W^j;JS6}o-?n)hVQxZ^CzJ+dEiQIwom8Tq^JV0j$-nrIK3ON`|7db#(5IH%Y4R;Hijoh%en"
    b"Nz+(uOag-#{-hp|ED-*gzz&R+kecjKsQoY}HvM~D?HTVL07a4Cb20396@q}HQul`VUMBO4BhEkBBXnCJ;FY8&$Ad6HM}!UfMEV0W"
    b"YL<vF49)>i{r1*F7dqJ04EU|1PC~R9h?IqM5;{Bpk!f`|a<P+P-|xu;cGY-v7;CNeTJhiHlK@>5QmIo7n(K)gX{lyCv8-pF(evcn"
    b"Bm3PsK(iucVM`do9CFim)p)h3sG%-?J1x@S?#E8Q<L|IB3cZaBh1F?nOyKpdnctL`2i**9vcM@E6FYI%*kV81UqPhNnvfQF=yKe0"
    b"#qd3A{c7=hy!R>rd_2s1l?c8$)O+O+zRNf9UO9&UGG%0?AU;0#t>lB~-n){a_dT$8CGUq--<3Gui>tmTc{f=2frR@`$n^us+c@G!"
    b"lDD|Phmtq!mX9Tr*Ad*0CEQmb+?S~;t70;%gEFgwFRP<3tHUp=<1ecNFsmalt3xoWLoKUgEvthqtD`Ne!!7><R#_caS(P05KaiEx"
    b"p_SFKm5)~TTNq<iNMv<P<bQx7?@v$eJCfD$lGOo|)e)1AS1BxaW#9n+7PfeQjpV%pXsnKCtPW|cj%j=}xV+F6afRg}y!9kL+@^0O"
    b"AB^E$$@|;neaX9<;X}#Wh5fPQHC*_P<b%PvtpaYi7VrB$)6hGJ)`wulTQmlMcQ73kYia+Jm^%0nwWqT6)>h-qh_+K2iU+)0%qI$d"
    b"V@gdf3!a75=7n+5R>=~8;jRjgGauhopzH7aWoHH{Pu`zbpi5B4iS$+v^Ek`b3lpyo7_33dAk&*4<c1yj@q}rBH{{Vahp<U5Yx0Je"
    b"nIx1PU6y^D`4?$21w>%Gfy;L)FgRNI#T#Wx6Vfk^QU58e{POtNP60s4<O)tm&k6cl*+i@Axs^2vMbal9wl9*`cEz(;rhHDNy_3s~"
    b"=b$jMJeazNZR^+xTe~#)Q59Pd86_K98nTtzmCPXqr3dA>q3i~Gb8)wm95-ZaE_U5os)i!m>J#B}z-^L<OV;2jdA&br4b27pk14j0"
    b"=duK9W*Kv>rJ{;INtoknTiCJdQ!8Pqc~DN!uArgfzW}4Ws><d`XVOvG&Y2hanrfug>sl#1E)`hmW~nF^oS-a#v@J*DnhVpKc9alx"
    b"=JDAm-&QxebnnH39#5tEh-wy+q&s()h!{{$h<@V6t<{Xo&JDhL@O0#MdQA1iftv=&6NC|flRntP5&#<zgEw($*iR(dv)eV};!cM2"
    b"^4igPgH-0As0Z;<S^!_4tete44xX<ngmnSNlRxt#O)$$-1HQZ_?9QqK$$I*uGz&jT>3{-FKC}<srls!So*`nmYjV)hoF`e`rBwMk"
    b"GXEx%$+v7%6aTERXudLE^MdJPf8GLn1YO6nPwHxc&VzK6R3BTd&MgXQ$KloFhV@sx#z_)VGumgQbe&oAYpaMJfM{nmTnv_(`aBZj"
    b"*8i^3<Pm2oQ_WLrt|@qiW}sM*ZLHUN%vWkaKg;T5Qao{vL2WmsDm{JG-D{5Zz}?7m-rY*O;+j@UIcsWSO4}8<G4iKhhVqymTC{%{"
    b">^e5haHLNY+iY9tYU3e+XI0iN^t#c|_{Ey+^?dmr$e}8ZU*74I$u_L^&b|(nmv($cBr_WYbf+Z6IzSNI+~rM5o~ab{1$a=M`;Epa"
    b"gWvPkFelQ;iZ&CLf)(LPo;RQkOd{j*@IhW9@)+oJt+k>D1B-g*8CRXLW(K4t27=;=29-=JHF}5V@K_ULI<k{?-17)ld#FjW<5G-$"
    b"s>L{nKG}G%n&tWUFc~uGK5WN;sXL|mh2XTvE;B49_#!q8#)fbpLO0EbalU!it_YGsoLmMs;+j5{w$`>=f@{ehzDiKsOb@&nI#t^b"
    b"LhKsW-+#`OZ6@9sB6!3RsuJWn;NyA?=Tpcf>5jo1TFvDey0uO2)j{HA)rSk{KR3p;5o_6asivqDv!A0{Omdf}Fx2z1=Ql|GbsHBW"
    b"Mjxp5GnE+4j|byQ*EX}Nq4jk$#;ZQyMQ~LF9o^dLb-Cmz`qYWF7WzUq5m$HFGgH!0Of^b%);kCd-F>ln+q(W%tD^Nu;M1?r1_~##"
    b"IcVo4tZ%sb;uj~N9+6@3unPVY6UE!Cm%)%=omG1)Dz4f~b_9ThwYFJiQ1)ExFUX9%nTz8YO#f&53_tZntVKsDYw>23;9A=viHZK6"
    b"p4~mmDjeB5jFqpQA8QUY6w7jYAjY%9t;po330si3vbu+n+_m(nbG?{#3#z+W(vsa_I#x(pKR+9-6!(9-wy~k`e#|16A9FH*g{%l%"
    b")CJy)8De+G?uu})Z`OnopXZ(-hZJz~b{*KGMOf--{(ncFc;JCg>_vlPGWw<nYzLiB!Q`#~qGTY>f6q*VS00{G&I=c`C2O-S$SCxv"
    b"d2nFn$;SJ(#9M%jDnbydAmkc@;|t5kXJPu=DipiEg<iyWtWz`=$5Ku|hbp-k*of8d*aY2}r_=Q}ZKQe_O0v4U3iM^|W>Wu<>gkai"
    b"maaCWq%{1r!4u0qc&}gCqquc0<11nFIsM~3XLwopnUKh^b;3?9!a=}G^X9!|Dq%Z=V$VAj9XD&;aoB5gSXlg#8KB3_X(HT5^<W!Q"
    b"s*RD-(<_&O1j`x!rI-ltipRpRGn~T4L;Ls;Qbwrw4+Qj={-ABq6MU!}Rq3#c3Y+;4=*Z|6yqSZSv2e0t1V1OiYxo{dNnkHs0ELHM"
    b"sxc$lkunZOq-P@CCHHPWlcAtk8tPC<(4jPC<XNBvck2i`)ZsZ-*hElEM^0AfryDhqk62`*3O`tk4AX_Wj}EjYPZ45HDl4Rj%ponL"
    b"xHa+4-Yu7WSQK{%PBt^z)&D&)ax`XlNCoXyT>sPK?bCrI)Y@>IKyl+dvbKE;Ng4+uQ!4j<9dJ*c)P-QI1#OD(#WGArLVlXu)R{iV"
    b"C9BbG0;{OD(H%5_8gI?WJ@Mx@zy8h#{^y%3s-wzJ-|Wyy)`EwiU~Y*r16@*J*~*22t5df=Vsjaxw6?X7-AP{2+Ih?aLxC+4Xbv>c"
    b"EeRK=to(kP$7qEd-d!nxt1ATrwG3xmnqpm2PeKpW-F)ME%|ueHXC*qtx&PAb7q#h?4^Ke3SjH6(F@Hb~PjfERSETfbVmh775P2|*"
    b"Dw&eSEd^TJ_M`pu^@Xi+cuBNHGKQF9OcI$%I<Lrbo+XjZv#2iST2k123xTb?M(nBTX}`8s76eX|5v-Kj;v*IRP+boxFQyD$%U9Te"
    b"r`N6OmAo_tS8_{SHXr<lgTlIXQ!Sby)+b@T!b*L>*Cn%z)FL#(a}~#ADTk(UZqC;H+Cb9d_)DL!vS>_fBxn5{6o)raA+GnCmd;n@"
    b"oZpG)OSlX5AdOR)CnQ^k@~&QS`}U^1x1UP9S(A7HTN~-QqI0rrOuxBSbI{Nt%e6kkOl-W_zwVz~asgF?khW%KypqC=SB5M4&4-+3"
    b"mS02Y>tvn}{gYS8Ij=i>F8kC8Q9%6=l26Q`jDgy?2EYm)%B#dLKqM7nmk$@Evi1durn)jfDrVm0P=%nTr^@rgRxZ;l_f;!X6gJUs"
    b"6yH$w3H$ARSvmEcZC+fUQV`86qMF$Kw@@PbUU^*+Ha}f@eBV9~Dg>7XZZibp5q%@mg+zqJX{9P@hmg&^o=98+aPX%5;K8Ry(_r}e"
    b"^_=l?^qrE8#~;Yo)mK&Cs4S<R@x+C5Z%4m~ERT_)xrpAF9<W!KZ+aB|Ij#j$CcHWc>di0dpzs4m6U#6|fP!o$X^SGsGM{=$55^sY"
    b"H6Ll5B6liF==a?_y6j-QqB@4Y^^)Irk``pxEUuc4F!JI~xl8P%lwJzPZxizY@icWOf}^zRBV-3Na(g`;G4eElS^Ur1QN?CI<!`E}"
    b"#<kOrYAM{4;jT4L10kO22_(YZ89iOfMrL$?k#~}|{y5_q#>p;-QQ!F-1HZe2vDw0vt`}U=R9%`${?i?yv?r#q3WoaTnRvy}{%v7v"
    b"StC44)EQK~dujzw+}p3JJPTJ}PpnYhO_z<5bxFwEiR13cG>C%E-)SIF1BaX$-0s;+bvKEVQAa|LyQ!KQ=)l%&Q(yNdcMBI=2QW6D"
    b"=TT)7ydIcm2e_{V0+H3>AF)!*tTc0AlsT~5%u*UouUXC4!g~X#1war#g)=*f*ssAg(TSHTF!idK8qMU>b*p$==1^}ySDPIgE;vut"
    b"f<hp_NBbSUpM$MG-lmU5vH>&Zz*b0~Vm3dJ8}N-pSuIgYS;}zMK<(5TmvV5uBJXPLWa9Fgs;nZJvwD)0l6AgVFvQQVb|)g++7inN"
    b"XCM>pF=dypgg>qHSjmBV8G->E;RJ#BsvUMF=!B#Yq^=uf$;bQj7Q)1D>pp_C-|%&ocS^1EW53Vn0YFsOoT2k1$vo`0o#@|L2zx%c"
    b"oIoyD{kG^Ktr#~mSV6~i(>2hBUA-aoVCH0%-g8QD(_>Cw1-#zgnwLyGBfYeR^wS?ZCcVV!uRw~0wb%`_k8Shw+@N1+k(KSS_Ix~l"
    b"N&O0;xn9e&At{EPDk<M8P3Nn0QJ3(BEW9qMX&tP4;9R--_A>-&lckQpyFeQcdBiG%_JrQ`a_L^t67ZDF1}1Rt{eej7+8p*fA_|q9"
    b"=_ct0fjhdi32Dc=y_yKYWi@Hi6!Rp*sG|VLj(LY`92D-a^n@#449)yAlF^0u=`;TZrw28f4vpfqhzq;z99aOvm%^2{H^fDJQva8y"
    b"a*z^;?bFNpZ<P9OBk9riQj6#V4O8xYpSh)WjumF$s=IO^oICXO&9jp8*8Gl}pT>z_xbZT<@tsl8TO;r2Ad~4*X-q>FuKHH+jLhIR"
    b"S<%-)i+$)YZ#GL|bJ_=@vU5AVeytcj30x;lacFTFItS$n(g(rvGgDpD)M;Q{m`q;#hS2f8LeG8eaL&yvwNgE&p_No1A`71zRy+9!"
    b"5a|bs0tzNIlAs~!xGaV-e^KK<QGfjK_}`vk7J4~UWQ~H{RCDm==7?%N|8r`J?8P}hPn+Um=OQ#R8ltcBSWN0*s_u6^G3O`Yqn@}K"
    b"2Q*ttO65%%ezGHfXSI7K!XxcxD(O|)D$h|~d0+>u@?7~L<BiI6b7`cRWjV*ibCNEvQx$M-m<_u#Z#*j<XYFYiMTFQ=uD)O#JM|pE"
    b"a%ySppstJ=`#?hNlLMSPwedRm*%V?>k-I874C1FQ?lgOKS5Ax)Kl_|i|2Xb^(&v1ib%cAJa|Y)~8lt)Q-Yn(T;H91z>ej7!Ww}4C"
    b"WnSAoztCy9H2y*y1Ej^Yr{1KU9E6euFSf7Yl|(GwxZd4K8mV}CjzazGQ`Ch7j%AQT{t3{ixZbvDgI}IdxJa*hYKqW6NIyOBAKb|1"
    b"dMs23g%=K2iv+?6f_g43QKCXfpUh=J1A+kbXiIVKrN%QnLUsZ-vy{k~_^A=;*s{0%+jXO?B2L=jp;F-lo2MN3!Q%6sSVjIDp6nk4"
    b"$N_;w4ZPbUi?+a|OBh!0kW#8_MAaPIrC;+Jk$?H17nkThth}#1LcM(elf#xpeIqaKb}HVfY$QYm6^jmPk5o73fA0n<RqtZdph2-!"
    b"Jm4tHE3P=Tv}v@sE649IujXO7WkMlna#(Afc;e<I%QBANuFq{>3(#f@8%N?1BNpLA6bRli(W=39r^6`B(NI85)7ef(Ly9>nJBmK6"
    b"A|oEa3gn!vSAVMh*`2_NPw6Gg_<^*7Lc&;o#o3$*JuI;+Swr+Z5`8cZ0?BOYYv~>+-nIEUZKCsMReh~-_}ewZ!XJ2tg$0qq@^Uz@"
    b"^F{VGGfNB<k-DA%*CA_B@z9a+v%pqFK>>Y#cZ@wcxc;*GpV3%PN&H}EAFRA)eohN)75(>cW-l^3wIO-CZrj>Mb`G^IZL3qeAzW%Q"
    b"L~{C#aplFN#PtP<FS8nK^9wGGBXBnF?O%w&oAZTh;BH^Jn@FXWzKj?r+pj#U?a%EYsq-{P9EK3*#avtSL(1-O@mL@^Ls2jBv=)^^"
    b"8AgA|SXX0^=dzB<21QA#fP5ZLZerp2f!lxgPyK(tu2Xlidl-@BZD0s8Ix=ok$erp@Z}Xq)pA>$xCi2J+70ouA&BV*9cBwc;NRaYu"
    b"mu_G1FC}YUA){3TrhzI~*H*aJ&OA>KRgx~Oc^5Qwy_Ptu<T01V{_J0CT+1dx{zK?BFc?w-%<TjFwIMve4I0dRn(1ZkR3qgR4WT80"
    b"4!DwJcnm$VNA)PdBmDcjp35CRe6^^SNF%N;@%*oj9|L&kU=WPThCV!$DC!oVbJf`Ja*(RJj^9+gc68pgWCTu!VoBxHI&0-}Aw`W)"
    b"0$i_V+nj4|m$)ZOtMu_pGRo;M{`JqVJ^HT)fg7@K`P`+SvhN&a{}cXw|33fkx&M(h0ZfRycr(7LwfP1KwyBKo#DyvMiV_wUM?&2="
    b"32_6K!$UXOQrm5rO*9~%VA@qN-H3k`xi@PFsS7vAh`Nn)Ss28cw0-=LOO;uc#M!^Sszm0y6Nanz4cncem)Z+YWmjOeZ1F_%Cop%}"
    b"!`_G?iTuIB@aK@RNL_8~JSxvemQnb-!i(2-$se;nm5`~60QQbkFAzdb{0eWQ-0@mmo5A{`8;tKGG~8q#6YJ73z19J^XIU~?Rs+yw"
    b"?7v4XZafooW)Jc#PiRfN{)n{+n-?M&bdx10Gav`9oWsw-lWFoIwOLivKPavsUOXqSh_4M>^J{xH`^AH!rq3O{sxbRZB~f&}8>&8X"
    b"WU5?yE)kuK{MynZrGj<!<%h$26s@~^B4;wj=QQU-)LHr&0=?c7mH7>}czV9@WS6wqFVTQi57-6pDa7ZsBLR=L7nJS%A}lTPyz_?2"
    b"9_)8g1n)5&l_n?7M#1dVQ=;g=eJZ>z7DEAcdBsKk1|OwOP9|scI?e?e6ywLPG}qk3+?K1N<KV@9$SrMqi#Un0Z*2B&Y;MTszBR(^"
    b"!LB|^%dy}-<RDhdjhl$|s%pwh-?DBHOmLd<{>kSH@TVmcQ=deEQuCO%exq(uhXJ>ki?>c5GR<&nLb`KvFxPU<><iKLo|p%fq1k9F"
    b"J5P!>kq%Hpf3It!3}9QY+c}Bpk9UT%umWXs1sd+BZkrP+YS3thB!h{D7bL}j)FvEXSe;C+)u48fav`GW+iHX@8F6ViJS9q88FESG"
    b"%#dqP(slvf%$`*-d8BM<n>E_Qc<xrjWPRJ3A3Dc!HS@;tg&-XR9%z@|@=2|TD>5$7k0gcK?|YvCrdBf%^`Y_h%3=#H-D+a3=bk;G"
    b"xh`8^?M*c5@BdVkFq-2y7iQ8-79&_;ZI2ND$SUZnOCJkMpQwdKoG99RqMhFr*B)D9NoM>ixtTbcZS%z3(O+B-{Vru!eZDe^$P~6b"
    b"-#p}Zi-ylu?34(d8%W>X{`#-c7DRLaX<Ofnj#4Sn87BOUWrr^_oH*+a3W}t=jx>%JKEJ^&^@;myi`ps5O)e3KEGUjo7Rjq@wFVJQ"
    b"!a?5}pu_ehA37X>TpYuu`VTyJnLSbsqS+7e@^k6SJSHp6^@gpAV46dNwTHP#=vdFiPoAj^@{>XG+8*1Qv(Ez!(q@;5<tal-fr#er"
    b"r3{IeS+Pss>!(%&F<r*UDk$cX=T?z+eYS>$i$hS;ZXNwykR`u~8$;C{z9~$CNP#X_+LUHfxGwU^5*J*Wf?2xSBqMHRAamJ@rTTR}"
    b"XSy74<^zqv_1_XdD=Tff*~tj44P6n+eCa-}h-JP+ee@$vtkTG5-n{EKp9hw+%!jvU@9Wsoqm&a?LNi~P(ksE4uiQsPv1EoS>!n8q"
    b"@lX4e3|e|aA!&;VTXL=?8&&``UtwvXWHavsQ9b9});E$$(aHoa6Ffo(RVL+z_DFsxgkKEJ6xT#v^SY25)SGbU8V=8Rv|+-beT{a?"
    b"+h3+u7oKltroM!*M<pep^<q$;fx=f(pJe^L0a>HhHl7a}hG{j5$Aw``{H2a9UC8Pu%tP(eD7A^KHZ)3G-ozZVG0SBi{N>sh`Ag4d"
    b"v_dF{tEC7jq4Z|t@2WFcQ%1;`260T26d;MlTPYX(OZ%dZ5Cv6{1vf+N#1m}>t>jL-%IP4jmn##CG^aPo?s(7@s7ICr5)~3@)Q%1d"
    b"g+%pIbY`inCQCV;^#msAMqqVG0j9I?!|J1Z2X>BJaW{8es`*FAJXarEK53=jro8cOy2Z=+j(9UlyhLs<T_fr4(%KX;KpTy?$+axZ"
    b"wg^1C+k9Mfa?|w=7&5ANbCB}h0r;*C(_~K>`@ckU!Y@d$YH)OTLO^6ot!Op7)Iwn6VT<bpeYbT<%A|ntLFeRirfqKLoht<YC%F?5"
    b"RlJ{4S%>%5yg<B(9^BH-*1FE?rODrZco{esGcQtr--^eH+hsgh*%09-X{)#+UK7?<*VqBZA`|z45f_^_=9cS<TKj9Gp0$QepX@mq"
    b"FvA_z4Ca;Wi%~e>>yBY|RgJMeFMF;kuLy@N<xArFmYjl1t`+}kTP}b9Yc)8PmFFStB;j1%0W{6*37d?y$KYWjWG#Y%H#c~=wjKzS"
    b"a3y3Z|C2huwCkwOr7n#Pl$8<HH}LiUK&e-OsrwJK<&>L~D+hDdFCs1)1Cv1*?Zke!A0L$_t%StB0;+=(hX&5YohJq7hX*l@+dyKT"
    b"<nk%REW=rFbp<T;HB_yQ`2iKkQ%VG|6Gex$VggfxJWuLN)?M!Hz;8iv;z9KDfzlhI48;usH&HxFRDIuL_$5FbQJrX=L}FP8`K_|T"
    b"ez}UZpy#xIOBOwB9<BKyMj%8UCC+6(udOC-J~S^#*T5uWL0G(`JV#J5aY}v|`-FvW|29RY*@CsE?%E)I{<*1F(VXqOzD{7)<3r97"
    b"uiX1gZ{DnFNYcd3GkdIK12z^#V<v=4lNi6|YX)nxr~mmxviX+nqJEyPgh%~8ZjNNd+NsBjll#r5(~@&|Tgi$Fquo|PzgH~?vcD?G"
    b"g1~B+q0D?L1RRbhwHnC4w$ha9wGqujh)1J{$~e;0G!B_Y6D-Vk>`wNTc_*9p8AGIB1@s@5HO^g{F<6|B$1{4=O3sd>ed{j#vtFR4"
    b"92@7axvCNpH0LsUZ%($1z%Gb-XSQbb-!FLhq(y+i#&v+gW5+A}&Tk8(&87r;SqL35(#eJi*;E5IEb?CHwXWv9WkciasR0Nj^+91I"
    b"Ul8+!L76%r%uMFDNMw2O>-FcuPZ#7>H@BGlqR^O6<RS=CD8073EW4O!{<mvCYR;xh*5Ds$@(~=-wJn=qiI_ti3v=fM5Aj&Bc)S03"
    b"X`ndu@L!2aPLVKflgJc!7Q2OG<P|-?z1=UGaan)vICp;1Ha;#8hURPwzqCF>U9pRWH!u)(@x;-NVAm$v4QUg_1WNTGt(WlCst9us"
    b"qHMb1@91H;dc2~5dR5+urQ@efKjXfD54IxuKvUZdeS6LhKvPqC?_d8jqcr-r&hcX9K5zT(ZBb&Ha!6zzER;5%Vf7#1*(CUp_b>`o"
    b"!f82rWuqjsRT-Tl($a|WsEcA1aC+VSpVT#pCFLF`irL|u+woi0lfDama=#H+r^%xf1eG}P!p+9kZUP!Lj!wW}4r;S4v&8TIA<4OR"
    b"pNUu)$$uROSOKuFCsxk$!~%6smX@*Sn;ZTzpzQBKG&8bcHrr*i+ic_WG7I6$BbrDV>&cu3vGZ(Xwa2!7N6O)cGj-Pc^%KO~Cr3A?"
    b"Mg|k=$Gj(dpc>M<F^3O8dkO>jIA(F)B-)vcq5Yn#X|3GYRb`EWHOao80hLRt0yBthb*K$(o6&x4hMS?yK0i(|u3YNM@y#3`J!g(Z"
    b";xjt<Ch|d!^dP1zXhK@k`vx0-zIo{)-H0sLXWBG1#rtzwcur}woGyi0@v&l4L^6#c=jrY`I8%F)7Ao#_#`=l5;1F}a=46o6qhu}$"
    b"wWSHVI3E2WsQ(U?QJO;9tr;+-$n>(9foCy&^PA7}O{}Q{!A~p&zzs@y8d%5hR6gp}RDLQXG;}y0*A?yZ^Y){G22H#`OqQSJfuv(v"
    b"U<i_EZ!&RFk}Ln1am>pqm$F=Ck_p#2G!!8^fAzHZX5RLg#L;m<lR{8ks&0$vtu(6|5z?{pn>P?!_PPH@bG={q!@;z~R%G}$&=N6N"
    b"$%0(c)%{F^ZH4JDw+E|Px4U-}kN-8mzU9uHEUY@AM~K>tR^AUjZJAJHZAoe31B{Bg=QQ+tP4G18Ombe8o>7DW(+aZrP+R_;#&YxJ"
    b"7HI`iO}uJ&bfN27gi!6*riG(|_YT^UfA<zePfrRmKbbmsAT_k9xn0EFg6(l+Xu{Y{DYa&pUu}0V&kQZ!YIH8R+*BU#urv38MW5ev"
    b"<Lb0cmA3z@DQguS)j33CNK7i}M*DZ^k91>{FZ<U#!(&I9Yb?_K3#_0BdD9tm_bi-&-yZ&gnvhHI^df`Xob?iy>q{S)VfHU7nt;<g"
    b"&8J1-KOO&9J%zh9Zelod?soZbmxw_t{E<&N7=8x&2wjle3hDMK$v$8Y#6A<n_{eUmGxqs?`_$v&sRJ}*YKafTFH*>X#QPlCSyn8D"
    b"yF8Yg5l`z*cNnS#XKLzE56y<h3FVa5jYplJ2doE{fD_sda|<G_T4HNYw2tqVGONbUpKR}%hrvpe2r*8}E{vzq*x3+n1sT~E#h<89"
    b"k3KC=q6SG55=#gPkbb*tYiiFaY}fq4cTc{^e^Gn8h^GkLwIO~$KhD}TQViNKF;aAEn0ZU$tgNd|`k*o`<!urR0DKJ=AusS1mlxGW"
    b"L$pA18xt!*Q+eVSRSVR%R=?Et$|Ux=OD*9!pt-!utXomjj**SixdmIx+hF0KEt}XuxlK{(&hA>?Y+TAzhVxNYvEzQRgcws>J*cUf"
    b"mkr(~#>yxHBXZoa7Sg{vg|iE^McFjhJFcH24j06jGBLHovgq6SkgnbK_R7vFV5<Ix>_Cx|c!?2jI2XnpPUO#D)Ua;!YKJw5!G5P~"
    b"%O>3QlC4tB<^H@#-{$$bxuw8@En&7YEyXd|BkO9`B6fb6CG&2!If#iOd&d_1;-1Rt&R9FJP1;^ZpAVINo0^qw1_>m{iTgJ)bQl;6"
    b"7bVt~&C`LAJ@JV-1%<mewK}R82QR3qIvIJwRAk9^zl*;SV~P@^hEgKC4b4O&%X^6Bw6c^4)`Y?bLrrsu!j<qpY_d+X1Z}8G$7JEH"
    b"&FiP=1|ulE;nRXV-C%cpv4akoy|3BQR~p*C_pklNJgP!68gebN+pdV|mJ?&eK&w<~m2{FTC4vKO2jZ1oN(UE=z^Quv96^D*NCp2r"
    b"n$c5x-dz>XqQ(KEN}lTmkDN)L)9%MxFJKW$0s>TM;qk)Hh^h3{Wb&=%KNBY_S>%}*(E^HQKdq=i64fG;ymg?LTGbcG&Rl@iK5QO>"
    b"#+({JATjt!W@9w7Re;*7<A}dlbX0n^_*u#tg2;0=#D`_wUcJ4Siki8;6i3)yZ<n#(fhcF;hE!yibXkUe+t37l^F7QvGUvKqvmttx"
    b"<Q}_Sy4KloKVR+$8WkHdJDK1Q3dv!|UK1hdq2APTpk+ra535DVc{fwFsL6+_Oa=uv!0eL+ye_czhSb^drpA;vmXY26waH1j(v89&"
    b"(;)tk1iSw38Zed_>iuD1IcDn19+nhz;-*B=W%w@YqfQ>z%mPjaB5bb1TOyCEodUg6(CyusSq3#0csZbZn=R6-MG?{cz6E<vBI6RI"
    b"H)|>K8miZOh2Y-IOxSWe&f!e%4M(d^=1=SGP=(BqD)6@~;0!QBodEf$;M~&8&|iWm9f&x(r87a1lcobrIs)|yWm$GgLl47JGYR^r"
    b"@Z8eOyvj^<S@G0%C-}&YI9^*_A;@CjqFN^#h<&mNBILt%=x%1}E631V5!go??}R8qc0C>^$Fdr!)pH}pS`<Gi0|9h-JS1s~>%5#^"
    b"0{oW?3NF7fSx&cAk>%B^TPzp2P{l!d`28t`;&0|<w}kkE?49O7yg9Hzx{$nKHE{V=F6L4Jc9-MOyzG&l{{O3V@wV8-%XY5uq%E<l"
    b"+5fxV#ha2BMBKan{_DGEEXj1>KJ-!DjN(L1;q~9ZyMLtOWJUK75covOk@YKK%y05M-|2Jdn%Y8_H!WYWE{5|Rm)~tE?hjQD3JBeE"
    b"%gF|#+a4|XvAU!lqWcOs^J}O7!|N@f<?OJx`J*FEE9a-bQ*ncu;+k%4q5OXp-Js+7tn}q9(nzC;SMijx1#gZa-z$u~z>2KakcaYJ"
    b"S|w=%H99aOh;|icEzSJ{p+q~~?lVa|Q8xz1ZGwQ}Lnl~y#zIMzsdOU9LJLpruT8E0v|)(Ihb$~#@0RgHk8uglCmWoPZRFy6nG~*{"
    b"VfpXVucmE{_x$7eg+>au+BMckEc~ErgnEQ_tC(>x*ki*-{-nSCpv%K{`)pt-M_|P1fY4r55O4{X?>;Y-@oohVa`DjOn>lz1>T}?M"
    b"GY+W;4fJFVIm2a8Dt@}T+nS4N2+IxPB$zuho}r2f&$Y4Q=e38OfviQ7U+sa*{&3(@p9%=I+JWMln<$)eXFj%SGPD+|3}phE8yy1Y"
    b"p{oN<IQ#cn3fDCU1xV(T+=RT)E<iIe(REZZ&ujdpZ(X)!f~Lu5RaAN@&vwDq(sv{HEH&kU6gYX22xaWpvPn8Eg@R!lR>P&==GuO|"
    b"J6{$TskG}KlFx1$Bx?|tG>8Jt=^WNp=@akmAwDbT55KHEQsa~{d*>SW?SK4ShAYgB_J=4ZMP?>pJ{09&Ur{dSg{?m?q(`<ItMRuH"
    b"(u5wo<hD%sE7tqvy_3&&+sUt0uUw1B3-$hNv(E~Q>(@~=00-!5m((F3_UU5Qw<*wn=oL@C4!eNr`fRiBQZc**n++jeqPY6MIU=!R"
    b"{*fEnKp=21sLLK9)fY+Wi1QE4uA9v2i+M!9xQ>aul<f;~!t4i<kK)b6JGIODCFx7#;~}3{eJX;wT~FsVqu=$Um>afka2@UyXLvk|"
    b"51apFsg4ATygbq;t(*32a+n6@n{ApCz!JVBZD?CegJvgR6Isot2FLj3L9DDz;0)8T&dx+RI^iD+49RGl+{~v;(gWUJ&)$sbw!gZI"
    b"u+jsr>v1|A4h#qc#Kd>vw+s#0ViV`h#rL`vOciXv2kpq{muK{HJJ!9zhHMb7nOKZ)N|?JvJ#m(bxNX2qK@ESoeblad`HWs}7cSa8"
    b"blWj9RcdM?U$Z+BZ|&~d_qk8qq0WUsucc%gS4$J_SUcIg6c-_vx432+xpVBW_i%an^2}HWufle!beJT~dT9N#hXIWlV0&PiPo^lO"
    b"`y3u2O)HZS&7Y4c@|7pcL5V}~a}6j;`vN&JwyiEkH!OKH57wfd`}aPEeBg7w$K4;64jnFt3*uWUQHL$tg2UUo##pIq|L;Z7pQ6B}"
    b"aaIj4EFGS+%LnJp#Y(!z*T=n&ANF^x2@t5uK?1cQq=7@t-8h%GpLJd%)d(P)ayCF9kRnSaILE+BZx!Ip`bgO)-&g8!_j16Lck;Ny"
    b"K6j~qjenZiwP{&LJpiVLfjuNwx4A;pZ^Yz6&Y_D+lNB-e=Rd!H9z@OI^LPU$Nf2W%!+s`uNKzoTl1qbZN&eqLmd66Zk#K#Y7+^=0"
    b"%a*`<IT2+~8@|unWO9s23WaIR-8o-WkJPWfmm*`@B~(s8!D#44Soh%qU!+ASmnQEN;Jc(HY$Sd|z<lhpIoK!t{KMtp3?NK!kHDsx"
    b"eA#@<2=2EY(4(Y)o=vajb7aEmK<#wRrTsM4#KKo<cEbRGFuzJ@4nO6r&k*p)rMVRIt-nf(FI+t^?7jDq?;KQW3k**s!l7N~;nf9t"
    b"vHt~4VI<~$wKoIQYYS{E3CuA0bO&+_#1=zi+JnNWSXMpj^uIwSHe~r#B*k`=e$MtXUQDab$7ePCmHf5OsOub?s9pZKkLIBA3HYJv"
    b"{9m&)x=;rc0HDV0af}rT<j#?_<AK$2Q0_k%#op13fhK(nVDhaC<vJE8mX^h7EHpRtt58=vrJ`0Yls93(!5yNQt=y&Jzj!Fq_RHU+"
    b"px0|@MEEk%1!-SaXqEJLN)3^4OPwz3xzjJR@jrhlBjG+w;b(>7J}y!8mZt>(_?Anmc*ElYp-_G)DQtQTQo4R(OEa~quBUk8G7eiM"
    b"c?Ihh-+QTGVx*z9|JtB&4Un&lO&2%?69USiA6v7LToulktV93+%Rdw&T%I%G($Av^;L8n@de#B}$dMZR95F>;oOL{&r`(e|Dc|lI"
    b"VC4bnpsbhUtQE#D-34hW)Ft}!Q`Z6T+n2U`YdgTs1zQyh=m!QbJ*qa`X-}74L(WasJ>HN}oD!={Mark<$H!E+?J2in>D-^F#WMx8"
    b"tzi11zA$wt^cuf{IGDr;6}xc?A~P`0bTwxmc+EI!%EMb_EgAFmJRY3hR&(@+lifH{|C*ov-;yu0T)i{_0&y<1WV$pr7ClgdLzjJd"
    b"Xu|@k=?t{AyHuS?X|V_KQ?x$Z)}IL#QhmTLzLtTi;R@joODbkb|1N1@8Jx^9&F}g>h}lQ!bZW2bQ&R1n>OPxIPg@)Bw?De<MC>u&"
    b"<r*JOt5qPJSbjTe^@vCLNTX}Y0HZ`cyuxO1y5_pO^yMeSSdR=={0FcRZFP(|GlJQ+DnjF#nws(=LHSn9HTu^;(?0+M7l2zJVtKTh"
    b"5_COfDyTB36=WHA<`;$hdwTt<?7>$C+A8qdOABp94&iH}&&rnhE3VJVAl$3kX)D_1uj{9+#3y`HLv1DN{0)m}B{1$yk+l`<^H({b"
    b"D+6*b^*Uf>NbW5^=_7{WyY<^Xw%^~W;r1~w_f8$Rk1Y5%siG@^bFb`@kA-i`$*m-OQ&Mh4;T!Y+rM<e!B6>;1S`EVmtnR_(y%DYm"
    b")&f@b;b89wKjweEEBuH8_MY%#&=#<YABWHVK==`G3s{lm_-+Nf)eu_13XH}#&uqn%;n&aXBjLL^Enp>gj`gl^HBRwrWfI@{3At66"
    b"#jBJ{d`Tf*rDWo((`hw0?`_q;RT#s7l_9-%tN*RS8wRXIqkK&R2CRhMy=DRfRv=TF-^*QHjSswn@GT`6uqqStE!}WsV(_Yb%q4sk"
    b"u&OimmXWwJLwH4ECjNc);mWWmU`6NYb;YXHSe@@u7gr?ZuFCCvm)f{uHPn?$O1_Hvyifo9Anda;H}qB9=L6yUlv}_%-oi&GBw&@4"
    b"+2unJ@V=k%{yF!7@V&F+BjJ1HL02V=eo)@>!)@mMfzbK>-hHn|(1*)*6~gH<H~mB5yNk#rgw)y^t%dRI)<WG^d5=<tp2do#mF>9`"
    b"hdk9e$zjnkSK3kJW01B7MZzdgLrwYY9V^d7P5b=Lp)}wAIW)B`YN(}rf{w~lvPh7-JNkNkh7<&F)XqlhMPgS4)pu6cMEEW|Y=HG!"
    b"=9<3GQcNSp-_k-!2|2A;N1Lj}Z~AfWbKB;dTkKKD9h3t_!fik7BRzyM{P-Q{1n+eIj?qa1?uSFpr#pyjQBlGz5|J;CO?LW>sS2u6"
    b"1pUw?%!Ta%#QT!yF#e{lb?_guifj(16Zgmg+|pKPswZ&E>oyUd=vWcY!;p@M%RHpXdXU@4LXDcpAT8FRveYE!6m0twgcSs^o27^Q"
    b"h$JyPTuXFT;cyJHGxXM60vr*RQ@itNK0Gq)CJA{elI)MZv*k)l+I6e~cx~n)P<Go48%nr{?yh4FC9oLihI2jR*h3Fa7G!l*`FB)4"
    b"kOY?BG~{D|Vtj)<gk4~(5I=!k%H8s;F#vgSV*?ZsOsL})aIpKx7t^ygvc`lyVvIUZjFk-82<jT_<J*zuIRaPnK$aJ+%IEbzO6qMq"
    b">=#F;2R((0{EQv>GS9yfxKnYh)I?!#r+-HSF(sMFnNN)47#7x-PwpH<>ypQ8Bb%R9@oJU({NbkB@ayDwbgqUHg#mVt%;zbq&g(b#"
    b">?R|oX`bbwMOJB~RjZrOZvl6hO^i{fYUg8tu0#1`y>CYGxpH6cDGg3!X#;Y63;26Wc(tDvpL))1$pp_gpv3r!`V!W4<8Xh)@Xb$C"
    b"zfF3P+*<F9*s%_i=XXD_SlW4RE~DTt-UNIuw7@`}-^T(zHqn|x3bM*O+pIe4WB=bt=M&TkurDN1K7JGu_uKWt#IRINHYtFK8J?N4"
    b"?XMC>^r8N7CnoL?D}awRrnXk!U^_T%^No4b^P{HqqiZ0w9`+W#HRA8@1Jj9TQ)<x&Y5!wXhkBx~?qK3g{^DBY+@`tQt!LbYfn1u3"
    b"u``A<Y&$CdX7+)gYN#P^ZC_X_NvR1$?=HfC*PT9C{)Bm!(9(<!y$5A=Ob5vE3*Z+(4iMu5-ebkiQA%n}dh@{3lSy0mja9%pvZi3<"
    b"@)o9S;bMDGm*7{!IL0}Aj!4>)=i4wJGMMbYue>l8tq7`>I%ve~)^O8(2b|g6bvy-9rN4p+uCK^j3_oxrp6+L@*_Vt!gNgR>;csup"
    b"CXo7f`ASs}xfSsOc^C3hCF?qCJyIvSXUMLWDfUQ;q4NxBTR*db2hKcKg4bzzl_~k8M?RawEx1j8fGeD_@d${;DJqf<9hu49>h)_!"
    b"{VAsI!0&{?6c4a-{)~h(6vOFMEYS8C2TMzIsON)_Iqy;LHV6V+9x?@!V)r+pVfPQpEhbAB1wFQB>?*E!05qzXjigX`Se2rsqC#He"
    b"HCv~jsKnyV|8Bq)5Tawwp7XXx+|xcvNeq=*$65NOBbxt{cu(F#TQ;i`6nE0S*=H0Tzj<KO>dLj|I+Av9t?~x!hr`%L#dT+4IigrJ"
    b"+SZ7x$DA%sNi(zx6`!1sYnOS}l$`yP8+O3%x6d#L(oY986z<x9FYxL*`{zjHx_Vn~Hz}b>1AcaNhpeFf&uyLiDyyj02g#(+qexo!"
    b"p56mflk+vo{T;h?br0DMaS3C-SAL3|^4Jt0ZRuc~{yFKqe#7jEa>MCAjk(CuD#m4$Kl<m=Js9F)W)ri~Fba)?L_-^jZ>D`|-#^u-"
    b"V(e9o0IA^)o;J9RJb3(v!zIb`bNuy1BL$S!U0?my5Ja>V6N=y`3e!*zqKM~`57q9P>xif#T!Uqte;A30CLFHT$cPEbhP;4+P8ld%"
    b"Sd1|qxmQCqr}DgVYT@C;C{E#D*&{QOg4Vsq?H$a;pK|~3L6sZ{o<tw@^Sbbb(LA8TYQqxlQATioR@Qtm!ACSz`QoC*CUaLdGP!rR"
    b"F&jy|zq>6PDWfB0dK~QnxVNH8d1_-S3=^#%-g95uR#{aXW!&G?)^iMUAc*WRl$<W?mQU=rcZC%|X&hodpHnBO>VcVKfNd8)%|T?A"
    b"NwFkucpm)J`2PQDO>`(1S$CJ09W+_2!r{*ri=~Q?%dNMy<p{*YnYx&XL{U%~5-uBW&eDvig21rfu6XXdLr3oCsly$097r1{Cu3p$"
    b"&g}D1R#9X|r5Ro;v4(S&${U2MeR2X?17&a^@)2%epl^Tm4C(HXcv+yXCdyxDS+LSBZ)Rl@awL?e*<d*lw1Ylngkv$c*yS>4N@W)o"
    b"88(3fwYg;wM$H=$+B=1y?`8UPU31`}#m1+}WF=|8B9*-l#VS^IcUTJ(7EJI>aji#&&mxbaF<RE%td2W{V23yY+F_0fJc5+n5VhGA"
    b"3m4DcOYM(E544^5kM>#1_bAQLBE-ZU=BW1Mv#sJL<~1xVUR0bbeb`LDpHu-+qf*mzd2!)Nc`H$y7oJfdSq}jTE$8=!)x>mvS)$=>"
    b"Pm<TK`#x(r2-Jq^=dy4T=EXL_kn1@KKT+uE;zulRIk4f6n!-(u4TW)cTI?GefMab(ejE>-K5z|Kf0FlSthsD0Qbqk^hCJCS*_tg+"
    b"vM|Jt*yotH?r6^Dm=r)6jORps-@o-j;8nA2avKKYsU%LSK@?N|#RosN@21-ci|2B-5vH5YiS*Zl^$AZiT2cFlWQ&_sSO|v>-<jwn"
    b"?2Eni4e;t2P0gcEzZ=`LxSo1BSrCeZ`AN|dUo7n&Hu;D`a^`UI&#JkEh3Oi2b7OeKoJtwgm$GoaXyguExHo0IHn0yjfJ|d8$OZ<1"
    b"%?aCoMv3P}p?KpVErJ^Gs2PIE?}pVl2W=n^&gfzKL=f0(aXjfUC6q)q<yt~FvDyF7RcNK#nb+8wqeIc`Y5hQd3)x)E$&{q9J-f!R"
    b"((nd=;^B4YK;|3`J)f{_NpYNJ>Us<-1y+k<c-Dtjb1z5uvLl-suU)C>e1?LDcU_!+IJ~J=8?r&<>-X#DaY)E7tY_^;_R}tw3S=Hl"
    b"6xRi}UiJ>K1O~^#;p?<E1?sK@a`I~LV1AmJ4*9vE2dWHBjGGPQfEPj;_M&3@<MMS<-#=0YPU5%VzyC?O1||$3l|jJ`{aE7VswfJH"
    b"-#0sU?yw03Igwo8E!wofFU|(ur^WusFX49V$n73cYeId#vcq*5cx7&y3et4is@MZ<=-RO7|LRhc(d-8a2=#beu2&Ts-?u{@fq`h@"
    b"r-&)F#pK|+QF&8K%9oIP*?Yj);12bqjrZ+*-kPH7f>bF1A?ZlQu;|rd2{}@lx06KVW?DCA?Ye@zo2WSYMfezgMqfI#Q@g=;c7wV@"
    b"M*N{%V7gsO3@2qC+jrI0QR%hi9wc{NJxZLczI7lHerc1kG_ND04_-@bkzPAZjH2Z3lvu>-r@EH5OQBsEJ#}PHHYs`A=pWfuQO`-A"
    b"lm*+-YWRgGH)8q({buS;C<hN?rI{r}bMwKl&yGYR4WY)k#lZg(MS}t7J+<2gev3O@g-^$iT>MlOJ&M=i@JT7;?}RbYlhhhJx$c4C"
    b"1|sg1Z#IU0q=dU2sqoQ~t3J2OFl<mq>dYEF#HtwEbr3u{td!A)NOF_f=zzO4UW1-2Wkr^0aLS}SfVh=mS|2Zso6tmXlu{f)ZHN)>"
    b"ZK|#E6%4LLaww?H;iRZt*Ge}!m}q3<(_a!drDDVfPj?8PY^W+tTin0v%1EhhMscVJQ=zOigomef%&#GbJO;vMcNeMikVx&8cxDI1"
    b"TRKobWQ1PjPG#Rg@Waa`#2JE<rOfAlG5bOXk8hOId=S4E+rGL`MuQHNo02c$8XlTpv^gtOUe)}pG7jRG&;X1qmV{LFT#x#h09_nb"
    b"mT94XrKB7}F)M$jm4w5;yXuL{AgaFL5X1Vqu(WC%GOpzXo7I8fz%$Iogo&-;gZ(WS^C4dK<OH^2;Ang?5pg*pysW<56hZ{fa|h0!"
    b"lL?92P2)a6*BD%yd|KZC-1P}_+bJ8Qh>P-(N$3}XdbQ(~_)6wF>m>XZU2k4rxyc5K%j*6KBZP-MB|hjfZw@QZbF1DY_@Q{(bWp+~"
    b"jcQPb@G~N(wUd9->ku){F=(Q-Cr+IX=S`+iB+}w!qlzS*AReE51WY`o-qBe*dn5<Fxx45joO-E{8L$BsR?UrOUjYZhgim@pWs#2+"
    b"g{Om(fyRSrwc;;+tWBE1-H(Kr&f>kipKZKiyzjYZ@N2R{(xVq0#V@j|5o$3%^2>Zq)dhcL@Qz2Q1?0MZ5m*0ZKVf$FqCHPjTT>)^"
    b";vg_tWcp&E%>(T#&5kSb9s7?lO;%5|%;pK{9u2#iD-ilE`jh151ZglMo`7GtA*bS_V{pd`%8q>gM>?NccjWgN-o&Kf2wihaR|@_A"
    b"2>bSjr0@OzZf2<oW}uduVA4{#2$~nX0D*>Rot2@cPEbU|vJ|(r(<h;&g@`CLHPJ5Tly^|T3!2LdpwbBwO<jiM1k)~S+c|&17j4^V"
    b"JJnagAAIqAzus@&ulMtHdtAh0?YKrras{Hy<LBAk{q{34sJ`<dM1|A$YR?olmUCTs>ETb;?>*bsh-j|t+7TPRgfl#I%4eMva%Eh}"
    b"8&c95@F9t5+#Xwebt^M&NQ2U7MrKiHKzIs1xDkM`JuB311mE}W@fP+-(k;`jmri5uy6Yu*+EYd=(RtvwYC(Dqutk(d2&;hII3_(j"
    b"N(f+M&=F_L(+iJzA#dE;{r98f6s+?d9PHk$4xvdr%NRSdw%@yOyKhZL&~D=2qJXh-=5tx6M{sMdCF$+R3r*3LHRaN|4z5bM+gEov"
    b"`vjXGOc2WOx}2A0K0-t$OX;UQRIfux@+Y6i=FE3IgvTE&-C0~xOB%+Q8<5}rUG4YMeh09d>8QgsnE0JnhVh+J_d%L0BQh~l)z})q"
    b"@#V!R@W3aK*k1ghoS|1q=x~eR&YL7Vj<BJm5>PF%hWZnK_Nv>~PJI0t#m_A9bxR{L2kHQBy$2K~W-l1Vd;YJeCL)ATqn|4(*r%8-"
    b"4!nO#3#DMVm^IJfn>#BMVRw)g#@<0_LZ}aV|J#e?N~LE}!PTRMYlS0n)Eu9E^1@VJZD|TYNz#WaNG!YIwk{FKI3%mP0TS7H-0^dX"
    b"+W*Tv1nJO(o96XabaudwV4?-KMl7-A@CSI+461l}5BA8+STk-XEpXVs78HnjMM5U9nIPzOx_J%0W66r^`b@T^B*f1bPxzTxzDkrM"
    b"N9QtHZ?_uK@+Rhz5>Ij*7GxaWeW>p(E#B@4S!HMbvN~*1i8<iIuB~adtHxpjx*<OsgSl9Jy4o9wp$SK(F|P{GD(AL(3!SPE-Rauw"
    b"y`#BOWu+A^@4STUMg$ku`s_X*HEcndzx4Hy2pu%zVYirQYF3Q?K2DSiH=1&gN^o5y*nnI-g?SUoGG=5|hCZu#PzQ!awPg)Er_cWL"
    b"=d%<jQrrtJu4T3l33YMoK!A3~`F4e0Xdr;CRLJCK<(<1?b8itA@3qFrS*z;vKlRRbZVvXZ6ozNv!3sf)e*1K=@w%cYg#yT%AAXo#"
    b"j87R8zxL+28JQ5pDM9JZo3D}^;HQV$xUW1Kz`?kDr`hV%RG_}2v~~ZZxW)u2yn}=7eE~n@0!hU03VGX1NOx<4IyX0xCT_1ZGxXZs"
    b"C)u?Xq*u`NtkUwBVj8{zU|BkdT|DX5=jdEpa{cOT_wYGKz9vUxAE;LKh!tzQiv7uO`J`$T>vb^kLBcd3Wty>;ri?;_q-~?-(-q_K"
    b"P*;YVOnPH_F6N1&^J+E}FGXp3Mj^$lXQG^zlVevjoO@|yZker~q7KFFqO9b^L8HSh;AJ(0bUmg*%Op%Oe2cSOB-!kWP-{XznB*7i"
    b"*nsEmADF5Cx~C;7K*ER*vrKh%7d*X5VvQ4K&|iju@m~-P^4_*;>HS&<>`4BQB+KZeib5j)<uXItKF@xDJ&1+fW=kA$D6|_)5MxJR"
    b"!5yci1KTfU8RG%pf*U=0M!R1E1PM{S0oB;tJ$>JW|5!$SP?zF3nz-g8zLxV(&Q+sbUV!tkM`_F*|EMfwVaKgAJE&K`mpN1tpZwi*"
    b"!ONF(Eudcwf20n$dbGMt1;y;T;l*BE-VPY3SOM@Jh;L0r)%6*M5i{ZxQh}kTx;nY`SuR}R<(xp4qPim-eZMXD>TZ7KpdSG*X&)v`"
    b"mh^maR3&u7#gC570I`AA33u>GjrM#=_T&BW5o3JiB?i*5zaGL`5k5DauimYRq31l9DOwwm1`3dKOu=J+9w?!A{3R4r)}1&a&%I}9"
    b"4&F9!Io_3ZmxaJN6AvIC4^ds(EJ5BW5>e@M%(-LBLyhIS%fq;QP^Y;K9D6^5lF*4RN^e9bo>JcgmfmIeTyDTQ?$C0D%HVWHBvrfG"
    b"mJ)1Vm=ip8z2sLXb~RzP!)2NM;z4;PmW0a<Ff^$LKw?>xd~N^na=9-Hg-h2=sc67OO_&TcT29opbR2A%Psux-njc&T4{08ro^ggq"
    b"W*5eHA`=B3(gv>_Y=3u0bN_b}2)|OMzP>&<A!{!2E~mN}QRp74!g3<0aG7>`Cw?JT-R$hjnhW((u|Y%bH}AmrL?y6q(k|iI=K%<O"
    b"i03NKC+|5utfn_+jgaMFuTZTx9;u0($;8HDl;QgW#umJnj-4l|{bxC~@ZQgO$0VV&y>%dAGPm3(@Nw9|koGRuGF4OVjSgd8(p3MO"
    b"fX)5xfe>-t%MJu|ZTH`W!@UPs1&(F3@9%(vWR;Z>$2uj&k_RGT{m>veNEtD3{hvy2ZeM24!W(Mfw-8=Z`?pU=ne&oLxU{@CgHt{>"
    b"gfkAy@{zqKEEvMo2YSl3*%7$v=WG3hl61+y_*5@AOP;ouh>h@(9DTBKuZu?5p}33zTzq^F6`FPP{tAO?Lfa8tx&XNQ9$!U6SH4h|"
    b"bMFohd^>ZmVyf!Im>%Cu<|j_YGD_xK%l(uGedn}GN6v+vm{<$OoxFK{DNNYGuI88i2!`P@v$J}&s2^22r#yAgQq>oRrcj#31w0&n"
    b"rQ71qUIa*;iG#4^<^8cDq(Bf><&<aP*NNH=AjWu1qi(@~c2WpH&K3E0-C0VqTkp`->XMhnj#}>*N2_t7Kw%v!Ye!_A`&V)NJzIDn"
    b"qY)SNn5GfLjJizW$Bj*QYr|rVyQsbis^dy}`Gl^v*B-4q-Zr8p1dSayqWvNA+KXgAe>aa|zYvbUe<4d>DVN7VouP?sx|w4!RSzK#"
    b"q$4miD%;v@rFnK&UMXNjl>ZU|hBNmVsK~&Yb2(&F9Z24c8Th}Wo$eO8$8xg~4aC>d1HBf9#?JU^k7Pk8gtvds1B6)Vq)dQr(3la1"
    b"7P==y_(j6VQATcx6h3E+%q>369z1oFS&BM#gk6yX8R)lPi0T?{d*dynw$%g<N7W9a0LMSeN=ZCbshq&tk860C<IP|^!sk2RU&ZPx"
    b"u7`Ff)@&_(1z>Ey>=O9Ecv-H>R#?;IsbS!BE|mV$Js+K7VMw8q`{eLBJh<zmJa#dX9t3*ndBa7474$SlPi7ZJAMh1lQxF{!ziOyf"
    b"meJOx9S~8Hg#F3FFZ=$6J$N)7HqBS~PfKWPQz8QRWqM`m=QT&mt4c0Wn(cS_v?N5X1XLEE>HB&7A-r8WbnfNRv5e7d-&7(RRl;g$"
    b"9CuiK3KU+5(&mU^E{z1zlIXxtB7Kask0gq~we*uKv{Rl>a^l6+O~T956ftH-br=H-o*8M0A1c<MlLI3M-+q>C`TIQ+iGQZSr=OXg"
    b">5>vBfG<9q81Jw0itvmRvvTfp100ScWhHCTnTV1siNV<`WnfCuyX%e|FLwM#$+prxcl(F#{&0vO@lIv+&ee>B(}JCT^|z)xtd!B}"
    b"T?(glj^C#Nvz&4Q-O^(q-1#Bw>_cO7Nwf(1+*8ResT}LVBH~A<$1lEWcIg}q_T7puv@0JDP@j$~OYLLM?vqx6bk%hbmvr>~Q&oS@"
    b"k?DqBu<xCK^fy!vt+~!nfXL3wdm&9!TxEk1N-M>nEc2apM};ZrSpaBXZjOj4EzKrd;HV3cupXf}B1}rS;oD^y0~e1_Kt!DN=@a{?"
    b"+_OaDk&2j>PK|a7eyhB`B(5l{_>3^+zFtTU$?5v_x)bjwfkM!0Ur~83_2FT+p~+<M(snV59R1lC0eI)d@<G$Tzro8pJz90Uiv}3_"
    b"JT~3CKm2CPQa!>a@JNnQW?(+MJsW=bVBmoeKbCiSw-WOxBK6f7+PSFP0$RH-;z~*4peIT{`*b7`(NNx1IX*5lNqyAl%hdAZS0m@r"
    b"$uX9q`xOvG;`!(4Hz3`DCWWfvZuiKAlIT=tb_=Y4hxb_%1fwKcZ`dnTyuyjNOwiyTc?|&6mR&;<cVd6F&y8vejac_!D*ML^!gGD*"
    b"6X3xhfBUc^dE3t!2x4GVZCHicSu%1RUEGct<DXNbe6^q%b!aU8?X@HIa&S<w4>p2ce$Ti+!KeKt5nzU>2*;crH~uqs_~6*+BJGE^"
    b"5;db@W^Nhh3$7di<v=z5WYSHQrMatTWu~#3hAJ91K3|ZuWV75ni~UI`tZRh+=CtbRGXYMlQTh$iU+o#HzR2kTRlayIJJP{4U}oVD"
    b"Y2;%+<4%<F?lZXBrHA_{KpD1*Os&aNfu<L${W*u{H8G#%4b~o5J0oQ00Tx#dQ>zkV{T%6g*ohvG9Ir5QI{2^n=`y)YeTd4^l2MgI"
    b"U3N8t^`7BRmMQ%d!f@~-D03Q(1uW1bbqusJSJLKnOw}b=Wa+2BYr}R_jP4%13#cAQC@Id?d+@W2UhBYZtEcTR6>!HjLC18g9$2JR"
    b"9qfZP4hP)3jBf-4OGcE5r^<Eky1AXW4Xd+{fEOGVn!6*$@U^?jRm^e&sAh^H^al&uKtdfe>>&D`N!kZPy&aSmZX*TXUlJ)5SOhm)"
    b"2{bD|5K=Q#FZa4yWKUjHE}k5=P&6-{5J~Z(c_!Y|1Y0MllhS6PO!Gp*hu{fT&vjvF({F`i|BGyJC^hk8S(?T2ULmX^55^M1{&t{P"
    b"jbFrh$-~o0|BbZ%53<3*S&u2Aq~%*ebBpvSectXv`R)=e^W|s+eR?XgvdaZ>r95xj8_z(%V@qy<d)Zr%e5AZwg_?gD4(>~!^&+U{"
    b"jDK9~M<Ja>gF=h*6xWfBLZnBb->dUaShS4|ZRP-Z1&8PiyBOkP#|V+XJ$t*+0u@q5(Qt+j@XwL&i$>WZ1p~eP{0GaFI~c%*VHjWO"
    b"$-+bHX2mmgXrO=?&%P(%LN%d5DJOXVTJ%Axl2AMST%0po=h7UP>{!>9P>NbxR(TQX!J4pd;Zdkw;KeMZ2>sVO|0_AQ&U?rz(UOfE"
    b"Ie^6oQN<{5URm>@Ee|CN;6_lK4|#EU<-?E&72J==T&|yCVnzwR(;2>Nnw`akub~pAJ8remWn1D#<OcyTl6`(M?A{=Dq~Gf!$$CQN"
    b"g{bz+kd#~Z1p&6Eu;k+xOqn9s$%F%&7sYP6>#0XD_3fy_<a?R1cO*351+aWooiYt*L98R|t-->bwjhKMfJiF*A>g+<|F?yupWEk0"
    b"b@Kp26h|2TkA`9^;tkv|=;4|{AVR2aSqe}5Z{*ltcC2lY=nkWll&L_N9d1HS#r48@|8U4^@a7J0X3sT+7)pu@^at6RH<aAbX$D@)"
    b"#E<5YHEeueq(kO*s-hzVbYsN7`o|6&^i`K9Geqqf@-K?9?(pB+9p9_-{bp~wDYiQ06Qw0&(idZew7C4KgM_L*2*|C=1r2wJD97&b"
    b"zeHO9yAf`Sqy!WU?8qb{B&TZ|T>Pj5wNVDQ0$^4uuN4^RD9gWAb`}#K#7-{le2pSisXV8LRFsYt5jta-04pvjC8$QN{_H9vMO9(-"
    b"R|u5|xpz*uOuH}suXS#C%cT8Qr&4OMOfd0-O^Z%sjh?|9b46Tn@SP)bNy?j>oLy3Yz&0dxk}02G*MGA;e_@k^s_H#U8P-@NhhQ=_"
    b"`bK9Uu#@p;m56onR7USDEefklKU6uHybEs?!<PX3m!Qeo1={UV2-(7jqBZsZdt1VCiB*d46b4jeL<?>g|Fe<XJ`=7<zo5)xLG0>v"
    b"qwnn2$U<$9Tb`dliTH(ykf@mEeQ5{UVgX<vwfystW|&5eY*r!`mAEA)a#Ssu{d*#>q=-c+!24B>2fSuC2d|EwQH2)YXWUqFmpJ)a"
    b";Kj}ZrhdNB?d!;;yLG(wxzllND8k*0LlPffYH?9A&_E3GZi!%mqd5r4hPxwC)%HVZ-|^)xye6*Ts0X)hF0AX#fqPFRQw;n$*0n_b"
    b"GS}ND>r9nwjksUIxL<zN=ON;T+9>m9xOs(KtKYR(6`31(>g`weWpAnT;c7DBUeKg2*>QL!qW8<PxccA3gRD0(?dxysBs44laq|3$"
    b"jD7S2ZEaok<1e>Vps9|+#gyoYCJFFn<qolZ;DQQ+rUn)PfNgltu9k=(P`mhZj+`M>J<<KBpXW~>BkPJlqRaCg(QTf$4rEbIu&n#r"
    b"2r>fKJQvQ6BZ~x;Gy@TQ*5a>NuXBSgHXZqlnz1kKpehmwL<C`?yGrnPGVq-Hl2)de-672*pVnQ8{sfjMebacB3p9Y{Xw@;kjGh;2"
    b"_c3SDVPAo;x{Bz4={<;Y{lMaK?A%B#L7@EE6NvjhRGgU3WsqcU{^1|R@~mS@C>$g=OMbIw#Ojv2<wj1;S;TYyPU>?e>=)LT+dsyw"
    b"*Z`bt0O^ZhKj(5_ly{sbL7XlLuT#I?Bi}>xuBtY*_1l#dm(&8LvxLc+weiV9Ehz#^H#mI+KlBbexopgpqs{hj4pKmm!}X1zZiMl5"
    b"aKKhtFntx^{bBsjZ`jF*?ih<S)-EOR*;^@moN{M)nI#FM9+Y0$cN!f;NdOX)@i6}%AS$ZDY@hyW5l|6;JsVfa5moO-7eUTmEvY9$"
    b"N0_geCu7R+suOEQWF}mgXulX=bc4{^3`P#Z3PB?3FGH$&j}x$$<bE&Fm#%ZcGPAm#RAG8^AUSw{R<B0eDe1i2U)9rM2}p0omX60o"
    b"=(5GW7rK)**`u$&@W3VpxahuK)*eF$chhb_f?65$&@0E%?k{)Mj#=oNr&Df#3BLS>UXW?>T1B`2gXvRuk~4Y3aa;4Iq{mhLvX1@f"
    b"?sfR6h=Ha72<*z~tK%%p(sIuDkR!sJxx{IW{Y(QW3QRBd32{pG`jJ~pOBCWcIKCQCy&y>Z_luxSD2X*duN`{ZX2JBsPo}+A<lqXA"
    b"gSDl75orvV|Fnt&k3E}tj}>7(z))VEu@1XLVAN%O7fYVI@&p~XT4iO0$#dY6oUws($W?XX^$|NFZChXuL4`Rp0L<YQsu4a){CTZ&"
    b"r|&Nq+u#5h9rj4<Kg=!lk6E<%6Jt%42)P>>^$PRT`H1b^nVH!cQ553@D}J)cuJ^mh#ca&k`GV)mP*wOq?FeJ$VR#YRD!?|3xXuZM"
    b"rCDQLm_vgA^~C6jmLw&u(yMWqt9izqraaN;{aIrc5`D=?setr)%fizkn-FI0h<3zOiL<aTn_C+fGGGgx<grdzaVN6)5UjYVzvm{Y"
    b"C^ND@HYnY6;`TDz2dHJ~h7yNj5*J%JMg9axs^Yp4<5;!_530F$Gru}WDLJ5NJ8n`{fTmG74TG1j`F}xvw*T!UqQ{L9*7f=P3eg#X"
    b"8~~>}M~g3$nGtUwdo(}SA$ELQ!bDoPIwv0b2sY~-8nH5Vm)kQ-1)k-l?e5>LijATXT@{G^7o!)ioF-R?1o)SX2V(nMqbXi3Y2;I{"
    b"-dxN}an78x3ZzcUM{E~bndHkuPQC&BYX=L`SR8Y)>gd<cf}lerMo3W%yP_3ZVfSeJmCWEY^z-nyQ?;dTm6H@W86QCoD4)<@9Y+&X"
    b"@EyJQekQGEjSMsnX9wiLon1H}U6CL%MKJr|u@I<p^_}<XyW;cg3)hQ3feno&h)*}_sJNdqYz5~v{TS+l<7AGb)N2DGKf@HqIn}Md"
    b"b-(<2HJsD;OL@ZiJtNwfJEzg$<7h-afLmGdbh4yyxTE{x9##b)ZFv#XXb|j4Y``^-JqT!7T*k;&BmAla)(-bX`F>-D^-$fphNCeH"
    b"ZQ|vAaJjV%wv-f5SPlm^vrdpiDAG?Wn&%FJ?p--n%Vb9^^B5!9B-*$7MyMKc42p!7jpjK9LU46}i6VK|o8&%lR#;w8`~J|z(d9!W"
    b"{J$M1Ht*%uG68Z+@HRP1#?l@=eK8Svy?omD5p&-vab|gf*YKjgo|D=EE<dQ7&@M;ZN_N!r3>6m3-G39Pv%D}#m9}0i2s@dL7X_8u"
    b"MmOg(H_4uLCAtHFvc>-C(@y!ivCnR2#D!vqQ!}T(tKKbNmt086T^4j#9Aklp5?EugK>j7#&Nru-b0jL3KX$4eI3(5SPt{FdYARjY"
    b"I@BJFFXv8Q-)=ATKclb`TohCF-4XmLNn{&crh$y8_tHb~xu3mvLbl$H!md#=uv%t~@<7_TFE%y1xm6|QGz9Ghr+B>rg)6=@(s0_6"
    b"+2%uirB^m<r78qhnA30*Zn*GZ2GajoOH@qoxV_Yzyf-+s4Q#%qXo*iyC8f;8ck-VdNbUD409|R*eQ_fbJG0UX98E61#wkaxJ~U++"
    b"=LE`(>-S5ld(?e|pg*4wiT&72E^E&?x6L!{T;@8yZ$pT09T`ac3-w@=d?*;PIQ008#--R<Fu?s=r6fA%fCz{D;!Tsi&wG)SvcFId"
    b"HZ|6BHN)lvxYc60?i2EGcXv-=>-~wKNdX}Hv~vrX91Hf?<>KZ69GQp#=ql96Q?C$0C&cXJPw_5X$`ET9T`o+8iNl;#<G#22g?)y`"
    b"7>y$`W&fY*{BwV`X;aCKY7?SZVgf3rtm7wc<+KU1Nnc5O*X$R+>_Z?c*4bTJ2xnx2!?wZ2M$+%+c+0%M39ubDfgFpAm8~BZ^2b0G"
    b"MMuAbWG0X;s&xj~z}fYg&c5z&TaB}6=(_)G`RfV2r~bTYQ*jYft$YwPO+!yH2MyegH~Uk3zQ><+pYm9&!~KZ}^cP6}CKoWS;R(dK"
    b"oLFA$({lRyYtCCv6wr1~%@b3>VKXH>E7xk2awQE?0=>%OpQ)qa$CM06dgP`}zN1qp+Xstt$~r+&>8l;39*^9I{E=9V>UzcDk{f{0"
    b"<<bLYY5iyj;b@s1xa#3hIjkq(q%k=TomIrdoW2U7C;8%oQm+Gk3hGU~+FRNNt0qBi`IM@Sm1l2VLu1>!!dnFRLd92OGrTwnpkm7&"
    b"C>Ta<pIBA}^@wD27KPnc*%0en`QRb_grQat=|ef<E6ig8SUoR}PG0NYPwYT3hA)lzHJL}S^bi(cSKlPz>8Q09uq(P?yCNDG*PjQo"
    b"OnxSAI)+wHbn`iq5?%=6W+g-`WkggXPF_H=)_MlOut@Mgc*9Knl%>u|KCr;uQ4^ki)JrI*R+zz`)jDg&Ym@Sunp2%!vIsqE9QPx|"
    b">SN7&nnNC4xEiq^R-7z0Ei77W-@l4eRD`E9ar<<_MP<C<7@R!Z3@lDcq-f6w6C=SQLHFg@FBKSJc2LY-(UU0T1dWQkdWJWfeN}KR"
    b"Q1aHFs*fPOUUUy-fW*XgYj0UF&T>R<wW$2!>{7;f%<iGo7`n#w+MX7KG$==r!`h3>Ex!eCfa+a`RGu@95}tp2leeJ+?OR-wE#(w@"
    b"BlFJ&p1OCZ!bC7q`(*ccKkVLUCKJ}*8jAGyvDOB9d6P&<tDfoyySR~6L;bxItmp__ln>G6iPud7Za2HhN@`v-+2%q|Uzl2Dxlwcb"
    b"6O|_<s*+n7LEFl~MuUGzb#b6m91SorHTh+fFGcBcpScR?t_v6FLz)*Xxo$4$RxYo&+(LQzEnIkfYt5m)o!hrYJbM9Q!N-6{BD)}N"
    b"2~SlQ%1;IWv+kpY5+(<sm31^)hg6y%V!8um6Ju$`ui;54!$Exo+8=6N2v>_B5ew{qq7u^rr?}{vuG&mnM$F@kitaso{0A5cbBCm1"
    b"5!{lWErQCpD~#B5q9^Z8TZ~|f;A#>4#e-sD9snw<L#eaPwArWs2B{6nFlZ1uDq)IrL_1E3h#hGSA|?4c$MmnhJsevNyK+V1CJisI"
    b"st9jywyY<}%4?(6o45TNg2E<i5uPN6HlxXwk3;-v{xPDn)4^%QGL9V5yytq>ojx|kWmorsL|yW(oLi(bA>6zQN=JKHb{mnHei4U0"
    b"29q$O854nMcfUl$Y_?)-1XD!u(R4&S7tfxIsN@bvNwU#CX>Jv>X*iMHaT7#ytMyh~tlcSz)Fh=+U9bsx0L0Dg5L+~_8%S?pbu%UB"
    b"jy~RrJ=KDpp6SpJv_ZkR$3-K_Jj%46sAgYT`slsr-vm?M|B>cB#zNAzp4hiZpeMSG!Gq#Or}kC=+<>WwuHnFP7X{V+UxVG=>yoRc"
    b"wj-3t0H;(KaW5D=0P2$_s2D!WHAnUjVRIx6LB23e`E2Eg>A_f<gvYy~I#A#u*&5+kuY=}hD|}hmEPR%5+0@)Oc_5#=B46yJ!5pIu"
    b"Q%2*&w2>>3@ERs~fBYz2*JWPoyQZ0Tif&v*YWlR7>T-Dse(X!h9);>|R_0OgNc$-E#Q>uzC>Y<CK^$X}5qJDS80AfBi)u4P*iqLJ"
    b"pYr$tO=3*O3v2yG*N!5T;jG-)F`7TVg@a+D7&{cRw};N8w+TptEIf2yjVhPe)>G%365Rz`ewz}vTw0BRiyy;<bMF#rV+`FJh&&s@"
    b"6^8o0!g<8fa=gyV0pHF8Uh#E@<t^TKd{Wwvz?NGW8>#<QFje_(v2UK5j<SskebYh&2&sQx0vAIv&tm|%3IbFp*Mr8Y=Q=&9`g>25"
    b"D6*<$0ENatv3?xGG}HZTepTc-oDRGo?bPE-`>^7RFqc#jqZ>rjb#q59W~se<A+9TtU9nT7gj|FMm|Llk?XnKbG(BvrgB2@6I<|01"
    b"caNsrk9uNEsx?%ONA`2?%_S(*xZWD0L%2UNJ*3A!m`z@+`P|vu;)G`OnNYD1qq=5FcTiiQZ*8e#)4o4Qhx8g(JXv{|My1r$*=E@v"
    b"dpL?-iAl>3hpH@k05WBoZ;V0{o;Za8f`Y%-22_?^OA)=4=~@F+Bm&dbw=1q+AdBuYShX_yaD;RBp0>6llkSN??uw>^JM?qt-N72C"
    b"t1tt_-3e!9>XWHsw<hEZQp}G%I(FxGvIFM3F}yW_pJ%#)2M72l=I+L-+C8zNd|^h+g7{YJw+nSF5NJ4}rC%0x<atnSR#r<Fvo{IQ"
    b"a{jnp>)3qbb&6Yx)gfP#{F0JO3m=$?X-@eG8rw{Bjs$+SO1=e81)>odc(PMIDw*n~yH@w_jsas!SL`e;M*7&!(0U{#Pzt{xJ`9_~"
    b"#v1wXT<a9ti9&wC^uXZ-EpAWD@L=yFH{CsGyfPMC>l;g84)nu|MBp%}`QVN?<FaD3pq2E(hjQ*7a;z(8Z&U<1=}8b$)lqm1rEn3Y"
    b"CIU1achlm^Bx4T?BS8ybbVj$&&@8<6`N3rM&PTpi?w|X<rV!FxI1rv(hsRHIAeNpkyhcRuc=XS#-iP5Vc23d*g%4{XX?DKoS_mr3"
    b"D=|}!Bo-G_)M})xOt6RR$nNvfj5ea2fsF?q-=lx8zW5r&=kPIZ3k#q7_|I85X+PDqa(tXqk5?R^NweLq{KWBI0%%S?zRZ-DxrZq("
    b"x$pN7gpex`{-p2-ZNltXl=ufWqgWZ6gU@XVUj!Xh6p=({>r3kEd-$z*(Oblob7U;Qc~!|xG0q)I7|C(;=)V4Tlq9Z|x1TmLE<M1O"
    b"qJ8WZe1e_>6#yZbFbZvJ?i){dL<uO^6NQzYh*BEH(Y#t;9}VQOK>Oy)qsZO^y}7}w2Y|!`c9yWmyXR_+-B27^ramZw4MI~54{?FZ"
    b"1w}0GYsHRdFdeyZ8!qrUjyxd@otR>PSpFn;uP9u1ziZY@@eTTjuc!o%WhPP{x`OHViRZJp-NBOYN$rP{c))F2$ejg0if0VWw;hd4"
    b"`62EYEq>T~x?i{AuM71~g^b*S8+%jy@6*u@jWdy_tS4YO;H7?WpKG0K`jG`_ab_E`Z8nMLi>#1W+HT>pDb??Y&am63^6}<$bWZ>*"
    b"gi98>nGZDQbt<F(6-YJQ8+Q&aHsQtFr-Hf69Q`U>XsFEUK<E-Dl2XT?4_I_GZc}6SrhfOdkhADMoF&Rvb=i)6Y|;Ppqa_zNZfj@S"
    b"?ZwTdD-RTId(WmT!5kL*aUVEdr15mTQ0`MCiCZ|e<x_Ov4MW6_@qypT@qCOB{LUEhBaGm629`@&R`_F5Hkv?B9Lmeq@racEr1^r|"
    b"s8k9eLbT=MoZ#Oidp=AG{#~@^!>r)nWqUqI3;sj6=Yzc9-=up!LJWRq&`3=M>Z@f@`iLW>&S0$4p?sM{RpN@3#_H+VS^JMrga2#c"
    b"_<<$w_iP+LKn{M-%JBp2;P>nt|Cb*8JI8SI2l>H&$o#DM`?fsnaATju_g+{C6{EU^sGm3naq%=A!Vcf^A%^fD+b92f<o{Ys{w7NF"
    b"Nf!DiXy{~_e)csK(YOOabukKKUgiakQq_kIxpENzA-4ZGhgkQXQO`%o=AUMpf0}OoX}<X<2<J4-G>XSBfwXuIK8Q1B6n@_krOC$Y"
    b"#Cq8xF@N(%sKoDCVt$fV{%KzMr-|jCV3wy=kdlP0sxg`JTb}=wlbUDOzdEkAER^)<t{pqL{eRiUf8mz@fB54cCy;wE0t<+MOYy-;"
    b"*t~^rl`#Rg9C*h_5rUV{b4$lIf1GjrJB9qy9P&?-$UjaL7mQ6PQxKT3)d45njr+oLt%z=B#_C9-llLC9liddegMa^`Kf*hHpAP<M"
    b"KKRE8;U&{_7y7n#R*tjfl+mTa8E8LkTn^a%kElLy!s6BsagYB(3IFRYO#f5qM;YVk5)2(ehofs<DzNsK!vba{@Z-$xB&_V)Fx7v3"
    b"em=n&|Cl57rjKq+toulB>NK}iw5H&0uttR@_`_lfM0MiPeMXF|CJ>3S-|>;%2mJeF>yOgEtA*J7rc@~)!Q@!u7AEEh4A~9)v5Z;0"
    b"Q+t5@|2h}FPve$6C@XsKWa>CX2xCS!X30#=F@eg7!pM14RhwYz$NA0gS;u~a$qma&N^S9=%fEWgT_Q8_*#C?1Z}<WCZFz&bh=Khm"
    b"Q5pX}>H2^AGw%<T{)Mo;z>b;Fn3oB6cr=s!{58D%Q9dh4(uBhyj(-*Pf!O!Fmp2)vxYJy;Th6*NOpOvJbVQhG^GTF#m5B?5<(qzY"
    b"6!~3gQ5z&wx=K`+C2g1YeX-dMNC%{Vb?X>_Q=0n-eI5e)9e(;gLDx8)IkTh1Hs=<Yt~Hnss?1rv=>g|OzIh#iM)}V%4LjxA>bcXg"
    b"I5BS(lKZ2PFiY8~LwUxwR}W5wU$%Gl-3rSp0<nvVXu}yyj-HQ7k#OR}CK1hZuiakH%<b@4Gy$;WAh#vx8i+sD)0q-e7%rc0{p#Y&"
    b"OIewAK<iBQYPdN(GIx~{b-coqa!*|ZKA&y>ggt(NW!DRi*Bv>UkU%rE3PX*uoU-VYx~+b?bl*olsO23S*Q?&R-j;U?iesw?Vbj-N"
    b"9{kdFz3;KC|2GkSl!LvI%>GjP=ftsT(^NvNzaS6ZKQuc9(-Nl+5-~&Gu<rd=stW%}`o|WMh+b4}Y6EsPO{;;<NQ_>>9FzY{C-pbw"
    b"<`ixDvqtQndZcy9no<BzW|2-NrvQO6vEuZwb%m@#P_>mBS>NBb7)ly)2h<%_F50Yyn-Ne3{s~MRb#dDJ*OU9w?1ue#S4$e}r#J<?"
    b"v9razTKzRgW2Q;xt(4-QZ`nfhb_u*jr&c-T#06c;a^pRNGakDS-Au2UA|21%Tp+K=?}&})eWJaV8(&w=OOH>vtb5|dz?4Lp;D0&i"
    b"_jA|gO@FaEe*b~<{&1<~k2UK}n?yZEt|EtLooKLd_0z^!KXiOhYQ@g0osOG6$83q%8)58!+X*!xV(r;dmLLj?Fc=qP&$_^-^vrsl"
    b"?dFG@GsrqY@Er9b<W>x#{IM5zd=7)6hOz!736DL!+U^Mi{&0bHG=@HW$*VC+=WrXmhVMV;Gi|6|1yFO8wH@{obAkBYMryz5TY>&?"
    b"iq<*GC-{b;a{xeH#xF9bWzxc@fzuhGM!msuSU-HQWq(Njvc>p>Qi-W?V(&bfsZy&ar)4oSe9TBc;_bF`zs{^Ax3ra*o4*|yI3ZZ;"
    b"<UJeh7Cz042n^fis52i~01tGmCQw7&o5OS-ZZ{tyO5a#iy^iyGN51Z?ALdC<t{cNu`9jvc?Ma@Z>AaTrbpon2p+^`dY-wOu5-1NC"
    b"#bFc9vZh5c{?Mw}SGD6sl-|9_QB}rX>{z{KU7<WSW0_Q|q{JHI=6uR*f5LBJM3r_0gCcf!NPP;P#fUs;qO4Qxwd8u;(OmyS(?yj)"
    b"g*cC^^%=l1^)!POM4;yx0NpG*`rBT{!|`S1GI1DMRv)fWh(QczVK&O##IIH7rsN$JLWR@8vszd&-WaOTKRgM$h<!BGJ=99oHCCUg"
    b"j6(?T@$LXn-TcB-xe<Gvh73F!M65?i>cM#Oi%>(v+_qv5^+X6DH;h{~^VH9m8CUqU%qMwzg$ttQSLWio4`wkREK>Y$g>v`eveZzQ"
    b"U}|X$dpaN)f9uq8*yQ*Womj3_Lfs~(gi0ut#31JT3FRk=YY3ry2u}COx+ZLq&_Iu}hu365QD<Hi@uK}GqTU4h6w<D4X1sx{$8s}x"
    b"B;(OSWza(<QmFJ3I<8wHV0$C6;yl116-DSujW2$f&-ZVx?Em@m#||0;h=ftrp{k&C<eng&_ZYK3p+LF#z}YN93PMJ9SEMUyj`f1g"
    b"y`(S9JcAr62NxA6jb?-<xdR~?)XmDg8I2~7#ZVMY&i7n5USR6kp55Qd!}?(oxW-sJz(`ax-&TWCraD?K$E)HegQCvKhnTyuswX3L"
    b"vnbSb|MICj;prqc9jIjO#cxK(!Kz!t#8;<l87_=q(&=JI1FHJ%Ibz>|+-|-$Tes(nIqbv4=^3B&#woglGANSxvqcRTVU8?>kcQCR"
    b"=TcR@kX~={(f8*XgF4vn=_vkP4-7+=H4Cz3M6%9MGKU|QK<=RSK8kFX)gse7(^>CH*uJq{_l7hu`MfeM`IL8BczRTSIF*doru}-3"
    b"xPzLx_i~imB*tZlq3{Wm(f#$%#B5;i5u`tT^{I|Q0o%ibxzR6oaMDZ78o>jVmdm?{QVw{`$lRn}ai)~HWe^GZHas0g*N9Pc!}0`W"
    b"P$QvaRayK8M|qUYDhmw>O$%p0<hJ+575xx1z~A@Y@Y_3WrDo%bsCbKo6%$NdcR|IAGL99tAS>Q^YXEF7BtO?2H9=i-7z=;IQteyg"
    b"Dzf9&KgZOErfZ`<F2J-tz?!-VO5}T$E7HmdgVa}inzIm*)7{$$D5O1Yt1JA(>?z&bfe~LeVt+BjzhHN5&2G(HhL+AhE@xsV36))~"
    b"=(Uf}p4NwMEA?WlK8DE+OgIHwG;~J^;yi2oLu>9MgyA`ndp<gQ+So^Lv~}$pT62d|ig6o$EVaI-_2GjI(igeMBLypayp0p57aV91"
    b"!WU8^v!E-%EUTfqE$7RDh~7oDi4BRPh{|{Jg@|^)sMD&3>(PVfB|dc{;+)!Lix`tNCdS02R7g<YS5zMItaH_i)ZV?3Io^9dGJE<>"
    b"_lK3#Kr&3g;V|Yr7fI=27ZQqc2AWCncW*@u@asRQ#`MRK(J*f1Vg@Uu{=`%3e!LvmYVPT>CQ@%?pY3<g2j*7)9k)Adl-?O8wRpB}"
    b"G-`5L_p{4(2gS1+rTuU-)NRDYLa7K-oPRzOKk9(H>gYV}x|;5)V2|pW+!8_3;UKIn2X#PMq!}<eP0PTlMs5^EzCHh*)RTq@)8+kn"
    b"Fj`PNQc189a`ETyr~kl&bCCMOclg$aN4edu8i-zj0;T3;j)#dz5<1iI2^tahk2VRkQx$W%<|i7vzp}%Uu;k^X|GFWJ?W{X?w%aJc"
    b"ho;Nggx#5x&q_;p5}to%6&EF<#cP;I-F=)W1Fumdbjrx|?LIDu+`V?A-XU$_Uo{YALBiJEczT0ygeepa{9L|Lt+!e*>@gmuTbBV7"
    b"*@D%$F&dJShhuolw^kEdu-zrI?mV2%12{4Bj1=X@JQRB*>P%*$AO^AE(Y$Ettvz?um|UwpB;11=%@KEMk;;j%M1G6d#|50wBTdFH"
    b"dgMKFSwvC^%6m^TJWFQ}iG1cpazw3uA*YZRZwq*l*D1Auc%Qr``VDVG{8w+2m+aV$E6aamtT;QyyGBiofr{5}AzGL`Vau{!DIuMY"
    b"2tA9Qu0RRB-mrHFG<p1CU*{e2kkwM=Z)=nWvO`W|V6^3WlzsHMAX8h)Frk0*N~wQQxZ~1jnaN40yU=S{JenE8Zn7{No_B<DwX6}-"
    b"QA=F|+===O4mfpB8@G+o-F{~Aa@}klTC8byK_)~2skvdd9-I$cJ6tOvlI-}0e6I}04EC0FYB@Y*Gwx^Cnfz<>TWbuE?;@eB1wum`"
    b">5H~CPdtoQl24~Osg|;(;j<ROQHM*&isFBc)dq*kM1xw^fdT2rGfIFW$7NCt9f4K2*A|nL0?{V5%xkU-Hx?7Se_-1CnYf$6UGVV?"
    b"nEKwqgJ<P`sq3$oB2r}mflk=hEf$lg@{M-@(i9{AZtp1}Msxpc<Mq<|paw#BH5A)stO&y$AsZcqoy-_vye{!ks9R?G;*@D<45!2Y"
    b">nK>Wq!uR+zB%uJ)UaVX*Db4FK^j`qkbatd%o%y{xQe3|3Y1~0gSXp~4ox%0*~vu`&0Yle4MUJS&>`Sn%5F1+ze1I{4lBRJ!=5YC"
    b"S$Q2dNg0%r!OM>j>F9^AiT?bPjo91f=EA)mog_<aF3J0Tir|I}o)`Z1CXN}0*c?}Whrb-`C(0^^1`wL^ug6Q089f2kGWP-S?Zwfe"
    b"#_Q%2G71hE1$L`)N_F7;tq3*9;&^e^l$uUz<6gQ3cg%n8ps=Wf5(Vak^Mj=KMVt#DQJMHx&l(0KKX&2i$@l`d=ICb2B0@Ki^Naw<"
    b"y?5Qc$QaYcIdx7ScdH`*x4G4Zl=FXuh<|&1!-gwTHQ5^b236VJT(@UgZhpq6N%O+n*OTxa^BKRzN--NVGWef@y}yC+l(-3VzX_0-"
    b"B8fxf;Eg4nLu#?{nfDX3hquo=5m}&Z(gv}8T=fgymxdF?#EO(S5%JNh#blRU_*Kx@34wSfNZNzEP_=U^zp-ZYz}>)sh1>E76)3oK"
    b"YSxp#3^R`($pOy^3i?_qse^^Ax^bl-abXeBpgMOW9RRrU9IW?z1UhCXQEd*na*2Qkkag=SoJAKXY`TH?#n|VzrwsPvI$+V3y~F=g"
    b"pWwmgO0JF{R78$H>1_Dff$VTxGJayM*`r@hS;zVOMYxz`yH?M2!T&U$Z}Q5#UG$wujl->QC7CY{wk0Ci<6;ux?bEcEI6)gYv12vd"
    b"jo(T#3+C~lB`=b|QI`}~=aV*5r}>5);pXCOHc7X{*^Vr4c{99hGBWW9F)GbljQ)lUP6Rl+C8j*<08xixD7{{!@D!46rVd><OP~EF"
    b"l`~RVbf#D@yU8(R=A8|U0CSAtx(HjZP&pj^;~!YF53ZZ}`tgKjty3y>AtDZ|7DpvvbZS=3xekf0qk+}<QE9S2bQ#wbW<Rj7mWJB2"
    b"(kZucoLyWXH+TR$no#;Hu)m_yvn3YFcx!*f!#3mFI5Jmh>ziRhTd$!;Xqb48lB{Fy*;F8`Je|*->R)^VeHgLEf<MZ+5LwX!ZHt)0"
    b"xvhB{N~Vomp4G@jDG+8gPS=U3qQw_>+7dr5YR{%d1HA6^Eah5N%I>PhjOYM4yXmXdsRm3(0CD_u!-l*&*J?ZItg+wJ<aO(E?f9{E"
    b"@j-s#l%Ogpx`O0j6y6$S-v#d<0{?P4nyVZ}o%;v1blJi!PPbaP6x-;Q#8Dfeop@nmn61TTK^!+32o0nSG1j*g*DTQcIP_^Z5k=(<"
    b"ME+aqnZCmp$Pv^xUgPPzWuqJfiJFkOU-;ZHK#xSlOSXr=d{a0OPBOhnACVhiz<&$C1DRMABP^<~vhU@8$YAU=CIt#kPzNMky%3H_"
    b"&Lqg^Q5Q}JJgXW2{U>4BB%7x5N~WU*=zC8^`Za0kjISH2^0rs{T$rVj!Df(|QYpZkn(J_r9>bYZFxpk)2#zGyFfM<iPmYLa@2Y%Y"
    b"oLo8|pK0`Z*^%1=ta+{@G@+3c*(cT+{<{WcF}{-?7C#5u{t}hzg_&D70kMe?G)0@#o%E*Tyo5b~!A%{i2TCq3Uq=4locsH+w(gFD"
    b"lC;?dtzfKeyz<4?O~LLFi{a*;igKPVrEV<aj$_2VFT${0d}r%O4ExsqtYG{}Ui)2XEG`yE-Mvw2ZuA(#Lw60;`PhyuY8vQJ*dDaK"
    b"VDJ*6(0vjyfYhjw`>98D>Y;C5q?k<)G-lJ&$&QJaqW$xzFkvEOp;VI8h@bS@<xLpyfN}`xr)A@q43dHu$;|jgnYWseGbPLr?>G(}"
    b"9?(IWE#p~e5U*o({u&bS!l3r+9rS$IdmZa$JM!{K{JM87Xo+FKXAyMG0NERW4%I;I|LO#}-+g^mgiTLMY~!Ok8nKtxSFfPF;9X^~"
    b"|Kuoxa%OuhHz^>uas-VHb>M{E0ABezIzVvm^W#5WB*h+yOhc!pE2f!YjZp#6IeapMpMC4#jpKnGP@NQ%XuICMT``G^Z6~xu`!T#}"
    b";lT`xhL-vq`X-1nVHFK=HP3ENX=BR1KYP=iXiR7b*EpYcPveI|_*krU1!V2q+q_7=Gfe0^yKM5fjqxlP75R*ObL3B}AMZ@p-?fZR"
    b"Jap40Wh`))+kowq-SSIHNO3v=KnJLpNm`pviVyz#Xkd)3Gg4Sl*x^KIy1BzoqvPdNE(djHeXd#>-u0&=|CV^Hp6j~b>E57Cz%dBt"
    b"%&IMsRymnL66im!?fAugB4!erMZ*BfzFELMJ}`zeif~<h9KBm@dc1<r4DShkNX~3YS%VPF3u3F~$wrs;G+|I<or&#2V71Kj>)r=9"
    b"9a%S%NaoOrPG5y^)}KSpaHn9NDbZGJ`Kj+e&&GMYt3^dk{h$`JT3rM?#;xgS<oXN4qUqjgjeq3WbvODyt$%AaBooJNIm2qpSlotp"
    b"LuHO_z?p}%r5@<IEFu$IRfK9ido`JUpjaMpM>rZ_YGZ~0^D>8v{-gZMs@h+~x|c-(P7Ma;lp5$F3(6<#VK*V31z$|X*Ipd1xY$Rw"
    b"tTdUA+6Em@7n{u#Q@xUb^*7pjEQ#*&*A@HHQ#l}yfb25J*}#^5cTS-kVNmA!>}YJ9X!%b_7*#$A7`+yUyBQ<V>qAmZWG=I>zm?kQ"
    b">CyNm>|gKt{S6D{Ci8m#|7w{sxnY>|`Pbik2J;0%IYk}p6d-ier1f{^bT>3wTf5>#v!5S(fut1|6vGr|EegP+^p<%SYg$9D4<gd{"
    b"V9r@VlLCxtwB963^oSsHSQH2vE^2W?P%e*y%MIo$_b=DhTNayLunSys6m(Skfa^am$;*7fybcvaVk5&U7Z*tcZE{*eLPUI*wG%r?"
    b"!5Lh;=AU{8iJzh`H|B{2?P=(8h1`0x@|x75A0H|vl*e3o@&FQixVL&W4=#<}l`l{yyHqT%EDNj8)MM&e=&mBPtl(E&9&JQhR8mxM"
    b"^$d?!?Bk|vxydy=La55`MfRaj7HB~E9UK>qQ}+QqFaK;eCwI>q@!!g;@7+iyUT=y8@McUH!O=<DX=_(YBI(TAQ!74wpbn8rZT!Dt"
    b"@Lp&xXm2i{JU1GME9)f1==?#a7OGdr21l+IHXw$D(ansjPA<Iq0DWyz2w@4Tko(XiPnV#57c*@4_vzxI?X@9HUI`gBEu+@WiM*MG"
    b"UZ1gHilcO&y+dW*?adYpC%Ymfrp|H2hfP@nukx3b<i!W;wrIa;xxX9LVA{#+CPZI<^UcagRZ>n!5GGu9qiHc)gSYCSi^?x@?1{%_"
    b"D@HuY9{eL%?A{>Lwfuk%V_8$by5|KyUBxeQ>iZ5k3*!l}ZtZDtvWn@>ftXo}X=?e!vc5A^#n0OMFgLKID63j9cA8gQz<MSP#;Jh2"
    b"%6S^`ZoF2tz5jc%Wm&xX)MBjY28@ELZ0|8ATf;RS)j13quAFc4i_=EMDhPUlU9omHqSX=+B<!d+mJW|cgy@nA+|WanVp5iZ7jx+`"
    b"M#zL|8e_Dg*Vj(Z3mjKmXG$b_EmVc6uswy}oknq~!MH#T7L3!IF7gh3fR0&CGDL#)xV!zV6z(l@HtyG=0~!OrV49acj9%b8<7U?o"
    b"rpoEr-N^ls_cSk7D3;IOJiXTW!l!W|a0FJ4$>~~dBC<u~!(G1+`e2JQ0n$p%#LmTRg@2V;>6#*}_{nsnI6J)dqSwd`$6@B$Z5p(j"
    b"m&C)~%<fGBW_k3#3=Y4L2X^(*m$s^iog#W({EFY+1&<?gnX-k-o31aCn+X+KM)^ET&oG2%_+|DqbQ0yN)&XS&DK@oSeWVocTp><7"
    b"_$ukw3G_e1E&+ywb8ux7SaHSF=5;j>X#C8Q)M0&aSqMVE3f{RIn@rpT2G+pkIYUK8zkKKqu?F8_QAE=rsJB`F+E;|)I|W3?VqyWY"
    b"%CMIY65d|68zoL+GUY=JXVlKt6IU?QV4MOsx9{<pzoBvvF8_c&zdKW0KyWT=ZX^NUS-Lh_of@r4#08z9gFgr!V&RD+c|&fW0*=@Q"
    b"6`w+mFw?g-mYAytZE15!jT_yt0DA9*OxyZ#Ir$A8*-wB+)@6)6h615ES3r@YzGnWVo(vs4SYFqoDvbB`7;TA_IDQ;HvY|u!as0@}"
    b"zFM=394lRCsXkaktkW=KbhmZ}3tV(mC4!EsbN(oT<lVm8N5tiSAM}v>)znZ-XX<cF6CcTn(=kbRI^|Fn9(tixBc65m7>MMzZ98TN"
    b"xCn-)(9|n9|4Xf^&iMkNGU#mT%9M;WV3KSvr&qtJm$ixKh9wmC56QwIF8tNHyQP|dOk;byei%pc`?}NC4+BYl-!QfnODVbUib!m;"
    b"1vRMYv`q)_vh~8qwCx{+lKg=e*!n>%$scO;ThY~|&?@J){$A;6AH#FbxdA!9COos2!npK|f3n4e>Jo4*5z58W;@iH(YiYRX^9?X1"
    b"0;}UXzG4b=?zQ97T#6<SuW_}_Ns0xrp0ke9v5on{XdWKAnT$hQDGFSnI*N&?QX|Zrz2CJm5_K7P&CFq9njO_St|?6OGG)f~z}3MB"
    b"{H(Vq#y5i3A52>t{rsgfVBJKd(LI0qJgWRYdEND=GQjI!%=m7&M1(rIe{*_zTmUr;-@%p~gH?1xr*dPyx@8A#P>L&~cYQx<Z>X1w"
    b"{S}%CLY1qn!iwjyUbBu|5e=!KgdXpMY;K(5TKzMtCMfi1CDN>9)U;m2j%4CAYMdxs?!6`5ms{#1=GU|D5h}OdVmjZ}bJ%O%*X2N6"
    b"OLY8<D`jFfk{ZJz@T{kY1y7K=Z8!Sr1?~t|_lZO4Ar_~ZYTh&{lfxrrWtJnV?!$gkoUUuSj9*eBdcD&iTM86f!Lx@lGc!&{yZE<r"
    b"Q}+&9hJ=S_Z?+~)cb+PCUpKYz&lGXrnN#bS@|Q_(q1tY;Fj5Zb3*X|CRid<ua03>;iE+=cTZNfbGa+?reypTaL2vl12e75ZjUAuF"
    b"(X|BavTMWu=6m0!P~#e?0TMfpx~Xlj;-aGUWl;s8qST)*l-`F5ZtP2R)IoA0rz`t5>NYs#auWu+hSxu)7sPqqa-6{SJwH72&*&|%"
    b"Vu9B7?@{EV!Lt@pF2|_+dELMpE02_KPV8}Cx9OsE3-yG|?(*q_gB5R>j~scb4j&mr=H2JLWpS$BLQt4F2UgGXP%NFMzP-#xn{YC!"
    b"FS0j0?W9vme)6t1$xdL4L+oDqz3ZSN;Q>(e7k_&aJ1rg%&3b$a_@ZNOqPpN>ac_0DnQlhB$d>wOzo)*&4$sEg9Us@)-=M+RX3G;2"
    b"f5j3`NJ9#lwh1#rqeK*{5lc!kCsOta@XH_Ar~eQ5>HmXo`UJqqd052(=wpIP9uv-PI5TRQ<yt0o5+yOk^^o@Jli~;zB+1!$iR44a"
    b"{X#qO@Y->Koh7H?AFjsYWT%4kESG?mP@KE^TX+Z7%<xemhydN}{m`Fs>(F%2M-VdagPcBra<YBr>kH<PZU}o!LdhDl&a9W-s<jm|"
    b"yk(m{43fd8eeB?W20Hm?DW?2s(R`+(BA4@}nIJ`In#x8}%U|}{MXT!V8<)ir>xbKe8Ug*3#Q*PB8Xs*B>z-sX6%Z)s)86V_*8va$"
    b"=GPbNcFqfzgN4<oJs&3rzXL;+tWR+KZF48v(~DnP-#)@~Yz@=)3TJr#1ugSG?iUCb7w|$^_`r9=rEN?u>~iM+9lPfqVC-=($S;J}"
    b"?`Q+(yz>VVUzGEuoMF)VnL)F$I#FL_U+vD1KyiLYL`j>hBq(P_1V7TgIanT1r7;yfLmaSj>iQ_$AXnfAz&P*wV7LUeo=R*o5l__#"
    b"^zr<;w4s~TeaHBR-aMGw56@>gZn$W@c*?}9nAmmG&1~W%B22g8v8E03+4);BMTc7VSX3gyCNB$HnH$Tgj2iEq^<85R`WH?0!PCJ&"
    b"VrS2hR}2Y28#>7x72Q5<?_mFXG<yuIbCtB&rlh$w%4~@eQLaRM?Y$F*>`#F`E|N99=s7-{L;^NWlsv1o<AtYq)E41iIs7-;ObHH~"
    b"gbQ0QOH{6S6#`51wnZc9v<_X67L;|hAdu5~1^K;W#8CJDd3?ED@Z&+HVDF!z+uyJJ^m??9Q2qZ1I}^X8^Zbt^W>#8ah1Z%XCbOX&"
    b"f=wzKhk_y6%$AYoh>D2VB{<XkrWwIb<x*+VM6z~D(FEg2QJWMw)HV+=Yg4gCFl(o&ncctO2R3I@4ITFA&G-6zKj-`Nem&p%L&K69"
    b"C}H3wZ|`<F-Bes{VU?-YMTWk@eCACZb2i#mkG4}|ZnUQMxSo7Q*h#NU$PK$2w)u}IcV=L8TcqY#tf?Su_2k*<W8=CMoVLWYYqvGC"
    b"yI;fW`R4R3<&@@wFL3M@(4UW9bQk-9pO1cvd9SP3|M9cgP!+z*FRG%D)(VG81*7)xxoXR&NrHc->i^SQd3fDBQ;@&TM-Ui&UWhbC"
    b"`u9Rp{m5Ns9+|TUlu!0;e;GH~ITrEUofuUt5DPSRgm#h2c7C#DvD}>;c2R=}?~C|sBW-xhawKi6JiO^*60W%%@sQA-kI_YOoXKm_"
    b")}8i*Rz+lIgFx;*ylj;a5v_WT5=H0<rV?B7tK?s^oxLk(MtFE6A&z^vp4W%GDebz5d)b69f!_9Fx2k%M4X8cORP$S#8<xhT1xR&C"
    b"`V*qCvjBRPvi-6Cgsv2N-9w?&#@@QGF$6`-;*$f(6Z)RIunTkMk%tS}X~&Lk{X@d>KLuC=sBsLtbxGD}6W$UzYU0_*o72?_@7cm*"
    b"E%}EyeLxV_HbWX+GH(o~-LAFxrs70F_EF*Kh8s`9Vzs6%%S#R`xv_<3BeBej@Inzniwu?M|DCrb-;kJe4ftlV^FIV7djP_#I3;ny"
    b"L;kg|e1wzBw3YTiVSHPyDJ*#3){z50g50CO>mv|zTm!qAiARWBfBPU<1S`uY`MZ#SKG~R59kLOr^Sua13qWe*+Dw!4ETgbgz$Y|#"
    b"BDoybQrKh=3q<-AN2)!vA6%Nc!K@k4KHHig49uW{orZab!z$ygopMrOh&>}Sgh`2~1~u&W$tgfwQZz0lz28jtec)|Gb28Vb`h3|P"
    b"Tv(zy`{N1?ALM9h;O_z*L8srJi^xjjZcB>&)<F6!eJp4!CuKnI`%7@!YD%?5K1pq-nq#Yaw&dr1x*^QI>5pdj-Yu0qMLF)5>oy;E"
    b"J-6$TS3l!Dm$@gXT02R7*<7&oR^RtqlY}AinMdTJZtX@Dt1k1JlbFt1ITk3b+pcLz7^6rD8{WtS_eL%rKvju34?Td>1@yP8YSK9L"
    b"C%Lzid)Oz|UqyV&PLA?h%~8g8j@fwbX`N_{G$3>>{g4ukdmsGIY36>P<;HdL)i)Nwh52z|tMj(;b~$MLf=R#DMzTHrUx>9Fmr^<f"
    b"%WY-j$&G5ySVE2;850=iQI%fPD%5U8&4Lwm=+bkeq$p`7-H04b9Q48t6`bqNWMEN^ppLXGond;E<*)9{#s_9dqA%>@e=Ps%+9tc^"
    b"Z+A|4xz%XP=cOwPOUsXBmxC-TaDq92+f$NiK9&`JU`;ZJ;ObkzH<b3Sl=i;;rnC;TJihEdL%qfgWAvRquA`@$?pT{SqZ8+?mxGM6"
    b"4ds@a`JS!TJaK#E{xx-D@^Uc3IG`DAxoq<JT$6yAd^~zj@G)_h2lm)<fc*|DQ(TfkZV#@t%D!qijD~-;OW>0d%$PfSt3PpTt$$A9"
    b"P<=M&rlyCQRMev}x6PA_=O-VTClCAjRQk6(O~@IJMwbirvbm%5;)WN;QbT7yPx$V^r7hF9)&!2DNMW{RxNc+X3`uaSaYaK2HSg;n"
    b"dg1R0(ElQBg^n96f=7}gt@a`3Q*pawDWfbU{YX9Y9C*9RXLIn;V)`NOj;T@9uyG)W8^N7EVe|7j(K?y5)t}Ef9YRk#lByt#t6Q5Q"
    b"0^;t(2}^QhnM*yn)q9o=!N)JHMt8flczky*!=L9Uc*!8%=*|eWS{-<83ki!YZnxnh`<$yzqzcP-xCVKT($7zMoLQ|*HlDN5{j-%f"
    b"j#3MGL^TE5m*f`nO~6XWT2q{2E)yeYFWnV=z7Z+@2Enh3v4iQU+F(+2&XH8hp<3R#^Jfj<9Ampb<GaqATfS<KGwphT+DH)UO`}Z$"
    b"{VjXf!Ntz9B~t7&;kC+AjWneQpKJ~aY+OjJYun39OTk(4&Q<Fj)Et=xfnXZ^5YL!}L69`mG!rQ*WtH-EQGC7>jpPR#H$0!n&3uLc"
    b"?B9@IjB_~bT|yH55GYYXr-Oq>;<GK6q{_yPr2pk?rTM#aWrBYFC>;(hNaSah>#YC#A!M_Fg*=zbFGiOqbQMMLs?j+{Q<!b~Bq<<>"
    b"T=;Rmw*i@4^bm3zq<CPUr`qQ7^1p*iiZrB0yg+VC_-AXIy3NeA`!tq@X4Kh=h~0}g6!mz-?y2s3Wdo{5>zB;SJ03P%hm}iT7$~tr"
    b"HFNYN=!L++I$O*I2)BPN$f8#w{EC8O1}-~CE9(*r{&&YiAh|}PmDJ`Nw57{ojZlJE9Ap}dt}qj{`QcAgBZA)K%KYTp;j}9r6#KOm"
    b"*QA|+WfQFe6@*1~xWhtL|HqwX9e}91es-cDae!2mpt5VJ(%)Ha$CUGc;&$U`2If1N+T)_Bi}0_O1W|0~k*4^k19<-K2HAe#XvlH&"
    b"lOZ_#nd(a;mD3pmViEfV1gl^s8A<9DGJsOUp_M01C3#PRY6G4hI8BO_Dsu!6!c{wIIgA3^41nAnr_#dt?Jp_eQx45s;(f^@LnGJ{"
    b"nno_Cca$9g3Xu1PDGvt&)I*z5{z^$-BdT~<);)<7^J|%*9V@OyzIGt!zFBj$R{W@_DB^+2Sm<9@H<ow-#}}Nrbs7Mr-I&DdQYCAW"
    b"*=EB|o8V+Msedi2KXK4s1luR_1$5Pti+2-@JU-&Kso)Yv&dc%3q{0-~MH-6Mnrj3ctvYaaqNj`pO%-x$Ci?mlTxCeI3i7vG=Jy8O"
    b"n0K|9yYnw729f*<fwYBUHp)%ek!K;fCN2(qaAkCphcZOiBWmd;yf7z$K+u>VS-G_EMz)ch$~Dkrq)i?&L+8|m@(MmB&R9R8DdQnx"
    b"jQPoGYE%IZOq<&a215M{F?0#RuWJYnrd>zDyd392P1ENmS1zAzJEL3lz_&VjZmd7vhLqNVCfZM-Xv2Gb6Hbbe&<FEW_NBAHWC*#G"
    b"IL;|e?iY+h0?GOwNNdxU#1$C-e6Kxqlmnb*u*qk;%aSYheRfP0SpnmfZ?z8)$6QrKO|l8L0jT|mk5E}S=c&|Q5KC_r4TWBzS(v*Y"
    b"))st+Y6ABHDUHL(=Hc(n$FQOqDg1gO8<Ji8Ae=3KQM-S4YUvnYLM&hlxY~m9F(`ZA3!)0<TG>iQl1hnI!}z=`2!NONQG`7c4R!hq"
    b"GVRWgWEVoX`PtM7&R%l?C0K$2mUrERwDn|%q$CSU+CE!!_f!aD`HA^kjRpTbKMDp?C@HG!%#3VUoR`Wv;m15}Vj49^#b@9Y?MPG1"
    b"0bsZS61XyCQ+;xBD!daeE$Nvu&V*YhB5WmzY~S!cpeb=cNZ^`2&#`Chrm9uK+JThdb<std^2%v#H|a4zQM;31?h6QhB9o=Y(KPL7"
    b"t#pUHj3W8~`EW2S#}{Bfzc_T&VRB>zG!CC!Y8eZPA!f)lOJ6fh!`GZ^D}gf!r#tU04dic=R$&f&e~KCQ)J&Pfs}ux!4bB={571BE"
    b"F*0-w@!IegD4kXCZE&I*D$rO(@z#Z~JlH2dwzy|&S^mU5dd|Y<bqf&wl_t&xT_nU|Pmq)|fh$04$~MTyG7V*;a_)I;2fhsvSK4P~"
    b"=UxHFZokpgn+LQDRG0_d^dGl`E2)hf%FbP7yKnQvVk>w;I3rEo53FOvA&Pq9OPi{KiA~IB&}c#5*`#{|+a4yBjSFz$fUc2pjCi~M"
    b"?A;Q$?qBHXEbX$cD{mcZPcteWQo0oDv8k$@i5Oxw5xQ~}W>)GL)5lUy;FeQd!-^R}_z|eFI;a7(B6`GfChYX!jv0;WW-2yx=$`+s"
    b"D}Ea?7Jz1Ws`&YxY}Q1}Q8S~iD<IVmojOrnKeYO94a5TzFuP^vaE}0crQs}daW^e6E!<agPo<qfuFT*L!hskb=HW4V9Ru@Yf7CI>"
    b"h%>Kb(6O9oYTy0j=`;)X5)fB%yHRDRqnni`8D#3b|H)9ixboKNqOE1mdXr=l;PlNi`w$o4O9l}F>_c7lV_(ZGYBw`>X(YUb)6q5{"
    b"`Os}<!J&b%6CafYs)vu&H{oIpJ~1yzL%4Daz5?qpff1O8xM^4Mxk-e&k#hdFjU=PqDOL+c5VEHJwLrXopkkwWVBzo1x#`(W_o^>-"
    b"e%A9~2h{uMRFZPb$~7Q;e0)%ph~V46kYO}REoO4WEbno7ySWmHlxb-ISrQkjwl8I+_SGG!=gll66&9|aKh0dm2qa12Wj}dH+Ux8W"
    b"_vPtzpv-=Op<uaBRSECCpeVy(jEmUqOkiYf3JFt~jL*l=nDk5(*4L6ylpn|nJY8L}^%Va*U}}$_qMRfZF;XAz9L_5HXauQ#SRk1{"
    b"Mo*tRazzscoH+x=CJxrpNYbXdE*Y6wd@LcEt@oTP3K)L@Cwv9;kAj}V6vCw{@OKy5r#guGQ0LxQY=s*6S%8{RuLh8B4K-W!Gf~0p"
    b"@XVvnn7s=r#+=$%c>32}JI3~2+3TTkj5V1Owe&q5HmYR#IHGVMV{hZ%MjssBOBU`;?gv5?`Dt~ZijX8|NIy+f6+Vz`?a%l$`0kTj"
    b"$+cjRzehGUUq>ngk1NPZB)QTM(%QaXs}mp~!vhq?8S-&pOhihF%1nezAwi`UM1HZKE}LMpDq9T)C8BXS2uK(b)|>P7qgyH;fbv!2"
    b"2t3+S)kO~0m7G0bWkS7y$%(XdD}lV}5}8(vQqkJ7WZ@0Qfn&(Q&Xh>Ji3eCPBgW}5iO&-@vPgLfbAoZ!ivfS=e<{SU;pGr54G@@!"
    b"-$k`<VcOy_`a_A+312+GG}QS@Xr*m!Cj=}m;LMpjV-gV@rZdh;vX-%;ns|&KB<$nTSGn!qFVo6AMD+HYstq%87z){rWc$}}_tYVk"
    b"Hy7dk7#0jEI}5Zfp!OU+GEh?4d9|eoRNbrU3K)qNVHcwP!_yEJK7bF88>!y1vZF$AikMl8T<X8NVLtVanMS+;#UKzfKx`r-jrQq4"
    b"rj?{WhLuP~yPM)SZFqe82(8cebmg~p0NwU9f{rv6&=rPfVY*kfM3(4AW<yJ0&*+J!rQQwz!X_4qGn%Ln?AKfE;i-WG!k-}c9pTWb"
    b"z1T*g<PI=-C{<OQUAlI5VcAhM$V3*ePwmCicBUN^(KngRSYY6ggH6j<aP~3{@^S=f<E*o*jjn27ArKe32MfOgMsA<K83`)ZptR*Z"
    b"(=$)TyYr0~zI8Y@ln<+SKP-R&CP+8iBeyice%kUcQUkkmA<Q_axf|Diw>{tC+y6tq$1<l>M)tB2H=IU}VTjMlw)G93Vp6w$os^mm"
    b"E+o%+6r%+5TT(P*#c<zyEkP@IU7g})Z@-4wZ1};GRovkrBN;lc`W6{`C{FK>x=@Am5UH9e5J5GXR1vGA0YH;>rZ7sQ>&QOEXlTUZ"
    b"**gR-_FQOrex<VRrvgh3P`)r%MtJvj8eoWUj#1t<Ch+H`3&2y*#oCh*PS_&x<fAy~f?9Ik<2}gRRo5|vEGQlK3$>gY$34NYwkc2c"
    b"($but@(G3#%qxM)?(rV*?W(MH{P4MxUd>BhA(Fx41O~NkMn;rH$P&shPudw1XU+hA0j<7ux6gIFM!PYdx2F}NIHiK{C4-G!w-G{p"
    b";#enA)FU*8^#R@q!TrVkypY^4f%_@;+t#~g$qz-{h%Emhx!*&PpViPj(+mtu3F0v7D%L#l&5647QTycslLYh3_Xj1zM-zF&DlO2O"
    b"P=TKqI9NqeN~{Iw90Xy6PB9<5$Vt!IGZ$}b0{j6K`zPgh9w1rkyUvIQXAj@$DSxnJrMfNqQ=dTuO{<Z$9`C^7{^q0BQ~FoAwyS@-"
    b"UHAVwwvsm6?EVFOI~@0SX`V?8*)Zu2L^o2T2ptr#daE~y92&WbjK6uKDPQmLXVC5Mb)v5F=N^secZ(1#4vbrjpcWxSbR;<`FG7{j"
    b"8=(Tc4V3#^%y}MQf^#(HUIOo=aeW|rThdd`gGXf%l0j>dt!bucyy30K{{pW1*$E#IEa_p2tVo<WWu3^0V3v+G1%;c((&=~$lMj5K"
    b"ApHGVrC$dy8nfojCtfglMrwb#0VyG8X-Z!q58^TfW9YE&4yC?N7QX5Yr}Nc{X)cB^uvz-a;0aSK7I*f*o`*Z<QDs<6a$}gsyTuK!"
    b"lT14j_B76Jzg|BsM1;)~t)9Ci2};`n_oAOU*k}|ddf<mE8ZRbnyEH>mid&V_$MM~TCRrWRiKN!H_Jo}SSocasdXvi_HJPb65En-|"
    b"x(h{V+p$;~zz=DRFOC4dOCtVD!s(7au0qj~QQO}DF48yS{@LV7mY?_zl{lUwVR{t@c~~{f^4hhNi~P>E5wAv?ZE|93<%a%RBV6Tc"
    b"+{-os-ywDQE%S7>(*a{w{i48WC7PM(?hVw0)eYW=w<n+eo!Gcz-ke?N6bQDwJk{f499DPTx<LBOiOd>EDzw~7Y6QGp^6+Z~0?c*P"
    b"bH<6E?1GX{fvGw>ca-=wsUP8=w6!@2{b=2s$6JnH)zkcPe6n?>ov^7nh;%}GrG!?a+wJuVp<RkTAbk*yiz^&=t>2hpdOsssfUFF>"
    b"V&;TCad0leS+^z)l!#}^(M!Nu#c*oo%V_`7o{^rW;-r0L=L=(>A(LkCBS(uNss_M9hLUe99L7!0;iWu%?Tl&g{!v(7&=bE@eeBAG"
    b"Z#?oh)uEk%(Tif!L?SGduu^_P#KaP}{qO;djoiL3#v?ltjZ2kn*400!huYVhUqYVCM0c=>n9p?^eloB>1H>?=i7E(T6LxMQvY9k4"
    b"P}S1JAEn+6*KH^t_?z}CkFJ0a1n-1vwpne|Lo{(0y~_xQK89R_x0E=>uAqUGT2|eqiH?*Uuf`7^AGxl$pV}2`hI-GAPiyaV?n(q8"
    b"vxl1LYGPR0iR5i7DzPHJl!x~I5*NM;MS6DVY8P-*F^-I&L{`ub?t`S6<F&Pi|7ktcgDCF#Xy9x|4IL1Su$iMyDl)fwL&$;R;A`Kj"
    b"4cUQ113Q~G1{$@xa3FEYuaPQFkKk!l0`8}Z8QR7x6KRN!ACm4m4Bwni_Za6K=C4ReVQun(VSDfBBQh)3c8ZCprxU%zrMn?Oe9o|z"
    b"3njC7XC5AiVbXUIZdW8hB5GsfM;CBtZ8V@7oh~UlMoEsVjr4Om@+DKpwuXs59?zCP$#tImU@dT*!zsBh%c*;+$VCMDOY$R*#z&rp"
    b"4ly5`$myNAIt^4Dk@C}^GkW5)sNnEE;@@?~H4j_hZKQ<dVx~B-12BW~4-6jlzNwu%nQlNbPp4x3b8UOmf4S1G9sEO#L%{K{0TcZK"
    b"!AzZ_m6r{NnP>df(WN8^Bj?l)s6)s&U_ZRo-rJvb5qF~u)4>g_Nq=6tBbqYpgXY=tA<NkJ?*uYE0r_>8!I4!HA23Y=W+tNg$)&@{"
    b"?$|5&(d_)BE6~Bz_lfG?pY{9a#NSZSf|vt?u9Sfgbjm_G!TiaDr2yx$TFX>H6@5S>@sT|l&wgO@J5oNdL%-b&Nh8Yq%QQTl2imcC"
    b"7eJA?<IgBx>FS{$ycTwg(V|1He=t_seK#pRpj8~dA`Wx~#W_)Xr-{(XAaGj=U-}Zvr+(@T+GPX2c8yccx+C%3TD`>rgjDO^H4DF+"
    b"<-0M@<Ij73zaL&b0dF3!tLM2z5b(UP&)vrZ-zwn$EqVo@Czru(Y^H3-dCG&WX!%2U{+S?hOHpPetrD3ZF8PIP`6koySBbHKg>7v*"
    b"AJ@T!h7M4QwqmyvW*;0350v{{B0gE#Cj15L_y*bXw^Zg--pU~bW0C&Tk?f0UxA3}?KFz&2BLpe2;*3QR;ecO{x4dom^8hS!a<=PA"
    b"WM4^!IqeU-S@5q3xPiO88-duu@*nRUD*+N`Z)v0bAfe9^B!%f6acX^RVST|?Z-Rt{X`YsJ{qFouEaT_o1aIU-|Hb}hC0n(3q~G_;"
    b"ugckxfqnW!<$y4i+E_`LO|K2>dnrrb(BR?fi86vgAjOf_bD#x;;AeHokbC~~U*I3l|GQ!K=gjIIePy=gAV`6qQEdyI#mRoErc|M}"
    b"RrORAhS|bOFL}`XK>@DwtK8?m;JyaR533z&Gp)|9Y=b~(j9)-TQuOe#^@}Z6uRnc3LX5sh)*@!eXqYc?`0}5x|0@^q_4OyJZ9Kk>"
    b"CuJf<8Uk12j=)&#K~!nnvnZnm0C<nQVm0|Yv)CU`1}PnZPY~T^dW@N=8<OAJB3OTxrbP@ie-GqG94S_J;_nY6`Z`Hny#58I+{@XP"
    b"y|jDtBs#fxCjjby5Ghq#I81+Sh!O95x(|U3MH{~RI{f_AJ;R?70B+Cp&l()R1sU8=^mF81oXA}O*MWc9iTopD27nmAgtc;zPxZnL"
    b"{o7O@Wpm-u>-|*pLcql<sQja|uIJ}VS*23xYBZ8=!~q+S;J>?z7)k0&f`0fLPQvl_3FKR|)c<aR2mtif?uv!S#DFuH0fTUU{FCD*"
    b"{4q?|BC#!3OXJQr14+>=>e7-mMX@(-ixD?bx{_VhQ=L#cnZ$|`CEbe#m`l=Pse9wHH+s=0nPg?;50ERLBJmAd_Ulqg|IL30;H=#0"
    b"r#Q&?XeJE9xkU*xpI$iIq{6QYSS}&#ytfBnUMN|_kMo_ePmawm&`+04Cpb9+8zyjS(y0%>l<fAHAZ<k29FDTmm)=4L_1+_Pt~7Pa"
    b"F5`^Aq^V>jxcVQnpydqAk4uND%Rq_?xx)qVCWNcAxOgb3k39Q7;KY)a#|#WC<riPS8?i$zEECT_%}ZO92<#8{hR7iR>e&Xt9!Ra0"
    b"fv~aoD@RJg^V^f#=~oL0`+fu>E*OE;QfE<JMuw*00ZJ?lup~{MeEGKz5IbqT;l;$hm*04-%9-3Tz!dgs_cy;vq(z9rlv$sIZTLTr"
    b"O|JQOBMAf=lAAaCD|W~Fbudh6QdjF6E}FH^B3<)?D*hRRs|!V{%ednou#Zmcd~&u?vl*F}^k|Q2>35)t-xLB+%db2bfV|~((7e=%"
    b"V!LBo+(OI({G#5SULf3MpW*OZqN@(C?CqB`kfOu!>#PuTBa6}>9|N8RkMe*M)lQy!1JcTau_Xv&Z-hy2t$hZ;YY@j@M)Uyy%hfD`"
    b"^RfnRW;i@WXfbTh{iXr%J&2#L?NRK+;RfJaq$H~?@n=E{KtAn|S;w3Xs~yfZJE*LCt(e!M+R`x9s{P&EVs{V$pu@tPo)P;hLQ;aP"
    b"p&2<SnZc+2CQ54PfmZArmwo}%STA=DT?Pj(QgQfah_6lk`Ptw)Z~kIGA3ehV2M4Gr3-sR<7y?q>hX*X~?mw%VK#KHbs?Jj%(xtX9"
    b"aUSD-0m&fVLO?~BQ~olctV%D)NzvvG?3C-6$eWK905pf0fOHj*C^84)+|H|^pWD=#Y?uPK^<>}%FkY|Q*Hc#uk-4?OOH{TQZ<en&"
    b"m#<FXJADAOVXdow#5)`k5R`}U(@WqW;}(%7ls3~GE}8!yuxf|ypnndR1KYuOX3a966=IG~;hEPa>GOMtI^6=`tzhC`@?f~iM*<Gq"
    b"lY$dvMg$^6C)0?iL_S?s2lX%98eH(Cy6H5qX(4z>R(2zMV_j<*veEmi%*m|BjS)o=1LHJa#pbQRU-~ci$IBgFyE;1fJ(TOLuHoT2"
    b"P#P9kIxd>Ozd$;~<sLv*m6d#JMY678uUgF=+t(NY#M#b7GwRN{JLVzBrsjJInERPyiyrlw^S5psJZ=sIOviB#??OaFV^YhzpUzds"
    b"uiFE=Qdu6l$kn3GgzJdz`olfSZ{;~<?kAk|!LQcvm3DW4UjAADAfN))KqrhD{jub3^0A-_)x@zI)HCE1gnsr;X7WbY{6?^M(vQpG"
    b"^q61<S<oVxVk{wO@7`)F$1}vXe*u}gY{(c4>a?=)=IptA?VfEXHTXU&@#=!}NG#?SV7Y;BaZN$_d{-Z2#jKRo!qg*3iDpdwp(?4="
    b"RlXelxjR}0d*cm=@_zRT0mj#d`>_)GP_-}kg^{N9{yjL_{f2b&KX<Ty|J&>LqfKbl@R+;WGun5-&X1JaeV={Cn)XLc1ed{Et4hBD"
    b"EQ~k}eV5_35#)H4R6KDq{$>}XwZ+RAm{MC-EBFSWkK0~X9G(UvCWPcUt;_u>wj`O?;|ugqm3Gp{2m;Ew$63h54rG-SgK(VP2HRw*"
    b"kyrOcA$3C+ropN(Agp4DUDh&zitry}R^-k^xASD3nOmmz|70bgSMJmTP`aB`aOo5Z;}^}z-Q_c$C8hS;GrCreb?v$Tz&{TVQzGGV"
    b"1dsaT4jYGUV~u@R%lwu1d1PAx6c}t+x&bizsh4KD7ZFa!$l}7nofpV8ZAp=ki<BY8&cx4ACJzM&pAit~zgo)zK!G=o;Ak3zQ4f8h"
    b"N6b!s`9C1jsqN?((BRz6Zigdd9WTw_JwwUGN93a%C%y&P?}+-yV-v6l?jeSK&Td<C+0P^|(@>nW$Ri0BGO&(|i$hFSiyJ41E%d6<"
    b"7<%d)@2B;9dbaW#7>`MpJR-AG9*roROIoFbH?xqSJEC#D9o-^hpt8XbQTPv!2DN{x>AXy<OxXo*wAt-Tkq?R@nbz)YTEgFrbzT5P"
    b"S^Ip38K=cJM>LYS?UIDy<CsFiM~SMNvTgl+Kf2cED<y8l;v&NJvq;5rLIy|pGYQ6~%?$GqfCq3mIs%e7=jacZw}S$cI|3?H2k$Lz"
    b"6$X6AyKi{9?K*(!D54QAal-a+;giHeqFWhTD{truX9$L)ea0$79+17zZt*)vD6WD}f*C78AcTX<Lr%1&siu|Lf!i~HA`ZtO=2TY~"
    b"^9{q7?(oi4V`^jWJ@f(97V9GRY#9V(Th3>YIljn6d;6lFsN4V^084#ltNl-59x}#wy&g@5`mh19VIc@~bD^A*V2@DUv=I+pb`3O&"
    b"vlr2O01TwFOxHaLJ8Zi-j7DbK7p5oZ4G>b@5_`!z@$(5lZQt0`=yJl1T1iye(9Mt(eap02xUF|qM9<Bh*y03$kmx{vT26SNYYavQ"
    b"R``Je0!mp8U2=Ns{mRNO<2@!CL=~Jn?jZ<G*u_H)l$XfvcP}!Ua$a5g@Gv49kW<_2JAZRv0j#LMlcB5^9>QvwoyzC{i`2IB%g0At"
    b">yP%*;^Jx!)*;Y!vqx^l4Mp?CH%Yl|H6k&r&jgq&>Z|Rs`hQW!s4Nc{fK78GXa9j&sgrzo^9oWgj08xjc`Bra1X=u`JR9nF@gggp"
    b"Ag$KF5}OGVA9yum0EkGfPpWNceVZ7Ofe&3o8-&As)}44UXmrV1S9BGy2`d6W5i-m)$-^^48w3{L?j}s@axC+iq~M%w?}q??<zzQn"
    b"L!zPxTl&L#Ck2I6+2!-4!>pnvpNW?X%dYvU&2X*k_Q9h3e|B#R^v}NMn8`Oa_6CMTGSV~KKl9MAnPxntY?!xn%vSAlWB}TL2~Xa7"
    b"FFl*6;PjoH0+yz5RCUk0pMaYQ%J@ZXWc0Djf~wkFtNk*H^dH=2k8G@Q+my`!dwg?PJMQEBo>8&nz0;D(KD|GD*|Q+egEqjZoZlcC"
    b"p6<>7F)EGl)Q2w!-ADKn2}0{LeXbKIC)EIFx%!R^etgdE)?4L?NXWg3Xm;<WEAR&`1<wJ)8IIkBjHIgFfo!M#!oys;c#w%Nh)a-E"
    b"gIA_hRUYq!pt@!-?^m-BHoRBPLV#>|9}3ltU3s6N#T}saK1GXLAoy+|>Z+G)!+SI>tN4}oh+52Hf3UyRzq#SvvX<A`=H9JqA>_Sj"
    b"{}b2mO}ph!{>=^V0Hpq!dF~yE)L&sO?-I8V^4@M||Iz>XXZ!Ezfp4|{!T-78?E;tIa?!oTPW_$#^R4z@34}jGVct{0J>TzNXL`QZ"
    b"zfQ>Wd=GT>7e&^4C0XwVudWu7=llHY`G2s#U6u82fY53o{oejAUDkVrS%35|zghj?wEtO}^)COqIqdEBx2UiFLVo3VYX!}FxBX24"
    b")_WCL@7J{uJl=<N{TU?f_zRTuyDM1!Z}#^9qaA;NjCTA57TWO_U}(qt(9rJ!!2S;Z?Dz|av*Rx?&W`tioZl`}`L+LftNjg_v*WLD"
    b"&VL1Tejn2Ly;2rJ-uwO6ki7T$uYVOc{gr&_FCfc*g<1Y9l=Ayv%J1+$|50Z2SIFeQlnT9DEA$((_3itozuDgdR(?kp9rmXEE%@X="
    b"+W*vk{*07;8$$U#AmsOoK$t#n`XAq%{s7*U#_g9(ZtwJ;{sAuh7L{7qJMF(4;D59K1t$2Npy1ytF5bQW^OvyTcLIUmX8*1H-)?t5"
    b"VAz}Xx4xo32n^oRfZw#g*+AcB|9t~|yWRZ+Z~CX-dV`R63m|^pet*0DSDrQipww|x%#V1(MZM-y#)In@C{3er=rBH`mUO$L^FrPO"
    b"U`$VYvUvxxBTmt7%s|YMW%7$#RiD%yT5(dBtZPQ5y%(Chc`cfp``t3!9_xp(MxJt_sIIRV=~p(K!<^A_fgEFLoTWfRp%hePlg}Iw"
    b"AqC{Pk{2MTl)c1BXdCkJ>XEi$D8^`Iek59(?2FN9>Dr#|vmyAsV;6%t3;H~uqNv+kDqmj0oa{o$O-C2SQ764_U)_HIz3T!v*|~kd"
    b"gHZtkZE0`&QqfVAbXLAC^xs>W&rpU8$l)2%-<bmsHm{R6v~om(+j&W!v|)00k^CT{RFN*B<0{l@GOXXrtMFp&urONGR=8c^5QPtA"
    b"%iC2MrP^0{@e3c^X;nO=ehKKZ!;OWo@5(7Oqa--rgR=96y(j}xOrkPnya<7r4`fy(c9;hLzA%~)CtMo4t*yPP4~_n30X(LaM#$b9"
    b"oxYY&EQfj}W`34DfnJh-gRa8dRfSr@G4eIoHtF*Z*(cVjiVTG6kB^8JfspVY_g5}n$X7g(#IVI=Un=JK`dxwE1m*n}5i;w${)0;-"
    b"QCMd`>Ue9Z4}Y=YLI`0D8~wm*jh>BHb_GJ7qF&Svc-<FtWjjMH9oD*yn1C}aJ;ZuDPzxrMgHrKyBoEb>d}8lW0UPok6RgM9^J2_V"
    b"y9-t2fvBg0<XQiOOCkK$US8)ylg><ac<at|9TU-;)<<#IqT7SVnF~XFYM4Go-ZoJ4VRECO>D7S<KlG+%Vd-rtKrOh1_6r!cS7I7U"
    b"InKN6ioZo3`EPUlnY|kzMZ@>T(>&^UXA(<yEzcMxKV+32Uc9>bGR4M>i$ak=q^3>Vmngt+Cxb3QPT-cW9>&1@)e3tpmB)^VRI3+i"
    b"yX^VBC)dgwO1p%Mbdcz}RhWz@o#57~rZ1q<Z_^ViDUn*0(o;>(?=wtiCTa@%Nu15(t3^kr)qZ-ZBvlp4Xf0*OdN!R`YmApM<RRj5"
    b"RZB#y1&#;pIonuIlKYWDbH?R^o{?5OrQj&<hq9PM5-9&8MfKk7*xHBQgp4{u#*qgB=^h#913}tLuvurdp#WuRx8kRMI=qQ~6m#O}"
    b"z9!L!%ii7%RV0NZ8dR8GwnT&ug750J>w<+BNtFrOw)U*)UCedM5#|~7QlRGa^u%3GLga~~2Et3fVpeVBqYdnF<a4@bLr(G+mki%W"
    b"m_?Uw3}>>cBh)9dx{?~TL1}9Fa@Iy~&+6i)cywaI{q%mup<!!WRiF|%SaYyZbG>08O4h<ZwytSZm2I(;(kjOhtP1Ib-Yz^7aggQ^"
    b"Q}egw=(9Jd*2<TZG`G0X;zSlzxSrd*NQ$+5K+qn`4b9ePZOQXQD(}@z&w;E#=&oy^S}8#t>vx*e0m`=95SM9peyaA4#H+y<#SXfJ"
    b"^@3{PE~9Fk&O|6DSiaDW$C~`2e(+f6z27k7oyugXK9xO>=se;7@b39?73bp6{4njr-F*qb@X}=UcGgr-kpyoTe<g@SDkby}V+Wnv"
    b"32~RF{zh5=RKX<>+9g^;A1L%v^H!8*qo}p2B)|RXjb>P{7>9RyPu#((`(JekV@U{_#^L7EFcD^GI&<)Zs9@26O9Ilz%gy7GhM?>N"
    b"-LWxKJ@UuKZ4}98C`%4fIgyhcKE5_b(u2*jMilKDU6N-;Fo<1cA~WiGuWYvZ+Wi&+M!bf(=|(L3%y;<tF1>NPww7+`KV}%Tz<VX1"
    b"MG|IejvfV=%2b2^|Eq=+Z9jH`pHu+7iT>eH6$X-}E`rbhH!Q$|PwffE=G!ngw~|3??1)SFT1j9`xi`5*#D!ndVZyw_XV+&YdZz_M"
    b"Lob3S%?x^kXc58J+Qlsa=z;xn=WT1T_}do}zNq#I8Qj*~{eqc#VGFA2BLc)&)6n*E!wlJPt)wNPKl>7G=ccOfagQ3{_beLfSXI%c"
    b"sfc|ywOgnlgSUo(7V(hzb@0o5agPcGuv?~y2emPX?U6?FOyPxrBtZWiMf9GcxQYoeHbcv$fdiK31R$?TK%(cpj|-g(67PH?0j7D9"
    b"@a(e)Yw2WlpLT(WVQ6O}&<wR9*{Z2wu9X<l^M1%Z`CycWO}nz;-hI#OFr5hXHK9{fv9@utLkXPG6Xl|K7!BnYm($FFim2!pwLvS#"
    b"HrN)G2iRBgd23sq?yym?$=(6c4<u)X#^kLE)n2kOAnQaz#DndZ|LN&9qsKe(s_`B9Q;$aTEB#B8o03I`Q4;~Q!iRmiKUSOsjMD07"
    b"yfX_eisSnxsTXR*JLqBws~B0Inl}--d2>cMu%$76a<`P)d@*7?q4$WcpI)zk`|h0LAzQC)yL7+`St~QmbT^V9SR=xR+$H}AQJ_g)"
    b"r0^<Dbio6rv|J(egoOX|TH_KMmn|_FUT!0_IH5-)p<ir`;}f|3pOu=b);66VAXd)FQM$zKF*)GdQgETnAvk1_5Mqy_{pL0WuVa^B"
    b"W1pco^ZgllckfpaUvA!n$(wC&&b*5Y9=hQ;<mZjPbJjG6sx@M`d#m>i&BR4Yl-4<~FMW!V;$<YKdTdQowMMZigM5aWGj(Abc&Ohu"
    b"(6l6%T^f#BY!6OD6(3t0d4v`CDoY*AeBM2jx#l5tO<T{4&?kl(0>`#A28R9zpotFe8;V>i>k2qC4kwo``<Sa!yBcm+J{sG%QPfLD"
    b"cuiFEVQTkwsaa1L(c?uuztT7Hi<&4=5>OReK1wVT&DF^n<uY(pvVn^{7r|QcsSLUsGXPP9ulvoxC}H9yt0yuR5Po6!x>nHn=<*@l"
    b"C(gi2t`pug9ZhdA9L4rShriz*!>Ui@4Cp<lZ(6q9BOfZr{PYJX!E{qRQvN(^+6S$BvT=^4Kb)iXg8CPEsU&5bE$7q(`$amwUXKvz"
    b"5kh8qeUB`On?&^-zG>25h9B~3E`O;+JwG;0(FDwd)T}wD_@ZPF4V;Sh9-V@jpc`77uNT}HYCAMcnT2|BXE&S<dgTB&h3a}V9texz"
    b"#Yx+FDe6B<J=hC~B}G&fiO$#b#-O}oRL9medy>m{p#GaxyosV+5cPd(L0~x~NEJl@o>CE0Cz?1+FL|{SrW5jD>Jc7QjTq4&C4*5$"
    b"pIw!-y^@5|q`q+A&p2?l8=?qzhblpZ&LM&7Se=HF7hYt{^Q4tp5t7uPj{Sp)QVJS&`%`|J?BqA6=i>yodPHcv(py#AjQDP2HvSS<"
    b"1HOucpIIMg^6!b{XG=l1t#bxt_PSq)<K<I(YTbb5$yJ;x2_d4pXM?CbPx?43=!+!B3<K#;`+f&9S;Y%)8V_YXLl|udd{dFpqo*p+"
    b"|1Q3io76bnk0V-%YU8st4_?7zuRnK`G&P-9{2rLIxWCRxbo~rP)wy0YN*R_n<65u>+rct;+G6bklUn?s8!L<S&qT-xLjq$S?O<5Z"
    b"OrzIO>1_7qv&GY@<1q_9_m-X^^f2wwXCoz|gn_U)45V+3>k=fk`AwJOlV4*hJ@{ZdjYQX3P0GLrzNca$(3@JxGT%roWXL!dpV5=Q"
    b"t}A1yhp7vF14QfottXfTgt#@U5E)k;H~xy6*5kRW%yTWgiiv*#r~}24vg60|>PH29-8JMwGb)ltAGo71N9F&(x|{HtnDXZ(&lc>Y"
    b"`?nPIDS%>MT7F|e=X67l<gRbI5ov4uYx@Hz`IG*8i_qSDQ5P4lu^me;p3?+Mhv-}8)OK&`r0<QR+jOO8<0t7^m5~o$g36m3+n>~Y"
    b"^X#(&r>9M$z@IPiHs2+x&Q(xrU^?X(Wgjb6etWLCvE6m$@^o!UDjRoPQ{(i^xYOa$RP7uivg=z(>f=bG1~1ejEv`c9K~&Q5iw7c9"
    b"EdWzW$ibW)mYG1tK*yQP*{G6w&~XCd5OvZENnN2jJ^)G^n&@8HmWplJS3wCzIYjv~8X<OW_@2J0<kFQecCi<7Wa$j-w$O?yGCN7G"
    b"*H}(?LPw6!-MrNN>k+E3HNQQ@n+rrp-hTH}#I!3#55g5iGvs#32@+Z>Bpo5%{tTkG<z0Vq;KtGPwa}bs&Uk|GepAzqrDxU;9Vh2~"
    b"tfG9qKx<9z_Y<=hfE07}GPUeG2T3cjqSPbfFgC$LcZ2Qol9c-sdL!0l+_E|XvcFZnEE2cM6-56XD+MS*Go0lYdnUUy0?`kA<0gMy"
    b"X1goo>P=D{%w4+)BO|0KbHjva$N8#ZRe~XIq6_ReAMyOeoNbM~+U7tNTKH79#7Ql5W5bX0VP?82tTZ9-T3Fxo>k7lNjK3MF6!FU?"
    b"SbiHrlt%q8g~KAn$#GVua|nFVj3XOMWL`t_MUlMcbm-%#pBj+`ww`s9S<k`sGYk6>_0|c7_}U+wp>zWGP5xOJfDuvz>)Ac1zDl$7"
    b"MosD=)KUD?y^#(@fZ&AS@g;h)r=x^l9MiEIT>EkV#eExAqPAEVLeqAv78lso2N4aQ@Q}AWU0Q;%Eqpg*2<aLRj6eTPkSK7F`~}a6"
    b"B_5xT=^x>d+)7J2#nlQcHApi(T{4KTbiE7Lik4@S_<fNc1!EzM8tX9)Sxka3Xd$V$9JQOexbwg_T&ixS5#cpS=4YSJl4Qs+*$=*5"
    b"yK)@aw;Q$fNzq>J>GGi3u&a~}mwOV$z-2v|jx%rDms`jfthF)gCz;4&((B`#If?(jaJPwMZ=#Ot2O7SxxoCWMEJtCu1Y=WlHBu8}"
    b"Nqek^^iy`<&%h*>WwirbEz$Hp`i+d;*4Vye8v9^Z#A1<f>s1mLLFnS;ElSh(pH6Q1_j*rRiF%;LdI*(ryVIb)J@nytG;INwa|+%t"
    b"qL&m~$<yBQCHtI1{(HZZ|Ijav2RF_gVD}3r)GuWqin?H(B6fX#<Y;qgWBN80p=ifkBu7eKgXA(3>Y>MXNncV8ODjDF+r{;kf@D#7"
    b"B0mWl_c%)IQH7HniBS*(AjZTpWib^JlXw*)=!D0U2S|NQYU(NA@R*4UtNno~$j8Nv#r-F%%0LvJ-8cHuS7vgJ3u{&D=IprC#mJ`d"
    b"2<x_I`q~F@Vz5e`lSfkieel9PaPv&9XK!MfZ(wF}7GbE35J!V=FJ8P#i|;szFc0En1-g%F*1X?=OV|J?j(|WmDxCOU))S?$FvvJC"
    b"O+@CBuQ&@xLesLDxv(~$FnQSM#J(6Iti{hJBPh`<N`GFdWrwY)v%d-bS3X=f1U0;B6a&J??Mrl6&D2yA1)B=N=6%W^jv=I|f;ks{"
    b"cz1HJU-E;!)eY<h8@c-khU*JW?l`qE)GDRU;-tSGb6$T>^|mZwf7-|dMCR2C!7BOfi$QRfBvv%HBeoY}Kqr2@ZP)$j@_$@T@P4N&"
    b"`Ilg{O~rIN4EGW-=qJEfEKAL(hD^|HfjJ84-zU6DzdPsk^BG*#`WK|$>V1^I;Vpc3dI>=7fS%MYL%jH)^s57pN9ICF3l>4%>4d53"
    b"jD3kSHx<Kc+#uUG&QR=nFTd_b0yZ7p6`d6rqPhKnxx{vqj;|_D7rGj^KB{tc);H@#^9OCjhJX}^vPD8YbDNNfl#4X=^r14>$kmOn"
    b"Z}Vm>o{y<3s!B{7t8GfGPo9Q&$F?SaN=}M)&Md&<3(!Eh7%#J)Jyd!9gQ2y=s^YehB<ak;A+4IF+-`cf(3#|gPd8_$lneA1l_kZ~"
    b"J0T_UvZd`(Exxs5o20IO=b3bGn)+6XzdtB@9*$$-Y0vO--G;d(vN=#yQ;eroPCZydshxd9=2kbGw(@HbM{}?VG2tQqiubimfF@15"
    b"Yplq%QZTv1+B|w8{fJnTy?iE8Gd;-YDD2dNrHs_eD9<0gDT#~SD<q=qr+@4c#OVazJaoN?5>;p}UPe4u^t|Cq&kn*O**CC{y^jE<"
    b"h5iTZEpojGKlkebM>RLyeY&zH=itCnQ#%Ou9N&^ms2tt&FLb9MrwN@HTEFLW__xF--cZrPqo*X!c#qv&qvKYgK026fD=6K25xE<w"
    b"9Nvn>dx^SJoHOF{FI5a7CQhxVz;taYN_asUx8PGYZc9Lj*GzRW@;)g+b!0OHa;cnyr^Fg4i$Qqpse#0wn!_1h>*Vq!x}vr<@d~V7"
    b"xwj1W74zTRY60adL#+P~^uO)+F&w~I436%h`UNo4aw4X>s?51HDEY)XGpkG|KPHPWE%(5Vh(~AkX2@=g-&x*?NI=SJ?JwlGZIZt!"
    b"Q~sMr4&ixs1qAx5{WfLKpU2RKaNw?C95{OzCy=&%U3{+j`K2$tesj@F+|7aVrx^N<8{3_zJ=}=#5yYPRz;g%zxcNHu64LPj17>DD"
    b"8yZ@x27~HkT$RJRO}Bj_kQH7{XmLQw{)0*wR{C&T&#qhhdoTOjb_oF)5m+{=d!VaO5!Gk*5$<gmVaX>N#}Do6Jo_jm^T<Wu>aghK"
    b"NlAqgt82RCj_-Ca!Xz5R;$T8)gva|f3RX7?0a_DSIZ(^5!YkNgh0Y`NXG_OPif__$|M~K1_=k}@Q+^A@cDL_UNfqIB>;5IyeWJn5"
    b"PT`GH)yJJMc0G^8TBHbF_n_}hQikOx00DB2DlQ-yuQl#RM0?4^8j}Q$tJ#VL4?iWRRkC(E*S#a!`q$k;K$lG4Z_2_tN2B%VO^{_u"
    b"7Xo`w)2iW}kan^D1HLx2Mst=}A_^q1hBqNc&d1SObUMWB=c2!LCDj!Rkzcf1JW*2-u|Y!_!HK24M_A17PL>X~->e-GpJ&EMV*<bX"
    b"jQj@%)EkrHcyrii001RG;WX?~l2i1BS7PHqwI}n@@p<Vj+{X;v$Z2wClzXM7Pgq=9Ub-A~*0|SfCEVL0>MWOP5sT~L;d$Zzw?=(f"
    b"I@=-^-pa6qhOJ087eDekUNNrCi>qQUK(zZ}a@W3R*8`O6z6VX?fHD<Z+RDQe?c$>*4SU-P0=0)W+Op8<por`rw*Prw<F`}zuAX7_"
    b"3tHtLhK$$BiTu}J5OJz8++03C4N5FiLK{oD;}=Zdw3$QGtVxQ!v(rBT@?#Q|vm{P?|M#&NKlSG=hs;S^XfW=>%pZzS2fLaq-o-uO"
    b"Ox&WQ8l9vaxx`cnG8%ru!6$gyPa9Oifrw%sZ@aibtZepEI$kA}buaG66dN1ie&DM<$<w(t|18V7>fPaAd|r~GKNJJMbfMGEi+@nO"
    b"8zeFjxwT*6*!dx`>E0B3Ng8+5H4z*mGiDDZBaN8MIJ|FZHoQ5RW(ig|0;mq{&4mT9Q`3>Nd8($q8}TC&ft^ICqO7eNX8tGP9z*`D"
    b"q>XzJj+9o}-r%Q(89PjF2pUTg@abx452+>?NRlMtjk+C{6z~IW<NTSr-ND6zrdmH}1AB-xJM9p7P@gU=Ej?XYUU)<()6G*S8H7pH"
    b"yrzVptr2Ms=YGE3gWaA6mNn&0!BgasK_CI9MO;XJ#(avxZWLkVw+zi|{WsQE3(^GQhHC%&%+iPX1dY%y*AXhIV#B_DtUc4QR#JYL"
    b"RRLzx;bTy>FqVEp&QS`*86$NB>oo<^wm@1Jt}-_^I2+qYe!Gj)=3n5HEhjDLGR>#piVd$0pAiUvlJ>xmjs7tuWjXdEd%<Ga;a1VG"
    b"9$_p=L)gBy8~^>8XAYOc;T#r)<ngD7WkTwT@6g4GR=DV+oa`ja;~a5>XWhsxG9xaVOQ%~sC-0ml1dUz3VPhC$_a{^LsEBipbqotm"
    b"0s?_HMh3EpR|Tdq+L?Il%+?8ToO!^|+&+HWLpHtSc<RPo*&Rf7Ygdh{u1Q_xWOh>u37}64JjSc5`R5GNXAWC<Ftsqy>RxfDhgND3"
    b"Ea)CXP)j*bhB@qf+HRY;V|Og84XKaI(uSGX3L0)?MxZHCd|Cj6RaJ2g^Q(^X`Bme@vLk6jOw}v#Gc(f%BGSaouZsu3s`%3>1AerM"
    b"Y7Vp!;oFx*7&Fg)&${Rr2SkJr)1=-r^zihjOQ^^ky!BZ$xULMd=SZ>{F9kcZQ&seX6>QHcdPBAADx=dv|Adc(XJP1%KxiKXi%yOu"
    b"+<FvrwG_y&Zs4EeR4<<wIf*RE*&S^nhwBM^5W*fx-#6ffLExrM1K{+VbyM`LkgnV#t!S($g_d5^cf4ufW+dbKm$$qGQxV+Jndyl;"
    b"W46f4Se`ocwyz0Vio3zMW0hoMrENgw%ANWskwVpG>Sp()E{fpu<b$0T8ulq`2p<$~f-=0Nqtn*Q;_5SZgiefl<T7sMxD%ze3%4r6"
    b"(v{x?ea{32$92bn5bO?6O!v(?;&^@?B-5G`FVP_cHMoiXANc@=e`Mm2S~1Tax~w<N)oi&$W(<t=k<nSvMcXnF$qAlfD_d#r*C!}+"
    b"xG`3KLgXn&z?BRAqIGe~D>$=ZcR27Uzk1xY4&vg<`dl-WMmT}KwL=rzVoJgG4`nXmzXNEvF*qS1)#4j@G!;vDf!OlTQN(i{oZI9$"
    b"-h@Nx;cMmeoZ6?;rjc6?2d`Cv453vLL^KYbrt7(u;s3ai0SG4h1=zv$0`XzALQ#%UVP%$uyHFwNr%zOc=uJugT0@tf1A~fvLu%Pk"
    b"<1yaZMrV^~o90q)muPFep%FFd?KOvY+E+83YJ9PaIT4l>*_CdwG8C)1YP=AZXZXK0$&#>id%%D`DbalArlb|esChZI;Lq(kRxV|5"
    b"zEC^^Qn~_yYsojk7WhqnQIlo{Brs#nODx^VHR1~>pO5dYSzU<z`Z<X;t@gwAvR^ZGPG=;hb*Jch7MAqc(wU=MA{mr2LiH}|bHkY|"
    b"^Zgx90BmptDyYNmcQgho0Vn$1Lmm4zysdP`Q?7h=cY=A}vbMu5()jrk5}>Hv0j42Fn1q~5NKw<*vllDZ$Tb1Ky9YVqhO5hWr{0@n"
    b"5*ppx$N(rhf>oY7ZtIWBEk>6&5IUIDj@@kki}e%jsfjC$K@S!RY#|24Vhj;g=VcB_sJ!dgASJTrM76?vPV>Ck2rx%fMWj3$%Y;PM"
    b"rqo%Y(9Ptnd^GfNXj6#>8o_V6w04*aw~hq*6Jm!`k>?B;1XPXuZanFDF-)!>JD43Azt&vBN0+i(PY|V!jDhV47j9rocEVqQKPJEz"
    b"C3XKNTsJXob@0wLoH0y~@>_ZC%xhy0nB53h2T`$Jm+(yp094<OpDl?|Fm!op#Xth(_M~4gv@`3g$0?!{QXzDk*Uxg3WpVYA_4VM`"
    b"D&LpwE~}{Zg$e%%1g!D|&sEFC)vGKxS2r}aOgzYgiIUPcf1C78Ab@4K<8;-Bg%<gOo*IO(rq+Tgj}k-kyM97UTIgJXcU-xl{O~2P"
    b"{gH4nDVlgF{{%zYepeo4jKMtj|M5n|xF^1z+1b$>hkx4cF9NsfGvwIHQfUK$q4u5NnR3`h&+4`%*KOJz3v+g};E~-5b5mJkU7g`J"
    b"qfgG^ylxLjNQZV5l}W;}v$-$>Se1A?Gpcac{Vl1>eG#OU`aDliX=>)u^iy#ICV)NKqe@lnUx@BC6+~GmCfUwp?jA3?C1B2+9i3pt"
    b"k(FarQl^|>Zq84}+B$nUUb`+P={<_WBCAm4e%ZWH+kJ3IV)ppRhEmCuZ$>&_&DzgbJ*j*>MX}qLmR@7!@UH3c<Q9UtO@k10hx*?6"
    b"-#XZepHbY-Xrp52=bPzwCd0m`v(yFcueQCKR{M;bMDD!<XDpIGP|HH1OVNS;;c&G`ztLjOimz|%^WAX@(1p*mFO-NDUE_D)Vgk06"
    b"x%UgpMG``UvofV6+5dOkvn4LtHT@_*&kYZ(FKM)u4Y;OH*xgk~E%(E+$TkAryQ*D=8n(qncRQYTv(nm!jL)Jd+Z7GCC)gJ53|36{"
    b"Hp8pJ{lf#1{FoeWH8miRFit$!=53|GM6IX)eP~0Ar?jU<?uRskKuWDrdt{u2oH{UaIBh9T1QVzFUF}=z^_C31zY8C9wX8&iY8>q!"
    b"7z~N_1A(%IK@gC!cE^L>)cVdE;k7UA|64bm!N{a=Q_t%f^~zQ)B+;(-`G5@*bOj^WXRmq_ynxs-ssz^a=xoH175({&?7XQRY55Cs"
    b"`cR;h+?%N@Kd@%nj!%QsN*I%OGKK~MGTY~^mtRB(G%Y<t*$X?9L6vJA;*!{1qh}6{+}VY{3|3T}zr1vLt+_Jj;Wb;>Wr!qyZ49xS"
    b"Z}ewH6h}a~9Qe&)V@`O^A?cn5GjVEokrhK-Q`%uq$fWuiO~glzN#^vDRj9Kw*ikHVc_@Nq8YOvmQO1m={EC47X}x2*Uz?j+pEX>i"
    b"q`F>mU^dlJ(CuMf2oeSf!SjtPU?(clKfA~;&&j*2GBXFW8lAg7zYVAzUhJ^I{-3aS@n<vX|NncYPKhGHqQs%!21$sn5}HF3L}>R`"
    b"C5ja!5m8!+-R^I@E3{NjLefP=s@<(K35i33bxPvUyJ>}DtD!1U?QU21-p^m~qkG?bpLTnDM0muQYp$8O=DKF){d~Q;Id_6p<FA5a"
    b"XSa}O&6;$1*>m2<8xx%ObYG|2@l*6x_Z~r4UhtCZS!C|ni924MR^KQwPhzr=jM)9${%&TV7wuGtOAT6NKXiBCY3?lwD_Wa><@xRI"
    b"spje<jT-9otZBRkNXCTpkLm3bgC%>Vc`Q0F^Ya|K>}e$<MMrju7fsawAp3F<K8j6ACEGtQXMXGP|D9_2_7lhvUV4r^5X+>RXKz8#"
    b"Odzb+7ar(<>Q9N+<~p5@`sDH6deq(((F<_IG@xG*cJoPv*gHCAJpYKkc)slaem$Jw3rh&Io7g6~jz3m3=94iR{cazto~eiSEeG^5"
    b"a}P*bg^F9ea9~}R&ExnK3{i+j=!*J`NU!M%91vNOaU`adfh^S%W-P@dn3ViXrnPTbPEZ{x$e1y(Pou)Jjxa72kU&t_$#~&<kUhN<"
    b"n9|Qqc@oUqvo!~S$s=V)DxT%3rlNoK_Z-xaz`(n7h)B242~8=2SFo@yOBs@V2Bj=1a?3z2m}>)MENr(T@D!K!1~(YFi8nDRvZ_14"
    b">YGSOlufU?WVZ;M=m_^LgRS}%YMj~+L19NTAvdkGm!?T;<hU4q{X}1_0lvPG$D8I<?LN@u2lVPPJy2F|7pJ4{Mtf7>Qt%rnjGPl&"
    b"9v1<VDPBGJ=`McAGaIsd>9vGdAa4E49YIepuS6#3;KW9sgM9-K;=KH=H)^eFX{yJL$VFvBJDF=Dh=l4XvYt`3N=}~Z$sd3FRs6n`"
    b"P|x$FhrgT;CU+&}u!&fgVUP7e?(I@u{jhkcuA|J#fXi0_UauuZmM^!*st%=vEnPesdp<Q6LheJ#WmB&Ybs7f|g=?~wsbML-yQrTy"
    b"+lHGkq>!60NC<jN|K&4>D<<V&%~pzjW?5<r%!m1Qg<gvvFTzwiT~l%_S0l=-=Yf@Q9OT6nmayLi1r^?<8EGHi(!(-9J@@4<Oz8Rj"
    b"U?a?w2R-~n{2(Vk^@)DV74<oIJk(ivJ|^&dMdqob1N@u?#AMH8R~c{Th8GbuJ`EQxT<vbP+>DOEq_Fy{t*R4<ZFSwDK856EQ}*9F"
    b"PF#9&^9mL|xB)%wvGk=Z*K(jlZKqYjAsP751Sa)#%SFz;#-|Wr1C5I4X%)wxZa5&DJa@JNeIaHj64#H|)=-6H=WP8kOONHYKdMtZ"
    b"PO%ycL?Ze09tNyk&7-n``WHPV49QX4oB>uwu^s-ukRw5<LK_jYDg6STG@4+=fC@S+Q>}9Wl|*7CK%`Ui_9NQ2F}xStH}v!L&t@jk"
    b"q2l@$*&=s-I65P}nc|{Z-?vrY&2ABiM173s*&{#{?tHi^0cG=J`aKfp_zBdg*Z$RPg6I8O9e26h(F@xP6y={T>i<aF+x@nlw=uO5"
    b"`u~o|NQh9lmv@8VMQZ=0Y9$PEdpZ9Na4jnE=j8BD>vz%)O-@uw@+0&o`p=uJ2-&C+C=+<H->0D=xE-Syd@U*5*O<3#!eu%-_Q%7x"
    b"(nefBsF>vJJ07M_dKLESh?7iamCw}|e{!{8vY{J4-$>h76ne&dbh2s853*C`%Uj{I56)MXBE^469M2l+b?y!LsfYgZW+X%$O*1@5"
    b"t${!Pa%;cF^<vsh9&^zv2I0_OB}(+s?&PYp>g>><pldv&r_cVLGM{fJvzBocjcBL4$3i9#)l6H#GOjbG{j#tcY4xuM@Up7a$-4aZ"
    b"P?<P4JbPl4<%f%gA+HXN#Be4Xmu|l}ka6oHNQ~&sz!ae;3{axHhavm&s(v&S_$-39PhUy;+zMCpt)f#<e{L=L{5NwS4->OJwsH2I"
    b"tCw=S*Q}b0f~Kvt6z35CsHdAJTJZA3)p7o?6!v2&O!|asnw&jQ-m0~BYxr15{ANNHccZHC9`|Oc+^&;&yKoSW-vNYwqH@$9&KOP-"
    b"HJJp)6E!eN^>}qm;F%36m&pkzRub`@xe5D@{131R3;7>plio|7-dt^UOK~l(q|@7|WYgaU_pM@>*eO`tFxzU$V>IK#Y!f}h>%(vp"
    b"Hr?xkbkp9d^#}2$y=5zKdK2>k4V1J0F5v6jE)BRG1^FiUjT3ea+iITbT2$57;w=l4Qoq|>a*y4j=J}|+Uyq30u(RGa&47M!<2B@m"
    b"2&eZ8>mNXzep^`o0OR!A${IJ8Qu?zEP+xQm_9i*7PjdbFmvPfdi&y{Jl_00=d%B4~r=0%2^8V+T)8E(r|CDq3$J+m&f=>Tf{979^"
    b"UtjJ9lTJFWOY?6{NEfhc<-BRDP&U1#7w45u_xdx`>G#b6c}V^t87)#GL$;+w_Yl^i=xc^y%CVF?rx5yakA|<Ye*!!G6Ic2Z+UcKq"
    b"P2ky00#n<>Jb(}D2|qh8PJQwmtRf0v>Ck(G1x%rp<_~$O>EDa^{tzD~{uqEBBk86RCQ`x$bok3mnD)IHi%9J++S?Ga*nAj?(tFu_"
    b"kcs*`)c0Ykuc(B@x`z0HzktA!m9Ua!EL#Dq+5KB4tRHc@)2HmUS?zKva}YBG!U~3{KlGZ!`Bxm{lh(byrj4%o75ipuKg31pe|HQ2"
    b"A7tN$(LRSD0C~c1IJ-F78PW$ssr(yrTAP&!l)n77Dq<;W=*^$AQU8Sd{wLk{VSF#evBx~j4F((*!GF`xgQe`w9RM()GJB~(+pzTJ"
    b"&-kd{x5U~Z5KsxpqcT8B=f2LX8(<!I+;aC!Ms~c&>TTpataSQM2&w<@UH=fn*C<%nf}i*nM?`!-C8^Jt&LA<_=1e$5<0Xl}43MZD"
    b"GbK3`N;~0x8%jL|P+@`JILB^5OFjy6drTudoVQTMK1@;l9n<@;uiA$=sy$GT2TO>I^>}+$XZtA<uW^Q!g+b5MEpw@po#By(6Ysu@"
    b"fSx+u<$q1S#5(k%*+-VtTz#EDpI}XDk*4SnEHRJJ^dXe$cNXu1FrFxCcC!~uN}0X}`*HL9c&66WQhZqZb_{FGz~c^S6rw*f{P~?X"
    b"*xEF5nvm~R<pok)mdHqlYbo%Wkx0sBhtq<O{NSJQRKF7m(V$^dD>+V>M`Q+C>PO^Y(FDU*9}xrN^<D}EXCuD)GotF>kh%{tb)9YN"
    b"B$u~<ygbn~wv{|z6<Ri)%hK}+Cw|%g_-1^1&Er3Wu1Nn>T|BtwZD3l>lc@G49eb;|x;*^fcTixGjy&Pz-x4I~LwFs(g;r7VkM{~G"
    b">7WaBPWbG9Bw*Hc{M`>6^|<`E5GkyRiZW#Wp5TcS>hIB6<&yXHgwi2Us?yBMMT~h$THyF(qlp=*r+cr{QAURMI31<Ooq=fk+)$@<"
    b"Mx!)=3+=lBRlpeg%buTa|EPExHW~3lO5oy-*wgvN?}u1#{O?k-E@xg2C@U=~p_4nBFHYF0=#p$Y3et>%&?UOO*E+sy0oGj^!y!p$"
    b"WB_48+MN93UcTA?z&h5OV>_L^aN;g}uBQKA4&mCr{_j=gUwHXnPV;>N>Ax1@$R8y@_W!dc_P<X+l$NeX3rdv@HFI{oA|teKT@fHw"
    b"!Jp?FBfjWx1%-q4-TmUyITVqc;QDoq1Vk^fti%t`h~qP1=?7q2wcUI-X`|q|pp^10d(KX!7oTGYB=q#96He<RKKD{x+>2b?fN~88"
    b"oW}EWAwNgEu;z|}$rI>ex^lW<>C5KrSIfN&bcmzeObY3;ycc1)Ke0K?9aA4msq;?XpMLc(b+`WOEcU)FdHCJV^xIi{m^1qw<oll_"
    b"-v>~>ErR_-GXUN{8PO@IHl(g(dauW`ll9g4C%Q1ddV&An_Pih#=aMG$H4rE^dKZh4FP{_iLxjp`zTA*!o1v}vSJ>+h)nthY^9b;|"
    b"+6ke`zY^5%RD(OuRvP(ASbP0zcBWVMqT2^>GyT8vc7J%|`_0hI5v0-0Y=Q+>)@etkE$<M+8%o4Q<v1N12Aph|Xz=)NBJDpUUkz$t"
    b"Q7F7*Mmd$8<(-z8HZhQ=TN{JYHU^`caqTt7Gyi~T`*&#2!4cBtW*>_leyAL4_CiQD*>$?Arq=GV5uETVTPfq)vRXQ?=`M*xn@R2Y"
    b"JZ5||B+lrygzN>sO}ej4P8obD#Pf9ulWt6JhAC_2PIQT}YswP-2yB=ZP?CIi_et*E2ez~S4a_tD*#qT1lC;t<6cw+xkrr)rl0{89"
    b"sriSw8N>7<fazVtR2?4vXVPH*WcTLHQnS%4g)&t<Ql8%On~-e0UcFyF`Nw7WkEgwT(oMsp4_;R~UrA4m-B1NHZrcX>t&dqR0AqW{"
    b"XFa!7W?kwm#lg|R-M)V=e0bS^nxJ24b)L#Uoqk;=`b;GyC@gDj{S-ef*ip_9xvr+mu-|JNa^GG$zn@LdqVzn4GfnSz+}570MG~3Q"
    b"+pxX8Hr3uJBGH8iQ|vzX_>Tm;L(J|7x;NnJsde?qy9vl(uw$Pq2;>d|b#ljWyO*~9r?5SRMF6I_fwBG73Nv>uwor(*2*4ANdu7m!"
    b"xRaX#H3R!L)e~WTb~r!#)4d!Vx^{DD+sz?Zv6};UL%HX&DWZJcAnW^TWtAH0&Qa7rb01GyK|>=X)gNthf0$r`=iNDzrRs8XZ&~iE"
    b"d1WsEs{!@*To~`SLiTlls4v+tX+Jl{?JLM*fI}!Un3*0_5+MS3Xd{f4+f-oI13p{Q@veGjxXtz5dNgLPsn?Mw06WrV&mY|$J$?rc"
    b"s7zA$Y#sk$^5@F%r0z1hDYvAIMXQ_)-Y&&c6A3v{#Ta3?N4_rQ7Vi-xZJuY}?l>XFr)j%|1*^tJ?Q4&`*pu?7&hl(*(Iq7+;wzGh"
    b"%-MRD;8r-d{S1u1SVyoHyf9!NN3j*1oDPMTD4!Ue9(%Uht3Owjr^F2Dx2=M%%<*4@Zj4`xxR1U$KVehB%3=8cL2iMi^X$Ix8>t?P"
    b"10lRcUSbcd(NVh4F!Vj$Qi*V(HAnEY7Srj^eaf!i33#D`?YF0mD-jj1heOlLS_egW^NX%MM)O_aW@dzyHVSxG;Bv>%tw6RuY-{>N"
    b"pO4N<1W0ga!~}bnmE=TT@F%UlY4j<V?9NBSl@;WvIo#MZOhfI@M#r$p%lTd@Fa9!pt!lC0o<LYA?^B{;U=!P|s2V_zl(S8^evhzL"
    b"jkJwNiM?Uq%JeSrDl9YQzm3`d14`^!-z>d#DR#V4fo^(b+3!CLJ6!-7YD@5a^q@Csr3eu8M+WTwO8xGGB)Ygy5qvIAUk+`bxUC=H"
    b"R=&J?PwDn*<gCSzUiIJ#<3DrwkLlpPeYK}Jwc9T4Kmkd~LQt&w+jYgKMf&|r+83yA;F$}P|Hl9TVd8~6T3Hz*O&;S?srIiUvPS5Z"
    b"B(;%YHe(L7Y))C~5d%|>8D&CL8iP1eR~6IMCvxb!mdmL(QIDnb6_SF;NUWqFyLR!J*?88SB|A;7u+0z1Azs6EE=3HcORK#K##BAh"
    b"r#=D0(#c^YFf7zF^md7dBd0TTsGS<0&Tq==8lOF7?-(@32~EpbfNoF4*xY$uzm-ZFe;W}g+LsU)mTlMWTXd>zl?e;s4R>Cm<!~-M"
    b"0fhy)Y%es>QhXFkF8$q8?iYP|fdPym70kPB<FVqAsY&tRonK?#NHB)Gr|ss`zUE2>foLTqwOfF`1lda5r`UecH;Lia;V1uVgX3TC"
    b"pnF?~^z~I$cIvqKad#y>pORZywQa`~E~Y9E!yYZXv5Fd^{y`4^Lb2}VuvofaG_DQKHW|&F-QUc+FS7!+{Q$nEfUO_gw|`$z`>N4+"
    b"_gP3+dQ+v3JuS40T8R**gvutVaxknjs+!V%w%cMBq=7-hV_MYSE+|h3c9(5t?#_p4StseAUo^(WaOOq8z%f1SE&&?B<m)E$>A``u"
    b"L!1nBfsydz0@YoB^um@D;R|v#Fg$ojKQ3N3YrOd-df$lB`$b8Ft<nYQ)5iMRT8YFmyC?X!pdaTfQ1-AFJ>@&=eY<UuuoeXi#OubS"
    b"y}sZ`EMtMd<qWU#{n3St#<1H9YG6Mgz3db@y~I(>k4>JYl<Lk7gmn4$AH3Pbd)v;dmm$hds}^Tsn2T$XQR9}U{3MGR=G!@RxM50z"
    b"JuJS!%g~m-K3HcOXQ&q)d7Tf-4HpJJOTWA095fWZ<$5+tkT$$ZCEpJ>fY-t@N`MR>uyNBfUwnI6s`WQSP3S&pD@@r0h3eZ8jlHJ!"
    b"H3i{rE_6ZMel+ZB>ppogtzDp&Tpk6$B%ZNr2D#ZA3oJjaiseug5}jL<GBZm@m=Bags37aPQd$N)@bUce+hjQ1z~;)uNaf2&xjkmk"
    b"Di%_}m+B8f?x3$(N3Q{-`Jt5M;NClplq9RPn|Q5--_>0t`69&~G|8wL)6db@te6E{abrYDp9?X&;%7UY<;3{_N~m)-@~|15Gv`~h"
    b"0oq76DUi2#SDcz+#%814#CY$aMZPcI>D5uD3s1vRMb@_+Ok89!7iw)6Hxs=WM*1@3uN{ABdDUEE3qzGHfEF&L$Ijw5P_0Yi`j&_}"
    b"NK?jOanC}8c1mrc0{FL{g=l*^5l&C4WKy)8p5J~}6aFUC+p+K56cu_#Lv}Q&qAzMGKSLe(w0T&UI8U}2sojb235sc!1P`SnuB{z2"
    b"npnQ9yM%eEd7Nb}Kyla8UuSUc(N$MY`vhX=I<|-GjL-7=BT?6@F$pyU3=P#+P5M;MErZSa^yQqYZFQUx+Li$XSbBYpLz)%+5ft$4"
    b";3CZbWrqCFoD5g}D`abCMhW2d*W$JFxl8$3tqr<)yNtOl?b3ewt%75}DiB0(zlCc@`LSjw)B0M(xL!{03->3b<=>Y53<U}#S<8*}"
    b"ZJ(f{Z9x44*|^c8Jwa|^`qm%qZq69C3XOF|S4M2^M_ypM5A0Z(X4@0{e45=aDvY@3WFa*`PrsuE@!!!|6XcHJP`a<vAW<)7Vd{kI"
    b"*KLJCh*<vDYHwg;MO0W>a(Eh;?TR5<<L>09Wr!4sS8&xCF`elV&Cd^oZm^%R&Y63yZ$U*E(cu!bfHufX`au-|R2X75bTicZp}{j@"
    b"GaYvsfQ%C27|2ail?Y?T-KjaAGK1Hs`Lf1iu*nxtqNGQ2&9^obzPM$#$im)btyb$=|CTWS1(q`)NPgK{HkV(Lp-r+l_wl`iPSkk8"
    b"aO7&|WPzi`AL^1Ie3Ign=UW6rL~}x4EFVH$e`$velmU>)sYq&n#9uE(moFSy`0^P4O?d0|=M~`U(JukN0_B|iz)kj2FcDC<hP;hO"
    b"_#MK(I`&Sfn>)Z9gsv_p671*;<=_Z49^?D!a1LS4tDtXotV^tQ<}mzDA=`#wweR*rOL%NKgrR)ztTl-0gBt0C_hx19KcU-(S+|42"
    b"Tsp`9!8>RHk89|jB9}Kpx~G-}Zz#p~gOuV0kS*#{8UrWArp;Fg7}YiDSmL}u(~x^Ea!czJbQqFznjC-^d?ozN!E4Z$0k!bukxT+d"
    b"xBCe$I?kFh&7XR$$YUFJk1ZrF@CguM&+fE-w=^)Jqxf$h#UJqnW~b7hC|$)x=hSN_w17FHg)h>Kmp{j~e8uzLYSaKo#HUoF$MZE@"
    b"B3q1NoQM_%V41IjWf+&t1t9(>Y8Uiyg1S}yCOR3v9qzfdb9^))3=@{0EOc?%!2I<dkHUnj?99Q<teJ<m-4A)kPq9c~<lqnKwsoIS"
    b"H&4nwZqBq8#e^K-S`?NYx@zHVMjx3H+BXK3=*o6{1`~TJlFmY?9X0JJ3_OhJjO0#2W6yF>na!E5%McoL;kJZ+Ols`ctj1LyGo$-<"
    b"XPaG?1w~d)c+it5nT{&#h?$*~f`R^a$6e)Qy9o|*)-Ycl+^*o12A~9i2CfzW7Y&5VeZcLOyJ1WH$DqRJ>^)~R=t)t@dzZ8r!QlJa"
    b"l|PSj?OctDvxbz|<`gwmu>n~tu&fERYuh+Fb+;AekTm4$MQP=oyVjH(Np4xPWcaXt0ArS14m}NHBt}QBZ}lYftX(@5@%4ZmZhd?@"
    b"AWXE53!7e-<@Z~Ndp}1|OuMu~Kf8;CUVewXQK3CZYJb+iQ^JgnDt-a0M-UM?(;nd1r<agYQ;)YJmP5NzFgxhp51pB9?*Ohbdorf8"
    b"p-sA><IEG&t#3s(0F#uea)8V3fF3Lyy6>&|ZZ_dZC)Iemb!D1Z-m#S8(PK@V9pYv!M62{LJ-zAm0j=V=Bwrd;NjFyyLOvx)(RS7}"
    b"F|_O+deZ=Fyk?^tw&epLKNil37R0ulx3vz=^<A$321K>6h;jQuY@<_<uE{j$EkO$HoEA6r7_#I}mfiEe9-9E+F$5%;&0ryUJ0ZBH"
    b"%W$SEGf%BgYU(GZm-}o8T{41bUSSmjPov&>@Ee@gDZ|_(%j!vN4*c3Cj21hIGdf|J;dxZ?_4Zrj+;=Txu9@VpZltncU9hZ8grs&k"
    b"Bi@<sP=Eps7nM}d^ej(Eb3BY8H`4RjCK5(-wpNE(k2sVe*D97aRU6$$0uNaTuoA-x1?`!vocsF80{^Hl`05)M-CcA{OC-ct-*w`|"
    b"6M{~7M$ZQf3bbFBcU+K+V$mVKc0^zz-DS!!88}VOjgAp2@4_kdo*hK}mqQam`_o(LLg#9xxY~{};Zg1iTme+xatS;|f7^3p!Q5t*"
    b"-3foB2!*@CnX|b#7Mysa+YAfxrJduF3DW_Op#2;_%bV7rH%?b<`;^=sQYY>qyN1~~W_%&^ww;ra9&Eikx)U-k<`#5EI*QPp`cTP4"
    b"AYf=z0~AB7A7e`ThJh!IRnv5fOI!TshYp019^mU;s6%#T3l4c_(_fq=3h_#K@m!BQ$?=tQOvy7h5np~<F9b3B*Bj6E1?3oO>w`Zt"
    b">`^A}Y(xw6_(eZ(ZHb&QIAxGMLIBPbdv7N>*HExRg_L!nU#p0qnW*~1M%S|xETJSE2DmaY9H+pAOcAvT>_jFZqrHan%gXHe!$qMy"
    b"QcoVM2+5nlGS9MGo@>sUGT~|5RYK*VUlvutG0q9q9zm~HU(As~=EW+Y7L!CSIiXLZ5KiS8)mlnjl-gNVs#~8j!+sqD<ICn<)XA!f"
    b"pC&)As@AVu>PZPOaYNr6NwFl~oJf=IJkVC&tHL?D31jlSUOoq%?FshK;2zA<huzvE!E2NH$cAbj>Fxx6ec~8s!n;r^aF$j$jooMu"
    b"lO(&lCG-ILTZLuItuDw@>yeBfW=v8YAf<aH+dDn9=Zdlzn6farsQy$JybzF>o{{mQnx&oG4tH_8QH|Z<rx=GFZd=Q$$5XU@LW_)v"
    b">ZD6f(a~%KT*nCg2fVX8lbK-WC*7Q<hiJWRV+YYY>ebEi2jf6|1K2ho13t`9-*=cd!var{Z2CHGzg+tCdC{d{#L}pC65|7SB9o1h"
    b"KYpw@NX=2|==s9ZC%vs`qng88ux4it)-#;-7xkJKaT=W17BZwMbnF9@xuQF;G*!%g`AXmjMpWuIaO0DkE@6~hN2gMJSyQkgsRp7J"
    b"-ATBZ0Zvqg0Z;f~4eofQqOEPaQE6A=7b}}|O}Kb5u3cgry%u_}x!fk#OEj_q^AN<drpY90Vzv@K9$+ywj&v>s+%#ll5o|M*q}Z^<"
    b"+J5IEh|S$E_6OAP)92(9(+Qa`D+$>(YdDgmn!b=_>nZy3%wN2e(cKOKLfzmjZM-B%Em$JuXaz__S#`dc>Fl}jH2S-UOjNf6a<;mG"
    b"$Amk4#_NRDi#EouTUz0H!m-<(!v_MA?&PCN9fhn5*^;P4reQYIha5cNcx{pDJ|SoqX!Gw3L?>p{-aLYfou#S0gt{QZrp9T-4=bgf"
    b"j;${`6CC~UUbX_#BkTd<a_)`Oja2@F*!1eb5-dD}weyV{3a?H)-h)_>%gfA8MiQTv;iz)nIL>Zz*?0;!P5I`ujpI5so(5yjc=d(*"
    b"hvsHdD=D|SvBcFm)bU{_R3Q`nuF<%BGkM|cCG7g!)Fe>JX8J@*4ZB9$SHB$T>e>vK@>6GCbsI~HI=|04lyQk<Q(LnI!=;8vDohj|"
    b"*>*@$*T_PocxznVjX*6T;pg4Xpq{31t@h30c)(T^QSe-L@bibE@Wike*zSm_#~qo`@5o1k3^U&euyrk+jF>ZY!O;Nu)}xvDuh7dN"
    b"n-yQwOXB3XeUVl^`GWgc*|+dK&#S?=cQ8DN{(Y~w%Z8tSX}NmxCifT&uXJ7cuI&|Ky?D8mchh0CmQKZd^A3HN=E3YF3>`<iN;jQE"
    b"%$^j7*#3wcx0<#FLre#6rOyAL($wZO+WL4D`y3*@8q-cZn!qnVa|xT4%kFoe=-9Awd<Wgqqu=jme<S-~yZtEy@&wZElxzEVurej-"
    b"Icb=ygk2qh3n@$I176)|0ME@+$G!FX`?Cn=l`&ey`e13WMgU`IU;>5Lfbv!6xg)0Cqbxl1?1MiyK~8Pb?{|QAr<(n;*<%^S+6R7T"
    b"Z=@ge&4Z7_aiPgI<*cHzku~YV>Ql7fK)^3+WV!JQzU4>)kZ13!T~42-R)--P#`@<(lm(GeEFVA%iwDL&xA12ckEjJBZTc%U+UDDU"
    b"`yZENhvVrw2h-XrpEAQk5g9#C6bB4deH(2zE1;f2?3+nPgpseSus!qHTpYcs|Auw}#p<?WY}#lO7jX~cCViF`(N}VOsO!XJ?BmcJ"
    b"Wb$hW9hLB{3j-nF>YjL^V6H#7+OOG!3NIA$c<h&Ay85hPW)b7tc{ritcmb8^f8l<vTU&38g*#<})wnx<<L14<y5^lf)kw5noS_Lj"
    b"r&Nzx^v?zBQbS(9nK%mYpZdaL>LEt=xE}iMprMo}Qi;OudBk9%V-Qwz^B_+wKV1o9)EhN~rTmiaBTThj!M)(Zim{W`Zj9r_%V^ir"
    b"0k474kCr_i=QgzTFaFg<!$Q)i<-z=MF;dGLUy9znVm;4gb&GLzD+bNLgp>!W?Sq43CUF*6d|}j$*Ys*(so2kvDe;Ni0Ewm@x?uGH"
    b"ApHIevNc7t%}?C2YmZS_8)e5rkM}Hl$<SQo<6o~ow^JVPN3APPb~VrYW2N2Ik#i!uvp=Oe#D9KeI>A9`vLCjFmQ^$LOeqz{^$@<{"
    b"c5;I737na&Bv^g0w!<yW)Af62O{q@Xj^O!jKB7+{dL&UPUHaY>f$rRE)oQ8|>OGt1Oz#)_NGvueB61;{all^xqZ-%-pjJ=@rGw+f"
    b"Ck}VecA#6ivO!7;dTr8Y180XPz8R>i^^@98bDHC6-+QoY|LSbgk6Yax9f!UlM=YA{M*HTDFwn3SG9HujLwjFUGH4S3U%g6O5Nu}e"
    b"NC$)ExY?sY*~^W($<r&5^%v`+KOU^rfa&=9sI9|a&#N=!Z4hxpO@*u}g`aWlW2`o?sg2zf5N$0hrKD9X%&o1?bSgX!kpsS7p3fOc"
    b"?C<6$`>zAWr&RrJZmSpX(?>VG!r1u?KtBXn|MS$GU!F_0sB=s{cjg8E3V3Fny5l#!<`L-~bdw5Rnp;9gxH(<Scj4u1Gg&8dv`4JV"
    b"05^ZSco?+U7J$-2Rz4fV*J7sKv;g9{p`_)<*@gK217LALe6iGLP8}@VoC5_Y&t)%X`!gI)@|DLOMTz_~a@U+%+Up)~6uG!;z~PZs"
    b"281#a{nG8B!c+9sc=Rl9yno$U(;bTr+?kkxny9xZ%6ylG6rJxQA(S9;!$7nQD!lU$pAqYVO!<mpf_Kin0!Yy*r}(=3`smlKvtv`v"
    b"H_fz3P#Ch7@ANva-OeyjSkX_BGO?bw=ePFXT-Hu{!xwc$%iy%U83MSlEBNbNbZ^cuEU4A-;?mvfh}YT1IUkm>>~sO3h}VE{WN9-p"
    b"l<jf7{sjTLcYTs&I2juK#z|1~lTD=bAcU62F@&<^c;oz0ww!t|T>kdUG8lX)^wb<Z<U%&KbDzq@LNkZG%mN*-{cy^ez?-z8+h%He"
    b"$LGWF90nHW|L&MF&;d&d%YnCB8h3DhJcnKrg5snd*4M7ImPeE5SwV*#f_wrD+l6S#P<B^vsA^&B(gQb9>uCMVJ6OF8;Z;L*Obd*_"
    b"tPzR7`UwXEYpdSgOo>m!J;p0u7f+oFXY*P<4|W9yJ`1dH;HU|1S51Q|K782dD)UFdQ-tJ#T;atzS)3aj#O6uXv<FXC(&EIQZMzyf"
    b"jHVQ!YrvJ8>mGG28{Jg*uxA&WGz;j@&*>@f;YEIVI{<(3=EqW<$98Zr0|6f89#9J$;n5Yr_o@1Oku+6~$Mg(Sg+4Y5Gak>ICfp_F"
    b"%8v9+c5o%$3EQo`CjG2=19S>FdM!7y517$^)E$on;6+Crux*x-yv+%M(^Zp{IqIb)FfN_9?3~aHLLT5*Zp=b!(kpdb#`WPvuL<I6"
    b"Ud7wYmIS?>p{ydFdi*eP%Tq%zI3%PFqidfyC}tsHiK!Vq*K#`<5*BJJ@z9pXsh<OBa;T$(ZpbAi>=@|qhaHjTsCREZ3&uT@Vot4H"
    b"PNetEK*fe*CEdq|HBq9VGgvZ8RlijzYavppQ;OGy#(=9NQsfHlD87{&TkoJrFY}B|qm=;7fY@(R9XW2`yH!N$NiCM-;;8bexpE;Z"
    b"(I_08Nw0Z+*4Wwwd!w*Y1QI|mlZ99|A<(&xZ!%%x>uc$HOnux|-0dwdQ-JZC71YPt#B4B2u{CnYVU9vEq&5|~^xvI77Pd;Oo3E!R"
    b"H}xn?r?=c{O4q;!Ifl5}J3N{9jCKRvS-iZkB@k3IiInhg+r<rLofhgg<4T(9dbk0)XGbb|JLzyg*C~;Kvkp;@w>|O%RXE*0PS77#"
    b"l%#o=@Dff=NGE7v)PZI))8{M_zpiNAQYgyLV1%9k>Aa2|X?mAFp;@w}UVE8Kd6*I(aoc@d!H<?X4C)CYKy}RcS*=<&f30JPc>FFF"
    b"`lD}v`si8CEZmBta&6uD^qy-wWISg}li^ErBi7ZZaUxeI<mWXE%CX*IF&8Y+cs)I4RN@@f-W&eTTMvMNDC8%aZgnQEJuhLp^V4>>"
    b"z-j*&x1b0JMq|l9gTUiU>c`58L)1-0OhQ~kYf04H@bRH99bKY31MS))q|L$SAXv^dpAx3|OW%6o`FcaJhG%`@DSvLCuu3&ac$*$a"
    b"u5ZE-`(86=7j;}%xF{MR6Verx&vbMUVjXnG!K3UPhI2tB)(M+@8s^(?@VyIU7oS6-$*&=OM~rH^J9SXooqiH2FQYdno2mt_j)h;h"
    b"ARg0KCb~7Fa?s?R+`b~Z#r8%Spo=Ue6hsMLbLSTA!6C)rZ;M&B?g_`*#V*sZO(3v&+YYXQyhx9Yp+g}F2GlQ*8S&3qe(|YCY4$no"
    b"?Vbxgf-AJu5aFsPM2O{zrq@7**I%4JteQU!a}4znd1>i!D|!|Wyr2kW5=5l|&%(seGiS~hTirdn_SMk@bzDNJY?_jR#}@S)yv0O>"
    b"Ze`#stIQ9_XFXRMleKPxRNBT}OiyK`b9A;ZdFikj%3S|u;8Naj054K<>sZZ4F3{$DJAE0+hc5L|TBMU#gJs=fXE9HQ8LBMOR5v~8"
    b"0dTQ76dJjFL|5FoL%NYaZW{Dk=$^UJWz2a^&caR-T^#-}(9`K(ylM{4Rox}&)q?JO_7gke)||Cm159W*CRD+Ml!a7{?``D~*w8D_"
    b"V(g0UXb6fETYo7&{6;@EFZEY1b5T@fz&f26=~UMJG%cw*XOVI*U>cD&kvaYF@btL+tGGi2SXqxS@5PL*Bzagi_#%%$Ub-Y)Lx(o{"
    b"zPlVYGi)cM@`#VA?Z834i<;8}RZTJGYg-`Tx^ceTK*LXR<pwZ*2GeJN<4sjZ%+DGe5I@W;T*3<S7vCl`U?mi6!KVL))7h6wdupjm"
    b"sFkR@q}~4<POUYSzT=M#v(>ZfCkRESW?T&LMqxl66$RG2pa#8T)Z_~WWPAQ&@Z(g6f*GN5PLPkis(f9zgFx6;)Rs^jRU)%&+}s*Q"
    b"bNC5VnD*H@{n3@zb{oYn5N~@Xt^O?J6aHQ=BHbtbprRjiTHF_9EPt-iWj?_OAXRuN`XwawHPe()T<aTi`v~djv%O#t;m#$n^mJk0"
    b"6&iA*HN6Ydw|njo?S!XT4Gi$j#x-Ze1+@u;l$?n!jwfXSP?C!7<jC8B_2svQaNu_Pc<BV8m5fxbi<Z$0&qzirgboN3{t(HKTrYv7"
    b"Pul!LQtDjxx@=Ur=Z;g(Q^JMHussc<_t9r_mv14mYK%~gV2`%q7?K&pf9NemQC*c$Lq|G6JYz9WX}3hE68~+I-G1U$GQ&-~6S;WX"
    b"Qr*d}P8!;eIm6CIViT?ABE-<3FjhMbBdb!b(B)+CPLDRar=A1?6;!P)4iv^P*n5HzBJR)0Q&~a)Nok(+FndpMqrp!97Mc0djQ9_$"
    b"zKHaL^9{9*G7cbPLRTu`=Y#6Cxn4WRUypGeL*JSmV(FGGEAnvbAbEIv+peL1l1u}O24ol2kNC*j-2`6<WcylmIJjbyL&_=u&V`3S"
    b"C%7=5RoQG5+4YecD{mJqh%DaXYe$eztLAWd>}!brb<u9U5-Ypj|J<zzpFIhzbZ;9u?CCt+SJwxGy@1@XeF?)Eg?oZUfJD*d#4Kfa"
    b"(E6eOp_-3{?8oNKZw2G^8n{UPx$COJQ>s?Ysk0|tA0^*<v1m+A-#Es%n9Vz)V6>iY5z*&7)KZ^~ypP*L`elI|zLy3)Cu2Y#4ikN^"
    b"Zf>YDuV*f>4omrd(<C!fh~8WGXg;Wfp&DcX5UR=PL;Cr@S@;=BC1rnCM%z>S0rB>P4PbSIaXQwx+eL<=4ty|F^u4&j935F}z}Xm|"
    b"_<OB4sUKjWOZ9mlH#nF^!Q&`%lM89h<^wwVzr}m(uV59G7&HR&R%TNzQltONonRp)AheZuCwM*I`8*;6x&H&<qQ8a4?bmS_U<$R`"
    b"{MwF@=lclfBJoyoNuEnF+-8+=E<H-_dMsfxe|!fsrPLmMvzdSbqDC`Oy%RFCo0kQ^P_rBn;@$C7)w9n1$g-o4101S{*Y1!3E5dom"
    b"ZDkL|>rwiWboqUqV&9&4t_`<$H)Qd}B#oA0R@BT2d=(KVn#Qc$o&Pju^mkqL#hEe-A@3BGG`ePnX4QyEeZn$@F}Xevb14cp7%}8?"
    b";E$ba|0P&@|88HOdoKi&Gd)LOmROLZ#TMKstj5d#QUo;JYtZM9-EaSCU$~n`qsl&!U^=dp@T+T%|D!t1Or@{`Ce+0or_jKWHKp|~"
    b"qSNL4=S=*=Mn#oui`vmJUhjN!|6EKLCsh*zXoJ@PVQa*3OjGu=9DD^O)<4Sm<kz)G9^ml{@$^Fg*v7GE7T-QX8b4X$8c=o$hJNC^"
    b"S(s(wi86E>05)*?i}iyH9}ezJ_JJP@Utl;YC*g=>@<jD<?3r{`SA|x8&=7j(aE=S4tn`|iTS<m%M_>i%x+||S!i~!<0qulevpozY"
    b"EnwPlly8ukvhfP8Xlc+vQ3NUKVauyawoh@<V%Y1S#1jW)6_iUB#2uf01-bDhBpJ)dI^Bu5d0dW*JsU<Si(0+rlG5H53o!Ie_E}NB"
    b"HD7$Oaa9>^#=CiIS6Xc!Y@c9RN)Cbr%G%AF&&TpTwE3B14v!UD<O&}&61Vm+)K`X2pJ)fq^v@CmL#<Law614dQYut(T5QFmgFg!o"
    b"b2=TrNIma<uoDF4l^mL5VA&HRUbS!Tr*er!+f0ck!Xg~SJ;0sJIq2Yc+)_PpJ9o-bI5b6z+lIbX)4Uu*0$gW1*-J&$^|ubfrdd#y"
    b"VfTQ$qZ#MPiIhF#y_dV)qdCLqQf+(c#S!;$i?VlKW?c|zYAEkU1-OGDzt~WfCw!Ovas)8$*CQ9f20Aa4ruD}?gX8nqZ3a?g1y&hS"
    b"XE=n|j5fEw`Of*5gG9HsH4{BCJ6;TTT-ZA45U)X)17!mp(YMtZUc~>GbP7mogOxDc>Qgu?9RfCHPCB#o#WDHl)kC94V}_#srpceT"
    b"%>b)>dc*Ib8ZZkkq3AdEF)lYgd8R6IzoADU0gzC@;$b+OU(K%%`o1uWkQM)qbWzVielG|pp%WK#ZL6I__($9frMF5;10F_HzQ2dr"
    b"2{=!7zk`IzLEAGg;-7Um|9nhpa!J$5HpFqv7XB1EuQF&81*-+E476QoGIv&A;NG$eC`koE*h2dE6Lk0#JzkWld`sWGpW5n$78q)l"
    b"IF;+}T~dn#LcFz-c^GB-LESt|2|0foQY}<p*in=#^&tc9!deAf8xJ=KMj-0(*|E^PrLp+Tjwjr01dy8nkIAV%_(8{lf6>(ckn6Y*"
    b"fZ0v4Lta1+?+(LSg3VMGCNwvGCBp|P^wKZ(EINNk@#;6_eQ6XBV|==>zgY5SqLu2fU_Qz$FQ^hKY~a@Q`d_|@P`Hx9fRMa_x$di>"
    b"3z-TzUi=9bIG(d%L-3v5&|MKN9<f-{rd-xdglm2U;I{!PF!pK<b^jfCQ%~>PBXd&BmSSepJ|)M;-qE)`5&@O-UC4cc;A~+B;`CY="
    b"R&T!ZC}ucj-rCoHyE`@=IlK~VNbivwv||>K@byI>17KYgQOj>1mLB>u)vABGglkg+DW&Ru?qz!CY3k)HenzZk%uTEwA&EI(vuX~J"
    b"o_7DuCvXn|I86QFJqn-}?YW&A8*YAEE?yEZx&P5o{@n|FtGdm&SXEPweKQCczo>;11g_-RhJa`;#sbvF=`{`qODHqS<3r*d?Rl<m"
    b"MtMtd{@D5UhqQ0<<r?($(<`_2e{ufPDA+x1qfD%?&Ay8Hy##sfNfY^)u;Mtq8h%%Mkeg{i)d56w%LKvJg>HF|xTZW0225Te3hjOr"
    b"D*bnF$?u(U$D1ijZ=4PD<~>U?C{x6Nu2bOJ-5d7^hOP8}sfLL%;j}2HeU#An5bQcAr5h%+-RR+FEy7oivP-7F%c*!XYP`*&GLOhM"
    b"Xa6qs)%4$;^}W<rr;$~X%l00mRI;woV}I5*e^iW3b=4)TWCoI6$mTtJj~GfB>$#y|@`V}>5G9~@e1*|z0J>vK#lhNN2gpkzn2keG"
    b"Sy@gR86p=vfj)}hIPwkiH)aP~<EN+rFFU`lz7%D<mCudI9y1#nj^&L+B5<omm*`J=J1n7j6dft(qo%%AFoDB3Rmv&?$pw{$>*(C;"
    b"b5Ui44%p3}`DFdFCc2;{!m-m0qXM;o4~w9ty{6Y(Ksst$;aWP@cQIS|&C;DEn~Hhyd%b~vff%<tf{;c9V(7YpC{n`YQ9}_KQO^4o"
    b"w<6>PkwokxLjGiki@m2XpOa%N4m|;T`Lx~_A$>k^46{y(pa~P}7qMz9wr@`1Zu^jZTSQ04&Attj4NLXK_P@7&&0gpFT`F?#wjc4E"
    b"d>SyV%uq|=v8nEGRg8aqKq7zcg42&l62a*WBQ~k-^vXd<0XloGzP7adrHuCg%FXv!==IGe%v(PteySTxWMXaH0*bbuN!KvjZ&Oi1"
    b"*g~eCK3VmyngM4}EFQPVJ4T}O4z4|m@$cu%YbwqGBuPg1`&aHHfg_v3b9%ff9ixerU+q6yD`_%IrE4lyr|zupN9@7!X~uQf{-zhp"
    b"rD4>%R2Q>y9}mMR3vHU&j{8zRCdo$+D`01?4u5qnoaf}<SfIN<lVn5eS(q9g5OGLP+p`gx7?~W1KmbG9b*=H6vx_->A9q^`gV$7a"
    b"mo(a%9Oj>}UPx4?zg={b*ujgIdm5pNU-cvQgeh8(Jg`VxPdXhVj;F4nm)~j~KlPNaU8wu4r~{rIa|CPORC<e^niDRx0p$#6^^l^j"
    b"J5zeeY<=8Xs{SqEr^16K71_TavJ<nDU0rDyT-ESV5P`$f!VFQ1BYw1X+SIY%8{fed4Ce#XPge!#9~Ir#S9G&HHD(SIZ3Lwl4Fjt-"
    b"$}osMZ3*dTM4gDpcy6ak@t&Rs%Tyn20k@x2z%CTrcj1jc_G8edLv~!)S|q;sPHmz;=|$fQO)^z6@7br|Rav!zG-?vkZU`C@Etc7?"
    b"lp2&6qvP#a11C)0`p_74{$sb8d@pwp$kDqr=yag+v7$QDIwmbZ6AFCwbxp>Zy4<nY!w}l7(n;SOs9#_g{WSN*yS0kqgGHl8WXPFJ"
    b"UTZ+K@eVKr403dE2f2Yd5#>3Ux2oXe?LeLqmO_u;9V4dH3zcp{7Z4Wj4vKDb66q4AX78bIo;*UNtNj1g3Kt%I9JWwt1>BP{q29R^"
    b"3iuM)iY=Z;C^guPJf1Ry_qaB?p>`+SwjS3Gc5j2_q@>AvG&&j9V7Uq`#*W0?^-n#vnHh9mZ_7YLoN67coSDBSy(HHkRsI5Aoxghh"
    b"jy5BrNz_5VHr5Bmv=5{Erdy+@q7k3aQIB)_Wau!14n~)>XOWN!^3{w3^mR>ZdzXDz<l91cA1&iaqveq-V<X`0?xn4~aP{~!XMZO-"
    b"r&L#1q6HLBpoe$xE}!z03;LWJSjx|N{zFkQT<-%iq+ru<xumFOeD1p?S^xdQwIn)ZvC%Nux7ONZiXP)0NXfBFbL{QD)y=3@x~4p+"
    b"zSaK43;*)(5jL^1cOry9g>*>)uMuz^ZL3n)9e8OSOin{}J}s9J=@`9sB;6Y_G4CW(uc7f>k;H^m>clo<932m)PUm<;0>)(lP7TFR"
    b"=PUPvnw05Fd%_|P^pbvE#&Rim!z<g%aXr&w^`NaX`M&Hx%EZ%Wvz9={vji#Ahk^=2Z@|1m!K2~xcGor_x%@|g&N9;)!LF;VGtw>R"
    b"2Za#k$RpjKP)1gs)@uXzH&ldt#M%GP)=yfnOBqMI?u~bCg>k~A$G?hiKK-F`_esej-W%A>9Od3nE_lzntna>ucxowFy=LEg4VEU("
    b"o|+vl3ocadEe8mcu;SfcY+*GNc>lhAtC1Gg+!jHxxkdch-kmxS`jD;(n_B*;)0I!04cwX{1ODAt`45bj_Wh^x@_!-(`}QfcyaJ4<"
    b"@Q&ZK_gCjAxY1@HAhrcFMNC${1&pfR<a*da3xI4WAdrF<_l1W5)b+u^(>NWKH+B`TGAzdoNB*DtpZPogZqT%k^vVUiZmMRn&=RlL"
    b"CMNQGmKd&Vza1tV=t&WjP>}-rKg{FbT*?E|vMDUq-fJ$L&Xz}puynf*%yN2G^sw^#s3HFUx$9!mpP*;w3Sjz+BPot0$4)-KiW0Bi"
    b"U;ijA_C(axj`QLJ|K>FFuS<3B-}Aio?JK=yccw?gT?2LX%0F|xCefGwSpIs=wKn<mp%pr@^=9G$E__ZRSsFW)P2V)8S~k7u%;%xh"
    b"R=R^^emE<xEEzWifQGKmQ-Us+<?uM-a}f#FYei40lf2h)S85uo>t1-vDK?!<7odYXRcd^N)^pJ=EQ!*8Is#KWA3C)Y@T*yS!LZwd"
    b"Vu9>nGbgr(W03l_$7M~!LkX6PGS3w;wqSVED|jD~9OPG4QpD&_Zo*qKbufdRCTrv6Y@a-Reg80hDAwx`f61hS=1MC|b&+b-(@X5&"
    b"dn_g7uyA_gBkgUI)6hzYRf<rlm~UKLYgD@hAROg&E+>7<&p&Dm?a!!p`V364!GJs4c1QlpK_y=8yaaXLR2rer%s?m;^~0{`GR9~T"
    b">DTS0CX*?`f_QE=zmhIbSR!|u?e56<0!ekb^@LX@{mRvSSaI!>%Oz!{WtO$IP2}_4+I~VQRt8HtZRS`(f)3beo5?4Dy!lOm{0>6t"
    b"Lv`$vL@1qpNlNgQJ#}FdfsYB@ogni(y`W0OnX!m#*rhmC1AgFbHhQ%c<7N2i`27GBDcpI2LwC$*Vq(GyW7%|ai=}$)gfA6Pqz-s{"
    b"Fs#8>vO;tY>)w7=S;fv+UzKu7QceTc2J2e3^2YFjc<$kJPgURY5rUxR@|{wawwg7w$%g%SvBVJKYtq1P+M0`jyEB}md~3ul{xgnH"
    b"UJ?W?EnP75<*}9cB<P`l*AV`bf%uR6>y9}Fu~?UH?dA~$<kXe~Y+qzA;z1tYDvb>8JSeV8_j1HKMY8qm)uw69WZK+Zi>vHfmxcA8"
    b"f$jD`lp)LSqtCBo9_&d3_}ZVsrNWJ~PY|{7dT4DZ+$F9KWzLW+&$^3GK&^uiV@;f9fFm_5Qk86#`01G2nd6nEqqu2w-GtEmF+t@>"
    b"G;h9o#+Gb~_iA0{`ouyU(Jmpw`cVM;{cWEf^!KpQkUFvfvj%=#Okma1frq0oooyI&71DVJcft472wRZo^zTva|Fvecf8V~eHV8fn"
    b"LiVq*r<L7G_I-Q{$%mg5_7pumLg>^V)8DZiLrv*?fPqj7g$1zZt?vX51LUoVN~%y9avU32Kk@62hfAAXA@=a~NcX^6#l$ux+JSeI"
    b"VsYh*&jsik*SH~{wpd5Tn_qQYbO#MG)3<XO?meZ=#~CB#rrA<!VhHkVkvtkeOnBDY-W7r_%PHEfx>LGlV_d(0g$QqV-0)9X4&dp0"
    b"t=j#kvnc>JA6)=zP`Jb|-|Z-UcM##-Er7g)^(-a6&N<v>VZmea;*1To^OY=Cm2cmxR?dq<H{<<yq=+eQ(VL%K8E8!cDY!`!Mkn~#"
    b"4|k;aVRLQ1`OfX@cudyo=2xmkk?mw?nj>ei8rm)1ZY=HR0{iv7!x6*Aq_2~|^Gz%AG2M3vrO=g%IHPE4;4Yzb>lvx;w4j!;jX0E;"
    b"kATRzX>Z0|!2a8&XXaPcQ1on5L+z$4|69mrwocNa7IcKACj}w-N4GXLZoQ;nOC^7x_qjP{^F%AYHs1grO<l@k?(FYvy?Tt>?ii4m"
    b"usKN!3VkMx>4npCXug49hqp8N5WP5K?h?<+%~+8<oEu7OPKDo%@C~iP(B*`y$SaQ0t*M8bMiqAC-&<b=1V;RG?U50?J6HR7Uy6Kf"
    b"4ZU}xd$s$1c4C28`F(1}?r<srIxU3wEB!nUnsY<l$rsnrO-6B9b0dA>`k*Y2n2*oDiB0MjEL0!cZ%<r(FHX1nwR_IHFVo)Ar$m*D"
    b"*M*=S!wz4yv+)JmyW0;jdrhv{Gqn;)bHsE15|$-e-9o+XtRMMCEO7~{rGyULB@LL_B~Tw~WiH39>~tHXZZ3l7?X#G>IQWYr5rdD{"
    b"^ptqZLw&LAw89(-942JJCc|DgA6r>`bTH<-qe?dKZdKXRJc76VY|7Ese-7XG4On+6I@U_4O!(OO%c*@#pBzf9LjJ^SdaSoA1lfv-"
    b"`I(#VDO<yLK6NFNb3PYZx1R;HgW9oo0Kl_K9LW_JNxSgG#2aX;jTbaPB{wr0K>u~Ne>bC8&vp1B`O|~DXX`fD+fF;>e=B*qbxm2z"
    b"N(&h?U+1SSpJmh&w>am>Q5aiEs|M-QGb^;rvr8zs%&Csq1n<%Iuri`eUzxigB?|8HTg%1lNtXR59+d8#eR$u#ef$zEXZIN;&o@9="
    b"0N4{S<XD14YV3{n>_!wuyYJX92Wqw8i6*mItUU$o?xo!+B|-Xx-M$+c_UEGVuqJ;W_Th{PaoMez`rWZkmwItX(>APQ832NO-)#v1"
    b"_H_G*cMG7*E1umhnkh{rKIXT|hgCDW*_EXGy}5G=Ecd6?L8ZNw3@VQSj_-D$d1W>_?0s=j<mp>3Obf(28@Zo$?ASkg;j7L6d_;I}"
    b"4*HjU`>3Z%O)>m@v<fx_ZwmDG^@XVd`7_mHkty+$sXyOiJOUajSeF+nODir<vv)`5vRgiaYS!hsNu?%O;?w+Wz2!$&czTmmR9I3J"
    b"D;R5%hDEl4-8u9E3RD>e-yS*S7+iVqut8S6`=6y-V<p1sy*yZZTB36b0S7v*Zmim9dFd*v-~D`PbL*LY_b4-)yA55<s*>hU&&rfT"
    b"1LL9x*><aLAh)w7f<o=uHfT2Yg8RG836bl1z~jbDi+1em$SVMPENAnTYmXiX(g0}s?A*K6fa6UBr}~4uI>lyosPEsv=I({SfReIm"
    b"v2vE5=+l?m98ohvuhA*g;tl5_;G{ru1lo*58_i5^cEBmF(cEj1r4|KYIdj)f(=8$4*cbcq0i@l^T;r~rSw$AJc)`3TE$#1pwp*_&"
    b"N~**^_b<o14*o%{|3fbrlD>y4?PHzFc5w@|8wxp9x?5A-8c4vc%aQ^z@OY=^o7CYqI+R=A<+1{{*8;2LGJd_0RYrhS+PP;_N=pj@"
    b"6qP?m*({G9iBbRmj9rUEl3Du3%9^qS#}F-V;HAwApwgJ42`U((%}kkM+K7sXR90Zq?lj}2GzAfrM$K#OmbU~FND&(qxu{K;Xy&9y"
    b"CY08+O}qOS{6M={sr|}K?dhEJo$p-U^FHT!Ur{>B<v<IZ!+IbOaF2}YsBu1#OI0^Jc*NiLzv<m%-!+_(eZruS@3*Oxu#uiJfu^Dw"
    b"%Vu-X!Q*I(CKC#?@;m_^+;(4(c!Iz@-Y(O(+eO45?;a3&)=;sJo_Gv)+_j3gL4_k5zK)P$M;O`6eTC>#jBCAv@q#=n0g5AX<Sg!b"
    b"<~wSXvT?%1jJ~+%3*qA>rH@Z#KQ`*mJ#tOTm`qpx{FRa!ZCC2pR4~Nv;Txrd!_kolaMb8)$J1w7PaM2^peL+I<#4Ry9KUEj=&ydJ"
    b"PuSH7u*@<Ei){%Uyjzf+djO%g69;h+)lhsEeyATA<az)zF(tjprEODvjnn4xY9^{_o7$NHp4DLiIOG%7aj5N}`z}f5*>v7hsr+!O"
    b"w({~z>Vq9wgS;%O%e#G^k#2<=Lwy9G3a562YJPNkKF8+Al*N>-4l&J&{gYjpwxty_{CwI2cF?4=RWLgzRlp-UmGR;KMcRxYGXm)p"
    b"5UqctlENGj+MzrnAD;5;QTZcgoVx$m{IzkX$m42R>v<w1{Ek<QVPLP(u0p^r@wo*mx`pJ6Sx0v^*x^bK2~|C8+eT*)nuhM}s4(1r"
    b"_54ZrSU>qxnrk;UJi{(6{XUd8t=S^59i~U|yIQt2stIv{_pVLxHg&RWx%mw{9b(vuEd(?^FT)$HO%Jo%sYYFOxT$JM{?VI>ev<L1"
    b"a(gRfa%hZi?U}_U=aXxoI+#yX>CUM?F`Vivho}ed2XC;8K?*`ayg%D3sA;F_D%u*HPUz;_xBpUDeok-Q=?2N8ntGic>N$%g!ODlk"
    b"o$#Wp&6y>&0dv^110&Y{Y037T&$bq_lgqQE3K3i(0tIlup*ILc*vuxc4yit@uH3`rqH<@hPZkbNpXctm-1n@puuL!)(ZNW^9?MYW"
    b"KFT^++So~6E7TKe$zceOk6KpmuN&-XS--zdCi^8Vq9`w)d9y_1x6B_aL<mkxZpbg9t&)pa&DT|;i~GARz7X<BwJfn;ht*up+AD$+"
    b"8xiTai*2RzHe#v@4Bsy<xs-*?jS^kj#k6!`hHh9dvHjZv=6bp9-{uFUM)6;hltx*J@75_cu%81oeV#Ja9`_O+CxQD{B5O9R7yjvO"
    b"On~(QKz+y~{1y@ge%s`?=|WTuK=UcHa>F`7pjKoXUMmdLyXXQ9URYVlZi&fWG6v8&^~a5HPOjT=tXcVVWm0?kBvb$xdQjn3hXh&`"
    b"s7)uOPB#M%CK;6E#$8JA6(Diikv=}nVy(3ID>D-h8Hsl}yl}JsIJ4Y{ysIF4DyY#+DaJJ^h!T|KEC75SjOmk@Q%QieLPC8Ab^`Eh"
    b"RcWj<nT82I1bc<4p7xS4trrfOJB83qMs_)Og=|<g>eGtGu3phnFT*}Sta&(rdy`yejT-zaB{jMT+RHqTE1Exi_0JMPD_Mx{8nZ|Q"
    b"9kt=65r!l#izSdPMbB<(f4I4LIxSRpH_uTT<$XlD01&2S)aCRwf}=|07)f5_k+DwCSKe)qdt9Kr38dtK#Tfujv#Oc)x+nSA)mW##"
    b"h`W<pFXVS0_Zjbi-6uRoVaEPurPx3NJHYsHMJdrw+r!Q@KvfX8>)TwfKkJLTU$zs+q*UR?H;~X#+h5m(g?N0+Ho`dbs(35zc3Qz3"
    b"!9<8h7YC<8|DJ831$LH!n-oJ0HYHh}C^l9dFOoO#`(*?sr@}s4nl+qbQHy6*Ksq@-+cOh>`Fg*BMlI^Shus$!Z5p2jM4ZUrKX1|S"
    b"Y+iS;=&6C2%4>t8M_0t_A4Rg1nTMUjEijTH4fHNYd!dU>gW?5aDV{o2WXaRJ6|Q80YR>>Agl|!2vOV;NmCK`m7WMIUC60XC-%eW4"
    b"=bweWDs$H#ERxJn791O}CQDq^AaWFyZiVyklgQvx7GiKl<Q7V~7~B{lwycYvaB9!Xs+??n7;@jHu4@7ck2z^UiNy&mxri_b7Xh@S"
    b"V5j0MZWTxaN(GJ_V883ti5I_Lwje=_LMds{o~?aMBspPK?5&qx2OQN8Gy=tLzX<&?zvozxWb@%m5v5ALF`!EWOk1@Gqb6f+X6|!&"
    b"`uo+%7sI(0b<H-BkCFu#Nz3r#v(Vq<XJZA(+4PB=zM8&MT;DgR=mQo+gTZvlR_kjK>duB<<wB6T(`<7(Jxdpp;#`vC-&+Hw+k;Uc"
    b"^ZkqaL4IUKarhPmBEo5NldA~cmU2j1=Ks&<8%kQE!Xey%u-Bvj0h*$gnA#N|B$%RZRr#m>vVc6*Qe-g#^$YO2k1?m#F#Y+L-<Ah~"
    b"cC7YXtSWbsi+)%``|kOM?2HIm&~-}RV&|DoOG<gH{llO-@fn<E=EnFvevto-K{r4h7$PHMPYY!gzKk)#;Ot_<o_XRz;%rG|W7$a9"
    b"zU}#73r|-YTF%XIJBFYn&ntzS$K8LpG~WoW(%_pOM@yCaf8PZlR_3%mxlf5xJ`5BOg;O%=w@h%6ht*%uzsk^KQu<%>%g(`d!>|G3"
    b")4aT(0xDLFTvQ&86eF=BN+jbhR=fwRgjXrkv7;|Gd?D%;7Pbu#pL|u=<}11WD-b;x<dccr32G#yl{BTd6};SbD--InEA>OZsx`y0"
    b"0X_s|T4S?W30W)R8eqNnS8vmaN9H1<XTutkBm@0KMo5zNE$~&sAoV_Of#CTZx4&-KIdsD(!J$?Os|IMLR8HC-?=I+oEn?EE`oj{b"
    b"`_r_4yYm;8dt6XH&PZOQS#)~Ifi}~G8_&P03N5WbJR%=l^y@tKJc~g6qq1j<0^Lzy@mUnA&!VpZ;(dT1kR?eSB_-jaA$j(oRyb!V"
    b"$4yg5&1C9ilI`$@Rbp9v5`hh{W<)L3`>aEp4l%~?nlxYzt3LBOZwzSK-%MMyX$zGn`Byq8O=4Cp<>NSPfVJXkz27Fb0W`Vw+B~n$"
    b"Gb3J|;sLKwPX2N*F?eWqNQQGpP<O~qK)ekIg9mYdaI_fCX*XL!4H9^~$s__!nJsz|{LO|hB+dGexP85lZ2-dTV{WN#IpmaQsR*uz"
    b"7hq{|O#>5m`jK|ZDToKqV*RTGst*~~-#zKuoL5pTD$caJVn-W3fqY)l$~^6BSUJm(3gc)8(?`h}I%vmpN&}0H%AGIZM~yI=O^Gx~"
    b"E>>iA17d=r68gmx#EZ>4YvM0^YH<~I8cSK$Im<sd;oq88Fk-(&Jl0^qV<2@(oUYEdLvLDvsR#wtv<*lw`yRShI;ZM3tit4f62uL#"
    b"_LYL<cMy@Gaeh9JGu_9o&A3MH*~&5SM)sfGdOI=J8up7TmhvbE5Za^DNr6WLqC(hHSRE^UL|138UNHXd>+n0s|L?Tp$1oO}q5OJ-"
    b"VfbC1O4BC66v5S01ec1K6(VNM>5JZx!U`&yA?2-hSr8!H$2^&@CJlAM77$9u29CY-jd!~<>U6WeROWpk35|CH5bX3|Jy=G1)B&U7"
    b"rpyX+TmeVY9yAJz3o(D2`jbTi4pV8wgLJT)2yw1)&~Lw*x^xY=VJphQ=vZ)-$OXh_8}X-%Vhy)gOyz|%bPpfF-X179^iytU2<Gg="
    b"-W#r6<~)ZJI-QPCDALy{yQ)OF*in=9oy%#<<cMrJ<a0@<EldN`>`7`sN%ROW37jW}qm?PYicG_af<-y){?V~zgK9q4n8(X+uqror"
    b"P3io~y3UD6h!+}L)dlcCJH>hYn-oC2pofxwxuZd`)h0e+g!p9i+5kJg;bmytRu~&$aINgQZjqg=X3BxIva9)h1+DDyg~Q&+GMl2n"
    b"J2%o|ui0M+zux)1#V5hC8tm0no@ro<;rmsYF3U-cgo;E6j2BRuRXuYhist+%zJVzc$Oo!Up||XtC+#3gbry`+l5$FBMrBrcUct8@"
    b"LHK_?PT)4xm5%NBbK|wvyx!WOe!y(V;K4j~i+Yc+%&r=hHyPxj9vabR`;(hf5*(rySx3eJpSQ(GERvWTv-^j)Z4pa#%8G{Oc8WrQ"
    b"9qjG%SvXvDb}K5_Klx`Q!9LjmB&pxv$$@64*?5lx+kvcVGMMey@T|Ond7$IYt2^-!yiuL@i^YeOS!;!B0~mB=?5v80GR5(Zi)~ff"
    b"!%>^c5Nax6crO;lS=7-jl3#9E5k7161JZjEPix+>nC3KZ7?l(=NagLPV%1cPDtHCYx8?x}uwHJgcQI;)jNHnKSUe-S6^ngcb*jP&"
    b"Q|kHzEbl6P@Qp%LFf;1|-OyFiSuXE85s?r514%6}WKh0I`LpW6W)JA8-+Uk7@X7k0R|yFA$+-mppkCe%fyCNVE(C~*LA+B7ch81B"
    b"#&P!MVA@}ora?=cc3rYqE3DZ2vjPC%Fl!%d*F76t=WEkS50J#B!30s6$~&i@6#aaPbQ-Q4?lHAx*07Wf<1xh?P4HvFkEgV=+Gr6v"
    b"EgmM@Bz0!wFWk_EradgH1_wCS-z13gJb3h&W=$a4;zKC}a|>1)-{x$%d$w-0pzdo?g^7pfBW4Vteqqw9h=%00c(9tffN})(H+k(5"
    b"#C}|g=~+Ig158r|=3y@7Ed(E7A83L=NIpv$aZzzbN92KiXODX}trnC-*Qg+eqvN?vJi<U8iW%~Jfc)_0#OAZMoz%fcc-6-4&nkNG"
    b"VMy2}J1<p~$j=<`9}m}u`B>fKlCy13MAEacCF+7FLbtT;pMtFTKbi(6H*ajYl)Gn)MA`!*u?A|IE~aw8$AUbbeQ55Air#Pc+mAV~"
    b"e4<YvOWXZBNOicIfDVdCNc2b(AwcA)NTBuL6Lz~T{3>nI5$>>1PPAA-M65d1HUi8}1OuMG<ny-dr->XJM5fREG>JJDZTvi()B0p3"
    b"`D?ObR-_v?e@GmYHva2let4B#*i?~efyXap%2<Zr=vWj7SQNLM-Snz|stFRxm+WAvK_#gpxvvS80fDi2EUeT|Z^eVLqB0Z8H{w5f"
    b"qNNVGJ~02*5wUf7vwsZu6!Pg7yAiM|WM!OF6NH4lj7*onQQqlA#~ff<VI8YbVryl`ur~0U48wQ!MFp&UB6Bh0MALB(K4G<#F4l9Z"
    b"Cfou5peu86Fp9Qutk6BuW_Hg2=0e-<Wc1<zKBuW9N-VRO%zpPob>@2yOASd?zrS^7+V7#JQtJAy=1z<uu|_|{!XkKZ7!(i%w*UEQ"
    b"ozzdj7z;}d`e~EN^c&YMU902q^7BQQ9Me87gzJTH4jIceJG=k@fHH=VsfW^Va?}17R=WR3eA%TL^4V@t9+tuo)ShZB^xlxhU<Y^|"
    b"GiveP^0A5sn|h8Y(}nO@?z~8KA}qn}KM(&dvj}(y^-u2<<kPxm?O2|jnUt>F#kowZHYh`Mu>)#Q{MZJd(jfZ2&H)9QHLikt{iHVj"
    b"(qI?E*<ys!%C^TztPi@J0%+#7c_T(cop#vNWMV3}KA;oB6=6&Uo<a)eL%U4P&0(9<?9f_UyXkyCMAhM8u?llzEdHw2Zx7_j=H3dN"
    b"V#9>V-mR-t==(-^MuS(TV)hl8i!CP`84}E32*x4_00h)2hZwBNt3ec6Vk`dq*f@|Xt0Xq`TEZ0`@rv>3+GHl6(45T2SXaa_XY~me"
    b"muf4Y#F?yU0!O306G90Y2ZR9PbAY#%U<W3U$><Z0lyum&-n+x>4D%E1IpO_BTMqZ-zc+|fC3!Le9<H*pYgIefMSB3t&fzBNPDD;`"
    b"Q!{XNh9H$i!~AD)&OX{nOb^}O<&AA50<9s4k$f5D8Jy)6bZMs@$p%CEqrc&GWuV4o!z!hG6lvU4inwn<CpGgA&*$fd{qJT&O_1M8"
    b"h;)Ut=dkncj9>q;8=$P@8JBqq-Pn9gsLPTKINEXEJddc@$j#q4Z|I6q2I0x>66VQ~&J$ozK4xl*k_VfkHjOs`d-jTuws=7Gggv}5"
    b"t0KU~w40#a6wpoBqwzE>hd~z_xDSde-k>oXK8^22$a*`xIVO_}mb7u3IcK6;?t7U5p4EZ%W!v>SQb768!w}SBrU=HlS^4-}<3B9C"
    b"V(q%~CTnZ)CElKqkZ!*UOaD{hk)5ot&T|6QeCQ+I5dZ;XW7pmSvH^jDgZ1F3@Wg=*{jHJ?A~&GnV&m-Z1_aL{N3QfL#)J4Z3H+Ll"
    b"x>AUZ>*#O)B91y<k~+KQcP_qqf&*lf)Q}SfA7}3JK3PB9=@u!19T4L^lQPSqgo2x|<h1Gmz%;&?iHPYRue)8ZIYujIFq%;pcx^E!"
    b"%S2WCIPP5D_kWtq&?TPo9T8-<H|s=j^QNaN;E0lT0FGPWG9d`w19oxwsS|^~{<l0XBg0^=s284`^!^a6sJeLM%!YQmSTK4Q2qRuj"
    b"8DnP$fsh8~!HK3*iR8!0n&*d7EV5>U%a1)^g!!qdzA^_mJ<luqud~t34uzs~ah9(f7RF%~h|~m<M{N6!dg^%DjwoP6^Db}X07|tt"
    b"Km3qZ9`mY=P2XSxXF>?G4lb<&#v&-wmkx_Km^YiCNSf-BVG>@pggU<ggx42Uuvz)_l~*g~M{_k5^RxYG_nNZCe<5cQwmms;q<RNH"
    b"K=JlJNXPg^h1Cq{95A!oA)zri@qU;?s5;$CjS2i&xq;!2NW%`(Y#^vO8@FJ?n4g<<Mp{d+<D8H(LSSZ$EWiM8wP}4S(TAqy>ZZkm"
    b"I4G!vVthVcd72hUo(Odne09BfdG#J%9=>(U96R6eKFah)zy<&yxLzad@Q+PsZBJ#mk8=l=zKtQl(}uFGqgUnm1sWkVb_3Ff<=q(q"
    b"Gb=ZO42($omg&lT{d5lakMJ#OVz&RKfl~l_-}o%0JeV#tU%+CrVo-9?NscTaEQ0Hl5jDK?P2fK^<RV71|9$0-cb`KjURen>7Pnv0"
    b"-1W`pxI5xfcb?K*_quD5HQE=Sh84$DxziHL5^Bmgg}z8H$ka`5CJB8xREhNZYD1(ix4NXgF^F$xeV=$1GJsTq>u(wOH0>U;w&6mP"
    b"Wp9XSWrz^H3U0s!W5SOoYv;pzNXP<&Dyi$yf-39l(YCa&761Y!<LzoPn}wMbd78f#Mi0LGiHefF%K;uK4azJthZoaA_EZn3hy#CX"
    b"OCzuiimryOQw$1PjGxFVVIrtl(t?0wz3*NvRbfjH?Ywa*3)&Mq42_o*)VFPm>=3tx!6U_X==MxbJB6jn+s}N&6K&;b;Fd4@WBG$}"
    b"Ts1lQH4d)IW4H0^FLYn&kAyu|Oq3%vCrk35P^(T#YIlMhf+3;j?So;osHJ#k*nYM^wG=)}MGe!kjVdH4GTsK%%1-Amz<EjvT9q09"
    b"(if}DW1GGfBO^sfPFsx()DF+TpfI})zvh@8Q)6d(SllD?BZsMS{b#AX?i&B~sFe6HmGdUQZ7dRVWDoc9(3LzT<t9pqcuI{FgFQ<{"
    b"(W(Nh*x9Zd+8x>o0u9I;PIex@#;;ORICrdgnslBRc|XgSr%bQHO@{jKq?G6Smxj!?Q*;J+p(Y(Qbouaks4-p(dg5XXJ-us$U<mri"
    b"lmD&-%ZwLitI7D-<OhPuf*21v`hEd74Q`<?Wcg{(#Zd{re3Lrw6wE<{k1I;h5xCUs@uT8fJ(O$BBt(FcGEEI5M7)IQ@rfGYR5~*0"
    b"yxOtdfGl$jdCqv$0pSIPJ|{z#dO7WoHmnoopW0fA1X-IlzGvYS@AG$Fz$b<e9`iCYW4K{b;zLgnqFcv;-mTsVkA4_GUz~SAaGZtz"
    b"MJZy~`(1_2ps=&>`9Tb?*2#F%#%8U|8s?rg??<NI4ebGwiO5u^vj?=52aDLXlVt?~tqoaKeW<Zy!L2LF6+0s^x4czO;L@~qLoq1U"
    b"rDh%`^Wrg#@hW#j5Uo4u1g$I!rI}|+JK2?2>>n7>r0*yfNCWj~WO4vk8XWF=!Z}Gl?PVpsy-UZJckVBEI_uO(@0hfR9X@{~@}K;R"
    b"*yAiGP$${5J1pCcd7ij;AGF6W8=Yc0-`^d~CuaV!f8JFFl~AC9APUlIRkmfH)q7UQ^h6pY0)+Ep4uoei&3eoc{;WAEX`V>i)qX3a"
    b"I|SVwvJ*E5L0`M_b;EOL&Yg(GO=30p3U>hh3`pZv^m@*+@4{2UzNEx_n;T)hJT=&)jhv1p$a_+P*G8#oEBGis!WYDts<(mv&DJz="
    b"O=8n>eL1GtST&bYXR<TaqAkth<8=j@%c&IJLCikWRo&4m+p?NpdpXa5=@jNgR~wcUhUQ$<gHrfXbS;yeDKJ^ql#T0&GO_Qn6-*mY"
    b"cNK<k35VxZmF>=@dUB<n3Uc%;8R5c*W;l0;5P~84La!(t-6;xOH`bviiBw@f1aJgXY#h91tOQx<>ak`fj}JaQ(`@90i#hdP;?g=~"
    b"&)|4CO(DXb6=BZy!n>em=WWvFHI<nk(ldMt`Ot;$m_p07w3#bYG~}A>X?nTAbQY;6-W@cCzYShaUh1}>)hhaMPwGP{I1s4yaDd>`"
    b"CQsG)f0S<G)3=9Kt{A-*@iu(1*)=a(@d12MPwro4x;Y(M!m3mXa=$9`{gAORPZAU4kB=(iwNc+Y6Pztp&oW~B-ffZWY!OO`f#-XM"
    b"AAN{I(2|w%uBr42)oHAjW;KgD0Hegy9v#}UI@=;n=e>VXZ!5Y!fHRZnZ<qg<j!W%DaXK8GlP11hosfCoUb8oD77U55Lw1&`T26KR"
    b"#<$hdL>Hs_sU0CI=Sdw_<vN#m#p@%=;IsZ+^69N;%gQE;YmY5Aw#L<B4bEn{f0u>0ORT~>-J0odP6wPb4{Jz^Zs>$_CMy*+if;!p"
    b"?MnmtOSW^RBUHDc!3oCs+PSov!;3u$8eE+fZt<(ULu;isF?HVC@%_HJ^PjZG)EJi}`3lJAJCdpMT;7(_e~SqmUf87CH{Eb-?60;n"
    b">e;ZQr+$&sH(vzV{wfWsDy#5alaN6lbNQ$(rXR~n`sRt(mAIg{O$HtFOPZ*3u3WXb%k9~2f-ILJjZvNSL0o|;cfO1pP0(pxlQ8a="
    b"7UB9XFcw)VDlBK;v;86=lMH|iD%oYg%4;HbUU6)U&+wlZafViC_2b=Y0fN01h3!%Je?i)5_LzQwkfFX$F@dHmr-X+ukKPZ2c(QX6"
    b"V10Gx(&d(CV|n=_Mmt5|_@kq85uv;V%q9C{6FjRFUvs1vow^ESyFGKL_Dsh4{;_bx2r<Ev+{Gh{$XBPHjd3(oC*k()s95~Ev`+Gh"
    b"j2Ofvr{HQj4(C(=Mtv;5No4Is8qawp_Y1tnX205rQDEkvg@Zw5Iqo2Rlk?hy40gp0jgKn&Sjr(^hTt))k16EmrF=3ClAYJB$lRW#"
    b"r&+#pk|Q@uMzBm_w2Deu$VxUI#|9P&PznK@Q@EdF#cci-qbB!_ddXjBVU_7F<&QWFvG1*joFF<znd$Lw|HWX25XMm3#T?XTa)uJ("
    b"6v|&8w1sbxAzDzs4v@P72e8){_B1bi-FZx}g7&K@y$k-KD$n^H%JFT5R#SHL-im^bIcoZa@k+2R^8jC!SJuxh{@K43thtGqIxBJH"
    b"+;MD|!Cfn3(YM)w-+B2%AnM#)xZqc}3TuTVb$>6sDgj<q?Pv}JVg+OWacDQEg36NgtLBe3vAKt`JF!~pxzj*g3)`lsDf~<uVFrz~"
    b"gkXA9#p0IzKb}Bbn%kX1xYU5nOdqEuk8dm3skb|EBQE8D>1^NJ4r88&O7w*5sT@(gP6TI(UzfJoRf%jPeJJ1T*d%~~`~rZPZYsF%"
    b"v!rZ^4j4V>ju-Vfsi=tdi!2$c@wxp3^%krorhVHRza4i;Y;I7arFWf9DZj@kvq_s1i0Gk1_6*sqJ%85DDMhU210(8v7Jf(Cr5u2H"
    b"xGCiX==5_e^xLn(7ee^Yaec;cBy^UTN$M;?GHoqYwsRVIJdkVK^q(IT-w7YceL3plxx9m^a8*c-(~E5-v|Yo!_~(yW!Ul2Y!_m9("
    b"iIloo?y-?)SB@VDD*DX}DMO7sIzQ$Z95^S7?2wN!d>ppIW9=h?B*?C?f-o^*unw~4pT*h%_8_m{_Dx~hrdVb0S(|VP91qvlp@mGJ"
    b"bN@NqbL%+gxl%Z5ux{A+Y=%;8UqZBsZUqfW(>VvoP2WGv>3CMFad9{mzEILA%fu#G?YsIfiSlcF?JPljd;VG7X48ULnHMHItc<d3"
    b"KmY?ZxvuWVA13_w2kU(r)7UjT{IbkGNiHc&m8C_+d2+I%ma=`ACW7q;5@fB_&P;??8V#n8_j8a-MX0DIn=X3EvO~Do0=_^Fsov4)"
    b"1~Gqm!<WF#j%e&u!-_<ApAa&uSgI=_e}sLuZki`8<}=93l9twnZ2;jo_f$PoV9<(w4G?iD9v864$F5smoNAG_UHj$_q;^hh@p&ol"
    b"SG?tkzwPb%vfAD!|L6|EstLY6zGh&)y!@8zF}vwhew;Qc&z$?EfFrWlW6oP=h`>f+WN?!$LA7~d_H3D^5LRU}&eGE`sx5n61qLx_"
    b"hmAlCrvHKb4c?Fzb|Y-+Y&^CeD89gc(j;^y?0H|2sR5?F+4P@HW%10^C(@jT=4WS%Jp>hlJwMMa6)BF3XJTfOa(OSKomIAe4{Xsj"
    b"WS;oQ_Y;;YOED6Z)FtlpLu3AKDuo6FflO_&SrXW9sTaW&X0@pYOorf4jjC%uDgL|n<5IHJriZm%a@CpXPtNz|QkFFOw}IwTc1zk>"
    b"z9P7(fQB@K_D_^6E$yFwpS0bpN~a<6FZ*U9KqDnc%V7+dK|`P1FJ44i`9;=uxBPe1GvL#Tj6{^FYq6u|XLn6ns^~2Qhxq`Jylae0"
    b"Qt>hb58|6kF-<Zfq26R(pd_v7MwAPuP2rMif^_ZSc>#CmLs|$m1O2`V!XnZxdqBCM^vnuR-}~a%tcd_`UdYF7xdt^?q(5kS8L1nc"
    b"U6Q{4>0Mh4=3%wQY_!<CLVvhMG$Hel(!Lvan7LJEqXl4nMW#7g5Fp+sJu}gVs_YPxHjH+6+NpGcT3Lz{sHs49MYHkSD5SIhx~k2k"
    b"ctHU3$!7T%^6mJSF8$+i^JmI3WPVNh=xwy0Wy)a0ILyoUN@1FBlID5I<}l?V_@K~qP7CT@DrI>#;z2>5#=xmDnTD%Wv}`6uSyJAG"
    b"xItQcwFZHQTy`Zdaplu^VM1D*jZI~>JTc(xfhqWacz=WlZlqv(l41Mr`wSHM(!$Ix<RwiD@j8?<k20HWFX2>Kfcc9BRpqWv7_pTH"
    b"mnC9g1rd(N;4vS)B;<^l3oLL>I`sB-(NbNqrR#_0D@FaZdDPrIiX-}2k^0?t=1W(6Iv>9SGJxg|<Sv3aQ*h2{>{Q#fGGETb&)Jjz"
    b"+3>!iPv3xPnMij2(bd!zQ4u3|qU~t;$xg(1;&zo`q&d>~_d|lban0TSfgo96EZcc?j!$A*=aIXUoPTsq`eqFp&|I14G6Vo11Rnr_"
    b">}Jb~XAOVVg*Dd&m|l<;C#?%$UHc&@iC5zsvqP8$ak$;VYwAdY5b~uN@L~x`zsH|r<HaqhKL<-GV(oM?i<aO1;(2wJn$NK1OS<Ld"
    b"^K5sBxp(u7OI~eloq?EQZUp)5mS!58bI#_xMg!)K^#dDojrdec9!t0->pD+r+ale@fydl09&ar9ANW~?v9T68b2}Csl>kiR3`bH_"
    b"Dv%U2D9V?>L&iHAo!s3&JapZ=r{=wV<>pamt_YcLEb`5xnU$%!$4J$^J6t5E%@#Z8)0IkaQBmFMzS@czm-dWR@UD76`+IsUTY6X-"
    b"7n-r`fIu((PbV@o`lPT6*sPdfNK^-RM|~kxnjo|r<mO_A3|I*~N{KgApA>SV2_VyK)SBC2esqHuU4=D^yq7<+OnW+X8vxK#8vx2o"
    b"$QT9Q&O+KdE*@@V7e`U9iXEaZ1<F|$V*AgHeFwtk=i~_Ib7de_W6)Pu&Km35fVA`TEEMM;I~bQL8G7c-7#|)tX!FL+q+?z<9WT%v"
    b"*FsrY(fVqq>v7>pN-MxOBjgGkh<Q?v@|_K?*B>5d<OKltX^=s%7wxeXmo}dfe`hNOL-gQQNGw<%G8n|xV0EN{j@bNAoQf@|K_{J0"
    b"J^#C3tu{3$VaF}l4vD*@(vzpsUcwE`r?G(3p+mnpUu{iHkVkyNh<&`$ndX}Xz<i$O8{R6>%#mT>oUN*O^9?<C{7XkgZ-3~_x0(uG"
    b"etvx>MAqS-K|}By)IrDL9I>B%G(Bj-4!a@5DQRyj#*mk9G&3YcLpYZiqU20$!`5=Dzo~o0cMO}*7Pecm-I(O?4r5U+?x;;XMA8{9"
    b"pKsu{QA@YJM2q3$Qs@6pI%An~-^(XYxIhxKFQ25zB%6L6(^xm=b>A4{c;Cbyn7eakbM-tP?ww&W2^0{>3HK4)Rp${%ou(N`k3+lR"
    b"X`vJCP?t|0dgVFF>`^tXh8FL%cV<EzzZ?!H=$&4z(tp$Be>Ye-h>yh@beQ}!e`tO+nOe*{r=<K@YGwT0>ZM~35}{D$9$Hb+(gOVH"
    b"nGf*Mw0{dxe=PFY3?Q0A5Hu+n#m`0H&=S)oNkwA_Xl0|T(kfW>kONFtyVDqPQ9u_Xxf3i&I11TiS|wx`cHu?}@vj)zc<{(v>a5>H"
    b"01V{4-OZCGNMq$KfYp7$KDQFz6i44?+%J}eo~qe(${EQ~GvvkkeuZ9FtLwiyq|7^X_A;jOsmB3PfqJ9QR_}9Ry2e`Nj$L`e6Y1Wb"
    b"Q64AYTGfrx&Q`~5v7BR_QY8-e2ggcDzfHtB&u}S?0ltmJIW(|sqWDB!0G2u+4yIlTs#a=U8|I%ArH}F6WV0h|c2@V8Smg8|FyNNH"
    b"R>V&lciHnd8)r>!eICz0Lt<xV8d3TA{#bu<s}9Z~XJXs^%0*Db#`7D;@)mUS;rhphh}eU(hWXj{7Q8S#z3OJcMw7YK8&4ig3Dl5T"
    b"nTY((U8JKKv2|3L=vaPEyJbYEkTpup=y=Ez$t&!=t`^ht<fbENUE`giVs0e^T|z^)jk=EQ7<&}w?`CWK514!cl;q>n(W8<R!I16<"
    b"Ebl~;B8(E|p#K?DhI`U@G-hXHOClmQ(awQXSrHop%)py1JcE499dsQb)QR_{!v6=yD#gt0>M%SA24Vu={@%`_|Hj#zhZZAw3BUaN"
    b"f8SLL1(VXTq52qZE;*+n_d&wZeeymxc)M8EPxTSTJ?pN;gig;ofOZIEp}`I&6R^)e7HngkF_m`^YWr)H+l7hlhyHsSD)Q^=O7*(O"
    b"nR;Ctlfhu*R-cT@1=5(F_gjJ}aY4IYeCI$Ibx*T4GFtJ#K~WrbACp~1KDOXH5qE%H-u=8Oo<p-r>tjOfWM$iTMU=5|;bTe=g&BEp"
    b"wm&kHi!JSa=-!a_zpcEXLizld_PObN&lr04cy_u@tLiV+*CKE6q_MU`8P6@Ywc9~t;BN7bU3PY8^RSEox9;NKhS*rgW3*Yky`wLF"
    b"*~1E+=B7F)+N9>zMs)Xp24+pQ4$ag3bjH$>)X?7wk`wluCy5wj7s|);4WDLcQ=N|909Y~z*5fXg?87f=w@e1&7sXpD=eL@k^$K$S"
    b"qI}Ej!Tpkc3!C&Fvu3+tD=_pm8I=_n^;+(<m6)|Sm6aId8fvkRFvQham5(v>RcVz^FzVHKl}|CNDaJm<7*}CdKEn_{*Ni!@r{#Lb"
    b"XjrVpK(3%PEY?<YeF$s0ww&udsj(V{_%Q{uI)?rc2eSr7y^@4k3$vodYhsKmXqaU$^cN;7;LB9xa+2hAC*fNc^8Z6a`DGF1ykXr*"
    b"n7k6RzKrsVI?DAK$q%WO{~t=q|BsY%ok^Iq3T90)<(Jiz^M<u2;To7##gg-ewI&#B9n5NS$uH_9*Cr>E*T;OWnEaw-@{2kyEbOi7"
    b"X5GCB@FgXe>G1%olZzj{dcYU7TuZ?<zaZvPIe&y%b<ih&idkb%0jxnEu6*@?^#omSU+ZVerB(Ke&oHa(7l5_ZSRaCIt}Vy<kXU;)"
    b"%qQ#o+JdYP188kU){3y4t7GUZ*ZH+D>J{t!+cV4hqQfupgxGCgRBoANhhJg}Ke*5TAHu``kMeNsRUGyyW?gyWnyYWpYM779a$W<o"
    b"ig0ip2^ThLZOrP@!7peBS7!uQQ3kFy$Y4pIVAdNz8{aE{zO4LPU;6h!Nwnsjr4^X9*1C-!E0R{fZ}f?3Y1P|ApDLTykqEA_k|nQ!"
    b"QGdEEuZA&xvMsNQdDmA->tjB;>azyMxMKZzk6Gu%TYQ;wgIRpa9IbYg`HWp!<(Tq01NHeaWmT5ylcU2rOxAmI{)3-q9i`cO%$mmE"
    b"$Cxjv#0+a1K&xXuHg49!tTb-c#Hd%8T7WOnGA6U-Q~qH!Q{r<n<a09tuzCo}l^fwliW|eKlV{_qnDvx9hE)gsIvC;yi7nuBf8?iu"
    b"&R4^HYO$?``NW!76SKk!_#E@us0FN!`N*tY1GAzum>B}lFv^%X7>#;Bj5Ob?#(Rwoj{NCd^SI>O;S$RQk>=dab`;2smMaL3oj8V2"
    b"Na0;IY+kd#^=iQ3eW@ZCts4Bu%b*M%NfR9h0{;t=OM-i<bDQTtNLb>y26z!FV-+YFm;QuKRQElv%?$9_G#;?=MfY>s-+=?uWx21C"
    b"rkq|;f?LqT=%}>tfx|hpoba2JOQa_kOf};YqNr2b5#Wbqe+4IN6P!YMsJWoby1PSUy_7kWQX`_ajqGf?aeLeTAD?o_#AL+i9GG11"
    b"IO>yjhczS?IYSy)EQW8DKjo?p?KtHL!UP1+kD>hW{kK~~I(^2@?vmQ6&;+_frXT7E2Je}8P4RqK&6D%3u0C-qogtj(=acvNf)YWU"
    b"`zKGU*`jYVkNg~U6U5m|{Z8I@zZM!*6}K2Y?5IDrMIohvE&aZQst(h;&SJIq1UZlzU%U(^5TZ{+4vP%Tu|S83i4KH%`(PvI>xDw-"
    b"pjG1amg3Zr(1vGUR|}_c459b_ro(>_YIduyxVcGiF?*sca{`)+X#>xt)d8N``x7Cj5ag2JfzwSHe)}u^^Pbes_YAf?Vu~JPpVO76"
    b"M>iw(@D{DacGrp{Lr)9DWx`y#fT5WerqWpC5&fSAC$ht#$|rQRm^$9W&5YYpax}jJhi`YZimoCD)Ps_3P<6G36{(1lzT_B0)xd@F"
    b"LUI(jb|4tE(2dN4a9H02H()~t!(&r@1Q)@$Oig*bmN+fWO2~<;?GgGP{8@5f@!qz`gV#H40#Y=s8E6&UsFd!_cJK7reiXNfmk?i6"
    b"pvVBH95DjN;zsp58#r7LemvY+rW9cwl+c}ys)-aIK|r!A0%YScKL4!D&=EK_z^du328RoN`tCL`a@27+K<E`!0=jY&HM9k#G^fAT"
    b"L%1W4ABi%DuZ$bLQru6w3td`o;ezj%Wq^A^?;*sNf*KK=*=vv=i|QoiX1~s3IjNBN-s381`|r4BJ*}WM*ZL_1@vE2e`?_*fz9m+0"
    b"rlH*dCMG-(=7I<OGD@=Y6yYv24+QXIg*bHuf+V;P{zaV}AK)ANC}l?|8e3@ps~0Xo)E{oAWWG$Oz9ddyCn{Z|_?cxD-qbWb>Ce0P"
    b"AZr9oi*c7xC^#qOh}-4T$HKrK3UW?<<)u6xJ162HNCk#Oig?<E_aI4xw9mOpW+M*_dk~>J8&mBM*hTmlOZZoJ(sjgXKZOeK2@Z(#"
    b"pwpuzWamsgF3T$x89&g|&Sa^!czQLpX@b7>t3EbB#j1tjDk-XjN(coNS-a6Cp!o2)T%4Hw%mGW_3I%X|Fr8zsW!u0wSUBQ-CKk0b"
    b"xsY?JPZeEGDHR`K<d*mQSLWDjQaI@fs8?iMY>sb1T^6gUKi%bx-jO9~+E~jkYgvGIpQ0)hIZ=V^gocZ~iMQpx`thT4fx&jq+Dk4K"
    b"LT@~BwQ=~h<8gax)GWA(9#1^{mrI9?{|by(?5>ubi6StmYKn-Hkdn};SHo%!lCCG5%dniTA<6C@lMF)jtkU^YI$zW<dtZQERTkD6"
    b"F;aqwiNxqT;Bf>sRgJo@D;pS$+w(w0q&;C#3C!N4jM>UVb9wmGav^WvP9-Y~!zH@RX>$^Y_);ljqd<-vr{YQN7v_3ew$ra`Hr7w|"
    b"ZihI46z84%_k!>GY*d$(C0~&H^bW$aNYduZJuPg8=pv<^U1!^Kh-y^e(%7#-!O6O=2|`5M+;n4)=6h~hyj(-94C|+=;Z8uccBWt$"
    b"2AVqX_qJCIH+ui+WdB}<ry7_X^_*4aThyMw(Bb)%oC8z2`F-BgKW+RkF__j~lhxpf59*bBi^gWzacIXk$a6LhlDuccD+gfGiwEN8"
    b"nPf?q$`H;e#lub*kasUdv#2Ai1e)zJ<=?Cj=$1uKEffucoyAH*DCOEKq+26(y@G|pN0>(qIJjUj-r3`@FaAv5?djo+Y6Ni;EhADX"
    b"g~d!<z}B+hy%QmtSW<zn;%8kdXx<v8%$zCJR4_FA^)M>pp{^Q9ZgoT)w5GoZEKYMs{_EJKTbN5-6uM|{oBzYE{DfgeDE(h!et)Er"
    b"oLLp)2O{{y#yiz)zQ9Y9%ffR*xp^W#l?Xm3g|$#e6kYr2$h@*-&!#1k8@)kT&&QL>>yefFDaXH(O`H{V=(6%%t>H~x^nh_A2!6KR"
    b"wf|YT*S?zyDaw*lx1Er=Tm5?O6aj=66=AnB<2jZ2(P8N7OE!cbM6Hp9%@ZOIt2CU1W&`=bD(f;wi`WB+x6O)0Jp_>vx>FAx3EO(K"
    b"GcHHPD&CFgNZZ&5REPHvBI-pkzd}g(X>;<4Iyq3iUva%AdrMbpHS}UAn4svxsj?ollPKrqzKx54oW5Dl=uC=YPZk~ndOD!ByTt_V"
    b"p|Jj-yevJs)7y6c3BNQS#lJL~u<QNtHRHam+e_isEkUH%Ei~kt+Mq$ChMi>_8+!>NaK`&H$koL&_hgK$)>P~fmOsp{_r4410ZrL^"
    b"8?rGtGBW8uC6St}<2iy1Qu5u%(R2bm%SUy0TC}|?3-%QVS@k4Wopp+uEQgQxvzRB&`e0gBGAvWjrhPIU7=B+WAF^w^_}exjE$ik#"
    b"&c*L?+3R%xm8Ek;^?{pam`$m9JQ2JhB#^v|Th%gF`4D=ur%uENwzexSzi3hU$&OIimcf}-yX&jH5=J*mq(uzfmin4vUT)h(L<&Pn"
    b"{N<?~7JDVEPLz=)J5@z#^SgKuYY81jGkPC})^)*0-2)O@w{s_OvGh{M(C34B^-rIMQ9S!9y0Di-9>I6JdI()?N=XEYz#)m9vvHY%"
    b"Z-Y(7$W<x!GFZFmY32~1MnbT=ey7CQ`!X?{<I)h|CR4*XnCj}<v3pkf;7awt4wi4cY4p<T_6Yd8EpPapuL7^c$#Q|R)&N36obhMj"
    b"i}BQ<Ut7CNIvF9qj}iAkGL8@{w%jjs2)3-Lu)-smU!fXt)xQ;Cq1;qi>mXys<LZ-kgF99iRCJ<8048y25HAC~F1xeOZ?37AA1f&C"
    b">JbJAvPIQc0xd*KH5olPZBVB-4JQrn^hV>l*hWX%KX}yaj7R;*<Ci;L-~AqQ0Oa~W<*6u}4xCJlPs~sJrr~+>@C3x*5xpa-Unz*)"
    b"AOGVY{yPFWKqXZIH%*n1xPuSeBd5Y#8|?-ba<N%LPwY&>0}R~AAeE~qHXu4yOnI7gqhfSSN@V_k_Dja@4D}CBwXc1SQD_jGi>RT}"
    b"(vcQXvKu{WuqSLbu3Dla+*Z-+Jq8@>>!!dr1vz^i;}>1gy*@uHtADix{}mEehY{96?;aNrCw8A*XzZO=CReqkN4~Hd?{p4ocOfBi"
    b"Ea%P~co?6b8xnz<qf{P2dEL|5)!ez81UsXjm8L&}tLEbV44DU&`{#ywTb-ELN)uu`jDDbTT+ty_>Uh7#I;xj^0P0N&ulajxMF)|o"
    b"aiSwGrT6oB2xYySPuVOttIUg8gOCzz@3a3tb9(22Q$C`C@6QI%P*-+4M78%-yQMa%_iT)v8*%#QFT016laV*Y3Vkam#p_xhP^Btd"
    b"1b!Qg_^L7>?_k53a(k30P8V}~@Aw2Wn}wkG%VDERap9sn@lMpJWlQrtII9j{1Y~AeIjLg^Q=K^XcCGf#?If0fr4mKlI^VRFIdIPX"
    b"4<6J??~-w-G|NkdkN1D(c>+Tb9^ppE*!?Xx4IL9))p13Lf+XgCceXEML;v&H$Bj?NF!?hjc<&Ren-Q0A+gkG3R{y~XG-Glv8VlCg"
    b"vEi2^(&4jzJu99ZCLfxH7nC6l()g5dFrM(ZKyXYo2g7g4H+KB#t!0t~m1V?>`v)7I-MgdP)G+4Wx^2O$t*%&JyD-56sYcL`cB38?"
    b"2C4MncN<TN?#=MSr^H=?0;|AcW-oK^OW`*zGnE;y+QAnUK{fNmO4ihbW2d;H!&M!wQ9jW6I->C-eIu=$Z#8fd(z?3iKDJ$zF`6wH"
    b"PiSf8>Bd9h{S&U8G5b4b=lhv*;BM{W#p>`Zde*ReeV^52UrN-(Nr9hW8vN#27wNSt>{heR<91y^)4*)dL-$*L1E3ev23bq6mP3Y&"
    b"P~7&ncP6QPFCBwkjy{(#)#E!k<Yi3nwf+5@%z%z_BeJny+fN7vwkk4$OGgcni}FCsUlV<M%khV1D|2TK*HlM~T#xQoS>D2I*^49Z"
    b"d2>5+YmvSU{(yn-ui76`eJJko!M}NiwKCn6ea0Q#hYIt#)0ORcEEVJ5M>PV2BkdAUOud;hGpM}mkM=u1PT#5U;+6UGq65O8!4h1L"
    b"sn9Kvgv07*>_{c2x;mPHQ)OpH#m7@_4lg?6cBW!~ANN3gr4jNDb@dM)jDeR>+1cl9X*}f!dk%KI#?6&D%V)<P_}>i-J4aA69|rxd"
    b"ghOFIkSa+jLVN0qLLdiw?NNt?q8i?td}c3XFsme?CM%Ray@Pfa#1~ST7j&f@T7XI)R82pS0h~XO;|_EEXPD=lQ-q%~@YW#ep7kN3"
    b"ZrHghngHRuRCUh<@%hgQG3}$@e;dA-gl;H}zU_Ghfek6jI7;n*lci)a?s>M?+>C$_+R6FXj&b##!psiOQDs+DALT3?fqv>y7Iyu-"
    b"gjxb>U>?lBB}{BjLHs38Rfogo;_)^~Hdf=lc?YWQ-P>GVFSiaF86J{-l{SxAbacHmb1uLKc?8KBm%z>-Vvcs8p8A7O_OK+ko|}f)"
    b"7`c@XLb63af3}3~+bK|UkOSN6`UpQ8k<~c}Ajohbac)QQu1qNm<&cz0{Z?>`JvdenI)*`~ww(>R9wR$G0>$)eUu6wMBwY3N_wh|b"
    b"D_mfu?ol!+5_-^|Q0p<U$T_^fX7r6$@<^}|V;RFGMI~maGK4zQXbz4qt&rbUjd#W03r*XZO}+0#ca1H<T90%E_fH0;;)p%Lr18Vz"
    b"7xHA97h-;=8ykh`nJB%5_Qq*R0t_p)R`fVAc?9LJ-1Ivqu=~j9-5b^So<X0$RgJlY!27ji2S$EpEtDW8v;_Na%e?bUgH_HJXxpH("
    b"cFFA{u~l|9+^#FF5PC&n*>rN!77T^ku#fvq)bQrfMCrxmhuF9m(i5$iZ;v+MU^b|TEW%d>Vd0szB*CAReL3T_%uE|kH#B1CGN*M`"
    b"{`z!4u;&RcPFe5qva$YxL%%}y3LkCl|2p!e|LEW5a9{hd3_<rx9JE2t1KPWI8&U>xRHD+zR=Wg9>b{g*ZRIhW{iHXb0ofI@0~_0k"
    b"J!Kq0o-o!O38gt)f09-RKaPR238mb`4L>5|eKI7-il&a4ht5}Pu`kmV9LI+g!R{2>94%H&#h?GisZmraq98Q<*y&OrohIdItZs)@"
    b"gK?$p<M-~2>Q3ihJK1~u8rtK87hRim=0H5!&vnKx@6O#T<ah|$0gmM{PUId^o!TEsm+NEf;hm*jLD%Cc`MEb?_vqAK(Q)mpee<tT"
    b"#gneDb?5S1xk}(sUcL=4-4$VD=W(@FBa+KpUgXIyjJYxQjqDWk2hZIxgvA=Nt$jQLo-)fT<b`pI2d8wT4!V>gOSUfkW^iBAvE%go"
    b"+y)WjtVR134KGWboT&zj{zfkMwUYVN2k#z+wIlw>KlnVp71WCD66-v)qO|tuv`ae7u?p&#?l1pPq-W?LwjpCQ89|zX<#BN%dui6T"
    b"KXWQtdb_mE8@&J8o%!F6`T%}wJ}vO!OgIEXcxbnOeA~ssuemLCkSwSTVb)cwxnG-tb;y%-OliCJ1f>-Z>im_ti%G00moV)UOU|Qh"
    b"T0iO8eo^f4sh~*enHi~|yCiC;GwZc{*m7@~q&2|t5qk#dte+b2!$i`pPIGz1Mmw>WZkC`WRd4aXB}Of5;iS6dDRl`|Qhq}JHV&Ir"
    b"_y`oL>DXJyh#!cNL9dWvg(OnuBVX0PRUo$Lm)aom*UwqFvV|;uUNJ+0$t(*EFUpeC5Bc=ExEM=RGuvoxmqe*aEO*Hr=v*!v?^c=+"
    b"OzUdDF#*0kB$;Q%`dj_(y2#-8O1Dqmis>;;r_2y>KD(lPV91cv-IEt?;}E3sMu_)}YrKL=+5@F5+9M(rrR_}X*b%Fw1*u*+E4V^V"
    b"tJU#q6*L)+I#67PN`BaSql#pOc+uXE=4$89^W=SHXno{#pr}C+!4=$h5}%^ZMxmUtyMvBv($a&qIi<F@m~P^65gDmSt&4+H0mJXf"
    b"<~chlVQtdUqi<^EBN<nNovJ6$1NRaToz{fE0tYE|4eWf>?AIyM4YO1t-GM&MkBsW7sQyndyM!|8$q!z1Z@sP0y6TWMSelWM5VgHv"
    b"KnNkl#?AN?So-MsBt3V855u7cxv227wLnt+sj<PalCCE~P1)AtT06G}4px{Y#3qW}Ux!Cf;u2p8DHFhaAMW*8+CaKn7icm8Il(CC"
    b"?ZwPa)9kSHMVE3=r<8EZJ9Naa0bDt~t<$|4=LgKaLb#rLQ=B89&6eC5$?k3$Nb{T+ws(JXE`8!?XRDr->6Hj^tnR&Em>y&^(sF+D"
    b"L&kS7>zJ}9%q&-R|MUVMm^#|BE2-Sz>&^3-Zl>eVBQfW#sJCLyLh679n`h*ToXt}Y!(c4_V7+FFN)((zgvT847;S@JAKFW?^nSf@"
    b"GN&8Psc=$_wZUgf>u1xtkYmVgle4U2?KIt)!d7KChVSs#M%s6!+uuNQed0U&#uaCkWk@Nq>k2X_9i$w$Z9J4(H!FWsn?lnhM;%XS"
    b"(|C0j<9A-+l?Bl$<+hhoo)}UpQV8T*0jHl>3-{hUe3h|}Gr@2pWe3-N>uHqQ(z`Sc!+j6uW8r}>3Z;RH(s%)K79H=!Ug(pdd%&>k"
    b"UdjhYaBf)w;_X9<7Z|wW$0N;G++Iwp;@~dvKDkO5qrtb{3gz~qA2SK!`2O^Dn1nvF;WCE)_@RsbA|l=s9TUL55KyQd5bXk8xoP;j"
    b"<jQv3b@#?}dve7L@P+V!Wn?D0M2oizlvq~Xc-}ML<Fr7M8z{T4ZhZhBlYixT;+L}eDl52KNe{eGW!d64m)DV5mezXg(vUZl$VnV="
    b"nts*3^Fi{zk6OnTiUz@nn0z8~d(?^Cd_GAa^55p8A88Qx526^4kP!cl{%-y)Zz^P96Gt#{!yBTc??lFyRH_}LD_PZiYg8lGc;m^h"
    b"p4KDt^yK!i``m1iVZMQ*J9wN{)m)Fj!wRbJ<ZPiMBjL@6u~|@O#(dA7#qVE)R@U9M{JH#OG^NKO7Xe32z(>+=#Q!o5oW|H#*Bqkz"
    b"Mg|sfkoAb~<|AO4{fm{!?Nd(G+mbx<1z7Bj7JY)4-TV9z{Po%G<sH?#Ye8>RW7>nq$!7!q)805-ad#7YI2pnp&9E--d);7H7=Ml0"
    b";0n1brt%t8sw1t*9bA;{5!Um=4I;n#?<G61)uE~k;7ix3trIak=PSy9{IbKBE4I)O$3b@sCx}T;TlCY7o$$TbGz_WuH~#kiJNXG("
    b";r%lkFCCcEzStUR4<AQH^CLZZbx+3js6y{a!zc<AmF3;etX5Z42-1@o(W!GJwLGi(`&d{BPryF=jF6g<8}ln;hA=0d20lBP@n@&>"
    b"$2&!7&KWYlerozy)tJJ|>jY30U?bXAx}X_&Z~?~(BYM=nJ}c-Sh((Sk`6nQ@1jpRJlUJ)naSM`tpu$9@GE@&zN_g7Cd$Fm_Qyrbs"
    b"eqNYiR5hT<tt~^V(%8PQz8(5uw~lYeaya+DVH~|Zxb*a-h~Ll}hX4JWS<-wFZKg$7tkGrtQyQDhInF8$E*lhxi^jITAZ{;Laf9Yc"
    b"U$;zr6AAw{K~k|8EXf+Q+H_$IGNCE-t=sB-?HCJ;Jn)OCIuw$Bgcy1|ueUO~b&KqWiah4ni;~t`M>%tUKX5I)Btoa*cT^p^NA&Ep"
    b"&AxC*j%e)EIL4LRFNUgyyd?T_A(SIDx9Qx%TUWYDA0}qlT@sQRX`LV|*7jRfkGw|IRAH+kwB(*K>Qs=O)|JyX`KXenJlWTL=Z9w5"
    b"yfLz8uxD&2z~Ny92@%(7v^BI9Rg+V$!`v{W*pW0^m_X+|9`9o}Kq{H!6UZZx)0rZK)#UJDM4nIs<||VznF4OD5i03DU!FmVp;$Hj"
    b"xjo!Rk#jDv5<i$pwx8sl$8}dIaJI(nhmI`f$wDdE7ux14xfM9{vr>CbI&0ST-womP1^22EsR#?gV3U=5@Wkd9$9mf{=dww7U2|v-"
    b"HMGh7h;h?w+@g)$@DxrfwtD>!*EHX|d0@0EbN?*80ybVTa^#iiTc+NUskidm=l*iL#%&@yhpezw(Qxr%<SVuSmd~9i7O23L2)v@9"
    b"II9O_CO*0w=EXsDi8(cCeAE>6^PH!cIjXbx;IP-FHmvH3?Y_=jW83J)%7f2UhmHy=n2T1Z)SES5^Lm0mzjw-O%lw2Y$_FypcLk6x"
    b"{GcVOl&WWmFoQhba-nw5p;J$Zb{wz%p04R^8)j>%FR&GE&WQNZoG-OO1m}dQnoQpUkyRr2c=aTzx%E{wy9bzwN+~h6Bc8%ND?-UX"
    b"ekZ3;{;VXlhwFt&C#aq|4A+!$)KGXP)|(^3=*ft3GD0QAa>$<Q;|OjqABrW~ROZr}>yr#2e%iyFj;uP7t>>G)^YY=uw0~W16~NyZ"
    b"_+q~Kxzg0@<obmsIgdp|IdL6e&wBWY+S5Jy3b)Op2>X<N+%x|zzdy=AbhXf(@o8~x@JW(FzfI<C7^t|3P3;~Ii#=+?Aul+28c~FA"
    b"oehC`0#Y7oM9!$VtKu2YMN4~*V|xyJ&i#<nM)`9#F9h9Pa|A9}(VkV<+T|pr@irJDeV<Khg)gW*+tin)Zq_WRY?Kroe<D>;GhQtt"
    b"%<Ad_{_tuI^LS4&qV|tcJ(k2cr${oKsUWu&khMVde~g`rU(#p)|2wzJ1TsaNM^w5)1q56wnt+1gp>1ZUX$urkDJ_NF?Y`SQEKN?L"
    b"(A303{Z@*m7+{L#ROFy`hl$5hBnMcwTHAep|AL>^4z1OuO7hTmZ{MGb>v~_;`{HxGp6vFE^({NUI-VFgoxt*DbT2I3Qx@~VCU`~&"
    b"Aq~vY45Ad;k$Th_s*3?}_66i)rv3QR$<PY`F31ZH&6pjZ)s=OD01rH4T>FF5C6kqk{QAmbOk1?5w#8_OnvJ~RizuQa<-n0eG47~M"
    b"gUrvAU5UDK%s4qm*Gl|85l_muJ;24Ah^L9FN4Gg1xlB&A-w{fWJ*apweK01+7EGG!^Uo-;hKd+DWfF4$!)@HXL>eI~|GdXCrZ`Mc"
    b"7d2Wkj38$Cv4Hw%d5a3>3)Pxm#J>`*8L<<x*<$n=&iKK8xPci1*>j-Rr)T~2S|`>%%l(#gA%fQJ*rNbTZm49U4|3RqMw-u5<RO^v"
    b"#ONR-EgaZ)lMpTw?CV77L&piMhf$fsQO*#i1ZAl~5~1m}v(H|&bGPO7<2%7`&z0*hRG$0#X}k1#fyG>k$85GtIAJHCcWw)-@0R)w"
    b"#h9Zo5|syYb^JuzS9{2P9Z!`w%A}|dA!=P44!iV?uLr1O+&StoeNL2#Ul7^Xp)gCW7$M*fN+FaVhGr{>@Ej#Xm~oE0WL<gpO(~ML"
    b"*Y@e>z}dNB8T`Vh2>v7NM0L!aFL^x#)^i&31}XcckD}4apRz{(;%9wOG<K|?eQQ>_uj@Ch{fqqplcRL^PA}+ji6v}LeHir;&W{o?"
    b"$1%cPA15Q87FdUJT;+N`K;Nvb`!$|--Q0p)O94WvXZpFuE<{Mwm&617NcWF>^J*p`8K5V(!eaCln#}UUwWr&Ra&Ox2e*Sz5gVWk|"
    b"tu^!7-%@t{_Fj4HTY4)>xc9ov5O`|EoUUt_D;^}unDtLcx|4cx^>?F8qR6qc-a9iqhh8cTvsjy44Nu8v!_%C7>)ZMh<dZD^g>}Ip"
    b"WCQ2beGG5J^QU`7ByF$Wfj{S{4eD0iDDHrD*JQ!&^Mhh){Swvw!U1Mzt;3YZI8h;*s(s7PACu7b*M9VOOe6fp{n-p*b;Ytf#XgS-"
    b"!#_xa&nCU}POVPaTf2B)*J>={<c|}+E>wgCYf6r?*y9JkXG(O=c>QhY_v*=rei6gRsoe$SXkM3Szm5jHCMN`~zn-A=eleR+=PjPC"
    b"yYzNEZ??DRw%7607b~Wa4_Y{_>|-gZq2AdbVN&pLA)ugpP-r8dbEgz$RsyP{_>7O@n+m-j3n{%To`T@_!preG7aoiqK}<tj)zEq$"
    b"F9m6PZO;F(yo7=sOYB7s&ew<IpEKvXLTR0!dk5BguC``gY;Wy$=ubl9*N<9m7a;)V)TyYKqQPc>$-7S5SBFYR(Jrkk5xzjGEUY;1"
    b"=$E23JAE9WH3^;3R=VXM)C<r5Q#)H8@Q&;Hjr{!Ub!n5QCRL;%>NTt$>NJ6<$5Zys$76NDzFqW(=U{GlM(Nziz!bVInmjiR)Lc>D"
    b"G^ztO$6mVM@{uudf|$NXuKUjmT?fD4n*(6CtV-BUSYTqz7+tcX8K2jTcW;)N!iWJ#Jg`Cd(d=kuj9LlE`S=UhzP56F`>C7WnTe_k"
    b"jxv}kf`cj8AuQum9?ZxH30FCd4^W+2`>`jUA~ioMPWIIlR)m!_H0%^R!XzP?+o$=lR3DckC^{~0nUt=N{fM22V=cG1-wXYCiMG(V"
    b")zr&=8dyX;!7xfZvvr|@QO(uq{CNQ0JURqxhz*2KsNpfhD0MH?cchZf8L!lObj~M@-HpzF&IgriP?(&ZzB&31$LD-?#0>owaBr+O"
    b"iXYFK`gB5_mwkXvk$zIJFIf5rb<Q%J6PSQV@NOqR(Vc~sK13o?GZW?effM)-C+0-E@`ZQF7gXq~I_QT@o^CF70s|HsFsP3|D1WxQ"
    b"W-?`gWIqoIVR&)CJ-6}sN<*@Qm+IxqF&?^p7Jdm`qUGZ!naTuV-Bw|hU(QW4Kl0EgI@6BM14G4^(|fsf+vH2C-Lm;4<+J2_50m>="
    b"TNLP+w%|wi;*~tu86a@)&T9zIsi@MTd2G@|S&Tb1>nEMVV@S=-nTsgZ!;gMU1><A)?raz)$POc&AJ_RQ-5dKoO4W!`@Dx1L{-t)p"
    b"Aka)#!b#!rs##naKG!qjg;<wVt=;2QD+*-Z{0W~?_}{_RQPFte=;&oaqPIzf-yNPIWr$Z99(RO&Hm>mO<5dR;IMFzrflH&r78(_%"
    b"6V4>XLXLVC_frRP;`tpaG8}W|Mp+8Wr`rLuWNplfJuDfj9hLXcM!S|~BE1!#m)UZ$@Sdqobo|0gZpE0$>@4Fo4L`PBY1j0-P8`p9"
    b"EOxNLftmQ7C3!Bo=$?_Bc!ks)A9Zz!8x#b};N-Mdo&-$8+p9j$<X$amH&W->$I=H9^5Z93I_+~L2i^;)qJfR5(lB$b!IwTgjl!fl"
    b";2L-2fAYDZ+E`uH3TYR1aZl@dTM<_<!7qXs{K)^Ee<YDQ1P&Xkf{McBcy>``@iXozpPkp(<AJbS3ZXQVwH+3Tz|K`Uqg*t7gxd%T"
    b"7y{xdPEFxRM?}?EK6W?sQ0Ah|&a>2?Tg#%Ho;rZ*!iKuKJA)6TR$j2<hfdXYbGK*es#+ay{0u)ml7+X{R7H)vbn#eQBP}f~)$4+V"
    b"zf5WL8l}^#G!4hAN_jeF%?@{>3a;PlYi-3`hb?;4ibJn}=+&Uwfg|jIql&|wVoG<?z_ctNOMvKq{7=NtBY9x<DqQG#L8zn{NA`rz"
    b"#Xu4&{~5YU^zMPjfGDw=+NhokPV(@xX{RxB{=iS2Me-bi?3@(&i7`G8|4Tf%4=n4e+E)v)*P*S&#l%ho;s3eW9aA5#2kfQ3Nb2XO"
    b"0Iw!?9{7)wFaLk0^YC5Efgj-O3wTrF)4%(Xy1t&;*RBY={-ji>LrU7+*ZfdGz;L(lwBvz^sf$ti<aHtDf_15P{Q6O9Dq?B=%a7+3"
    b"LAJUSmp$roM^^5!g;SH|cagr|OxgBi)DyM?^%)QTJKCw?3$b7Wz*Jff=yTSxF8IWNFt;;I>9M1{giz5-ll30s^tW%uv%aMHV@m_~"
    b"uE&Ea<R2X~h#R8J!p)iX_*pkDG7axr=TP*)v&@im2AVDy34hDaD_lmYP#N?J<w<vV<p=JIQfhRi%7%cQnOd7SPPOB1j6m1O!NU6U"
    b"j1ZsOPUxx}Z{MMrti-8p(Ww^^vGt|MszPX0eRv=A$Y+mEoVi17h)<a2H(E*Ik>T}e4=k)5-Thp2H<qQOpMDjz<;zCG-l2bP9>NNU"
    b"K^R=1B*`XTtmtF4@r%W`#7X!=x5z^J>BPmnxo!Vbl5#sl(Jh5j$EfZF=$3&SYO(g*ot|>;=ijL^6`hz=QU7wMadf;y>nr!;Usha6"
    b"W)I`KMB`D}#j*Ni{6zR&6$Tvo<CaiK3N9NQODMldT9~YF0nhMPK46wt^yx&Pa3JaGLE`j6l0+C~>x*<@@J5|ki@U(w;SR8L*c#O|"
    b"xph@M{qN?d(L-OhWB$~J>koSqx;rS{^NZxyZAd5yq0ji>nRY>1b(^}Jr*hx{EmWt(OE|~8TR#O&Q#;bil`1$*7&IO~OEDdf&v0uG"
    b">BOj$=EJ0Q$&2X+?wdksQ=j_)r_8Oq?)1|C6)i41_}6v?wUe$Ji@)>Bi)cRecu!`oK<kNEi$}0%v!TlkNDsaG%N8ZBP7OE6{RCKd"
    b"jMXITFYfv_jBY`noduu}BdD|F<MAPy$a@H3?lO&h%3m0nmV4^*G3|*e_?Zs2ugg-{^?>0Tz%f#o9d;(BS`1OK9{F<dqss>=tZSa_"
    b"F5p-PEP}SUE0IFbs|O)Dcyu#S&sXZ1ayWB1cy{(5G)hiXRkpfqv^^TQG#<vyj1C!ct-0neg4`jAibD4QXS!RO-CSY;UcTPWm`}1_"
    b"Oa^(yhj@gQLatsnE_Kiq%CGL&B!aOlW<#;oVvTqH(qJF&Fhi!1C*&z8RG-bgM_p;!zUqCyXB)rW4d?=)fR)hr+W^HAF3N>8(ERu`"
    b"{Asd;cv$W~^j-b!(PPAf_5gl8Gc^vKr%w_eAYi5k2?ky8+LGz$XAPqdrmcL}tHQ230VUOEd=8~`=WQv^VTe{d+^&Wqe};t;N=q+q"
    b"6*ioz*2OQWkj~(^gtWSf3p=zZjtF{uDVIAaI$eV85uPo+?i*yj#6^_k$TI`CNs&P>d!)`i9{8Zy5l)n$kkMJ_ct7jXWNh;(SijyO"
    b"HmtS!V@6>gv6y<ra2Il1qLA`Z{&%*&{fqu>*(=q`oa#|dzJWfMQD-L{YS%_!6qfkgM<A;`KNUg|3_tYk?de-}#i#?ofU_5p@dpZE"
    b"-<>s%o11E<ADwzRglheY=k#;2Pf+)MwM`%HCWt6(hUuVPBU3TYyi5d4no{LoJA|>y7-agMlq0p~p5R5%UNV#=5#n*IJ?w^)`q~dA"
    b"#58NbjcUmOZlV2~TV37RZK=g*E8)CW{qIFl!44LspIgjlJnU?E6hS~PQ<t|jHcpOR4b!LiC93o^Lzd*yR$9YAJ|pn+8;GIa);+A5"
    b"!$prCP#c1)PNEp4J;HIVpRViZtkxcxqhCtf1!_jP9HRl@9qy&6vcwepQaETrozX*(NW|t&Ox!*5hqY|0RvDCP4}R9=A%se*?QBXF"
    b"H7MkY>LAnCa`h4W-XnVCuI7vV=uQ*hg=Y?<hr&r|6*=Q9FY5%45Alc;CfW&JGux;;^`nC<yfBb!?{<RzopRIqow+$w=LLPI-~c^B"
    b"*heGRRHS|tx6P5U?dKam6=TTQyd0x+^Y?!P_IP!cYBC$&Tv2kldfIy^CZp}5(}FX94$J*_MYHK{RC2Iz;Mi!sp6qg_kUCmeVvF)>"
    b"sGF2u9lXsOWVO$ydtlKEU*?i!XRw{6e|b;)FQV*aL@&#ok;So>*)c3=<MAoz`6*btFZF}3;~;7K{Vq^cQHwLLG%A-C*8M#FmAClL"
    b"Gf?ljH~yEC0h?-b#a32;A8Hcjni_UrI}3`Tg?%u_pKxaYo*k2Se_LwSU3%r`*S|HO{Z$3z_j}Rlo|{s^c0z0laPM{zx^S2q)h0Wk"
    b"x6pqKqAE+(v#8l;)C|wd|9Q`S_-k$O``IOM0G~L@_r)*WwBckc=NK1rQ;%SbcEWacSY-M`S$0E_A-JeP6uz)7MsM<OXQnuE_&){D"
    b"O)q#{;rX04Ga$Wmve$PI<WqB0rfleH)Rcb~N>W`Ju6J1;^*=(}CsY>+Rk-D)$NcQdJ~tX6-nl<zh}+S4UKbeKeCTlVNf*ifB_FE2"
    b"ZU8&%G&W7)0K%7ano5ATi4+?nZd2=vwegji)KBrZgP==j?Z;1X<7r;qg`Od2A9%($7jX3GjJt#5J4DM=0>bxv!}+@;3(6kkHJXF1"
    b">Ii0BF6<N`&%&Mtqh-Oo3wM)@J7SiDYUY@Wqx8wzm0E%hiPnVmmMo?R1=b+*kefmB0aEi(+xcUkooR>l1FN4YrNP*c4zZ=R`ej}{"
    b"M<QSH$htAFMp=WtaVl0t#>}+3wMS7=X9}arsV8%kg02e7Nxq45tli=#$-|rO2CKjBM}x{zk2LB8>!R~Z3u{x~BDwt5Q|YxRy-Q7-"
    b"lSEf4EKE6<zIT^<yNGW!`i%HEx@8)!0<QybtIp+z{m#^aFL?q9+KRFPx3D_0C~C=OURuW}t@&7+PV3zs2zA+#_H3*U>G6+Udrx_u"
    b"OKqr3PmDalQ|M@g&C*+pPAq#k2XZT!QZQ!&u8JHeipn6zv{ZrX-dnft)F2JH-thLPjk(8w1-<a9_(;9@{t1U#ytmR=RKm$$*Tpds"
    b"vh!dHLHT&sH$gDPeDc~t>br>E$KSf%iINLiK#CM!vGIaz_^Qi);pwWZIlgm03&$BqIwO*iIJjhL28dmhOG{xFZa*Dxz(fo_Nkk0@"
    b"8h`w>Ptnj<(F>!0!lPv7gQZ0=anao{PnsUJzg-_|g~LIf*UJEk$VaM~lPf1tjl9}P7BGO{(omS6@e;3})Rt|pX@>{uAYFUl_vHzf"
    b"_W&i|8h%yxe`1#Evhn)hSHsWcm9VPIx{R5U`Ng(&6AUl7g{un#Zu?P{BuV$Fq0YtIb&cKhdtr#=oX5|qi_LHN$$h|F=TEImEoHr8"
    b"Q?3h-@lLM!aRGzZ#YOglQ+a+$c!7F->059YE~GAAx(nAb8?Juw(}D?IT!czgn=3!hs2thzY>0{~mtz=hY+?%ghO8-6Yxf%Vj%hhl"
    b"I4JHuae(Xk48sf=IdX^+h`9me<{)NU@!HIRPnqHMCfjX`*&KwjL|xA?!0yvwRb4j<TY|six35)>r6&)LxFY@#^E#IX`$~x_bbV*1"
    b"G!){Mv=+0`OmBX~%6pI%T&A^VUCJ8ofb;h`Ry|Irc|3z?qSx=@r`vnN`{RG{lVx1@W5L4LTM=YhYsG}=SAODeBkUuH7#YZSyBM9$"
    b"QI;^=(qhGJ1!!FrVLY83Y;qpfAUT1sE?vbFtGeX*M>F=VD$<3p<lu*^Z0^LMLV0d03Sjy_o%pg(s+Vlac-Hres;6!iel{^vg)Pm}"
    b"z3}OO3?a~tZ|~E%wOX9Pw{WCrXK9+z3Qm1s-o7rcIllzZH{RH*^%6<G*hXFlRQz)7<F8^~-)dH;t^_4#9Nz1>7W2P<TFZxHC9}F@"
    b"%N^p!sWkY{dt2*2R@7g_(;5puTschdyoTLs`coTPUT4h*p^)^=ul#(mO)hBLo0f68utF73`h7Iz=Zd?*yzb9<NUn}q#bq?LQ3znN"
    b"O_#!rKH{QsPE{D_-rL4!&1Kl=DZ23lG!AoU$1?;Y<(fDg4DNUJ0%Nftu+w<op=M@OL5B<W6uwG1)>}>xsuACqzs8TCHI-S#IlW^~"
    b"8@0VBC1ek*aXS_vHjWsJ%_QAnAnw>$W*9w@u8=pkEM|l5(X(_ldnYb-I~|pT67l7tYE{xz4_<Ynk{!fa*IF6WXUK3pHOf-QU`A*g"
    b"Qmdv*ltXjCy8g)Td2DJFD_wHNrPY!ddK{Bl&jgvk6JT2BoRw8;^S@z@H}Yx=86%5JK)KCS{8dy=F<7mwrP1#pEVaYAo1r7qRal=b"
    b"`!y&;b4Bc425L%8uk^bWL_2L5Vm{SRq2Vvt`?^H@Y2w$r@U)XtW0(CTSNXaq6gVG!l|eH;(>VDGGIHak4wW5Y6;%(G?u^+-K!MI~"
    b"xTV7lxsZ&O&P43YGz;7ZX_S75^0W!*Vb5Yltx{3A8%|XmzkiyXz1^}Kcm=FSX5i+EZe^6EJbQ8KVG70jfd7MziLMrT_Z4ykiE<N#"
    b"C(deD{T>%)txSBSNlm)(O{@|lP_HFlpqD%+WBYYyw>b+xGr8*a@zcag&b56_2Njp<!NM?{aCrQ3R&h!9$~1ErR+FdH9a_<io}f;3"
    b"k&v#wKO#Z<7Pyw7Gi+p*C30k$f(fSAXC$@{Jwh%cbN2E55Ot>-6#Q9Z;~kTDoWt>fk2uj)M@m_NXY`e$xmN7qE4qq$pTh7j`j_hi"
    b"@)Lo9gV7DOC$E~_uPYtV%9*y#$$RzNR>?zxG*gW`WAP7XsopIMv9=~rb^d-J$^I_*_9i@pF71oVMt87fq6>bm7tWqJboJVbAfzW`"
    b"#V4a3kuQEU7uM76g3HW!niAs-PAro%5RuJZd_bfZd&TRAz)A~rnwSgo|MS_dKS@4pa*-h{xJ1)*OFudcF=FBO4DEjLd5X5|Capw?"
    b"l+*&6q~Qh77~SYf<>;hJkoEMgV~#eIaLG?{Sfhmhs3dEVa?jo?|3;Z2Iw!Iw9Kaxu3kEnfOe}g4bP`hF(FhVXJA9l*t-M65Tg(qU"
    b"YZ!@t)D$HVRuwjaR7}VfvXd~UF9=z6*d<Ptn7!yvQJPFMlVwF^Me9_->11U%x&yJC;C_8izz9>A8)SFeGA-v&2X7lvI#r#lXaJP_"
    b"^Ouhqfz2XMbZwOWiyf<p?#-cRq1Q_MLIk=NNJiBd0sr**KN%U4Pk0>^dLTv<74u@|<}of8PIDYCFC3koR72#q?YX7u<&l)w$9Kz#"
    b"7u4TkDu596uE6nsNhn&gvo8gNSYo9BfwYDo8h=@khQISu?sTr*D2OU&!oG~);aFU8e_vKr>ez~s`U2^v9}TY}3nEbJF6jI{H*JfH"
    b"{BC=zZ(3@!PiB`Zo9{C|HWb^pqvqpFM}$^wpBdsG^mufYK4UFzsN<W7gh{nazjejoz8#N*;DwD|l~;qi?}#I^!gjy>OupC9mEsNJ"
    b"6zOh<+3`=g<$M$`wx^jV-S-UUi)`)w^fOprAT#1bT254EevYhHyi}_xeldKbY0tGKKKkHQ8!^-H!MT(!`jpY{%wD_&<6uWes{wl3"
    b"91T8f+d*1pfqR>F`zDF|)2ZgMGe8#+AlixqGwd(@@srD;yE|bI;-sGg1CtKbtvq$&$>UYoZP5|8l_}ZvjYlP6*gECKVd~K5cuo&4"
    b"y-I+a8$v$(elj5e?YUTYHkR$<6}wG(s{a;lOb5@6J>cKLd$65zne9QFvNj#P4f3{hbf=y;Fa~XXrW^M}NUq#MQIv;XaL;G%hlElF"
    b"-ssP3gXncP76M+w)nBR6?%A{nCK0A#ZPf;GnZxjzy#9l=@)PYZJCEcYI~stzCsE~a?(XyECyF`(yl-V&sg58HK$AUJMAFJ5pQgn>"
    b"DEu)Xqi6>=RQp*@)H{z3{xW#H*N=&BA}@u3`@{Of5}oCiB{R!6Wj2*DY-^GaHR9bX2h(MB1^@c2_IEYIsp680a!oNzC0OTQD9NIT"
    b"-iRrm{coK^B*~J{AhUGP`kU6Qc$#!`6E|*Y$(1|OYcq|F8v^*`f37GK%yA0=ctD=F&z03qaW80)jElwn>gI{reDrm&6Oho?PXbJP"
    b"Hl1y^jdpjc=qjAlM%oLOJr@PFJoB$QiCYHfm((7OnO?*N4%zm5K<j>fdFv(^t9#{#?X_#u*;;A|-_T+kMfu9eqVy6@(t|U+t=F$O"
    b"i9q4=!V`C#GPLMOsa377C_ifv1+iRGIk3Xoe9i^Up|ju9=Q=;ecK0}ZV8CQFnwP9r+mlMZ*}AUK)#SRq8pkT(>oTu;xcBap-v8VS"
    b"i;+#01xaUeQ-*F=Rg8&T4}nv+luwC2kXTsQ7+I&}M!GlIrtBoWmhH4XQL7(Ig8=I){mhy@RlD?_b(ey7J>nQE*+oSqm)8}?rU%DM"
    b"9yny@L7!&ljVCMTnew|4`|m{lc%Xe9iuFpAleD&u1mEJW`MHh;sM*XoVXe0A(oFYvW%Z=+CFeLy@iai5(2707MH@7L>}8v+007C1"
    b"ug8>T%Z7aZ+=j19z4C6X&-!~r>utCKLy*SQ;aFZ~=AelcP;tx&6I>E^sEse!dZu7kjiIq2lG`{*%dkYcw1>OF#}uGp8-(#Q4GvZv"
    b"GaS@Wc}-`PL+*)=F+QpAgth!M)^%$yBj-SCWTsY_dbBS`jw=4nn>k!|`ize^AvW9fMB4BeDmF|H2&lG#Mvx_z`>TiVE)5!Y<z%!k"
    b"1dk<BWF}<D;K%`5;n{|41M+CoonlRn+jYO@{W^#}2qY2ESM#75F^J0@q~dDHY*<4zM}mz%U%7KN=s@&c{V83lS`9lNhwEINC@SJ0"
    b"#vUNe^<@q+i?3<O*tJ$T4CXo=K$@d}){i7b3zO4iE>rQT*rg6FL(=bNO2y<sYlKbRY3v19>?v>gCcTnVRMa227jFo+H99kLKoqsV"
    b"rhzjZp`cJ1wLX4zA#!t0fiGOjj?snnrFaiF*h~pr!JUt9mx<8X^4*8Gcas4U8!9-m6+at+3-B%0Ow}g$7C-2CIo8rJA9g}@5%z&x"
    b"9yXsI`;T6a>M2&by$;Y>91F~gnbHNP-drRp_dL0S!e^gLN@1trFCW0FNu4Sjsq+`1$-N-Zb~pt;AEg>vKeT0q6ewN)uOX(RxL-Az"
    b"3%`x%Hz8$+OgWKe$%Ltp9Nh;GDjeZj$WZ!Co327ItdLFV*i3Y?A#0*gZ(5N0CY-)Yrshs^m5=khW`@Q+v4+BvoV2{lXG<jGC7B#!"
    b"%<XpkNC$p03^bM#bG<TX@gtZPTt&??%~S{zE9}v}Ie_UCqRde-wd)!l73RLQ*fN!gqn{}Rh>8B3z`~-Ut5jHFwehs_fQ)cZnSj3w"
    b"j<X=7YVJ%s5N{g+9|<@c;-YehbugTqgFF`3O!B6EUcxj#j2-%lzfW#@RBWN6rj(r%4!%&-VgSdMR2Kw6e^&v_>6Hs7_XG&fb;*F8"
    b"ue5Xb9#|(m?gh!?S>LavPEM?BsJXWE`s~EMO)2JeImLCx+bh!BBX-&a<oXu$Ez1kG&@=t>yc5U%;kmZvx2~*zz4~}%O~+3J{qk0Z"
    b"o>}m(e<eX>ORnPS!Kan{qcrb^TyfEv;M&;Z6H!#L7KXU3G%Y!UL*-nX_-e;es(dNZKQ=l7Cyp_g+SDh>T18ffX1Z8t?o_u#_Bn$T"
    b"@kEEUTF%^Jacy;x$##km;W@D;A;82Bng04;|Du~7iS~kTod6B9vQyGVBH+>lTMZei?D|GIe-$s<ftNdb&aA~86=PYCIn44)%rEG="
    b"r}aw6df3U{=htGcZEVY~Hz&B_*d^%HP60@sfTJPg_2J|T3JMJJL0xP&(Gh8p7W%^VBb6Ovu_vZ925Okw1->%8aW*v49OOFTc!rDp"
    b"a;?q<ImXc(!LL3Jw62xC?ff8zwBe|={9M;O`}Jr4y8ezfB(n@p>(Sj7xOaN8=XyNk)~QOIO%$!vs9lGoDtc2JZYBf62MP}e_SEU?"
    b"$sL7YolBf38lWJK=B9U#X?ztaF;NmbJG7lx@LyGMB?yx=6CQ-pJm6c6MQB=9d62$yrhYoe00GJzo=zrh1OG7n2u_~P)TtV~`mLh|"
    b"v2|UHemxi+f6$Jm8D{HUWA*+2NdGi>_qYF8X#{wu1)gnIX0d?&RjIAGlIE5pnzFb(0(7MCT55H`Ga?smINKn$3x+wvVhdMmiO5?^"
    b"=S9zw?>;&8U%t|aNQnIK^N&VLGND?Yfm`PQmUjbbFlTabqOx<xb*bS)b@3;WNH0;f2pXsXKsouSkP2E(%J5QnV%TCr!lKuHj%zqC"
    b"PI@usYvz4qJ3S=5`HpSOKo?Y1^kI-u{q1|PQ8W%J?JD!%6}~~OH${;NfHYk80rntf#9G@S03U(dXiz)ruH41<n~%-%6tpA#Yeu8B"
    b"SaP{S+EiJX(z;~T$m|-tq{@0Kf7XdTby^v<$T(Sf3M)7&w%2*~Cb)_DX9(sL-@URbz>;5_5A;M`Vbss!Gl>&))ueSvpOs+J^tbe@"
    b"<JGxLXBimGP(Ixac|Hcsj?#~OKJ#yAzD4AW(}Flb(P?;brf)bmBsyreM9CRsS#l$QO&S6$QW@N@^E7C54pq!tYL}8($)Ds~!t$e7"
    b"5`9)wU-ei2sr!HZMfT{$Y~PalrAY3G-5h=kI216fqN(NIM4fK}k&N7ku>E()q7+=6v#l1X)VQ(>3kj9ZqA(ZB3uv!j{9YrZm(6Lu"
    b"IzN=giISSiVSWZ&le3{ny`UE(tC*|V2!F@xJMn00-wt~{zoeu&%fbp{0dVDj^cX}HBmm~)vH%gSjnQfQ;pIF1Eij$Qlz<6q#Uh@X"
    b"gC6iBM$A4X8t@qhrVLW<gb~zU!QUhH=mf(kkYi#{$>lDk=diuc1&m!AAM#7%M{g9N%x$F4zIc*8DXwA%1xVr(tfM7s-K3;M2xf3V"
    b"0ShL=zJSoIkD|aKwf}K*LBud(_x5Ks$1AA-IxD-<xks!(upfVFD`nVf({VGmMAO#dwE|^aVlTFv0>Je3Z);yRVxP!H)ceRi&u-eZ"
    b"DUwC)n5m~qswI~J{<HBBV>+)hYb8kzb`>IkGLAFumPcxNC#D)*PxJ;`a$EGHh0x1c(I70V!&V2gozoZ1fBt=zG&drF=rdv_GV852"
    b"0d}#D86SUC#0ErHR1JY=RG+q9q}`ibt{Uxj0rJW_q`|kwl=O0bylb?Th|~K&=t^r@efiJIu${ei_{_7hw4$!qj+u^FT=0=rhztU9"
    b"VMVdRUC;wUa_o1tGsPKOJF%8WBaD(}U6E$Ec`ziED_H9&nhHgKeIR7y^opkuKAb|<k2V6v&8eALwmwsQDhR^XJSvXOvxqe0+=zhF"
    b"7w76FZ6-95cyekir@OF&#eFhKxRsZw7>w-{chh#OBMFSF9dQ?U*x)<2c{y@PNn#|M*@2qsl84Z36a1E2z*eWrj=sAWs7;#qrAV3s"
    b"$T!_CH6`@Wa*mEEdW&a?Fpb%HvHWIZ3^XhvFStFS9ww6(8EDj?zSa<j{uC&xKLReEji8-%(M$BYS|N@X*=LTg3=2Q9Hh;yDI@dl^"
    b"y?V3PQYQ$kO4d`T*C+MD`){tp*GZ%{>(avSnjm{Ned@VsQy@P@fkrtji`qMjdAcrzBsb;jV?kO>SJ4@#K8z>mfo#YGF7{|f-k4PQ"
    b"$6a+gF@P=YXuRrEBs^BU>pEGWP6eel!)`P~pdp36{ar7PMsEYD5>FF#4vvXW$V@64LE|7&IlkPIv<p1~Ildcxf)h_-r}4<pvsXm`"
    b"!W=Uf5^{yc5FTYy`wi}VsD;_7l^nY*ybI;5t(s?@1<Lq@E;xsZ5Gu**Q%|mEx)zxqkx3kr_e_Ih8$Y)WJBUn-KpFdZ@f>~I_c4My"
    b"@&3!jzBa;853GNr7*-B7WQOVocwKlw7u>>xE-9e}xp5G>PcNjZYmZ)n%&F2I1UE5-x?R|bljP+q3WYW$77|B4Mo9PRuZOS>NjUo>"
    b"1<#T=I_Do~%k>AJ(*VPxboqJ1xHBms>H{%iB^Rd!z?6z7h5vQPG1p3iw5M#M#s|s6(MP;x9dvuHjzF)BobepvG<=xxve9+KJguh>"
    b"2=7Jv8f-<npe|Jd(|9}qx@BdQr<y9v)Kc-}(zJ_{V3B5Z7sY$I**mU$m!d!o(rDJMUxPLyIVsLhbQVv4ZS6j`{5G)R5`@0mC>iG5"
    b"iD@x3?wZvoj)h|{PU`C~mh5kp!MqK#8vUVd2LiiZ($hJNJE+uWK@i8ObRvk@DKZhVSyjq0_9MZyMYXHI4eTU}^|pAX!+!QG@D<<u"
    b"rXGBnJmOQ_?N*seiM1a@+f;`O?zbH$X<46M^&v}ojA}lqh$<5>VKPAg`$mN6qAa>-XN=M3_(0^8s6S#BU|~^Z7)puV@iUYiIfO}="
    b"K1%ZJ6eYqU14KW1-oYo$Qb;#dgPJJ~3&owg(>L1lja7E)W}Rryk?aKTsgz~UI-auS%f~o6HL#vbKfQh70X{%>w!s(<R*neG5a$?R"
    b"4rpB1bNKo}-<GRn7>`tgpLB9m+%G&Zv~{2<MfG2SgDFSpp%&c}+|lC<>H+{%QCorN_mqkHXj@_cdi{^X9RUwku6#S*rH?vrt~uR}"
    b"qBoW)y9(w`%JupCL+Vb_@w!rpu?61^C$RCyE}s=`>xUZnratsx7D1II^HKm6AP`E$<w+YqTHg7Y;3XM5Se*Ber=Q~IMwf)L%ZSdc"
    b"dY$f~tB<bO3ltK|?ij84WItRmu?>U|o4-W&)e`yhD+`A`btK<=&yWC`_OXi^@J+Yeq9F@f412G(`xV+vWBX5}S=<jb<UZ|e`5}O5"
    b"Wg^QmD!qfTqh{m7WG<X>%N#u{s<hb1sv&7Y4q_?Qqo9X&xG^HH=lc|C6DiTJ%Ny$B3uNby<0C^&S$)R(QipP4<s~rQuW9zq=$_8z"
    b"(l`dimcr7=0=`$PN4UC0X?Y^<6cMS$51l<*W%O!&G0O(XAJ6#IRHWJ9d<?&nSd-6itjlsV>z)Ecx&4(b69tskp6%J!ZyvrHnZ~W_"
    b"NbKse#*g6UCy0-RozBnnDk3YYxqP8E=JCNy`p>)fx4V#z5nwH;^+%~E>_N`$LqUabQ7uBN!-*R4|2wbJHtTC(u|q<Qekq<}m~G7Z"
    b"j$c$Y$D~GaP9gO1Pz-&Tq)GRv#wNfj5vFAPIDlo-2Iv<Mn0`H+{H*jwI|T3F<a2wU46Pv7#^bO9#b@(~iG^Zp`^cpto?V#fDgtOk"
    b"X_`Afd}@Pb8w%5&40a7u?5oex8OrJ6mQFZcXHTZpN@esM(nqba?B*>A1h>8}k60e5$W0^wYHFS5$|^eyCnYR1{GX3~3cB@71M8GI"
    b"JR@Ydpf>>+rJQGHu<epP!Xx~eo7_jZ>FPP>+p2i)Cq58N7vkFB?q@^$RsLB|HPY|*@^c-qfSkI4G5yhF^6=ZFA;GfL8G}cg{0b{`"
    b";^CjTC9%8Jg72p%@>NbWCDZ-z5wDlg4^JV+lw-X;yK5@qij`z`^6(M?SA`Z8RwJ}g%c3r_=$w6IKuw>hB`O;#)_kRMWn&AKK&C>s"
    b"+v%Z5bEbPB^+posknxFiZ-^GrsUmY3Hs-Zn0a9{u`p8~7lMr%M=^k0a$P%8rik6wg6)}qm(}XVP?R5X~yQG+x)fw#|k-Avu4I)f`"
    b"ZuflX2DfYCqP1i(kKP@WuGQjTcGJ#zR3p=a2p^grxmkDw4l&dcpdmL^<l97k8}UU`Ucq(&I3|1XYky@{{ax<z^v<KF)Bi{5E*>oH"
    b"D9B~#Q~GzskR(_FsCl>P#NsdoguxCqF<@@16OHvlD2tbN?W5#1dz533e|?Mix-eFTPrCcA4|4zzM^t}U>qw5lJR$)sCtWs&!C3K4"
    b"#D>wH)8~KKmtKb5j}JC>?7yDHOfKMLMn)IS-Opz<&K_P%Hw^0GTTjz3-H3a<qzf(yy)-C9s<2*KNmg7t5jYFI8tE$TPZuZk(kbF9"
    b"-{oX|HU6>J4?`C2>8p?Vx+_Qsv!ca>B2uCK#X001`j>Tnp)_B*kc(;FEhID?j{Jt9>T>qMc+<K^gezS!yCfg@f_{$D$}%4Kc{FE%"
    b"&wDK2?ib|3Sv!>q&Vgb8oMTaK{R)~`)WF{FTgzw2P@Or4Dcbo)2grcGWEF#)2<ur=n+Ea2&TgRpq%@|{d$Sq$PcAY`sEFMlHxV)0"
    b"H&7zuS%mm|G+_wGle?XBGn<fxqD2UDRcv&n>I#E_D6B3Zs&9d3rE2S*_M}t2bz=utbu1(>px22)x<_0j47*)QmP?CZG&56U06vh*"
    b"hCP~f*@{v7SXo=mWIUhGrFGAKo1?0pB(<e#_K9%1pMqwp4~aYnWDNc8OGmR2ftGOnt^`(hYm}%7(Q;uGr@M3eG+Ep0U$Qa?Zh!J^"
    b"z!7!RsUF~L^&kt{J+u>iwRo6|2BMU$n2a=uEMp~-B1aKN@Ik)iovqiXz!=d-9{+m+J=wpK^;2=$*+I$G+M}p&S>E?J!8NaOKX6|l"
    b"L)rA)iJHe|J(On+maDUsWNTq}bZZ;pcH7syUX`rng!Fty!+sH^ihS6GfLTJu24`po)#Sc`&K&EB5N}NE!i!X4OoJ~~3Sk$4ms1cT"
    b"BJQ)Mqgc2h2+mZWv)aOF*M*te-J)|FeTR5NuF#iovD+bobKUf4(mVQYmKY6fv@UpEmGf+m1><6*OlYJdt`Q*=sXxv1C>JYklZ|(V"
    b"!KbTl-p8t{(#!7lk;%g8YRW;5EdFbe)S9&)aX)c$eJ~}ZQ*ZTmWi2aXa*(=k>SNVU(0F%W#Ix3nd<yEw$k6Sztmw^9hR=Gkc#*Sv"
    b"{u2butm50822=-`u8NF|IVDprnnuWL_Rz~tUVeU1<ikaE_S2_yR{4pv%>Ikk`Zym!ZNgFu4JlqRJLktBC@(bX$=weKQ|&w$2dT+o"
    b"#R~n(G1*bPf;-3lMUG1~G4UAnp>8zbt6aeza?S+3(OfCWHANf(xY%mF5qL=$L8UYnc|1tXS-4QIH33;wMK4UAsQMl`>17A_NN4KJ"
    b"Ayq>1l~e86c;n>cE2^XtenQotPr<ui9d5$nbX0^_W}KdaH<n8I`PYvBcs|x|d%Gb<PG2ZhoR7arMYO9;skiMtI~6k!r>`{qbnN{g"
    b"syWjxa)y{oiM=N-eLR|6a3sebCcfa>cKWN;(9fY~a8UM92uRyQ>m{nc(Ngye=RV4QaEU3533c6luXWWoP*4_s4xLDK^qrS=72Gh-"
    b"2z{<NLqUnA{$vinvF*YoqPkT_WX2GuDZR(|gbaCI<M9<n6y)~T-Gl9>e)@-!;H$^&nFoJ7OQOn^+b8PF+S8Ns#cACknR`Z_Mxca6"
    b"A4V#DIw7$?%@pRM+_G!yw`67%mbsQ&PA~J#3zVYq-J!atnATCflzq+5p|?zhvL;<xBv=UM&H|aR*S+e+L9<3eI+;jowDUQ$j}9K!"
    b"KzwCSCi$b4QElx*QKLE@0oba^3ae~f@$VPe#}(hqN_~E~qB5q;TMtqQ3#I?{x9g}X-(m!>zf4)4b*L|>Axw}$m4`1(50h}p)~;qI"
    b"t_#PXk95jDQHdUwtvG0>i~f)P2-WrSDGnIP4e3HMULF>GT{)U_ta9ri_%e$;(elOI0)S)pn*x?%!H7c`fY!SzITK(AL~DYZj&08t"
    b"@^3o-pgP^phlh3YnnFz$zp+377+Av}8X_1Xj{|k5#)X#p48oko)`h_0*+1;>Id2)KN7@=U&mz@*^v7R|w8#i$F|W?|Tt~LW_q&!|"
    b"Pwo}Z@gl~YVZ6FFQudTLa=s!=F@At9Id`xvcQz)?!LQ+AAZNOTJ`JqsW5%_v?y7TA9b(d+hn3h!<UK2FWBPYc3gbF}M~t7Ylb?)V"
    b"I(#~?3X;jNS4(f{ds%v`1F~Z`6ZmWaLJZ3ZsQY$kri4^a4mWx;mD7XK96itH@Pkhe-1~Rt^g(&M^2McYhpm`}Yf>r-T?=JUh4r1O"
    b"9-tg+<MbsSQT6eq46eurFXF-m(Ti7b#-fHBeJ*`{eS%`xQ-RoT{kx)B4@*|U6F=GVk@>%mJNDJnRy92<H|X6>nqp67L{D=6NI6+("
    b"QIeuHFWS-Nr#kHIAFh-|iHz2h)DIG3L`8T^RS-E3dPq1Yr!*i6vV63Cbb$fU?%z#pq;j&x8z<|HNe?@qqCz@4M1iaG#<wKoFh1$r"
    b"`58Yj`C;D8_>sx@uEvf5_w!1Uv@fdauD`ei8rg@q%7oWy>qENEa79pZc8|B+=A2h;3PF38kQ#JOsoTn~PZovuiLj1#xsHpam0!DX"
    b"mjaoZ<{p)?gn@n5;$2l=dSj2-lT`u5&b9l(#*H1`<4IL*(B{u?l^_(6;=lpU*sg5qe#r3h1nvYC9FaN2s)pUV;LBjSW@2JOg36|J"
    b"WN*s2lyodS`(ypd-S7ZxW`{pBWJt0nAsfb`_t#b$kg1C2(k%A2fa_KtY*X)x<HCc!VTG8Y)x+(;>+To~Gi`r?@Bx9uU-{_FwT#RD"
    b"vWk=`ZSEn@nK15Dm&`c+_}~X9BISP?bGnM@7@vM=2C<uVp!tQnjM2KAb!<HT-oB>i=2Ma|uky+pPN+ta(Z@-se>U9b+T7?IQ+xzq"
    b"IymlgXfE&h4Q>5s?Y=&&c$)mr#i1Ll1&Gf3^1jovoxBTYq$s4UV2V6WMy|RmwbgAC`@XDt9v&&~7?n()=lbMAFMqY~!2)QBulKm}"
    b"*gXc0xmgal?pK@9;5z0!GZpVXt-<sMxvaoBXBwjhuH=JqprPkIen6Tk+=PwQQR@3*kHx;4<A$vCyk7ftWG;z09)@b=D#lOo%xFuL"
    b"n^0W+a-n!!b7QA=U^#pEU>2zxWZE6bsm|y%+0*Sq;Z;uMyf3SdTPv>7zVlKHLMXl@!%ovA{PeN$(##TArZ&rGr-MkxJUl5~9;v{o"
    b"WKG<}m-R{rid0#=cw&G(j_Zt&M5!*`*b^xgbx)w1ef-Z0S;udf)xM&;ORb=Rk-|!k2IplBH)vb`H$|Bje7N1u_D~OB8;>uT>pwT^"
    b"o$EF>Wp!UA@cHBSatNhpwSJL{yUnAgd4O@jFUxOnb4C3-_0Gc7c*Ho)cHt(D%aRlN+QlEiM{;A*3U`s_GKzobFPst~q&PhEbRe{B"
    b"`?Raq3nbI-h^ZTnR5no&YS(L;6~?BzY!gm?>1c5!$Jxy=@I{%@=%d_Wn$He2A0eL>qmvE}Xef0Dw(&$xKb=x{IcP6ZbM(+EX7jLY"
    b"*sV_d(FqRtQbktWQfDN3!2IN7+!ZteVU!!auky12y-TGlc_q|hsn*A7A088jIUjjosR+?yq7(Ju;d90=X|m(^vCJuIn-q9K)=KN<"
    b"C}lo}FOu@*bvJ>h$wFbb)4UpR5laf@9W@ae;irfD{0to)xgI}%jnguTsaWW0Q28p`3ULFz@QW!onXE&TVddCpIyw7JR~tCc$geEm"
    b"y~waopAUJ!+#vcZF{<iawFA-{0_<*~A)y!X@5{T;#TgA&Rq4^<)P>Z6VV&k&7H$uVg^0W*Fxe7BK7*-WJRHEPkah<ZL3j8{V<3Jf"
    b"M*f+CHx&hsg;S=qLqXp(M73Y(nZr!(W_2SO<L15EY>n~gwf&c1)hzV%hunBebL-NH7hA)9pDjes4Tbet-CjhgIPrYHq@R`=Kh9?D"
    b"l(zK*Uz19><j$07|Fk}wq&<}{Pr8vX+&a*w8PRGNQnZDdT&e4!v<!u}$Rznr*L3p8I6aVBe{WD*?VJcPIV5s}s^+pw9(-@(BXI%L"
    b"WNh5Rgx?3xMtP993F_)WIH*jM!Qc$z%TtD-Y2$a`qK*lv4O*YT)mw)o;3mJ8mD;0^0wu`N;tN?p$08F(AT!tG|4IMx4iOw3mo7r*"
    b"SGtfEn2bBK3&G*^$tK??AFl2a!5=E56%6AkVSe0aRXu!qA5X)Tk#RLdW!24}CMI^I+l02m9n_&f%Uy1IAs8}G>EVFZ)<%3NGC_eW"
    b"&gdm|V{*lZ%E0Y-0NDLhe|?vBDsO+SWVn-|>I`S#?^+d-JPwo`ejY!GuPuAFoAMYt;+Uo|rVcYHN^4|o>gwrkF1cW}+B)*ltcoqG"
    b"xUSrd%?mA80)Yc!M#;1@JhoLA*{Q!b6vjk9RKb@I+P5(veM7BEl!X)Ih>4dhoz-IFq>w~znxbz+u38P~PKw;=BLE4)Q<uAjyK?g5"
    b"rYV8U&>0F(G0F1OF+m<Ai%miAPPRS?vL(O3^c1kHaBnOrW>A<h$6bm~K0{)vx!tOJAGw8M<_VzrOAf}*KH2~)O275*VNrVK*1xAk"
    b"F*COQJuV8LzV&Z;QR^!7e+!J#d;Vth7s0<_^nU65H;vw_o&N`;_ku#+G_t>s6!Hh7`1c^H{%G`W9sakC4DSSrylwPOqR87u?~?2P"
    b"vr+szxFdfy`m?D2yNnEfB9FYw=ufDscNx8{{r_&G__rV??>1unkz(>5qd#B--fQ#+j>-Fs-UJD}-zfeKlF2Kh4Kd+11cloW@ohuM"
    b"w+%7hHUxd!5cO?C*tZRF-!=q(+YtF}L+G~+vEMcXf7=lKZ9{0c4YA!e1b5pI-EBj7w+->#HUxOv5aDfO__hu4+x}+mO#gdO)vpA%"
    b"4I$h%#BkdXplw5hwhbZLHpE}s5P<EyQ&5KI`;6X$SKAO@Z9{;y4H4Ehgjm}UV{K!QwRd)M&$o;=gkswei)}+Nw!fTRGCcp5aP>Qm"
    b"Z9_b^znVDSHu`JY+WXVJ=evylg2}caDBJroIVAmkM(@M2ZHUXZA?VtMsB0TTs%?m=wjrq6hNx;A!m4eEnYJNl+WWJn=bw%2?^=cI"
    b"{%bVW>sMy?U$U`&=?1(15{~s2U2Q{nwRa~(&%ZW$Cp_()9qLc?v<>0YHpD%%{Y6=}_3vO?`1E%e{Uwgf_7~;GdyM{AZoJRv59|M}"
    b"8z64Ifg5}Oc=6o)x6Cbk`rAf-M<uhpf62P}ok*>>m%i`iZoRn{{R=qPyU1j=_pU?!4!x!Ke7Dh`*CFo)biKXkc^}2=&FTCtwAOpF"
    b";amKzcW1-5KvnPVDQ_9QtCV=B(c8=R_Zz)|O5Xeqc-EiigLfFk|G5R;Vf0o)e4o)DFp+;@^m~Td{a)(VALD+H(eHn6_ola*?r+Oj"
    b"{#I@%s_S1S_eGW}mj=O2$0?YyJ%Jx5msGU|)$Hu<l48paE-DW9y~TCM8sA-TSlOuB@sG&L><h%@529nZ=Aas9NuzRT4)COKGF8us"
    b"DjOb8-Xe0w69z~*9!i%w1dBMGQa|Qg(_R##V}?ps){<{c!E^St^i2ycmUi~Hu`#Wu;RZUEt8dWJ`MYPU4fOFSZAOSBtkb)8+PFz6"
    b"mP{pS8!|s7d6k=kgvj1Q*c3ch*~#hV28uuCL*|f%TibpmYh%|>Wh2VhgKhYes^_bf>znC9RkUu+UVE;_Y1e-e_o{$_a;W1`+3fM~"
    b"U|rFx|D26&?~2niSN)s))>@{W*&ER-+QMi}5C!FylpjqujO7r)EW-YBz`S$kT+Y7IGf@}{UY|alG`q>n<^>*7m>au|9U#(CHkS?~"
    b"&7Bp(un*KZ$72>^+*?x5glRWJ17Uk=QK@oVFjW?%>w^E_GF}G9wx5FbK_8#6Z+}+V{}P$F*%1Wic*+}4EBukvxjRcydL-|M6jUua"
    b";C2ySF=QXYO9m@7o7Z(5eY?%9sa;^HPxtx_m_&GUtUG^Q>*#olQtU1Eq<L>{@03i9cKKcq=GUVq%t#2uesN#bHlbXf(lwvoaDt&T"
    b"kroy<$Am=!yGH^hp_r}@YWYk2BL~we-6lGxmb$d`NYf}99j{^OHXG}U3E2iqJ*#R8rWhF`4&W?Qf4!P4RO6P_wns_nKJ<w6P3?Wo"
    b"^kI3J)Hl|gidOcM#}#^t++C=|<W%+vYNzXv>E4jeUtgh@>*9XD=20Z?_arKQU4c~F-@A85{jE;10XVXQa)XWdO=at}HHdKN$i%3z"
    b"p)kw)gZWWTFS3U(txe6?^rxM&?!^SwTU!lleYJ1$w6%IrbzvX(CzxIB69A5}-)IU?X|4uf#MMG1qQv(|z?OAi16oNutI7^z>8Ike"
    b"f1e3F={^}@ztvCcVj<3dyaG$ntBDEuTa{I0M-FI9e(~|!11(~9hS7hCt8)`2EfxCpt*Q(18s}6Ge0=I~ki!S`d4P<o4o%lpekGZ$"
    b"Yu40lX&i0%+l@ZR2B`AC)@*;X)wfoUrO|C;s+8Jz&Q8g)ldv1k&lPtuhn^QCv|XY2t_*++wu{qV{5@O#x3cXeUALY?yWz=eKmC*b"
    b"@2>^IU+>ue(JCbQ)lVDW$J_qPJ^S=Gt=40E{fnIURDplBYyY~up@4wEwGPp}t_&&TD@U04d5RLg{fG7IT~`;Lrg_#)Z~2=|zc&iO"
    b"H>^NIzggtGrA_nxZ9mAntzw<uvAyrP*1zoQRt@p}BjYeul`a0Xfr=kd<Mg?4+OBj@dRV7tdc<E*=ig*`D?9(RY;AmNgT?bN$n$Sj"
    b"mU?vym=B)!oH{JfU&%O=-?$bdvE0!0zo=|0GWA8W=tCq_v*|B(|K2P>i|n>vu5J7`s{uV;tH!;$zO~N`&-eMVzq!lu4y)@vf7Ia-"
    b"|5oz;xx-M_W*0jyjfp5wBTDg`p!p@J5LiqWXa(W(1QMt3a~b~PQOt9%l}NaPZWkgw`k+0&oAW_5jrFBe<&+%ztg6~wJ?~EQ%@qkl"
    b"r@=$n`0E)(nw~l4;O10bbHv`VT3)(D$i$;s5W=pnL)VgcEkeMAYv=AHQ>F>GVzzL6TH!)BR`Xb{AGik5(e=W5TFyqM$6nj=a~DK;"
    b"(0KHI?aGcVd~F;F=t6%8*lr*CX%H?xX^^Rg#_NgX>4U!E68+-2`(YPATM*HegEI`+0b2OP(f#*Lg*^Y^Xi;Gn&*A?~<DWkM3=q^0"
    b"n-1TyuE9}Re2i9Aj20@%Bf0D1&lVz9u+Lv8zu<dGngJN!qTRgSb8IhDrvT2Z5aBL86QrlC!kKu?+CbuihR9TV!M01!)-q<N9;nUh"
    b"UCWVhC7h?s6DpmA)PY6|S~vm6ZbOU}y|}czWt>^rf=SOcJc)nM+c9lx-ww<^HI;pmgTzl{?ffAbG*FP1zpy34SJ1}R68>>({7M$v"
    b"h|e%(*Q@BV$4s1WbL|P9A^VQgbNb^gP(}jz$zds+&%0^2g$tbvy`N>>yBsDcvefz=x{F^nI;{+x+Qb6_Q`yXG4B&L63vhcAOGs_="
    b"e(ZJV$UL?k`ERT0x#`q%ROBXIHW-oPqYz~8lnIJyx+rF>&g5=%<0*^z6HI*Dp(BrdA79#RthOg~M$R49x+(v|d!`vw<ciT5wRgk9"
    b"^{A>lt(gVK_1g-)H^c2#5>3V(B<_)-3uWAnNHsf3-)x1fAAVNt7B71h{8aL6J?D_tQq#kzH;0BD^2<=8?F>G*?cDB7wJ=98gEJiE"
    b"%=O_lvZgwM2=^nUxnpIstpNm|y50itGOdUFdUqV0`g_O6(tk@l8J;vJuUEc|MGa#pKukcEN=ASKjeI2fK6ex*H0~4XgQf`M$B(Rj"
    b"@T_DLzZ(dAr5<jU21WJ176D#+DB;QWp*nBz^30{5E|IoS##br<!-u^d$Oz7<#u|Qb{=T|N(ma<ro-Gqig&zxX%`LdInIivnseauf"
    b"R+cpPi?0vu%_r9fW6vvJYvWODe^0Tj#Ob@pYir5hHWvPR9^Ja>)v5f<(NnrCiLUgQ^}CLVfA#$TGj=V0Nnh_@ExTy}6_RBpXtYoP"
    b"5i3Lk47{OjD^t8JR6w+}6kFe|??jgtBB0XpuC*;i5=<aPa{+Qu`lboqR-rY)w5@NoegA?V)>>_A+Yc0Y;qjd3oX`23=Q+>wyx(Wp"
    b"qE`^-6|yz|57*~gFU8;KQQzN{dhYW+ZS^YZ{m<UdjNg?~;eM5E_B}oiDbnohB%+cM+^Zn~B!u}}T#QbQoJ2mRBV+21lOmb8I-~19"
    b"cu9XfN_wnT1q=)r<X==sGDCsxy((my10`NSUsm|G8+`H6lMU0gkKBl<@UUD((N2&4{D{lJ_AyV%3}<khajwZk+>to?MR1dNFMX@q"
    b"-}*q`x=>bDlRvKI>_0@B-|xHpW2o6>#s0FdXb#7_zpr*2MyJ+TdHz*hzmCXTuMH2?OCrz93A)xH#f>VzyKy1w!gpo$2p;%_>ne`r"
    b"-735JqqxKMuYIcTgqz>f;>r!V(t|g$`@QuOy>nHRIV599Ro9lwuV@lT#&YNO{{f?hXn&%n{lGd)^xG_mJg@L*K*BB8jE&!%za1!<"
    b")8yS-?e3QRn%qDwS~)8L>s-cJ4y*uROve4#l0>3qZ*YD;^^05C2sO^$+yKrs(osfwoG~vhM0gTM)m-j-SvYsw*ZoGmoc*0koEIca"
    b"XA8|F^@J}~dDe{gAGtGd1XT3UyS)Yuu0JE@!D|?cZ(4M34h0B)J*fe?!aGloe@rJC0pmtR!<5ubK(J?#Z(<eA!JbmzRtZuo{P6ik"
    b">|76u@2kb+VFZ^9@>%Yyy0QR3$q}Jrp0^OvszOQ@oa)6#peE(9NwmhO*{rFxZm*a-qGf|ev@83V6?IL~Bro{1uYc-)eS^_voPw>C"
    b"l6pZ<W#Tf#-Kbd3wK`UnVz<CpN|LgwC>o#oDU`7S-+!>km6D$ujM18b=-vg&<%Uqe-CINfY8CvESC}CUoK!Yr?BzFCx+KeA!QLhB"
    b"tb)Ii>Z?gL&MWqx*#_sRW|R~cr*MkRQ6U`jp8QmExO0QdST>@!SjpG1eCf<Lw{SOKxM5g17e?~J0m^}0cp0{OnUrLif=<iSK9ax$"
    b"y8m{CIWODT@6y_o8{a?&7fUSNmuO`<LpL=w0bgZ|9U}Gd#$ZwEO()2Ls)KHM!-MK3okZkzHxzi5sm;CCV<po#y|HXnGqgN>>ByS%"
    b"C5&1(;z3SNM76=ZM^R%z3_ADSxz*Mv21mVD$&%av%JaTaM@;<e7U{(lm$4y$Ucm}^2{%i7vGkmNA9ox_G~OiMkEr_Sz;xqT7Z~b7"
    b"F@J$y+pLfp8BB8h@;6gWte_K}qW+PNEVFwkzcZXY>h^v&@_cMQY5d5JGrm3__@wW0bs53P9o!2ncR3~<J&hX>nh0QAZ}sS6(Y|FJ"
    b"Zj$;iu<q-~qpo>MnT6X@Cl-t(u^epiKGCAFH0_!5rudjN&JtT7tt8Xqx9%M3--Uc#5ci^NIVE`FOhy^jV;ACz`qK4@bPG<{o*Q4+"
    b"edJF4!xo?g>+%j8B>A`h$G*FrdDr>(muvYe7h$cKOj3Cn5rCIS-+9;S%%H2R_>cU4N_NkJCVOFy$7mFf8$8|q;7)#jNY{nhJnG;I"
    b"v<?KjrY&@6xH&W2snLE^`}0`D*(73b4%7&RySe;5|K=MfXxs`(!-KiGw?|T_1PTk^IitH7mlgl|cq7{NgN-g;5)-{NG`EWwlhtih"
    b"<OXh%f4QmT=C|GzcNaVpSNAI_ryuRFb}I}5a8kUy4{fXbF1^<^1f<`OESB(toy!&+@YP3y|LGITqyOjjH!kzHk=A#{{)Z<ke?`C5"
    b"Ag_5iUzef_puJQ@fc4p^5LYHqduDU5w*|F!WBF%uuJ?fwHPj;Ae_W*AE5r#9&?cIdg%V_vjJJ?QEYf4AE%6EqC31eF{M^+D(2km|"
    b"!&TzvUhUzahs+zdrIWfKULKJX7YS=nIFNf&T?wv+xj8kirB#^J97-zdInVN#oa>$lzI;BWdidnSTc|)Z(>?O6D=57NIJ(%C8$3ku"
    b"Rh@I6o+BtH^SfHblp;cYp?hfB<*)q<TV14m33K2Txp)&4utYP(BGo8%8(9Yge3DV^)byxNbWcBbMaIt!fFbfFMZwI)Vrced;nUqu"
    b"O2Ad1jn2hqX=j;$QfKY<bc=l5M@JORN&riE0Y=tgRyNT%h|;s<K1>p<{j2Gx|8kY~&B03eRDg3NDD!Gj0Lx>m13BFKV@@^+Cb))V"
    b"vvVh-|K*yj2Y`SyAUCv^7ffGkejr??6OFML=g4I&Y%wZA#)m}gU)-e9&dx+?2Z=12A%O>vj8Pesmi6Nn{<dU6404{3#s5kd{kbc("
    b"I`RGuW;QcAt4m;Rz7|>yZbP^Zu=`Az9Sz8FdG8wbgq-6-;)y!#O`}UTN9PUD!dX&3G3fg=k8>FZS&1k=0(J-aj(L&b`oIeW0&*3{"
    b"<`sQ$1)`Y)_Nb>HP>r{A^_!xe1It@+SY>}^huc^MOAT(J!V1y7r_1zvB$#4rtS&Aeav27C)Fb>ZJkbX=^0`Yi_~AGLF+ycnSSY#Z"
    b"+M-geKBXrtA#0_B$gE~Q6WtfNIO<l>O1;_aoQE33z-fn=>emccOmi$pM;++99&%q54vAwv@^CTch)b&GG%L(cdmVw&V8Im+B@Ays"
    b"q>?mvBk?#1i#H_ux_BeSC4yK^D#tT*gcWr<9{&XMQ`TlNjK`ic2mSDIqOYPzHRR%L3C+Eq&{ye6!W8-lBLm2NiTVbyoXzhFzo_<2"
    b"ygZZpau35rX#=MgV)}DY7|0MVH$6(qYQb~yW2H>97kTn#`6L5Bn4RtdgVc-^J1@781(qMHC{czm`zGo<yxOI~jWcs;H>)Ge`1<p%"
    b"uQ)~^gKFnYlpYD)L?glGQIl+n@g>s20vNlAmWJswpSdn7G$KaxIFuL-OO^<@^BZFHf&28WBt0o`*qyZ0mjPxDZFMnVWuk&Ial0@H"
    b"l6)Y)U?%FT33wc&&IoNwMhO&H%&4&c@HZ|Gyb=MM=E3tF^Xj$DJC_(U3W!we*RHU1AYp6;@;oNX_uOZ$3~dVs?^RP<dXL|VP)S1B"
    b"WCxpmVgDV;=HxSg(jex<VJy7BH95OD2fGVYSdvQHImNHghUW&tCyDxP?f6`#6#d_2fUxZ6Uvqp`*qIhq$hPKFX<_o#ZKfqx=hB2X"
    b"Y)s?TZCLGf>h(xS20I{$U@0%Shvw8n(xWqAp7U-*S{g9r(+$&SKXWZZ=oFq|I2gMlrmycoh-y#Ib-fR`;5h9^Bxw%)Vp*-f8`|e8"
    b"ON9r)%YvMCOvoS(d~6-V6r>>Ma(j9EKuXK^XD&=XTI*|bLpmrl;I6^EG;+=UijQh9dBm8)hXf+NAOpaQeo9yy;*r16<cdt)#LO;S"
    b"Qq<P>EZkL;?~LGki@$IBLXdIp<FlIuq(0>@H^Vbs|2YT+b9JuwmLAB7lVxR?dGO#`6Hy&t+$ul})EU&7M%(^AR*QwdQ1q4SKkx|}"
    b"e;*iX{;kxjKcik3(mQQwsOul&UVqd@Zz55CAPxcmTjAnznpbt3ITHR3mD6}-;DN8snxRbBP5<)UYu&N3IsBvk(Eqjzcz=s4`=?h{"
    b"`L7ygt&2;L&UW88EG#Z|jz$UT^sP8!63N0YpLdFt6j!BK*&lxLk;~XZGdGA?O=^$WO~!9MrKkj~EukbsS@Ii~GfKZs@V7<wb=A2d"
    b"4+7Imf(Q-8J(QFzKiWNHRW}3uolIyzinF9hP^H*F0ljpK`;`#s)#LS{21xw4Q_VU*1pD`_9BuT;=dR-7lyG~~oW^Wb0<+G}^AG}@"
    b"CW9g)DQ|CmX=v^>?5$Gyz@1j@ytA%gjKAJy14|LT^R$-Tg3Wj?(8yOj<6cKj=j%QxaP<yPq*86_*txl!d9T)tv8HmEpnGJ&N5+mh"
    b"FZgE5WqkF$FJUfxvZ^B-4}pXsq9TBjkwxkj0TMh-J5I?Hqr%O;;V;Tx0;g8u9nSH3EBz~T0Vy6TUon5XkSiPbPd;;v(x;YH6hn96"
    b"A9C-3t-E-Ojy>%Gk&c$zd1u$FV6oa3`KJvESGYuDCa3DV*;S6wrToL&IPl01u9t3`CWl{zzbx2EcIbAwx;jUKPcXp_*%m5rqNx1C"
    b"Opg2*Tou*6``~5j!y`CMK?IZa{pW6=Lxi%HXzqe2H`pw04TY*YwLZO%)OKYK=#=Epf4{Bg6;A11+c|T>V%@vaKU1^~w_*jp8=$YG"
    b"zwpkyU*Yb2udn%4G;nlf3UVE<=KhMECR#an%Q^4iE3-c{UgqnvVp%n@VgTXc){0^scs?JxO=9|VJv>)ox#eTxD~!`KFy((nUE@Sf"
    b"k%WAlWZnjzw~48}bNNoee16D83Yc}rZ#fMe#`u@-$hFe)Z?itz^p2m|#iaz{oXQu9bq42K*@=y&%>vbIl41bvhZJ~V1s+o*(6fs>"
    b"-8u(tZyym}j31F=rSls4un8=&bY)5o?*8mEx9s3L0VFKAt}zYcSg=%sD-Uk5d#4E=_Qifh;m#YOqe%WfyKAX~TV}1BUJz<V%UYh;"
    b"B6?4^WPaa~DaI@6Iv~-aJSM;EV;5H<<a%J*5&;8=8Of79p)%sTl(a5tSVj+`b#V6?z__5eF=N10c%$k9J*i(=x8NMqCjeHyeBKu4"
    b"+a7U6rO73YmwK+zdrYl%NiaBfR>g?oi<QoCyFd3V?h_N8ZE9=2MV7MY_8oG{R`^#xx{R#oVhpORq>#-lo1R$N$G{g~F=;E1?5#7A"
    b"{f|0aT-@?glI6YHMo&2gLQ-i07nQarTP+bBg+8vk=*7{xf@i1TB!XM=Ce)Imqf-T5VTg$ax>uum9tX>=6B<zf0km?;C;jTZ;frsq"
    b"+EKCNZIn6w&8&gzU!}shyz)<Q&E_((xJ>M@)LE%Yq)4$+Y)-vfL`Rxf8LQq2N&mXg{Vqz5dX2w$PvClGMo@lh(a7@6_^VRC_rm;j"
    b"sds%ME2TE!rK9zH!^!r%jt9nL^9u?~%FuL@u{BI^`#<#R?pxIrKM8$Yqk2*16B{9T$#$>&?hsP%cAJdPZjGVU+p_Zsk8y%yi=Ui="
    b"xF~~z$T(&h1|si;K$vA>j6!gct3Z;a;H9GC13lcqNb#{fE;3Uvx7WH*eWJtYT&9<x7;gc1w?Hw&+EkrK?81464@8xG@4P$aj3;A="
    b"_Byk3z?z-f=y{<2Rmfl^R-cjKn}yRjrH7aCtHL<YLpB2)>YPI8&`v)|rJm2Cnb8|yRq^vd{aG)6c57XHMMCYo(!UaHwqk!%GwAi{"
    b"zFEGXI_uI_gXeJ%6T%OMP-+)%>*EKEIx#vhSt#4aT|Iayp4OCMKY!dU;iAL-<h~MCV4i1$g%Fk&6u_d*D*Dm}cCa2)^GzH1RB(N*"
    b"3-bELc>{pf2`u3+u&k{&Z#--`S5qaj1KTV(_L=RnJzLbpSKQ)^#l^**pzMotoy@S1P{0iX;yB_2h#&exk~Bm$*)JUY@>q;(+=J#i"
    b"hf%}5cd_}2LFZgJ(Y9tcl_Of+5P+Y}@iVMOd*1rgMI+Igj-{sNZVL$x<1SK)ZyOH@=7~!5=UT+@l`j%EuX((=sL|y$ANQPnK~(pK"
    b"UT$U0q+(SM<Bb10la5Q<nDm)zAv@MNO>fLkj1el)p}vw6VCf;sNOj~%<xSL~E0Vf{V2)+f4G-g_u_f0-VymrcW6CfkXX?Jv3)EJe"
    b"y>ti7j_-@gu8Q!Ta)}D#l$K71LOGrXtEq-0h@-ZKYb#ZqVjr;QxzFw<n3Pk4IM=2?QV0ptZ$ut?n3d6<V-3`fHrBSbT&z9*ZHBd&"
    b"bvF@rzhj3R=443~*O9=hNiWf-^x{s?S?b$i@CH9i)~)6ft!Y|5ehbd(`Tz(a&PM__#(=#N!TxyfjSvZl-SjxXG2`4DWnj);=)L-B"
    b"f!n)xhviR+BymR8N{Wb!(ttp3<CeCxO^lr^=>@9*ybu%{h4Dw})H^z#Z+$R1F!AMiS2$?bc3Qd#<^@BIBf!$Ew3zfVhcT-V9{+f8"
    b"^bz2h(7`>dapOI_k?PN(1BPu)d50Es{`g2<t_e|0G?Byn>Lq<ejUB@!TU~Yf?HeIAtfr_c3}i60TLhCOz|6(?$0M7EZO6j?)4ZlK"
    b"(2?i*o&=ZCmUrBYuvgLpw`)Qmkkn)l+^Il1BoGLyj15Vo3VoBS#wrr)jpN65Z?wA=mz9(NfXGTu$aW4O5Wqnc18Botz`!I0ImFFa"
    b"@U!rL?O%WAra2KTO21cHI@lR=F}KBL(P@Lkiw1Bcm-x8Tp1{Kk)M*N&OKUxJmwz^*R{bEW7i<FX>`!7v9MAqKfY#nDOk87Z01Y3m"
    b"bJ4MxY!W660i{(>piyGXb{GsMvx{gzpyuqVrO2666W`mny2W{qE^vB<D|Rh&T75IbU+<jTrVwggcb(%2|6%X9r_ja>7cI8}J-?w@"
    b"V1Shlm38k=7&nk|gUdqg4~`81a<BN=a@Q$0iPw=!sd-}s;EDROaspl-b8#*X{*_x|Z+-29zH^aqF<m~GmhmDEQ%WrcQXaJBu@1n`"
    b"TJ=rPJK|es$_{SgC5(9x=Z}bMLU51i3CM#tkS1jM&9f8zNsSLMut$47%*6O9`mE?W`Hd~s`P#Lg3n-MHpwtDC(4a({NHSbd=e%X~"
    b"Br1~IzEd{4D*Jocws29n49oXosEP~u4G{w2Ppo_q^B(S#_%pRJyk&_}aBLn=gE>4bNik>k_n0)41U7||FV(f|ANTW@%ZhQWMP1_-"
    b"%@8yz!y@Ld4^t;cZ|aSZ0A>qXch=PEcM38ly$80Q_{7v@DPj5hMWHl^V~=%r4G9u2ss4<1cE6Go(k;_(s|$U8tcF6H%FZTSk%i#0"
    b"mN&PJT*F7x6NwNVZ8l)YNWW;ccra!3dD~EFT)Lcmw>!&lj<88@LO+I89W#{>7o*B-BiNC?XFhrG;i;1SyhihcQ4&K`5mafU;zIU5"
    b"TQp4++ty=Grf8NF^hWUnL}}b@LE2!4^q!I2EmiDb(AImK%lH$;*xu+?g1J{)aoA{omY*TGIo+}QyOF-)AvYA+hxh5xbl|2S!h%4W"
    b"XgOtz9#Kbe*nT3Sm1P^qJBKfCXMTJAIkIPqM|L<?4TgdB82qH)_1!N$i%PiShhEm*rKklzEH-d^Ellz4i{d6c3<B~?4Hx&=*s|`#"
    b"@W{cSQa`44Qc?sA8h#vZ1J=*1Z>s=D_bH>)wqf|ZAFV7^swb)|gLxIVRpCoAAz#3wy4QUV2$4>&%En!e*iZ)ZC(XJqTJ}dz(!jv^"
    b";UO{<20AjW6!^qmJ&Px{AVR(NUa0~n`x%*yp}rZU`5t7E8daiTT%ur0?h{)F!;6yQt%o#0;w~W&M&?sP+SS8McMW`co7Pf$LR!Sr"
    b"<A{cA5_Le9g~uz2$)VtRO|V`;6sU=!JY@1x989bj5*X1WB@1FaA`Y$IWVY$dGAmw@JFv(nJUNAjBz9?vsDWkm0oPS#7S%|TVWS8K"
    b"Bz9u!Z3u2QIA$$UM28w3@OHY7$wsu~!CS#tTDH}%(NgV6waZwh!RIgo$UC0`0Qx3Mb7RKm`L}0n>yOnMrX3qjHToPQFA96=JuYa3"
    b"QT(`2Gs;wH=wUT5SB+u;%|_z(Uf58^NuhV#A%l`wzthXzyH`0w>m{(S2>dI4^r=o+KgqvV5E`vh8U<O3XGA<u$qKdMjXPCq^C=60"
    b"qij@JH?mFWF`e{Lfl4Nz?mjQp<ZiNY>VJwVEh-G|vR&#1oo)GsYaT<3d*Y0M-es=lx$O?50gFF?3PI7;KzsMo5kJyEX+a`Qpq>&j"
    b"rTp-zr0jM)6uWis+vC>(iW@DuC@AefF0NcMNGmd4j4W<t(D0hUgdZ8<$E`u6nIOfcwLvFq`l>kyay8d{DT-Effaj&&GzEl5wFa{z"
    b"zPlN_q^NRO)+9D7a7*bDaO?4T6|Ui8u0{J$>=%}I_6Q{(w0;U)b)3b@X;37hRZ)y=N%O-SbVo6ZcsDQAaI<z?QI|(g9*awnPdvY2"
    b"T#XkaV1)-?==%2ZTjRV0nl?qw59PtTdd<&R6iyPUS`lB9ht&7TgV85!i=D%MHil1N-@<q<qQ6r`te!ytbC~@`5_a^I_AsCOQN*M|"
    b"hK#A3$b+U1*VW&r`Nz#P4145l5G)_+72n*CKt~_+<`hN;6$=>|t#meLkazJKa<*rHn@WgcZU5fS;nTX1%QEQ1N&@ObVD|Ee+tRlh"
    b"BC<hRqLsnL=<BdU#4YBy0fq!-9F1=gVb1&v7!enzwm<I4=PlOG90SU=q^A__HIFaucA|`z7N9K)-Pd@jCj%9uM-wmWS)06#;$Sea"
    b"ucNxc?<0ng@JXAE)RHUr-@Uc*9=*dG+XMgak-Wp`=;RJ!Q)HacoLL_qJ?4sSw#e9JB){mvG&p&1&);FNLC9Y-Vm$soAZ*fx{|5@2"
    b"1l#au7`B=?%!(JWh{n9PsE4;WY(XY*<#-zfN_2}jrzYy@a1$N%YJ2gfl;iKS#5VA%8W$svwELe{&l4Cw?ogiVNKkr71vzJb7~M&E"
    b"jNl5gd~Y$<{Ua3nRrc*aVzF1eL%)?8GQwYd`>J;<JtgTgUlq#p{asy-zXZeiZh!|BCrjis^B!!8mSt}C0h#VN``$dZpH-7Xn#;f|"
    b"Wzqc%3L7A!{t^WSH-rMfR{=)njyCy6ALr$3FO8w~Xfque*<^!(_z!^W*Lgu3{vMJ22Dzc#W%ByPH+vyNVD~bSE*{@r@XJWgGvCoB"
    b"c+A<n+aP_fFGbPd{`Z*dH`tB81!ceSZEdKktC-l6IIP_TAzK4_=Lf5UafK>85YuT(-)X!ve_I=Qw~9jfJ6QHxAjse0vfm;>BE9gm"
    b"nQlqGKgmWzQG^96S*0-=*3rP^Wf&Wig>Jw^Q|r)wgUo)LkG0`%pxJM8$u`J=!@_K#@eKP!r*+TO5x;u)^*%TTY}%Ai6PMd`Gn3+n"
    b"h1KuV-Mjsa_SkYMPN8m%3+?%-T<fSfT&MPEJ1S*VXB3sC>2zux?61+;Z=>_hKF;AprfzV4usl(uC4gyfeuD+|=t^4KWW%)c>GwVm"
    b"x44Tz{u5clpBIWP`0?MTr6hxZ#6h0I=iL+8+dBy5Dh*qK<iGy1KG6>(vs1641l>NZ4y<6kQLupJ1C$f(F-g0P^`yruH968&zZdO|"
    b"t}^8Qj<CTHT}L;F)_c=>WlfiV@T+5<QEMm`9{I-Yc)PI%CtLSr6F1_+_v5{PC;qQ+_CHTjyrTSfZUsw@X}FK_fg^~K-CyBT?{4iG"
    b"@W^;Uq?4YeI*zbk?g%FiZfITo{tVD}#DB%wpkqVgi}oiCLhh=4#b3t%tDgopvCPXG4dMv+^`5KHHoo^J{mu;hoT08I10+SuDf*;V"
    b"Q2v3yO4pad>XB~~Co~DSk(Uc`ckAN+0`>iy_`eZ1yl<gU28-WiZV)G>mcYOKPSbkTuz(k#?qf+QEI3CgKU7&uzeVEQ!eyk~U4{9J"
    b"4A3`|=N*!O_bn8^j{dKuP=RR0179m0d1Z`(yL!}A$oQTh|CF2)B2xOIa{mj9-Z~(v_4=y}&{yO7Te{5Hf->DZHJe#6dvRgz+g5_z"
    b"Cl6HbMNYEA<oS#(4c?Sy3_UyYFEc<_1p6Ju!F!hg=eWKlXCR_t>gLwuW3m-d%~@3^i!&x>dXgW0Q(n9^uC`HUen_8g2!63UyF(K+"
    b"IUwtY-_?<AVnPZnHftg1?g7}LJW_NjN3x`=^5&$1|1twq+*R;4^+rQ#?Adm&suVcMt6$x0unALRko8h7)aL?`=WT*duWrCCYJvYB"
    b"G&#vt03h1!&wsNGG|3A_0b%9GsbxIu>C}fIXE)DoS-@&IY{n0_X(87;$?1dei{Jb4u73`|Iu&oL&(q@6ef5Vfk+w27GN)~i_VA8>"
    b"9guy~&moP@M#_Sp?jK-yi4({0@FOOoaH^Q_&xrCjEDirZnudR-VCV$^55+<(M^%OUy_I*yz$He-2Ek1)Y52Xf*7JRJKc?)}X0IhS"
    b"t2^+6v``Slv4?DXe3}9igu+YYza&v2PY1_w<l;}L@(;FRe-Cp0I~In2reRQz4nDxrt`+rybHn@%a7Ce_ToIiWVLzUIyha74_>4tW"
    b"om;^D5mx=zL=6AT#6YbRljA|Ou=G&X((QqQn>+y_8Nsq0()U<&fpmF^ie&3*2L3IU{da^7|IFBcxi}Szg-3m0D2iluKFn;W37_d<"
    b"MkeeVybBh<*De8zYNGlWv400=|2=2JKa)0uhCuM3W3lWMb7o};@@Lsxb40HQ-Y}3n6nN<84rPEx&nAC)M24QK=)qq?r2wsYo01na"
    b"26#9*U!KX!Z$vjGWLb@y+dhoLVgDM^{zu*h3w0&EJ73_S<QvUzd%*Bbhss}<l6nJ2OEJ#?Jnu?{p|40b&@rUeAB%b{k1j~K&o8OR"
    b"EqnDQN4`E`jcROP{|c~xy83)Kw!?lv1Soh4nC*FHWD!ko_#OU{-~lnnYwTc@{}LSDJzTVHR?y9BUq5b*4I4PUdCQk4<X;LQ!)wBJ"
    b"{&NQC3dIA<?65dX4OKfRq8>O$9rsvG#CAA^A?gK$l~BMH`fup|zcaX3Qe3LC0?JCttO5MqW^0uSDY(Pc`uPkVutdd=eh}Y>ew?&U"
    b"rC+nRm!On!K!nD^m`y}K2W6HScC>DbhlrU_N4!#ZkZ9eN-17Mv=-;E;-%vP&R@RPrq890fvig_nwdl)?kQ~SHt<HOaL9RFu9f6zL"
    b"v1t>V{GPnWzhZj$N2&*DUoHd!p=on`S^6Avg}AgECN^9>^U)$wq#oZfe&NEU7T=b?%>exa*~34wJ+R6y1h>V)#uz948u*p_O{9*;"
    b"M|v!aI0#qpoQVE#*|wOGeE`Y?0==+32g;$27Yq~%BqHIYU3&&;%zC8Fa&N<@JL~2eW)mXbX>rKdLd`ddf5+tjO<y?$%0)O}r-L?<"
    b"2FkwM0>4r2AE)pd8r?iA%kBS`n->UaiQ@J=Ct$&^>za!-vMzVA#ELDX@$&Z|gZQrw|4P^@@(5f@G9m|2r^G(3DyQA(BLK`gKO}>Y"
    b"e9YlDb>*AN@dlPaks~(d{uQ6YN-42&<#g2p#$58BrlE@fAhRoF3G13eyQj8U{8;hHOS@S=zDn<0j}<61>>o9Cll$J*<!F1q_$zTr"
    b"QegKuA@@Y>K|`t6RT~r!tYjsU4j1I}Mu5l@UDLJ8pz82U$Vy#GV0b?-xVvqei6!_krx9Dd{#7*&<jPTS8NLnEZtu3Z&E!A}x>)4#"
    b"KOuu?+iAHM*$|p_p`+HgFGN-S`N>2(U55m<KQabDRhK|5<q{L{4|TPMs(v?OzhZtKATdlfq~?@yU#=-l%Ne=Uvu*mtCBn6TFVoCg"
    b"hNE-di1**Qp<Zz)C8HOg+GQN9AQd$szLdvX)`$J)ykKht7n3=+Bg0HFdyxLz;zMfXn^eQ!Ff0;A8&00>e{AOu6JKmT4@Y0dXqFid"
    b"@|9WLV`{in=SQ$+->mlx0_O*)3fL^k;SdD^mrILa?;bndAIR#LVCx^=s1HNLZ38~_e}9WhuWrh>s2OxjV3L1HunCvTIpa8W&#UoB"
    b"{scOXB`1D@iyn;Z7gkAPp2<kwc10jA9F!rgsFFM>kUk5SI(E5#d5xqvX3V}N_fmei%kYH`zhDf9k!=^-9mJiGOA-GT9q06?fR=yS"
    b"{S;OP?)pTSAg}&#wHZ8Cs@j-HO)2z~vmLA;?uOY7IgQ>;4pIH559y;gcvljr^1pXt<9KBkbT(lzVs9^r$Qk%CiF#l-i1#?Jm$wC_"
    b"N6&FQ<`kPTAau)U42-Ds0%zY_$4gdlPwkssR@B|X7|Sn4Unk5a-SCm9a9Fs%mp7-FpU2tR&q*$i7tw|3wI3m0qK+-6C&g&ao_H8%"
    b"+7km35bVlMFUWRxT4PmFN8Is`8hUZ*sAvYJrWq<Cj&LSRQx!IX9tsOgW4Gklsry3||2h~ASF(bC1lR9sk25O*IFDkCth&C<G4%HC"
    b"djKG^dSXi=l6ZbQ>C2+LYl3cIlVqp0-cdiv8&0dJP;8k9OvW?yi4^T_$c?_8LppqUQ%07tZSr>B!Ew{(uUTh9N8M<<CaIz%h$_dP"
    b"J7ZYbL?shjw=M0tvg9-1cPqGsmwV5Xl;2S>j3dE->4O?^`w;Z#bQ40}@`5L`D!*;^<jp{YYj1dJ0?WTfsDn`j=9Po;_*86u3H-Qe"
    b"dU<cMBSrBdB^M=7!T1VK(9u;}!o0^qf$3~38Y0mUz|#F_&ty$(>0#CGuJI6Y53!|wKD_zmFQbPb1#D(a$ZeGu0&m8)m=}!2!8xH="
    b"B}t#1d7njYncQVNsvq9MYF}9F^1>2~o5vv&^wzrPQMtTD(Z#Q{^&pvGy+GhTzoX`-kj2*E>4~VYi!gO{^qIun5NS#Sr8tg7>sEG;"
    b";XTOAd^YvPCA?xP&(~jjDD@Ntn|nQ~C)$0~o@Y*T<e+Caf$Wc?kM74bE_L7(fkEK#FfcGfJCUR<pn$h7g%3#ge}L;d@~H0X^O#>?"
    b"z{U?l$Rb<~PMLNA=QXP)z%yV^hXs9NZv`hs5kj7E_)2S&BN+k_=`EGP-{DSx_`#-PR3$wv=n_w6IT{4&?ZR55t-<?oq@qV3umjlx"
    b"7y5^Gyi1Glmt2c3?2|2ZWi8yY7{qZ?T@SHZ9WS`Gk}gn0@zJa8EJfUjtr?G8;C}wuNj3b4K;sx;Fh4#efn-b)junt+S=XFPA~IHF"
    b"b+FEE{1Xww`}hyvL)Y*=tO&(8ipcK1kq9soh&L%u(OHOInDAaHL$Lbp&KWez`hc|Q!t$E>F+zS;3X*HaE86I~ON7vXkc0QYdxwsW"
    b"^Q9LaPzEE*A_BqNAcw$?QvG~zV(i`+wMa{l<Oh>FXgNUwij>;ol|ETNUFY}d2ej=QNrFV2(^?RK1CgwFQLV$mLg~|t!wRB)8*&aj"
    b"J$x&0FP&|zt*P!RaAci%ge^-HhGd|9$V|?y=I*E&kzwq)PqY^zXX^v6?X++&$UN0XtGZ0GwC)gO5@7Q?F^xUHY*e(L0_>zes{8Q+"
    b"61Sq8Tb2#tR&;*LSH!RcJ1$GZ1p1Vy6uh34OPaA3dGRR`iz6-e5J>;1)lMZRdsX$kWH3Cnu<vA0R1hYgh(t|i`qjI;4s7d0stUyB"
    b"FfV!xaY0{7+PStRDg6BB>)PVX_{8+X2rGA|0076&QJeC31H22sN(yfIP8#^gd9C}><=}PgWB5gEnU5HEtrVNrKnF8SoE`!>BJqRJ"
    b"F~4iWp&|?PNms+ok-pRF7v=oevyVWi=54eBhn;J+w-vwq)*fy=dNz8i#e)^LNIxWEUfOwUIzsO218%CD_rgnBY;(3e@4JZ%lR?Z7"
    b"N3)1`b4bJVpwS$Xmp|mx(baGeG5S!>30_Fd0(kzABvWQWUI;MN^})X$y*Vt!E#h{z-#NT?BpYM1f#p{2(xcPbvgJ&jIPP$=64jni"
    b"qC?9%?ooRD()aFj8?f2bR6;Ma#w#+&8_1ZTboA-frvPJK<CgZWK>w^n2A=g<cztQh++0q(`aYN2G}e(k67ht3RclYss$t4d=C;6m"
    b"zlaaGE+Lwl;;6jfQF5X!@?|=Kg8lH=+H=>-{KtXi8K`0EcT(8Dd_8{I(i2oRVr{q`2tQ%ib1i{7Bp9~tVW$N5PCbWJj&1FX3TFm4"
    b"1+R;W>CD%4XzxLh%YoDz;zyo9_gv9E&b1*J)N#y1vJ{yf^Ha#CcOvS4%{}KbV&XsxoVTrtgBW8gkb=e??cJ6nMOdzfk<o#?iicfM"
    b"0}t<`w|6+kYD*oJy5QWO_r+;W!DGoqGrI=E<xE>>9G@9io|ilx65d}Y&Mu3psjbHWVxj?eA8|Kq3D?5>EA}3IQrqkIAyTlmKN)7p"
    b")2TzF7K%%fte3DyTLh#)i*Vzu@TzO>4TDvqxl+rnW%o(qJJSE<Ho(QD7jOeW7T%6_n!vHY@ah*^FVZuXd?j^*n~WW;De7l8R8M>9"
    b"TmD?v`-oPk(O$}0^of8*T`aZt!`*1?cN_EIDbKls=!}@0Y#zi;325SyQ;9|(FkBfGtV(|@wKtJO8a2ywyGM0oFlSG5%jf=U>xw3S"
    b"0L6t%Ac;2z9@q!G=3#7ru`0^B@if*d4PKXF;20!WY-r8+z!wP0PT8d@1{(>Y-4Fr0+00(vpUc=zMBbES4}P=jWoG#a_V~6x=83)+"
    b"6z{?=om{BbLH+AS?seEUC{6GLsAC&^2w9Dr5ns9%XOM*j+V>)&skjpt?c+HK#@nOj4gcA$PA>;>k^PMB_>ZI*a(jB#5n}PJgQA;C"
    b"FK-}lqr8QS0pxQWkE?cMosx$=t+yMU%NTvJac^JbH!h@Vp{GB*9qKQO=9up^0W=~cz=-aJCLa)Q9`7Ihxo${Ueb4*7d9`nLSZ_?Z"
    b"*I7Kj9t&xE?QDLXaEipg@jVxPwg>LdfzoJM0H91seBxl>fwKZSsY!)CN}3HH_lz@XTDzbAu(>lPpk*`+=<ES88kn2{(W)B`qvsL("
    b")jk8P<<?A64ZSXVF$T}8cGUY?$BF~)os6lwRdqpjZu7EwCmN&~D9hukboX*BtBdfzlk0Upra)2tTA(V$N-Avnsn7N#3p)A-82bL`"
    b"Lx!jb&bGVYI5G3mQhBl;`$!_HbFf%&q_9bg5rDlpz9=>X(w`6XlJ2k0h4y}#_WX2v8Y$9<d`!5oT;qFBvh6)Bs^;S=UuEG6x?YW!"
    b"v&EhgeQd+Y_TZ%^;f-z8*87WF^hev*bw>Ar|8+6)&d3YO+Dj=7WH<=Py?{Uzr_~gcUDz+l1<Ip(L}xN;I4jsv&aL{NDH)G`+WJ>5"
    b"&Nn+-T=k~KWRR@R;nW;$HX;8$L<Dsx3m2%~Y?DJ!<ryUNO~*Cph#r{5&~QyQNaox{!Y_<Wz(H0^-hIVj6|x1W4=3ulrk?RkiYrQx"
    b"!YwTkBedKyGbS|^K@KtM6n0jIqNnlxss6yn&ymx82iL!k_2<t3RTm^FCfsQvpPY~6AQ1eYI0~xcG%jDfkdiO~jYf;&69$lqX#~U6"
    b"{lqZRGp{HHjE?akV)(;nls(tgk;nA+^AkAndouHNBzAOuFdM%;q^TH_!|u-~4(~4y)?6fwMLx;@vCdd1kP|uTf!zo9Nw~JSIeSIa"
    b"%^MCh(`>Ci3_Qik?;cw-8)??gfbS&_?MdE{<)OpG=l0j#qw8Xun;S+Hrx3!em9+Z(de{kjJtL9{BY8xx!k{RDeg}bE#i%;JXInu`"
    b"0lUvAUf$_f`_c2<{+zks$yH_lF2X<Ff=#KiS9T}FS#oO#Hz26C>)PlI=-e*UY6>E?9ky^9VkXYr0!BHMG+1D8rS85xI%~ur2^d0-"
    b"oz6>*#Y@rW(&9;<%tW)OKZJ>)flwePU<s#6s?l}KTWeXh^E{&Zahwv}*K(jicqxovFZm!(nN=H=DhRz;O=?epm&n(D$R&UJJ&qTT"
    b"Xx#nPHJ18^pKfuZHk7tB@S9p=2axl2mVYYuTnn^1crTV&G^yxtg+S)d^okhw5AHR0Ke>&GuWP3U&wF=v&fBi1k!^@{KkS8GkG9l1"
    b"TjyV#83FGmyt&#>7JdWciM!r}Abth0?QjWV-A_Pb<|)4Z7-(+?glU9Dfe(I)55iSZ$d`>(qNl|#bJKmL-pEn2*&Igm^5#ZC{QU@R"
    b"ikspGdm`6Z%(u8abxuVo;)0SqR*}<;<(8IN=ZHZlj-US-((YjRoo2uUD>u;^8-D+ww&#CD;Db3s=>#{7s7yDjvRF`z_uyAJk4S8e"
    b"Ab9>`1T#U~5Cv*D0Ui7GRP_s`r58$DbIP)=@wxDxLtb=u5mFHGT}1qT|5dhVre-{NDt16wYal9zsW+9h8<K@1iv!;Z3i`-%e9-~6"
    b"<@z9FEt4A+gJ2naYv^EJiGE?^0_%Yr_Q*YkZcr~R-Vzx!w1jJ8!~dKw_s2lx3MEu3GTONcI@dwjs}-FXxM>9tYHJP#Cj*SE#_0yX"
    b"r~muk<_7~{$UNA2#nfu>$~$D9cGL`^?Nm8!H&(`EJ*MvbXP<pgnkXtxYb;e9BGiN%0pZQ{Ba4MR#q>8pTnU@AIpfk+-9hV11U&g*"
    b"C$Z6UK7z;zN?W>lh!m4$9^STS6n^Ug38Q|hc+~myhIxaR7Sp1Ba3c|SP&N+DO0rH~tWg$hK9tk`&`k4v0d3RDJ|jNzHgFwSO^E6?"
    b"rz}*K-{~E)Exgl%+Y-=hHEhAhD4sSc{U%0^LD=0>Ipi?Hq3ee_s#+SNCMKHgt)!lgTL^DG43p!D|FSOfxY`>cO8{<y#CTp04~O6("
    b"l0-1%p!A5A%+xxl42rR?v3#=OGv5y=HwL=`(;7#L$xu*W&qeW)%{D>bISX!`DE^rS;qM-pqH+=e?<M1+{vNyO;v(o)dU-)0po|u7"
    b"5ZqDM(yRmmWq7XPcyvQOY2K-}8$Me9jf<XjpKB&tN34fXHM>rr0hmxvNIyK+*kUYHV22fQem)`tze<=@IM_UvR_4f(TN1)iC34Fg"
    b"49-r@qv6_^&_h!Bi;tftfnqIrh=4&axwwQaOc`BhxM-R4>gTY*+0&av=3EN!_}a6{6A|%DE+zNAQIj7yq8Pr|Qpo~9B6l}Nf!RxT"
    b"V97Q;06l1PpK0Er80f36>Sdl7RcN^F6ne^NUNyli0DS%(58m2$I^J8#O4~XYVF?Zk@3f+~19vY0Fgf!Kwm+WNzK}cN0Pja^cM}wi"
    b"W3$GpeWj7IN?nJQ6_ylJ9N@IZk8Qu920)r8vMhyaTB{ukyFQ*Zzi*%`JT9LY2=8UGPk4ed=9^2cMlK6tZTezM5xdsE?|kFO;4UA@"
    b"#u#v1H4~Fa?TD`{@k@mu%cj973}ibr=2+!$5+-J^juq&kiRq4Z-u(qFcDwQzNnAGAH<g0PE6q#4aB)1jmGsPKJI<#CpzogQFkP%H"
    b"t*_P1-_NZnE!CeWzBs3e@xpd^*IK^!kul~x+9L3>T&=h<rJB$P9i~zz=;Hd?5%cu6+-_@D@3seZ>%17DRTiQ&u1%AI-Ew}vg*k@6"
    b"=UPd$)STTad%`mU(92wYP(&jsJH7pSYYzm9#m|#GGCpLmOf!=-qi>SQuX#G7Nln*=KmE9;@~PaLK(YJG!iUI~ri(NhiIe~Mq3(>l"
    b"b04bBOKJSc<GefLO!kR#`u669(KTOKe~OBP!0&w=Qowk^4mGKL^m!;HE8M8tqY}YU2dCF#JV8Nn3WeIME6@2lp+QcvrZYl(yJ{j2"
    b"wE>v|9szIoV5<b<7uJ#6sxgzc<V(-&FbgIb51I~-*HW(9dd_z}fPwmvU#b?+yHK5E#PbDBVIic<58&O@6s3g0l>Q%9`*S8N4y=Dx"
    b"J80C)W9I<hpcfjR1sF(%N!@5_%_%&Tt!<w9(%0tKs147KCQ?>m1)H>UL^BIzd$227F~~4ZKCV^uRhPQXKS2PE>e-XW<0WVOhDO{d"
    b"%AP)>pZATz6CHLl;gq&wws<n;={HH?9Lmzb71FgjR_B8aq50iLM%-A22~9emhng%n;c<ze3@m`(TBsTtkoTnac0Oy~opAsYwIED>"
    b"a5Oeh_el-C9u-+W+X9Y6wX;T_2bgE@g+1yG8t>`jYvzRN;7P0=LM#^$sdk1U^1#zt;^Xf9AqY*Iz@`x_P4<v%!K)Ve+ChKV4T5P{"
    b"r0z(jpIF-f^%tEem2-W6jFc8>mscNcKYjnnDt6C=qG=9`gssbj1<vt5U6#`nLQG8zhy^*eYB?b=WZmWec7(5ER#S`CMeF(t3Y)F@"
    b"0S^`x&v}6JJB!3S-R>!GH<$_`{%2Y~4_#vzfOWPG9?fd(qaOmVtDDFksOwU*p06B-LTpZrFDHb<wl~+h>u)R3385|i%=0==rs{0>"
    b"8Lh&)Nb#)k*&~KcER&A6YRQ1h&sXIef`_9pt$9dELV89-4Vy^OMu*n~AWBv6`_F>E6wEzfjx;y8Nzx%L82-blh1_eAe&u4H42IF-"
    b"&HHBAaOh46q}Sh;aGgV9Fx(e%v+@2uaY41sU)OGJh}<w?CRBl^H|!7pI*(Z0r94lp%UdoIuWAYjf|Q=U<*6#;KhtG2^QhZHM$wH`"
    b"?5q(2$v-ON>`y)N#-#W)e%i`wXIs@1ogxOsU3`9KM?QWus-HuNGalKy9ZL<#GXnH9t1ES&FP)uQuVAD-oUYBMSTgTS^lj}dQ&tN}"
    b"qNJEseiMLQQRwep4;>6A?oA$VMPRKFOnjErpWL%iil&4`)^#n`jqBHZ3vH;#aq9(3Uv#FC4so`fxDT5W&GR=Q)?VGUJu2hbp(_)G"
    b"n=GfYQ7<<U)_|frLLkS38y@OuxCEdBU0%3c*00cjk-W>Yqc0`do>>qh{YMvn3$Yo@0r>-g#*(KAQNARWoV)Ly{i}nT+W~`E6ErZD"
    b";uH4Njfm%@3LZjVT)JYpSa#~sgScjK2XCP7h`37hINbM!=%(xm*|KIei!5(ldyn^M1PxUACVx~tsng}3jX1B?xv#@?axYFb&7zo7"
    b">sG<%ky2%WkWu!acAbiWLwzBvX|5lA&=Yq95NXq_KQHQQ?3+5eI?tZl#1biS0vZU}7MsEL8|pju!zdvn^!gncWU_oB<0n>cWZF7x"
    b"Xiso>zie=$qCr#Nr4cFiTq*Xb$t69{WctxhNTzI=kxKB_t3|OJTgqg~$>$RNuG^pq|313Kge~&GULkQdwH)~JX4T}eNyL>NH_Ns*"
    b"f~;@1Nx`mwhjNnVrMPD1UQPcoxxI>NN%kUsIF`d`c(y7ifE;RwlMkc6Yu!*T)5cxcVxQBy2t-9uIYG0@RsF2N5Z%$MtD2gl1L-ie"
    b"EE}J@`el&^&_TFdkND)Fh<0F|{bgq8{)8FdM3R?VA$uf7ugl2?8ZB!9Z8Zkr%MA)?rk%@}T!_uOPV|dJQ-N5ldoPp`<R5j~8a;ta"
    b"ob|h}M)K%mm4zzC&fV(*$NqQn(qkwwFYdA%4MonYK-Xsx%9?q_maQ9Dm?~eeNnEz6eJk7CH|*HZGNBgJ*24V7Jt7o7df20<xwWsS"
    b"!)u5vl)%pl`v1KEHJ)N-U3(yWdh_!&adV}P+6HxEFgNDgEPV79Xf($$0S!Wgn`19kz!=gE6{+xNcioy(Vvf-So6EwCGD@x9w~8Oy"
    b"DARdaEYXUme93B4;pk0vQU8!@=v49T+QlhGi~Q2HYP}ZaGdY*Jtpw!$cu$xl^3&&#Q>d#x&$MguJN!FkLu7)0Pq8t+xK6C4<+LEb"
    b"AGX)VIjW}vPHe1z(him;xOVo7MiQhFT0wPK*1;w?Mr>nU2u+~gxPtrOa2HP?W*#|Qke;|oM~=y<7z_x6hGNY)rmEMP$tU|;Rt05j"
    b"YG<F5H}e;W{Lr#>?q$U`nyz8nV0bTao}r9Bz0em<AE-LqvwSM`QO2HN$}CP*KBjdw2XjM@n>J60&5Ca;0l;r(E&AP)O^LpKay*=J"
    b"_1I6Sf%*}}gewUcE;0xzOAWcDIl8f`dyIhb1rWB>vi@qs{>1vEs>h2Xoyxp**e;8#Atwhra+U@)CD*I2?ebf06F#P=*ghHb{z!A="
    b"Kbr&p8{)NYQaCWVPnk~U=da7_2evB^m_f^@!KP7fc+#Do1LQkMh@piz=Qc*Y5xRB55H<_508Y;z^k+szqb%CWR6H#MW0ilnW!LCI"
    b"nD6In@LT}Ke%~wASX?AW#*Lo)p6~upl%wL60}f3eIJMBb|H;h)@egYk^XeYm5KfHMlYw9EXo6TXb^afD+53(L?b?89U)WcsP-UD}"
    b"Ou5k{sy%>6RE&|@yGuf5Rh*;j{IGKj@u<4^vi?#iOlmkhP<$rFC0Q&?ZshfB=_TF^o+Oc*<4;xPbz`QXjCo1zasS%fu1=#Ku3gJ`"
    b"*f6{{ALSc1Y*p5JpWiPEU^}{$)p#v`7Fw%sLU*;J7di{vB7yJ{_S(bT+T&={&Bt{gd&LdTCb%;g(X|a>*?lwT=Dd@`1r!&rL4pcK"
    b"KN{p`7~G?e$P|aQg+}y=h6>5g;zvy)qH;l#cDCr_)wT1LDO9pwy0s5s%BxG>iiG_*%J-Yh)4){Zo#b3WYzRb)O>yga_@p^>6gL&1"
    b"+m@iP)HSyn+E-CZ`WSnD91*2OV6N<z7W<jhZuGF8^Ms>D9kV@!0cvdx+3xr@eax~|35(<2W7%)U6&q`{mr_?jV1XXwtwST6hpo+="
    b"L~I(``@<~U<1Oq7b)8ZKrI{#gbsBV>i|BTHj!4I^6g@Dsdcrxq6cEQhYl4|5DOjTyRv!GK8xwx-=r?N%nSPb=)f#R|ejhZ28;JUO"
    b"Ha8D2oN1oUkPEl=JT<MCJ>IduWL-(e-6knrlc)iF(Z8@dH=n-uaEYdiw3qU76g)SaL%8SrgEFMb)lzY>c>$3?z`y9J%p@4JF!Lr2"
    b"rk^^*s{`iik9m*^TT&y)+3u4g*FzQ`%6!X$Zlm-H5)6K3wq{M+y8Lt8pL%X`^nKAA@*4;kH%q86J^nO;G~va0lx%BydCW7$%$xD_"
    b"pC2e_HSOE;*r#uFDe${h<ebXeJ-3jR21{^X$hoKLOKF~3_b|Uy3Rbx=D&<>${*-wL_+J-Bs?{llx1ZoS;-cAGU`*CfsR`nW`{qoe"
    b"S|ht{eE7?*B;4HE=niweLI{u?fSteEzj~OU87DmN-DcMA9<P<upm%;-iJFsVm95SY8(2|KFIF<;l09)*Cl?VwTtB<L)o-${;~VH*"
    b"NS`W!csX+WTKq;+hw;&<E;Q~kNE;CM$>8m)wH^L~nR}VMB9kv3^GLUxJ?XiMtV=mRL5M21#i^53oP!*y^1$ix%l<V=N(%qdzONAf"
    b"m3g-Stu70>R%3=|r6Ba#;y(0HeOhu}(%#1AP-dabu`G}VZew}hfo#FA7L3rD1tkZIY{-~e`C8Bq=d`m#;{-6e|JXuW2bNE@u%wmx"
    b"4EKCR6oLBhl!K#-v0Q9$wze6poD@T055J154V9dZpQP`cuGL!HBSQ{k42~bsV*ON6lPLAc7i&e6;UqtL%p~-Z^?~ep^~vSZ);?GL"
    b"LR4fQ(Tme--F*N&_VSZ1WTQc{iy^hMYhi46kyVIm9RNO9tL5f}B$J3xj0h|Y5>GQCde#39_88!q>03n;QF;!l9*i%kSxe8Z0>TvM"
    b"Ckd<)`IQlVc?l|FB+7h_DYWe$tiC`~C&|aF9XH*ILA}W3e+jXSv982L_Y5P%FDwu@hB(2ZosDFUdANK3N76!Wa^*3}CB^iZW?l`?"
    b"QUaeS&5!*mc9MH5%1(qmB)Us4l_x6fd23etnRXi#Xg1@8ho~3Err9<9k@<LuatnC~Ek1$xRLiI}*h=$UX^tLw99H$PEl;JQ;gx8T"
    b"k}+>&2(;)@L%LYXNK{G+0z7xEqJ~haBJV<@rLNfg0P(;PvL2W{C{kC3QhYAw;{^4qC$}v;*|(0=kVcWBLuDY~l3lzR8xlDf9``A+"
    b"zjV3Y*MVqm3HKS#;|a8G2z^z_SSFk6zt_eY>&dn7<*?l6b;5p2GUe50&+8An9^Q0=X~{vwU3VwsyRcL#FW576tDe52?_e*+K3)Tk"
    b"9?bGma9B$rYx8TXQqNhS*5qV4s1Ihn-O7#xUY<-1j`aBovGe=-rXxYmiIAyP)H%(3Yo5vxhc&%^$C%Qc9TpoHE3d);&tnBi1!=C6"
    b";HTZ$DfAPq^w7a%;R1B+7_o#WGZr3<*3(1l7x{hk0`_H<D`ifjug}Z2#$k=GY9sCap&H#{kca0}KGiXJ&f0iMg*V;))aZvC=lieC"
    b"9xDg{ziw0zycgu2ie(*OEP2;HnDi~qi>`6+-FQJe{Lp+!EX~bRzu?zWS1~|j%331|oP2<Y=+jJqldIM{d#p{2MyrU}d*t!+vzx|y"
    b"{@By+xN#qzp0BvoYbPqvaAz+AJd>-EG&!!6EFp#`0Y*PBb-rTiCtklsN!FfE*zYipFmO*beFD&`)B#>nP>@)fBcSVlMgu9;;Fe*F"
    b"uvFn+8pHqzjM+P`J-NF3fcvIF?!=A^{9v45YD+I=B6DoUm-v`(#<LM+!ZJh7{@mWdk;`4H)iga#(4N0dc}~bm3}=x<p<->{>R#zF"
    b"vNp+~VJ=5j?vW1%uc^YOr?3UN{l*iU7~qnaR)EgxM}mPkFE%^3mzM$O89_;s?Cy2i8;F+sj0yxMrM%uj65o+5;;I2ju=%`(+Vf0_"
    b"0ztl>An)0_8ffy(Hq2S21^3w9)TUN&_}LvT3^qB`k2x!)U8<XDqGK**uUjpH%&U>ZMlgy)N43z2iL5H47a38K@_&t;i(k_B{`kFX"
    b"X^JyMo0{UKg$gJ*MKl4$yR}p1C2gW2AWkc>b-t$sSXzpJh*J~E+Dgd;<dXM!1H7~_z_iVj9AMgNZD+r~;HR~AwsW?fgFev5!?&-`"
    b"`~CiW-d8@K=kw=SSLc=|uo!-E_+@N{4N=6#@-2lUsCG1Iyf{bgrcEIwn@Di_3N>TjAQ$1RAZL|+Zlz(B--%4b{REX3sr#Nv&AD@1"
    b"hh`yoL+fqxIZo#=3UDPp5B12Jci@9462w031vCawtekDdLAy!ev%?1IU@y7w{7uA>oEtEPgJW9o0TtkCC&O@Ur4va$8LkrK?(YtV"
    b"=CMabinHwr4c`aJwW@GymJAlTAH3FpR6x-tJ=;w~aYuId6It>~zFTA%0GpLFh$u$eF?m%8P0eh=zLGp?T-yqorZ$js^$N*x*3-0g"
    b">ESJf$J1qp0^2@nwz3jbzw%|)#p~7-JQS2qqr_<#g#mC`2XOV3nY9f_1Wr2TQ^h_>(xJY}a->In#0IvP$joIl286YV)?vWRZpiR8"
    b"%%wrR6Wm~ivw`h*V&^fBO*(ptM+vNKHKLH;xX^@kmJ#IuE@|<f*7h0H1{zkt(Xdi$MeA@Wv~4M<`C@pZ78sM~iPkPnBs{+Q;j+RB"
    b"r&4#D#KRe(($t$*@=x$@$`vQ4LkTd;e2lw13$`S#jDT?cY^s|{9oGOjg~sfy47TLqJ7IVX!wo}ae>&BSSyN8Bs=E`!88&&K@w78R"
    b"P2<lvh?(H1zUXMOe@UTcb`MtgEO=uqXp$lfwJ_S8+A~gn1l)JJT-nXJmkbY(e~mjTNNYN@e18)7WN%-v0*jw1aNlt9reSlB&4j?~"
    b"%R?aDM8)9~y%%rBYe>90*`Dvo5Kc29`l<IC-a1EyfFs=Oxw?LlAiUrHmd;HCWt%2*lt^}hhFY=MUGnu*OOD-wOB4{v@*j!_lixne"
    b"2_dSKTfFz;>w}G}xTnz2mC2ihPi9L=wy_}N-V|@_A)JCAG~U;;Ab01J1X(jg==bu>uL_!u+Prw5>KE+jz1nO1I;jd4gGD}u9LT$S"
    b"d&?{jRvsV3nVZCUH}@J3^|js#32>@vCQUvNzRXF2Q}4tKoJ%EDSAml(uZThTbGKhBGMDk^a5d@iwwRK17IewS8Og^z(hOl-pRn{#"
    b"F^mRh=99wNzD#E>@c5NDS+#?hGNoRq<J`>@p47dEJ@e>hI9;^f64C*L=G{N`Y1B;m;amf;+m;trRUuxW4wcuq97b9~6i~}1KC!2U"
    b"8RNl)ol&ylNDVQUN3-p9y~%*6?S5nkxm-1Uzh!v%u!2}vgHLylh^4_eui^f~ByGE!V=P*+-@nG9UBO@yjli_v(lOQLF=Sxn_4&yj"
    b"4eX9oH8%<i4RXXMZj04-lc=jMB{lXl9RR5JtHzuQjXTAV?yTIHMxT7=*C9-6%+scjugKU$$L6l!YArCAlCLV@@TcZy(l-W6prx~Z"
    b"=X_#IzHm?lu+QLW9|?qB!E%sn>--#EEj29(h~ZaDe7Xq%D)|$2bT8c@Df{Z43JiAjSm2`MY?)gWSs!rX`nhjKMaN($jId2!HqjQF"
    b"FyN@I=HyY>R0c%0%iN^6K{ea@GzWbpPaT0(liF8m+ruMcQXPZ|8rAZ&%JiGNVPP6!LL~`1n}dBqazm0#lVG{6PQy~PNDLXOpd8Op"
    b"XR%XpQ%3nxL^Dz#nG4_+a5?hlsy%~gPOh-fs_$^c2cDhEBX8M9AkbXFPo8(y?|cTUg}cNrH`bLV9jiTM)fc<fk420X=y8R)0#!MZ"
    b"!G|!*d>Cc%eWXLh%72z~G*nUf8OI!VB%B0?x``S}cR`l`;Wm)1j$mtvY&U4ePN%2n80|oQXHSxB%yhs&`MgzJwQ<tVbGr~Tpnd&}"
    b"TU^Mlo)U?~ji)r-EB&_U^=TZ3t4$#~<Yjq3;u~0+y)eS85K6QgluYhvYp06{-|%W33z<`_!{6gLj@s1Z)0$`ig3Bty%|iGb2K&2w"
    b"a%16P`PvoEUI$heF4;&7k$5DjdW{XJM0WliW7Et2wC?`p9C_Np3|!SnDk`uZ?DLf2%n4Zngyfofv14smkK)#r=2P@XXpdua_+r;Z"
    b"uTYnCt3fk{pxpk_ctbs5toOP{p{-y+f-xLD<M8E}0>74N8az9a@8M{oPUlhD2!?QY&7J)GMKw;o{0U63mysDCtE|aCIzaLx#~EOD"
    b"TsLn}Y(%TqKtTM%_PQsYUW3#_aW}HHFQBpBCtr7V5`Rc~Fnrr4jNaHlWpf+23}_PDhk~7CNoYIo4I&MDTm3glC1q5f9`9tsHx<Z7"
    b"vnv{8W<%0hcI%ikSa$Te)EQ02cW?${6$nE$E7Q-$#uX&WT!J5(nnq|xVlGsLpV)jJgSvH$+#l(Tj2O$Cc_yAL-(Iw5iN<ey__b+s"
    b"V(45+&0e4kqc3|ldx3t=k5zm?ld^dHJ`GPALfWugqekaX-34u-M(IYgV|{g1VHJM_*r{vjqvq$2OtaSaZ9F5{NxSE6_Mf00JqdtH"
    b"wpyn0V=3G{ZG<-bd&+466`Ph&v_#J;$#Ll2N+oev4Y%~b3pR=8r|vPj@`mxe;p3u_M7|p)jG4Z_Y5C_F>*@R_(CB?gMO_?yDk&pB"
    b"h1Vvw^?!jbtfyoj>qH?)=C+uxsy?@>n}aP&rTYG|a5=YFmD--xR0{lYUGS83$WnK3XhI*5ztQ_?mR%pfTjkO%#e0BA<u6F%EC^OZ"
    b"`L?X2*tu95*R8pJMm0~mcd^lGigx#GWAc>~&5PJ#>5bID@#H~n?Hz(79!otGLJJ&vjVj3QoVA@(Nx-uUmgrk`gHkzM9vv}*5l-m&"
    b"g(2M#NMl+9*6m57*NanjfU@rXhZE`Z&d}MWFNq<cqYbn!-z_z5kKx!V)c&0Pi^x9mm2VxvSkM-n*eG6dt6bV|5pR@6glM3kDqo{O"
    b"k_ZvTJ#O?+2s`GSN_4o|IAm=AIMKZjp_w{<B4RY=ER523uwtlKt9#N6F7Zg-|D&}oFG-OW-7(>vm6%8`&$|>dTrV@&g9rq+#=FpM"
    b"v|$pkQI6GGVeTc$&F>$1h?gA&cEn>IK(?e2FFC`H(@-Bb$YbM=CGX6Es=+o;<FMFQwqW>BHgD*!fv$?-5PU>)d1s3h#+DNUy)$V9"
    b"=v0Rz-*kIM6S?ejxH|Bw8=jEnRLm$TKIh|mY7^sPg5@z*jt&tApslHElXn(5w?1hWw!}o#1otP{Dt$IGv$~~vUM=p<M5MpLyt#>U"
    b"05_t$mm2))pPj6)x=v~+O>cC$1O5uKxrl2!)6kw#KDZ$fnVjtc7lU%S*p7hjaK=PLAQ*1+$|frikC2MITtWO{H`(+<19~pVfq<s6"
    b"10G`8+u^sq{8)t=Pg7l(op<?xcs^k^?4H!4j62)+`Ch5@g1iAfiM}jn10&gRZFS}T6uw;16Ef?T@!aL{v$_!AQP1|)RVRQ-Z8=r("
    b"R5~ddA1FejnmfWs&o2HHQ0d^N@9ez4?g{^(ZN}1T4bvAqZBlm}9gtwkVw#GN-Z`md7OZXhfVK;#uC$;wlYEQrt<s(NCLBC#uYXcq"
    b"S2$D(-%m(p<h!9$Xs=ZlWMc%fa{?Q(cd`4W6IYE37$>SotubU+Qe{5)*t#QF5(S#4v+$$Qk0t7~`QfwfnNA4LByW%?5x0RVj#Bu&"
    b"n&V(_m&*+2u1l->GQb9JjsHV#YW0`45=Qyz0PBTLs^0sBxKTKbhqypMu8|TFw)jNX*|nS6+W5|>a>u^Gecz3+WP<6b2kA2lb3NL&"
    b"fc*V4+N9ivRpITd7@m7U)+v?2iNf<5iKwOjt@znM`yJ7-_0|A(NsT!F0z6RjHwn70jd8!5dsJYB4&~JL=ZVfK&nYFU^vOm8W-%eR"
    b"JH8XMNaP<24-3uUt@!z%?5V?In1yFbH7DT8-12iGu~cyrDO?8azE6JyV}p~y50g5BU)T!cE*G9KPL5wL#QS~6QYGI)d7q@18;g2z"
    b"s{xv$Ah={Ld7&r5Mw}v+_iULa)rO@41nKU;U?%)J{P<uj<pQCx=U{SPMI^E;h3dd81sfkf;E<Sd)cT~N4S^u}!78%OTc81VatdYf"
    b"0{w$mCc2XyHumA3kD%qz2OlonMM{ujn4(oD&-E6q=-H=-U~K>B%&NL`muz*O3ie8;Pts=EYJprOXG#dV(<(Z%a5yxF)Lve<d?F4Q"
    b"q5H`inH$pfA-55pXCP(Kg=g-tp~^bZKwc*{nPE7;pLRg2?~ywGWEa0mE(dT!Nyg?}Qsn5KjuxzQ5=LN-pA`0o`5bGp{|M7`#Gh${"
    b"d!&QNS!>dEv`<>3A&7CQ(K#7_1-A%tXGNjxuAsY0av6wX&xCKL4%esRj>GuSSa}8hGUkCHzzEA>`xLQn4gMHT@_mi+zvv`t$_>mM"
    b")Nn2;Spm!yVOg!mrvA*9Z*GZye7msr?rnWqpE#`2sd@_+H&|#mA5(blo5GW?51}?PGo!L^<$cJ8L!UegdzMFR&29oYQF>yB6j(B;"
    b"d3e3$H7WWyHc_yVd7`ZE%yVs{zkK_6R8z>8k!=pE>!xIr>f#(Q?3+DQ=dZ6w@*|l_TyMWAxXO&stWi$fpALTg$`-ek;Y9!_AYR?T"
    b")3WmGMwTwSM0RMC9dP<1q<SXF#eeB`!+|J!J$^b+Fz6q`R#U;z6lmlEiqRJ25f&Kv6abV_9hXa9&dG)T_N;~3>h{`%M*_J^MOy5J"
    b"o1#!EsSnyprVaVmgqOUs8*#m>xlgdpFk`l+cy$K!!k&s!pPHZ2Vtqzi+8c*Q&hc<@10`FzIfk51ifjN_Nj-Wl&;F6byDLKNy9gBv"
    b"KiTjZKnXr`D*4`zV{aG@5MHWskPt&7GrYO`k&og)1^}$qgg+gENjZxMGL-ZRjve~vQU;xKrqUt#{=QiR6pTcC;W2Y9EaYHRPH`Oa"
    b"x!ctc?_}r5o9D-4kIv*=Guc<yP_E^<GtdhO$KU}(HDIff?{&GESA^n*;ay|XAAb8{Y-fIG>#xGQAv`anV<xGYrGVEy#j{!Dm}{-I"
    b"-V3N_N!#K<!u5lY{GaT2DvLrlV&?hkuK}~Fsx1V<lW;vww0Hkva~^WKag*?j=1-K_`-_OpIpT0VTLLr>Akg3!K8x>Vp)ilW0mrAQ"
    b"?f?dgYeYr<0taeF=}48FkvH4*WyG56pr|L9D-8>PosXwz>lW^_6P{!~IsEjXeIxYwaA36v;z+%+2G;t^f)~P7xsj2DUjE%pe|z-L"
    b"$r!GocQw`?MlKigE>XgVErWUcGRw+1w*~zzYr`7>(C;f%PuC{Rwe69NXh;5>R;pue_se2$ki-2I9>eUzWu0@=KPIpTJq;dB331=!"
    b"UP)PwfZ0z<B6ThAjU@95%UF?v>;9nPa{A~RaEtC9p9xZ|GS+Y)g`JK&AQ8<d2~yadE0N)<nG-el&bnpArY`obobSpWj^ej|*{wZg"
    b"V-8og6h1{3V3T2t34R$G{2jT>Ru&3;G$G90#=Y392#%V1oaZ2owCFm+kbpf8mt=gjYr~iM+>XA?beHxsEBBXsbcaHc8_vC~-+lD0"
    b"Q`#1n__{v?!`~K!sL5UZXH==w@y$RM?;k_$aei@&5203or(i}&E8#m*_~QhABKv*&ZnxfKl`n7ByNu=9>H3t<rnY&f*b0Ct08Wc@"
    b"Agf&_V7uB=Vo_O3kLI?e8X*`R<5FHf&UXDIzRJE1&g_h34*5wMLN5wy<ZgLcFD6>Ayp-B|muIg$Adb=Q7nBEnV@J;l6~XAU@SHj<"
    b"F$6JkJgf+`WQHrpNb-!TlJLNKS5Ezho^1|cLGJSzKk9;Ror=<FQmcvjc9Xx?`YPmfMd^hu7@&T@u;-ZP6WfgB%m9eL>eJ3W73zaa"
    b"Q}BDDl?~bY#UO(9dappfIERnzR=m{P3^uS03$3sHuV1St0m07tLVrZFrSei-Q%H#u*3zr*>-9JpGHVkCzm{3zTrA->G7`w@G@@i="
    b"dvBT1L-LUG8lR_~{%0l$qd1JQ9WKTud3$LNk71D5Vu|0S{PTE}Vmoh8v3B9%DzjXuG3Q3|60Gno6cZ151(u<`i>!_<?9@r7R^aM{"
    b"&=(NYwr8kDtV8oBR}VTSt9gV~q9ygTbh-Rw&QvujLV~_7jX~<!5$!x(drKZ5%FBJ+aU=mf+K%>DoDDP*mmA_PWu3+%UCYX3;8?LX"
    b"d&_ws2sULRr8~-zv{M3ZJYwhtJb&Lp&i3s#7gzQXbDyg}=?j;ej8mZ5C41K_TmC8Ih-ox<NPwPCh=fr))=SH0I^N4x#;)j~SZz6Z"
    b"q(6uXS#_ik=$(3q_T}j*0)Aasidl&8Kad_u3)pb$;PZxkBd-#5goc;)fdeK;;3S*BpBTwTT!1BP;!=PL$LHt^afhz2fB48P0v(%0"
    b"DRA<a$xDT=!GZqyk`S6wE7>|8#2nq6CQwT6J~xP=BhmBeX$47+H3Sq<C>Y9tJr?H-y194PwV%mv;E_bakMd}#suqBW!_VdFZK`s*"
    b"+Eo|<VS5fesD+Dle1fuiZT{Is1m$*%_bZRE)7RbZ7E-LMuj5Kf)czR0YEPM(+|d;R6Pjz~U)JLwM?AIUsGjP$TX<ijeU+<njv8~Z"
    b"vEHAnTP#hczQjFLJB#Cf_&@Zi{2%+1S;J(wE=Ocjw<eJCBAaF>Ucmzt{5>rcL|WQwF^5KY`h2bz4~<s0b)F78Vy}Yd!py{*M!C6X"
    b"=6cI}&c$UIlY*dTEU!)auk4jStJQstAU?5L;+2S`<L_ZrbxLty+JK53KU@Dd=Pl{}(ByO5z$Lc`uf&GFNjuR#gIw0<GeOChc<l>("
    b"dg&q+IyDmNjTw(n7nYO@-IAG|7jI@eQXtt!Ts^4RM>)(1eCbimHhfVs`^gK>rw4gaxY$lyEW>bE{K7UrueW#Pl}BTJj;cYQ&-c;$"
    b"Ep0QYZ5$~|<2n0fqTNpc8t?c<M@)Kg*xJq;Uw=Pwc&UG$kRc2i_iZ&vqrvU3-0FQrg;7n98g1+F!AUq!8Z5=_ad?n&lXV7maX&@x"
    b";OSqM^oYm?<b822jlO)xesvva;ReoA_jw@!jXxdK_-_|k0K<^fLUQXpf83FaP9(Ue>ZYwbSqI0S!8i9`IUT1QCMhV!6EcxB4Ik~l"
    b"xe>cGI}zKmpgFT(KgU#(J7u?tg0w}fY4pMEg^NDlR1v}|f^m_J8pH{*PM#1FX5*Au*N=raw#etpC6L#war&GPGP|$zksJydj`XY&"
    b"&<%so!g^mPP79)M^M((IxE+oBVWtw>=g)42Q>4DIbC1*qPtC44ZsjhlVQeF(V~WNx?Tv0!_M%v%13r;}#rdJ<`T~w|)!|E@j`wqC"
    b"L7(1s@Sjp?rxI>qF1R4?aflDR7X9TzmGVSyZ>~yF<w24B+>=-^Y_KL6TT_d{H>*(ycBWB&*%{<>u8X$+N1u$BpG_6@{q4viu2%sV"
    b"waGLMo(`l28Z)R$Y;qnJLbA*gzq%d4k_)j4Ha{R6jfC?nF}4j!M;`!Z<Mv^NdnGsG7h_V0ZSE2#aH(JR02C-=FA@VVCC)5+B1K!Z"
    b"KRwb5-h`2RtM*h$nM$6^^bg1ju2IUNrr?R3e<Xf?S7BcxEnGoKdialKrWeF91@|=KTBRdxJXUZl4ooF$)9g=dkAxq#kG0%x^BvS="
    b"A+iQcm<Ot-^~70Yp{f(AfzGN)%&IflM@dzm4BEa)CYUm!^HSW|Fqm5>H{2u?i%gJ7_LQ(aAT+Y+Okq97er>W|w+bnNZT1xzR~OQB"
    b";FD~C$5*StYXwT#a_Jze_58B{QoT*N0<K?!`blC}HgvCRb@Zt`Vj+dNlE!Ak`r7V%c-fE7l(+iZ>l8gj)LWBAFSgu>Ie5=_W5u$D"
    b")=!jYT<o8uqlnX|AGm#Xy3q;OOw#ax%e)OUXV1qkB!I6@Ex{LnnC@!`qfdlNx{>j8els@E+LdXEHcOj0gFbQL-?v=tDzLqc6MprO"
    b"8D8rqPOZ1-0~B$gMSRCzW@Edl@1pViwLVf5p-vA8U+=7+;=YG$*c3|?IMIBgu|SexA4om3;sL+FEr*X;TCnrS+vP%Z0(e7!%qx>{"
    b"N$P1<nC1wUXg3Xu<gTeMnD(mP%k#dFwTNsO-xrIeIw#$yt9mg?MH#>oeyrJsd*8ETxC*gZ8AGJyUyghMzU}-XL{9u7o;eY;9s!$u"
    b"AbfwDx8G?v;*Mf{WEg(sw#$t^=tp~V<$BBGHc25pcjMX@$6Hu8lrGIK2~MlT7q&kVDfc!{&IZLknfCaI((G24OBXPbmwK5ofN6P)"
    b"!E$EZDr{}|(@x*^1b5hI{l&Ns7Uc6op&G}N6OX)_2$^9^?@`jOWqowcR_0eBiPa{w3PSi5Uf)BDA%}sX<f#wuY}dD+F_OT!71}{4"
    b"jA_%Ws_v46*Ns+&&tmiIQaq_%M`E|NuFTE8OKyq6)4`_WpAEk%wM|=JBS1&TKR|G%&ms8V4zn_)OPEGWaSy<8<QTbOG-M#1c(K_E"
    b"(Ny?-Ka0bvg~9P)NKuJ`{4@iCnj~qp9^KG%XnGENRb6keMj#Kl7gxtsMCwt)L$zTh)RBMCYe(Idha1drXG)QIcydj@>0pP5y%kLr"
    b"(=sAuA<nKUu_nA)Mnn@HYoJHmgAQP4#)?wjPyB-C#GYVJ9@FCz>1gI1*R1utE1y_^GcB#oV1AMWx;zL*#DS&+agK`epzX8!ohxcx"
    b"hqRIU_nB;|G}((?i**!U89Fqj=k+P@123B#cthmnf~h5CJ3iloDcL#<CF<geM{sI(HaB<ur0TA!=gByPU?r`XkIM{}bOwFb;U7uZ"
    b"mLAV1s*?w6IN-;QG7g>@FD?{3ct&;*<c4V>IAn}>@Cv=T38ta5`|{1G))~Z2R8L97!)FPjK9PCP?CRk6DvO`KNN9wk^(`4>d^|^l"
    b"dVXOVo1<>j22hjx9{Y|k@v+u}-mz&40C<LInJzze7Q5JIAz7mzn5Y(ELmq43{YYc@)T^RztomZpTT*EKp#pWr!Jp6PCg9EFSMyEf"
    b"ODE*b8Pz`=gl<k|PUuUWmI&_Pd0x`c8Wv`_eX`a7Zcb<*V6{D(?#DonDDFiwT&(`&8*5R4VI327@ZL%=^nlg{i6o~qlCltoOjvDr"
    b"*cpO+rDQ)Hy$H9a_8gfhCqVqBFY!a}uROgx6n*;C>8l!L(lOIy#8JC2*s0O93cek@#5F(ZzJ49UF+3#=uGlIx8Myc&NpzD=!=vh("
    b"p=-Tghc5=(P<5t`>_$~1Kyr%7=5Ma4!(f=ApBj>Nw+sCrxP0G4Np>i|)@)tHBxOxprEdxn9!kqv^SdiADp!-okSy(|*Fq*;YU<+d"
    b"+?U;*c4`DyF0b+7A;xFe=eBJcOZfHjYF0GT{5r=KD?R>CqK3Nn)`>#fjKnG9YK>|lY4AkyOvv9QI*?*$g4P%sUraB|A=xkY!Iq9b"
    b"Mp*v|UQj{*JzFSEGc6c{vdd3e-aeKkiM}j{8Be#1WAqtC&}KQbMjD^fZu=*I!QU&X{j5V&YCWDDf_{=J^C8X7!{pN1??{*#`1S-T"
    b"X}uhs2ghp2*g=PXAqIc{{aYz@p`Ue9cKVgujm*3SOea0?6>cfR+@!VL4B^}a$mIIe!#N30OtsZ@4)0)V{~qpFt?*k8kygimFFu8%"
    b"WbO?l==Ewjs>ll}>PXeU4!-BIb)K1`Nl*nC4%_@GX3!()x4fdAWbagJyNI-1Gn3`_Whne5*&jdf{Ofsm!=1s>Sat685K)k2*aYp-"
    b"`>cRYKVn(#UUu6Md*m&j%9l-XxLp44k$!)49)98Z1kIZM(WrwY?^D8$<&0a7cj;W7<do(uOuH|7XtHk#QD~JxZ2RZ1!MA1jg<2Hi"
    b"P7}3;1E!)Qszt4(fc7a(xBTtR5H5AjPtbDwC>NHz<oM^f!8hmOoh75s6TKT{VK-V+ct9VRI@zTrvgP4?h=r&1S;jAO4MKtae**M="
    b"cOKqReJ~(n!w_<x6W0T9!8gU^iTJ2Va-l+!Lq#m``t;KUx(+;5Q(*fS$ibcS@GB!oM00aZOE!6~l(`zCfuXJU_`pFTTJxX~E;(1R"
    b"QcYqDbi+$6_J08#<ljB`YqY*zkYGyQ^Ew$f9If5zA<p8%FG^a#qPE+Y6RuQ&i^l*fV#=uPAEN@_hO_@yG*NL+S%yNN>`$#;*OvOf"
    b"mYtqj#<dJ<8NdtAI!V=y@fl{_wVSqo0UiX~{VQ6IJGc<8%o?vu1$r#x$q>r3Ohnu9WJQ(yy^izSiOYnwYjN0R$3Kg<>ofUHv|d;g"
    b"7$YYN!(cu2jqy_Yh3|k(YG~4$Jdz>T)nq5>5x12eH#+_=`srV|N&m$^y>m5LsYg6vyIwu)&XF`c^a=?(2W->Ov2sRagB%#Mco|!L"
    b"jAO9<?*{5O=%iio->yMW^v<hi+Wj1r-M_051XFffHu&Oli_?F1P`}mC>&#{xwb_zEo-N<?2fyKtzQg^!2~Rlx3p401E!1zlYg!(Y"
    b"iI6ohAhH<-0k-?!q>%64K0$k^acno;&|KWmfAvuR@>F!MCBxg}BIl7~8aP=WP-0f|_AhaLJvEF675&7h=h{;K;2~U@<9{(xzk@ch"
    b"=Q6x=8otz{J3Pek-yd>=v&}ioVc1C}6wUi6;iO?;xqc2`==9ev>UZtgO1OkiSnx{^9qHGT9Pgc7z-@RiXB9y9OgLNKk}WJ4Z8yB)"
    b"NNn46^9%4%YL%AEHfI#?R`Yjbu%=xTVu(hLKJ6z#iRq|<zt&OzhTQb-WR0kHZEwcZ`dP~`mP>%m?Dk!|f))wSui!6*)V~qP^@$@v"
    b"ak9^WIg_cS5LqG-BKzE}chZaB7v8qhJq&Y}+ecr<8|?l<N&Op<wAId-#e~S3<{>gR1O9N04pv3)$`N<ZJvR<}A2-AqdKo|T7gFlq"
    b";C0>>;WhW2Lh}6-d*V0!?+kdV#p}x*O9dDHtfc=^;Ju5M6Iq&-Rs<)hy%iqUF?}T13?Y5}bo#m!vq8dMG@hvoY}Dqh+Jh3;*1m05"
    b"c+e!olAA$%g%c&<@tSXhySapgn9kyaq7NC|^kn<^*a{wLTe|O|{cNcwBN8L6qRc`EEz$+uS>m&Xd$ETX+?cG_4vGLit}Id?vtoPr"
    b"oC&_YRMo4!7Ee)MiHp=0VArHywrz4#dXsHeJyZOYy&PP5yjFnIpxAj7gd?*3B89U*@#cd-)`b88uk0qqUIk1un?2jT@-oleT@)&P"
    b"N;M^z&}LNik>EuNcJy`6-s7WHJ99Yg9MjUYU%Vy2s~|r01%}4K@P~JUug=M@Z9-M}gIBSWWzktE8$5%_=htq0I8r_sfV=&?Ww3pf"
    b"je_O4M)~Vpk)V$F;@c(obh34%9~yn2^$9l4qy11_{+(LN9X(0jcR9D?G&V4Mf9()5=T=+U=Qe4?t5Q?!Mh}$*jp`}W7Gt6*<%{ic"
    b"Y0LA2;FZ76`k-Uu3d*nB%Bg_f-oB}6N*^mI{CYL<Ttx;xF}e8~$iL+)k;|=K1JrXfw9`rCIXItUw=*8e7rw>OHRJ9N{gkCea7FG2"
    b"*uM|TPDsJFKF(;fVbbCEiYxDPyU`C&idttC;<`M=^ubEAo0gGxQcaBR+UMnpH`-{21w1C?A$DTv5X%@(sV_voem_}+c@f?<M!cRp"
    b"R+9kF@Cn^x2jLs^5&5Vyxb`f!vJpZ@DhNEB6j8BMZTx%Lu6F#(8}TklNb5n(Cn+;&KL;y^?QZonLL|l#X!DmyV@L@!C4XPROXA5U"
    b"E~&A|raU=spj7zt`vRu*RcWK8KLhyK^~6?aqbYbSeo>Pzo!gjZ#BN)wn?N8?Np_uI#*?SXZnEe7U}Dxx>C9J?&gKHbfv)Gh$3B1^"
    b"i?+_o;-E0aLmT8gUxbT^4CA|lKRWef&$*EN&c{DN1@U&b9@~5lax6<kp_|th#RuflrclVkG{2l^5;zYF&7MM9oSP5Sz6Q0A--xwu"
    b"Q1&RQ``GmCHE#H1U>YrHs31Lb4Z_`?rJ^DpaJGCE3&*FwvCdormR0ym&yKzdDxZFx^ubeeUb`|nU-j5)`SzT*Q{TRg7QYs_W0lOr"
    b"DPD{B1kfp8F>qJ%M|or1MR*%gw=d*X6DvJjdc^K_?3g`N^mJWtiI5UoxAHB`Qw5h4-IhE>Kad@nXL0<hjI6%pf+ga#6+ERWAb${w"
    b"EQ!88B?OKqt$JfW@2MiT8v;+$uR}n`Gn;fzzxJ}8tEs7`*I~hM$rGUK&N!uEHEVp(dKh~W{#pYhJs~;kDUv~(|HXcd-D{PJg2@8&"
    b"A&WX1(?KsZO_o@udjpZTAsQrSjP>!hF4sGh!0WdCAN<!EzrFv10DBiU{#yp0=A9L5gB0>clC?_!e=|Do{T~2`ySQ<ylAdIEzYG!9"
    b"XY`#PFaF_czx~`xPOMgf^p0Lr1RldOx{GWZu{ILM((v%GV;*-#4o5&(C1W{8*h|)s!0+M4`LxsZ;X%raf$^6d|C<H-P1m}cw_VZ8"
    b"&b;AWkNZcg#JyJkg{b%oP25ULw=gU%xbc~;jPV&}Mv01<u`!I{4r6G;m}U~DFktt~*^0GbTsN8AJ5(kdb=HuExL2cUsda{GsJjUD"
    b"jWd5+j{oq3<L}#poBh(c`?$^5sFTsz1Fz^uCp*R#5UoDNvupDBj(P+LodM}T=lEBa>t6?uy;ewFyEL~DbMIDfyb6<1)z2EBre{;n"
    b"V;O=LXJZ~`lm<Vh%)96K7oO|iu)D270`q7Dhzt{poI;(XE#SyBRV<k%LXkD}g|Dg&FNZ!f#2KDB{b@AIZ&;yw|3HZSZtbzF!hVO`"
    b"w(=%kg%9hb(XDsux1GsPFSy}UgUrpjlVL;H6|YLg<@>cmte?-@{wgE>kF|Iy_8sW2@E7)#LcCiv3p6J|L$ds$fP=?qNJ;-Dga3o|"
    b"^DbOr@mF?NnpsX`t#Ndk;o_N2iSH*;!4>5(8W280JY)dIU$7htR~6iOVk1~vn^>?s7nIL-)$Qbuu=9=4c!1ZS>}OEECM|H1Sake&"
    b"tJUv)%D-D=|B|`4V6I|U5jIKmlBh_3A<Agckk20wxj{p)Dm}ii#t3mQ_GlFVgB}0P&itPh{1)@Yb{Wl8#Q_LuSLV_}W=9*7N|>rV"
    b"ES2YTt4;1F(j5*6V9xf&+x>^@`QIw|Emzx0ZWb{3I}_=V0g$68*?dtlc^Wn|mc|~3cA$baa-<|+2=&;(s@=5f)@#Y2)>tyeRZ+m5"
    b"pKm+~n(~mH%&8!|3ScqN>W>7|zpkFuq(i^>*QGMa)o=}_Znku~)9nh&*fOnIu)Y2)tfcfoT&w*<S7o7nt<wHabk*-FxZu$5Z0=^n"
    b"?w^a_CVNd(zv<jg^BoEf5vL3M3T>_aINC4OZ2fDrswA&@QWVcyqG)hGnAg2haFbkR`ZBSvxG$wa;V(!<S-uVgjP0&=cjbR?qkPkE"
    b"JU;c#0l0J0ccQhxf9sI{qopjk;9m#zyyrPMf=QWtyf!Ut&`T|o5<o*pU<S0SLR;q&UD^2a#VppzyY~NsO?%fW`Y)yP@BZ>umHp)1"
    b"rqpkZ)PKGPw6-b<PXxJ37<^a8vsBg3ynqdtY0BxlKN5}-N1=b`&9+N0eLvwUZAF-l1pN&9NT09UY>4dhi~J*hU&H5&B^=#*7!)BB"
    b"-Kc0neB8X>>c1(q-|i2+Nye}!#E3T++>C{Q<qBP=cCI(Vn|pIhb{bY;fVCC!+ksIO8lCUYI69N|6BI>6<Q$zRbpNCMOGvsZlo`nj"
    b"uw-*vZ2!n{{hx$stD63SEH81(0)iSTMwF-wc#29dMA~Jk$_;0Wg8YB*D~y%I-M0E;WA?u@rr#z@#{9{KjbF=elkL1-=S}^`-pNja"
    b"e^2&@n-0HjIauMC%<k|S7}b*y)8|=^If)JF9<zVm=8Ji_f2Q0ST)#<6vrp&PvnMnyCbMR8{T2J}sdK3c>>@_pExFG}9OP>*HcpMk"
    b"N(Xt_&W?Zz9%o(-02HWhj|{3yL+T@Q9!K_irQb#(ZZCekK#kL0jX99$;GgvE`uex^^tF7_^{iS{>wU%;k>XqYz0Yt<Pg-Dd=Vuys"
    b"+Lvg%5&0>maUCd1FFC>F7fInyiSfnqKu$vE4D`p-UN8EKW5_wn9kvUfBt_9lPuIC2{@@a`fIfUDl(<?Q`7A=oEtSx-(hq+3$wtwq"
    b"R`jmWFv7J&kVW&}i{Y1;GfUa8dMD?jijT=p;z0rxka^9pa%$dY(zup-12`Ht09%B*^g+^lAu(S^GGwoL-v?zXOIu`dlZ;8nO#A5?"
    b"^hm0v$;3Ga$8(l)#+x=8w2q5Gur_Zct6+07Jr)?h$wSz<&&vmL^8quZ%2Uje=qoYx!{~+$DSSPs?WM-0x@=>nETFjy>6qh+2BAgw"
    b"0Dznf4ApZsodhdLD%q<k$Cq7CAQm0%xZZNfgHmi&{v3FKffpy1VP~?VSVu`jO#M-wVlj4*cKaT!Y#npSf7Cgh<v>ar^*WfvxrVe4"
    b"9^FU1mj;HGC;?}%1JE4aYE~~$W&nIc{jtDi{cbF{F%i8p`5k)_TbEU2@mF~t90zuvuHQTOsl$y;zksN^FXh%U>2SYML5Ck1o+%a4"
    b"NnfBGzaJ3bw?57l9z@;TmqAt^)^FY|vmd?@7fURuNyuy%QjNH)%s{#0$7Pyq;^gB`^s2%GOdTEnLQ!V3SvOG+SAW8c5(CMM8>uAP"
    b"g3CyR5=Smx$lf-04wcPuUfK-(WJQtc5WT%mlQDwEAWP<o1f5D%TAE<Wbb(jOXS7&qVZnLp&kL-oR1--@FvWb`^R;7*eX5DVNnJ4K"
    b"F<m1s70)(+o1cW3s@VnJHhm+*avsT;u`@`Uq32j~Xy8$mPzgnI-*D6l)6U7E?CH<!LUw2F)z#J0>go_#Q_6Zd)`uPP9VrA#!P3Ss"
    b"lO*hVdD*k?9n;p=Ozo^UXs|Tu>@JM$E@^i+NezE%(%pG4sQy1YTuQ<9{^!G`&68B%a!kdUx@mt;aT)3b(}2g)u<?Gy7kY><>vyHX"
    b"Z{>`;(V8E%>|}^@XeY!G%}$`S-EFR2%9vd|CMgO&F&ok2?w|T7`Z;AyoOstPk9?1^cci>;xgkO{-%{P}Wrs1Y>FV47#XF_gDFRXy"
    b"G>X~V#$S_ny+=u!A+aY&1*qj`|Ig`d5qgYoi?BsSDA{-3lwsmc8SX&~0(KAj`;u<G!JoY;C0g^Q=61&L-DK(!^IDoY0)5ZZ(_@8N"
    b"s<{xyXcNrAeQ51EYJ=Mfu0w$Kebs68N72e>f33N_0dII}c6}p2cUOsl5eWi0wtF>P9L9LclSmO7P+PoPhxSv&o#ZbPC^#!N&}>Q$"
    b"g#%OEdaIq3NA~g&^mRX3N=pnHBV?9zPsU!>RsB$Fi!pL|b-Rk*oeC+cxq2a^*qA0a(k|dB!B~no&N*(#uaI@?mkQwoG;yji|H|7g"
    b"@NFk^ViasAZ)eVaV4Jr7?Q^_a@9O&cZV`;XB-;{FA6dwSOFQ{@vGohyXSLbRx(g1SNNny`0IH4N=;?5-TOzylqjN7c!V=%j;%HJ$"
    b"{}{#o_XNN<-Mny*=6BZOT?eeWd?M4#X<6eYEb@xS(u#-n!Vc$EfB7Tivh}QVSv|4TG3MuW-TuGQ5H)YGaQ{sW{)<xfudUy|I%VID"
    b"S>`|VHh>G@1%Dpx*F65B`mowrXE7I;SLqp^Wd;UB!JXgr{z8hH8Tj3cWGRk_ABr2YeeYk<{%Ek=iS)}s)tZx{1D=YY(N*)~i5HP4"
    b"ua++rikuHDE|tYK8BX$T4_&zH!&N$@jr3SdyV`QG`MECkmfVMw@`7ZU+Wi;`lbj8Dvq1XV#>zag&`b-8OdlC3HD->7A3G7GX&-1M"
    b"gpO~|yUEvMU}aw7GyEBAEX~ioBtcML?M8fz0N?U82u-xpW;N&)n0+65`iGohjDF~Gsf}6PGf7G5@r(-3%tVCT@E=JV*6)iSxswyx"
    b"u+rpy;y~B&7II0vy`-shi{l1>D)Qzx5&BarVEgsSwE8ABk-vv4bQdgmsoQ-YzI3W_o4E_s(<r4$hNbXV`UX-OyQih7{thGyIo!oz"
    b"`-LUkjaLObngjxxM8oK0Fq?~~c>-*?54XT%JQTM8H33(!r@bnqag_e+_ON*l83CDSxr*z=jdI*I+z?epkl;P?SPpu+@A*0ZX4%Be"
    b"gzMIV36-+{c`iE+fLRx0jvGgWKYMtVSSw2}-3_%*g1S7QU&3au*@q>p4>H)GDP~Cxoy2+4->HD7u@V$b6u0ezTSI!YAFATaEn5fr"
    b")m$R7DU}Kc-r~?NuupXs$KBO;+*c*rUHRyw_V&>d|9h%fU#F_7Fv@U$<Pf=xnUYvC6`p(2*OyX0I|08pe;1A`Y5Ml(&&U5Rbo2%k"
    b"GOrS<OU*5^r-@D>XvI?N`zaUhFnA+Vr5pQSU8`h_OI1ooQ8B@7=fv+j;OXh^3Oc}+V`k||v!wJ50;W$Nyt`;8VZXU-M@Tw=VJM-Q"
    b"BLQI$*8L_gWNUU@QH9rh?t8*WWMQpxV>42tZgt3$Sj^^ivvzJ%x7N@V(Rio(F1&H9_q6Z14B1YPdHNAlgRvg8gVE^1+!{KMY1CAc"
    b"*4FTclgB)}^J><h=*bYE^hk>$J(`$8bEM44Pl^KlVWWAJ+{m>!UC1)a<4Q&R+QSW^qP7r_=F^d|RETj}T?g*;;-*cn-q_vVTrefE"
    b"2v=CM5o|n>FZTh-Yg^tg_~5c#Qg-@01%ypH(9qG-JEbJwm5ABuRO0td{^UEC@^Phn+VYYg(N+%}?UBreX6N&HkyFhKMyFa^2)<{y"
    b"e0W^CqT{$~NUgRppm}TW^$eg9Wx)-N#EOh-DDG5$N{%mfO_;3Do=}nGd6$X}1z%sbqlE7?(O?5|pJgruN|S5~COS3Qu(DS@5hr+e"
    b"Ul%_>M}BTU<nHhW5lFdLd7ZxVOBVwoOUw(Aaa*ABrg^!BHFVT5?yLB}y=S#EI`6#bb)VGK1kl_<7lIXCS{!+1JBd^+VvWV!d1+u3"
    b"eq?l#l_pnq>y}WB#$*?mVX;)`TBQY1=N#1_Mplp{G=F8E?;v03_#ejXKiYk>vhq&exk8HFTHx;a!3&WfcV`Pw3}0XJ<yObA6;OX@"
    b"_j=L)`(nf@#PtXu4=|u+1yH;I;6!=!BS|_1{#|H!mj6^Mzq;Wcr;5~3-`W3(ru(;@>fU!Y@3->sH;($Z$-Xl~sK0JqIqwSU({2Pz"
    b"kwNK+SSDpOK^BE;=qIs{o;fvC%aM%NG(6x)jxnU??IL;7r-B>mpd{t)Ex95|SIvoqvwdE)2oB=lQ=~QaiT^!vSdA?+oC@$9(Gfx{"
    b"`pkyNE<_6$64)O5#hLVh=$-~mDO(O&@je`HyVSWjmtiJ=`oxR5#SpiF`>{XxDNeok+Y9w%U)U16xXU$zHN<m@3@QoSml9A=;i<3V"
    b";lagjA|4$0daqXJ(Wbs8XMB`Qz8(qv$O##KJ%BN7?8K!rW>2DzK$}bpP{O8*=jP1|xZ!o*cJu}YYo2s)O+vs??tzo*iaAzuc!$e@"
    b"JY6cWKJdHFEFKE4xmLMcpZRgxy4_$NmV0m(a;*cHiJB^@2_Or{>cev4bDLg4gPkn5XD@!m>MOWpQz-JL1!X0>xP!dGc{|NN)Z7rw"
    b"n4L^0ebn+EJ0Ryp(&dl3B0q8}nV2zhPBFto>*35uQH9$<?_0FyN%bVt|I-7j;Mg+BYvI^F|J^$i)>nUjT1iR&&XTsW;s~fM(tHrt"
    b"ZC{Gp0D^>aXI~2;x6jC8XbJum`q=Peee&k+dIxSQqlSWK-A@b*gCv+WWD}`z<P2=JpEek{(letT;fr3WLhsml3rxukT<E~lV)sOo"
    b"@LRL_IZ6kX7=zI2;m9X&wC1t4<@O$_m5^t7b0G=dT}i)edeBJNncbza#E-a}HzB?<W#3Q-5F8c&-WM1s=C*KnKV8E;E1;>n=T+%V"
    b"sbFsNZ2y~fTEncP*U{fFJuM6-GX%H$aca}f=v;1C8wwb*O1H9_3OyxjtmsWMBSSyQ0=u{H9>MqHi$UI4*Z7AeuYF&k&aa7eX2%lT"
    b"#G`5!N_1}$nMdPwa*0inaR?&poE{Im5+nL-?g!L9NgCMc52`n#{`a4w?H0kDfw~8nS5ImHn8f@N0s($ELKi<%u062b>G{1dB&i#C"
    b"?jWku@sIeFzuV0y^xKU_N%+HLzf4(>Z^_J7R_!K%ndT3ROcy*?XHP9;c~0$AkZCUw)R?nLa<rV?2IFyTTbtFs%4V`jn31Zeyb53I"
    b"k!;Bmki|_aQxxf5!T|Cv`cZhAHve-ge;D~GG7%4qp9xp?Vv-u0D`x?KlT%Z8|JObj%2V0J)f>gib|)fCSy{v1#1nG&Rj^ETe#%q)"
    b"Wwlt>kit5Ongz{lqE|5n=Kopg6RrXWX@!>O;mx7_^INIh%H{}pc;?3@bYTkAIC@JgA-$g~w_OF~6CZmOJR%TWKp@Z%7qAah!E-Ot"
    b"gzDPE-43$LbXDKns#vq@^Y-i=Qg|Zi)6LVvh+Hs@$15qJPp4fT>(#InOH5}A8IhcBv!td~XB+WS4!xS4!Kt30sZjYf;ew85DbR=D"
    b"1GO_R*<~1JnRWU4s$ypjJt<SV5zWZ}ak9AB9W#J-CqDxJ<SV3ql>>+7dW>4B=dboCAaJid@PL{CIrT{TEw>orR~FCBGkSbac8>Z%"
    b"5C2)vYdyzY#{1>x_kxoGBm&05a`+=S>K+Y85_QowZ<HRO50__7WM8+<0j=*W0_HZocG088Z`ao|GBSV%#7#R>_|$qVcoJN2{p)|6"
    b"w-cHMcIrXTurT=iozdtQ-@3(2xPq0Zt&^Z^(jF^oD=SDv<*1;pv{=-z6>ebE)KsI^*M^7hug4A&)Zzt-f5TS+pIr-aWW#l8@-<bK"
    b"TNqpo^q%K+&C9ZY&5()Y=?9p50JgUG*}~)gc?USNJEP}-m^OtBb%~-^FUV=E&N@1t7QVUna?Z<r8KXwUov|<*mN74XvOXX&!wucr"
    b"sI1(=2efEi4q)b+$uMOZvgV1yc)a}VMXL~Y0-tZ$xg?EiYC?F#&a|L>Vtr?>A>Ua7A^h^;uZU+}WInO~%`AF%_PhHMk9fcNVLU#y"
    b"yGQ=dpT9fc@CQxiU4wkPDQWw+-L{aw56fidtIBf+<e%`bmg+;N>QP)=IpI`SW<!nr!=-N6T0ncc71$!}($!Z7)htx|ABhDAibpi?"
    b"^6dPnfpkU|z*$p?{Xs=;X6+nwr`KZece)shUjLtMk>vcwd2jXq0r$>!Xa"
)

BUNDLE_DATA = (
    b"c-kcT`CAeQ_dbrhV{S+WE|VK7PN;~8qlgP2-~!f6xnSD3AquAD($n*vCdJZ3R75OI+?p{Z7Z7kka|A?0dcrkxa;reorlw}*^%s2R"
    b"dwqX9*L8k4_Ye0u_kCa2VLT}8=&q*mJrrH>(=|f;z7u-)f=|g*Zh?rKh;ye9mF^d|xO*48N@F3Q=-GlRvuNbWn+#!2!9tZDuWtDg"
    b"Np36voTytI_U?`dYdH9#1Sa?)^Kb8CV0iTqqyV%0U*<sLG2^b-=6EZ~blvNLh13^;?pzlRVNbkthX;PS{zqml*AF+nL+>xNtVfQZ"
    b"9YhR6fyMYyeN89OfZaKR!%n>U{F8NynZB?=g4xPg-bW_WQ@U=2ZUHR#no`JfuC72vhx&0Q>Ib;`H`%AYM-HOqXVC5Fz@uP(R*~-`"
    b"-jZh#u0at<iG62I%)}AJFGup4a8GtEsY^g7!#Z}+8ah+VKOA0_d>Rf>I1_d2l-Vpzo@EIk2|EtC8<Am;Uv!tOW$wZw2wL-LVK0DQ"
    b"tdGjazr%s6Lz+brmLS|_JmrIZ=LP*z4#^Pj66{}{m$-0J2*}&^J^#;iZ`uwfJ;GkNBq6Q5c^4pHI-lf?Sho20TnY%4h5H<11N3nf"
    b"O$4gSoF>9HJpXvb$=Sg*AYyRU)6mnHjg=0V%uC{DebJ#PJrpdf^4W~dE4us#qU3m}5}?XHX}fZm2Ki{2M{F9sAjOf&$tFf7)q*$1"
    b"eth0_*KrffbIZQaD~>wJFC11qfmqCv;<upZoHzOa!+Yp^ZY-%+BIC6Z*JKGogvG2jHW-c8C1XP5nr!^phZ?z87S9IS!@qEGydvTo"
    b"5MeDOG&b+(a!C=|z#j*|muqWIqxbI>S__MU{cKQ-H^OKQPoAO5BQ_SvtAkmCW@JU-21_^g^$G;$szrP`s4b%T|8B%yu_8C-oG`0X"
    b"tQ=iY3oK;DerJ@jpRg5915g#2_>P^B;Vpo0A+b0|9KQsY`_X#)Y(|tQ(jDybEng5VQIe_G&8;xb^~oT9)_Qn&!2H?9pG!QFogesD"
    b"yy+?P!^(SA*|u9Xqs1Bf<@;N}ESj>I7vUnx|7o;UWMxb9Llt(pA@7!+Y4K0wl0e&q)HG>o^;K(B@0p@bc<BAg9^g7cV_kxjHCDU6"
    b"y6X3igC0JJ#=7^C%*WdzyPRX)!nh!H`Qt=Y8i?f*wCt0cWfL5)fxJFnN&MTPk~mO!hZDMl_N$p#3bsI#BAq*Y|1h;$aZZvHH5~d8"
    b"0wS#3iMBzwx(27uuuEw6<$f1>&uw_DHbV7mh>r~u(&F^)yax5wN)D8deGyc7uGt=J*v(q@dM%eCrln4uXAZWez~zdB7f}^iAXb4j"
    b"Px3Z%qa#{+Z1ewbeA^lIZWtn+1+aaKvC1Qv?5H!4pCPkW1xyBk)WLhhn;BuF*@gY|ZjG6VqD!@P$bPH@G1!L+Xt}FX@E1oB$7C_?"
    b"v52o{0rPjQix3H^zzX?ZmtBT_&emL%o(P`LtL6W329!|91FjNVTq*5Ih!KGE(LzJ0=?3W7My_bw`26D9GagS7FuG;w$H|v`J~i$J"
    b"0FRfFtGLj$M&n$z6t-_6j9CQv4EH;HJ<DH1x_X9gU1e5%`jGNp3oRwYggf-P*JcJitZBWy&kM@h&+}0y+E5jZhq;B^)evznJonJ1"
    b"`-6J#^NXoKK49B*dFk6-K*mcmRr?mxxOo1-TT7=Vat)}Wc`o0WwkJw8=LZv2quJf@udK(hZHV9t*O)!A90<u^QB?Mr8(XjZL_VV+"
    b"Q^x@0fQwWb+9B?Lw$#ic#uo=pL!|owWol#CxlUJ@wY+Mov|uLqLB2@d{ER-UTt<d&u>7AM420>P7h5u<iD27n@}frogId6(h^k<t"
    b"dBG*OT5Vc@R3JTkYo85)q(rCQf$?V&#!v=Di6xt1^y#ep-s`r<fp%DI&Q3c*U;J^os9ZChP{j1n*Ij8fbDv((U+sGEMrO%4V(q6F"
    b"nZ}kDlgSjlW$ZA>NBj1FAoLj{IS9~W$6uH$$F4@7ShThaK=6+kL94l>hgz8-UP7pN(4Gr?3y#NP%{EDKoCZ+zxs~}&R;m7Q&>#D="
    b"E%x*ML;)9n9NluM)PUeSl!YQ^4J1(@u{?-hRzOYyVw{|Jqaz6UfBf*sBTx~Vi#PWv$SminmgUn{(3C2P(|w_2gmG*X`&raXLW5+@"
    b"vZz)2s_OLtvvTZgcpc57f?c4X0OLQ_IX^bH;7UQR-4Tn&H_pbQ3xkFSOEl=%a#GVPo7NzoqInuFl>smnvQK<Z{9~562|n>uYxp56"
    b"4PV<op6QmQY!BAP%wBW5EhtTnw%88>K_maTfOWSbW`?<Sw5p^LKGujAbJqG0;j7&<ov+n^ZZf?Ad^7gM-CwvnFl|;{$V%t;$MT+A"
    b"qC*ZLc_PFr@HEZmakOo@pL6Z@`9zF|GkuR$Ra_`P#|eH_WB;f5a8E0>yfHy6><wIQD(se<<NT^chLx!g%q!X}UBZz48xh$TdjS&t"
    b"ve>ha0dtvyjn6TsGge~w>epL{rVPTW1v#YJFTIeqOkGCMT=Dg{JHmk_O`bfW<2=?PnYypj6Totq+)vhU9i&9KhN5+1y|_PsV&R<H"
    b"2-3~ojG(6ig%qYU_xz^uxChagy?Sxgj3Rf2aj|HA%WRTl*%^Q5lAT`id>0j{<*CfnCsWlfJGWribvWHmkO6rx>f4fhA)LN3*kaDq"
    b"I*y-8_k{n&f45~kP?MH5J|dUj1A~FwFf+1IVhnYjE9i*EAbU2rK09NpnVthT{u$2@nYAV~v3h>!1J9+Q$@W2Q`{sGu;PT7wg?>JF"
    b"L4?<Q-`=7ET79Mc?2_*RtVo@+z2q!(tL-?tIz%ftbx4gK+U8l{j_Ls$gRUD?xU-z(FmpaOwbt;Wo1~J$Oy<G5%JqADF%pXg^#00W"
    b"_mfsi8n$i^4SrY_YgQESIPx`F<s9pc->>r9n11E&8XFm;c`_D<Fy~8;1ggw}gYNS4yR-ZJf7Ar&n03qYqdYj$Or3~(SNVo|{U>H}"
    b"^yETyERHgPPgy}<zF(-f&}j}!z<;=>A&}9b*=wGiyxCSdYMPcz&WkZ0_Xu0Zg~`&t>|!%CZtYK7f`<Kw5Ed-F1#dwfD-oSL2r9<2"
    b"2ZQsvmUhjIU5y_`9h}NaYf#Df=<~m)&rLcefmG4T6Ty*Aomm{!6flPldDMQ;dZV=PkqhOmnV}WxEgTK5Tt|{jW6O(sgrB`c>s@hy"
    b"_E#QQWYr?YwND=#^}7zkBGugM3;F)i@^c1Ib6d1oQU3LQCfeAPQDBb(v*NYqfz<_yFl>}$`@|d?5udP>tnB<r71hg~A)C(oqA?+_"
    b"h@bC08!>NPEOiJy&W9x3_ULV;(NV<*Zn#dYL1M`9F!L$u!mM|`Vr2TH)WeIae1Do5o?L4233Scy`1cNji)uYVi#x7P;;?WXj4%le"
    b"1GS9E268E82hWC&yhV>^D^1FC_nx!)#;d)|Xu$kpfv&qnVUj3!%bT?O9R^r%Quss`?ezkC#DvIaHchndikjPJo370nA;%#3CoiV3"
    b"_V|UdF#YWn?W80T8u`zJ?`_T@QZlEDm6W*FFFDRdA{Z7m{auGpj{vPjaYAar)_BkQ<xl8ddTTqoUUMcZXb(YN*QKH*1PPjvVeo`4"
    b"Z+sGXvZ>6*T(JxhL}b)ooM!3Z!9LsNIzQf>brsmDG?uIJs7(r*w65mBIzxltj2Zm!{>I_uok|xj<)8~aq(Y<T3158Zn0D5X=yR;&"
    b"98Ymf!#0D;nsT;sq%sBg#Pp8AfFeV~_BjJNamO3)0x2AK-{PF(lEwq<qw;RV%(YNGQ`nBHUp|5rtuHbTb(?1$amHD6-YwB<D@Mha"
    b"%+Rf*#|0VAb4j)EpU%A?M<&)5ainVCZ_Q51D4$<M2qD#%cvFi^99^I?$4t1a2jeaDBus;p4J6aybIB{tIf*iAN*TBHfaWwWdT}|t"
    b"Zquf{UJi5mO}VM=xw8{uaUTBue<(0C6tOdYku6s^l4CkSck;;V3|Bzyxuv@<2di|^VRu6~aHqR@s#s=<`PMT*<d|Z@<6g2mQo)(i"
    b"oNeaq%Z8|orNybLORg&sI*nH%_{e_?c6|SI2sfu#Z|{yTXc;yyJ#9Z~t^nxthh*9e)4w+69y1s$cksOg?U(v2#vwx?J(6DSm|p)H"
    b"$~?V>xIQ4wyV}DpeEo<XWjF|GdX5;ZQ)0y@picPdH7J->;8j$OeB`>@jS`5?bXjY^)F@W@-5Xf$Fv42cG+)7HO-FL@n~R&(xXdN0"
    b"z#+?|1pd|Gvt)<TZ5DZpmusm<Uy^TRS!t724wX(X&t*V+2YE-`=bAeplM;%X@y1Wh19~@j%iczib3u~8rS9T%?p`2|BdT3e3iE%9"
    b")Lm|QM-VKx8$VyE7d8zVkQ&NEnR%~Te3<+-<Qku=agR=^)o(gAlS=Ny4Kd^*`m<b8u~?51kM&O8KxU1n2zd!LOBE2T;i<4L88?qX"
    b"yG;y<mg;iJi4{-DOk_N9x3Qj@CGaecMG-g4!iCMC9H&L`yts&v6>VCd5ZJ4B>!F)Er|1WY48LevmSYKTQWIT--w5|AWsKN$GthtG"
    b"kS^<a_fN>{>!w=5ym`YCr4m#;l(GnTj21SjFBT8a>vYKdjRVoJl8ue-FpwyL9<DU921BZXQAdfx_B+}$M6^iAz+*blS-rd^K!aKD"
    b"@szuddp;y@T@cPQuQ{A0txjLP`@^|j1W%j!(XxI3t}aC&>PnkF`XEaOqs_uiK}Ptc=A6hKhlnr=?YR{w*p+3J*w*gJ)Z;#j=+EX#"
    b"5PSYsV~@eHV!np8?oP-8EJs)N)I#a=&bOb7xg4<tYa!U@6c<g4aU~bK1r-!cZmDsSo&#F=(%L$#Z^40LPMz8~7@RJno*<i-IWSBq"
    b"TNQ4H5I^4a-I2sJ=yhWO7CFH+tkyzjpTDhVA$6M80o@Rp*aGByrcChKfA{i<v$BwPGXNUG5Fi+`1~U0MBXB!gBoHnr<0)QQ(X`gR"
    b"6>C1cJVwn*oNiBv?#prOvIjvXXwEA7D*y~#^W`93>rOR0NHX0SxSm)py8$m%qnJ&-z6Km&ZOruxw-(YG%!my&S0|2l4%8I7J5?08"
    b">OI*-stHqMi;my{o(%Jm(RR7e!bcB+dn3LXVPVGgR;$0=T#tD;Q0_AFahm1df7xCG*|a!b$`7ITAijw(VTgTZ)13bO>Z@zU^IM(%"
    b"!BKr~%@=cBl9kdn{rR1tO6U~3)}kf?LiVR>A^%si!JO(UJ16~y1!c*Aj;-(gul|*BZ*$xNm6<TLWAkJ6e15A+9us(9He3@&rN}aM"
    b"(0S$mOGzJ?w#e&QDcQGvH3Y_Q6EZ44eY@Tn5$R6TWFB{MjoM-P8<@rV0k875kg2q*IQmAoe%Nf3%WRj(D>bJGm+1Z`*ynPy76P-;"
    b"{dQc!oxPF3EAj&<mEGztu0<YJ`jlS(zxW@YFPdS)NZ=fcmj%!ATU1!P9sh`g2gy8A;l#fJcCWGNP_8x$u0e_vE6FyD`BsTQk+19V"
    b"c!=yiprM4XLn<1X9vSz{P#79^t^>Scssbc>E-&sTe8jkoC&Kycq<ZkBn-Ri6b3`f$8S(^S^}M+y%5JVfxAaOGE`rj?x#7>pcTm%("
    b"I<K&}k3+`@2Y?aLC8&=I%5(*j^R_v{efnrTVa`#b4PU&{AA(-;swV8Xg5aEfOPJQSd$n=4SD6C5W#mKSpG3=52oUNI2gxMI9VY1u"
    b"x&=c2`IKo+^-qkGjeDQicLHAG60;oL9^os6_T8~J9~38@Hg<gcHMb?+hF^{UFlrfA1=6)f4h#K%Th0E%_Pz~1JA&-+_e7B<(kBRQ"
    b"w8`6ikprsEG%fGzTqc@=3jY!P_$kPuX6DtR{Tg@nmh~l_$GT<4WB+F%+gcv2bG-!&-ZBwPxOs`o2pVzSdCnOvCkQd!U#!`fmaY0-"
    b"Zq1EkYdQ4-XwxbYi!MKhdJ`sWx0p1MIYarEbQT#sb(#ME%m&>4htF6-#%n)5Gew5mheAq_o)@Z?d;dv8lmactBrt?y{h-plqpGKs"
    b"!m;_u?@2e>#c9<0fU+|O+^XFKp0BbY^uM9iT30{lUC@Gko<vX8i8?Z$SPb_lpu<5IeLLJA4Xx2F@QY0b#1Usj{q({YOvg;I=xW0`"
    b"mTgntLJd(CR!!3t;luS7L@;rorKOQCN`9rREYhB(nh?ZCwhUru1mn)Lo}Yj1)Iy)|hvFI9_CL>{pVii6-1a?G-A}=6zK{q2#}vov"
    b"B0{1wDXzu)xOEl-E8na{x;|+RjkN@E5{yN&vCtbmfRp`z%uSz3P1pLF;Oj)@l6(+Cx%ob&xW!yV$2|t6W3Tr<9z$w)-5a7aCx4}%"
    b"oksLD=&AsC`OF3-ufvQk?l(GDM>cj!@5nNDPOrBweUYBGuk0Th=`}DKiuq@+q_6;JqyO6OG@(1^B=AP5XWrfpw{m9;h=rhm&NO@@"
    b"wC7PjblO@A_ET2FE;zs28oclOy4!C8yME&kT;h;8MhT{evgA7m>pM1Rx8}@)ys03v&(6iF!R~zE@MkIAotRb%rrA~yJ@MF`moF@o"
    b"c+Da2d0<4I)5mYiLwe?nk(vBkAW<{LtwtX-ZXkKDzMZzI<|7s5Dkq#Yw`XP%zO24BvX|;@o6M7WyY6B>`1pIszrw6b2=S?|HO~sX"
    b"XIfT=z!Np^gD`7hU?Q9X&Z+!c7u|UO?$__EcUi5D+ExSH)4ogW`j1PxQ;Wzn4Pne3JUfQbAZxOKLDLeTsMvUb^+c}h{NI>eyM~Pq"
    b"6+|Pe%_Q3xk74&L_6r#Nv=izJdgLk4hFO#>$Z3+~mJ;l>nd0K-RjrlNQOe^I260V&<D%Qfo3PDZgGB2cvd<z7S;LB0wPbsG*KXlt"
    b"f94pW+9xId?V`1;$_LMzFC_QsBfV#O&FP~FtxmLO()p6mCquQ@OOwez7kp!V5RTc^+#abZxX`=gKX1d(q$VAV=zuSJEbduv%<-3B"
    b"`F`+q7(O&Ixz(Q?$}>AgPzHc{n}peYdtp4+FGFy6^<XXsf8LqszFsV9tND6f8w;Q=PUTwQal9(pX@**B^qwCQf42HL_D%}cmXjJ@"
    b"$(Ps0_>6s2NNX)hGC3?~*B8Us;+~~??Dh2^al&8VbIDqV9u4hN<qJWXYk|lDUW#j8Ke~~*I^ffKWW9ly{dvmk&of!h&4s4JmBLtY"
    b"7rO~+Q@IAey7hT_{ka?|_Y*wK?7r$-{rF68UXvXD)qG{(%0<yug{4o?#LNbB{?*bh!7hL5VM<BSUzXSGstae88>+wq^lv4SEEjWn"
    b"#6q8}FH@l?*rd7MwI|1Wi)L1=n7m@}{_V(;)(_wLC9eWx?I*yRQ$>)AeC6qf?!w&<s=`XS%Pvd79Y{;40G7mFi0FyEdb|}vXalGp"
    b"x2Apkt^tnpJ?zHyf^mJ5B;v$a+2|H_*$0<3{^2{VP_9XHIE<aox5!eyN^;N!w_~+e#L}#e?pb);@P<9NgiV4@vXj-!-?D!Vv%)6G"
    b"%IxD3>*8>)rUTWZBU?9{x-jR80*EtPH(Xnh8{wzWFbiFeQp(DWh|D25K>KSFU!KJx60O`t0TF`-$BP5&-sGftpcVaaAM+%#D*t~;"
    b"dA*YTf|Nz<8`hFT(Td^h!?$z|^IE6C_oDUj(r&Xn=HR~XU^K)B)v2hq#W(kzMT46jMNzBHd}tOxqS|aE+x24<#8BZMi@NT>&?m#T"
    b"wW?%+lPg5XoyR!{>@+7Rw?j)O6kJUA^icj*``(KT^7i{84_IV6<2mUb6^|ocBy})0ehmjOO7mO25}}LlIZ={#!@Rn6i8EpzNU7By"
    b"QED?So6~=hjg;Fe{YscJG~smk`ORO-RKZj0&h0@VV7{jM*+FrllQR*DSn@D$A&fma|K2p6u&cw&JC>_|Z-Q6!o(;afsYsCE$<Ka%"
    b"c6_PK#+{Yd^x_+lW{wsdJV5I8=RYU3U2xa{mrBODg4<1MWvh>S#YlBY>)tNJ8P8_L+;{-ctKo4$3gF$GqSngOky_5dG=YK=H@BML"
    b"^NXQhR~CH5T$=-5{D~L-P}PyG!7AF_#k1L|+0TLM$004dV?dMY@@pPhZso*Q<aI7+r>A$4VN4XWxtx=gkp*Eb5bK|>fH04Tt{EMx"
    b"ZNm?uleftjTIhE_EyxO7D&p=O)$W{eO^D$PwDNAT9@o~qVc6hGYaqQa58szpQ?ZbOREbrGl;rB#3wLFbUKk5(s24I`zpxN^Ezjy3"
    b"x%^3d?8G~7!}IjXj4Xx=>A=}}fP+>KUoCC<RA-@UTV&IJAKT=PbzIqSeIYBEsik1-M(CQF)Z8V*PoyCbyxYbg0b%|b2i}g#sZF67"
    b")&0I-!}Pb#p}Td_14Xoaw^uP0p(gVUlKN8@S9U8)&%J_pz@!!YosBh}>D842#Lczsg@2r<#-0NlWP&!znT>ZTKX#HlyP`-RF2B~f"
    b"y0-W_BhengPI{G*2JN(_t4>@$k7phL-0v^-&Rn~1L(fjm2PJP9l<ON;ldGFDg4r2126(xk6XpSyhQi;obZCs`@_5F!OA8XbS8?^1"
    b"nt6x2i3P1#tK$ssk(0CX_3mOmV<0GI#r&fzEp-EVU$bNn`Q>uS$dx%~>QK=U7506amLd0-=3D5~TqouJcv8*|#!xx4Sjk4pf+Fml"
    b"*q!kQAt{8=Zu_<WzP3_JN1=J>xC69DF&Zka!+Qv!dFf}I#KMEtSf7pgM*)SGECHtd_-(8pvMSS&n!sZ1u1Df%e;xpxRPAjLcAVgO"
    b"UqE-DjWxXI7100HTOsY!i(eCZ>c&22ZV2r_e#%;DFP=0s|M!p84oq`U6?e$*-el6u|BG|WpSxVgw(bHvun>Ti+ci52sh+B(4tlk@"
    b"^tvFG@|ar_%Ew%0%ViHndWZP{P-PpU3U+XB!O8u%cWN7J6@7M=FC0sLB3cpidl&(KcHg`RwrWDuKG1n1{G3vY@B_Zqgto9}vzNC+"
    b"!uJ-9d^(^1+r4#Mr@gL+SL;Mf$jmF=w|#zWp-5;0?_~?4Yw~XYmiIbp_-5f_)jKPp?E2$f_|nO{?*iGXY{1r1`pkAVche^`W4^ZM"
    b"+EHQZhC`M;A`!UQ{pUDDxsG<?1Y0-JoQn%ActNut<6l(HbQ)J;Wbo>9{N;91!sgYB^o-Cs`1y#RqD)()ZmUjG*=ChX|F{hCKCPO8"
    b"CW>%*(oyh6Ej)rtI43C(bk8ye&g3|w^tz8`uDDmSv1EGUmn}ghcdMHgHIM+iZOL2j7PdRX-$AV>E!N;xxQMjGnvIMmmcXE>VfLLl"
    b"R3=6I$9|m^P`X$?Rr~Qw>Z36iTU6R+CAR+aHEiQZT_LUBCAACmdC9S4LCAv4-#F8~>N#*iw~?ThG1FTwBg1_d54i57m4N7te7+lf"
    b"61ngoV=So6zcg=6W<H|jQo!$OLn8fSmB;_c2h$Dpgf;i2zNEgP432I}t1z_G+Bm25h5H{^9(1k>V;YRgY_|(h?*&#R{O<PB>9Mlh"
    b"4`-ikJJ|*ot^}9MV<aQLy*js&Vc>RONqwPmKuROVwAO)>n}6Sg41>&t3rAHYhnFh`e%(^;!-W0UlkTMixM{8n1f_<~>lwoDwhMQy"
    b"wMkvq+4}R+X{G>+e%cZL_3~kfz+ASm>fnkgS@vUAbO!sH%UJZjOr6z-)c-d%kZE7F8Ppl_y`N3%tH#oRJC_)d1Yps?v9*xYSlj>B"
    b"`DQe~i4kJJs#bY$tjLWq2~B96R5V{w#{?d^-|sy0ap5NE9E!1U(s<M{XCE7s$?lvpS@v#x$1XskwbvAjQACV$Qv+u1I<@RQNh1NE"
    b"_c6;D<<~MfJG@DHbUmX0=9-fXk*qDW>yMJ(zh*MdpZOL55g&EM3k%-RJM8aa>YsC#qvVotXV=A{P2+*<gx}1~_QF`}P{?r83F+38"
    b"tt4u?srI5<t`UsC<Fd5T)kqG|a{$5a&*o;$#fVh~xW{S9$Ng0-%O~MEI53V*bmfe4$kFoKht4nE&b#iI8MycpjClJ@=k*xD5dLMu"
    b"Gu+RZHLw8A4TtCLdMbjKmlZbwY{?rrZGt%;EeMf}u|rP?`6uTiY?da(`jeqg<i7)eSAW)+5r^pgL!*Yk`5)1T>lz6Ve&{`O*;PB1"
    b"N(=V-^uMN&+GIkvb+CU=Uwm-R*|Cp{(?b;0{j2{}Hl8}~3umK2_=CW6<cUZ@zge`O6zJ*>`ToCc!hlw}CrQwR6jZph#4jdZ?<sN5"
    b"1FYp#b8LhQ1;qF@WU75MV*j|LiE}&Z{#dRXa~1B@g!;t2L;(IX{;du2a5khrso@Or3JRrj*V`A^|CRmGs>r*bhgqwO2WhUfG>R6<"
    b"z01NSUr13EiHnX7+^l@BY#CCgUU^yN3b-FmqBmu1DiB!^?NAjqx4-W2y4Y<RFdgJsUE0|lIROfzP|1*EX2#IG1Q0ys$f6rw22LS="
    b"lf_g3Xnq>tYEft5+KZ=z`{zgGy<)fA6f5@)y9Z-%*7CuqhHd9#Zit!vQCEM-r>P)W@Jt(0M=lQKo&y$f-21AWUl=OSdXx%Omg89B"
    b"QFnatYFt5GdCU~My2}$9Fy$0Zf0qzMkC#c=dqO|D<$>>9WWt(%WvBkCsNTmo02|2R!Q618(b83bQ$&@wNA3JKwiz=I-$0Q1@s?2-"
    b"8+56+Fd#HYNj!JZO?W#lCwTr$7g7yx&8T^A)!}z4Gmlm`Vxjxm%k><u6umo*{p@AUm)lR}V&!d@V2g37{p4t8CwV=WE>xdlIR8kz"
    b"a#fbywW^P`dk)3-&T8t5qHKb@>l(f11{0FjJ9+j|@Rxv%)%OS|zl8EuO6Qf4Rmy}>8f%`6HtBptW9h^$z+<{L9B2@SuKIzi_mRk&"
    b"X=_&4YE263)NI7@_wSTn4vM)yU%{Sq*F1k=@b%H2?M-_4Hrvk!D*7vJ^gre9sTG$_l5SY?;#p88syi53{N4+Z;S;fgyBm30N#fr2"
    b"bbb%iiClk5X$W`0emgj+lA2?8seyRb@a#nN$yGlh3A+-dvhO-K?fr*2`nN^*uZUa%CdP`<6!cmwjmy;~PiG(>Ih2A-$R#gVmLbWZ"
    b"VN5dDeYQXPXRQqrg8iA<1UYPXx!aAI$oze_Ozg@8ieqOxA`@yyZu`GY?tcn^XMhr4#iK|wrfUe7mp!H51ZS5h>=n3=mr-%VPd77A"
    b"HR0iw64)~3BS$Pn0xrl9^Zk{(@dT?4*SyW+_zNxmU(o;NKtz;vxMRVxwWzfHBfst`0i09(y?#(0YiE*O4!%g;=z!5Yv#6IWCCe|K"
    b"%?kICT=$Q-fJ9|{#7t}Dw*YmH$4|^sW^cV;(A3pV^WdTW^IP%5Ukcyf{NzBa0?j-E7Yo6lT3KuWx@JE4dQbB?9stFEeoZ8LB?L42"
    b"!IykQK_e^ImX_Qks-4JLGHxfNk=`;`WxFBqWECwZe&JrJI(si}tLC?6&P}g#ps>@jrVyZKk%3UMy=tLZ#}El!{&(Kv2vjUGZxh-^"
    b"FTH*)D?JPL)AEw_OOocfRw;u>5eN#Ymuqtz4q+$;(sQsGWK+%HT8PHP=z-;@_*dgKQwc@$<{}Q2@>Md#7QN(RW^puIV-=AyuaOo#"
    b"m4^&A%b+FUpMzW=AF^!>t=?Z=eiz2c{N;y3DQLo4aQ*S^C}_iU<gkdi8JIE~7@9mC`&DPjJ(6?Xen~LWPsT)6sAvb>1D)2FQGI8U"
    b"{zE_JCEoYZlAH7Nml{A5bOJOI=2X;F8NOelnR9SA@hO*BT;5E!QX5?_;%@S<!a6Aj7Sv}Dp(^z19QP``TEF(iYO57OxsbSi2QKz~"
    b"60(>)>Gd&fK2Ke3!HH0hz`P#po}b(O+9B$&VUMla-)>Vd><h9UCv|miU6<-|ugr~@w{GO$ileR0KJEBU1Hl&9qQ`<Wo;Ky*`aApW"
    b"!$NfY-E*9{4GsT^Iav_`6%{+W9(vu}6i<FVTXSLzzrQ4t!Rd<g2^Wh`f4KYDQ@{{ef;d$gt4m=nhv^5bXMQDaq*@K&u4j)RGPeJ6"
    b"iQo81VNSoYygbf)JavDX^kbVLm*do;7Oz{>6S6X_*JNN+)?7g1VS4?qeKl}HC&8wkf-ot;u&+xCkr7%n7ozdsqy&Ahg9mFO5F8RB"
    b"?xitd-3|h^*mbVX>1^FVUWiDK*zm=l<;*l>C*`*3abXGP#-+N=Ydy2wV$7bovPtmxAPLu6g)h9ExbkN%XGp`PBfqy&rz$s{(LSlk"
    b")os1rAxHl!99;%BKZCU}yKdXtp)OklUzcXx@k<1k{QBOz<u=Qj)Uc3XO&vKn<S;WdEl^oYGNq>Aiovp#hgf`9rZT>!2^&HGd+LHb"
    b"Apu3)kjm++OZVaL3bmaW*`w7g9$;M6R@*Sj$@ia6_xY1>&RU|^#6|w|aLRC5Q>M?E9Ga7FU9BpLvCOG%Ty=W%Y{hkc`k6%J1nE>b"
    b"!wg$zCln=vj}#Zj?*XtQ*{Py_b5>G=e^pd@CDbqz@JleoS~!%bW;cZggqkE*);jZdU;pr7@Z!x)bI@Ya%Gb-P!<av~j^y6+)}4}>"
    b"+T;pZ7WWrAP<h`?j&Js{_+P;r>th*hIO?ZKzy14OkUzWxHl5wtY)EQs7^UK3<OKaKcRoRz7nB6D=tV}vYn8u}?dBxRS{B+hubK$l"
    b"!k@3+B5nTAUu{$t<(Ya7{5*?YGJ}bsE*ifA?HlmH*WI%c#@LhoY5gV6-@jNmt&0lWNF5peIA+c-$ZF2YX{+rOKWivYZZ&75(p)om"
    b"zw$E1<L>)K>#JIxb$jEtx@;gIY0MJ#Ti`Kc2QvP-!Zv)RCrBn?<PQ%Xxj^@!EaCzG65f5(3Q=@I8js@U*X^nhA9_7)OY)FzTy0We"
    b"apCKD5^o4savb#2@3$u{Hh_9$(>60aoF0hJk`AhIYyI4cC5;)3y-&?-u_xBDYNMJ#$z>j^Y7c8_@z@h5B@gnOn|Woaw?|pERsYW^"
    b"Q;I?TTgOW2A;p;I`EyFcH`Ue9t<qhNKNb5n*HSW<%;NAQ0lj;xXCpqP+a2rlZDDRkyp{gy6*jA_+GV4XzpYL+*Vi!14$*d}refTb"
    b"Z{6R(ChwH0tmXnv$<x$plfDgZ=sRP*;Ey6pzP@c(o~KIh*<`4FOD<Wu(_0e#tH)tX&RjE7I-Va13Z4H;mTkF9EldnzaHd>e!V*_0"
    b"3wBs%C2L{|)Yp#h6lYa-0^MiBVhig{HtVlQT({<$(R})~h3K94fF*QxX#&{3lk*XF8naF=ds0&q995NKS=sM4u@BzW8Sm{LWWt^R"
    b"Di3KWro&voxGU+Y7V>%)?Y-_7d-Jn(Jrl8*8gIy6{o!ewwkryd9KG4CU1Xj8*^?!O?guPGz9elz9r`VuQ};2c;9bSdv98C-?HSg+"
    b"+(hKqq2KLH%;H`jsqe<qVZ+kQ%{j{@9*4{cf<4lgrM>5-oU@J90)voXzh04DXg*~!AYuc<z2Ek{*J^}Un6C;l1TJ4obonFm)SMii"
    b"NtZj)+<wbm?J1ns@g0Iw^`!71YiW%_sb9AGJOZ(gU3@`2*TiX#gP6Wnlt)p)h`Z4E6Y+>@itKGoPHNYyl_lNypzg|&k@%8f^6`~9"
    b"L8w@5-sD)yA8C=+#0AyMDn-#kgi%`eXCwR|M;IapyyNdnoT{$|*Sy|axg9e3Amz?ja&|oP01@1bF_|)-lqEMuHUFVocOa7d=*h7b"
    b")nHEaKZ8~Jj<N`BiR@XHbF~*}<4VPmt0pFBYBhRaE$8+O5`BcbCUevRx{lJ+$M*qkwzQ5FHOC*<98QzMYEJ`_F$;3LyL$%UhW^|-"
    b"|7gNo(f8)I59rXnplZ`OvVDO@p-#<mn#%V-y;R?lhCa~^3Vk0{4k)LiLFT)N#}Z2W{zwiT%3;lIi2(ePM4h;~IWIM>VV8y5%9Q(k"
    b"7~6x{g0{@c3o54#$C&cZkslUX6#1v|=pp>qsdhZ9Qwv=#>kFCOx6|5w6!Ux2%w>zJh5`S$UD*eYPlilB2vhebL3?q@(Y^TO^pw>%"
    b"?dw7gREv_)-Obm#@>G$<1XAL+>xI3s8-)>&rnV|ublBVUt+6hQs{P`f(QAg|9QKs6g>p`j!(kSpUYu4AX~nb6BysIA|MlA{yMGei"
    b"IF1?}rJo!(i;-`YH;OD^`s1jo?+bB;5>+)P9cB1VRkqDmhh{Ws@V@ZItOGu)AZhg-Zz#XOOihg2hipr_2lPofv$XbjN1rC1CjB||"
    b"4r>5xSh(HRlmow{L#boX1~bqixIWqL=>Fc-XRo-)xyT41WnUFIUrR;)?$t`@v|qNT<_g(jT=#;xTF~=(aFPA_@+HJX=2j!pm8<|d"
    b"{6h$VQYLt>hV%>--kAtbTpI@!n1!>li3-6&9uN)ccdM~0Ag12<8>wu=NzI9cwTX7(M@2XTsUg!v=#>Aqw{B*0V=#w^y6(J;4v|?K"
    b"WX(XAZCO**-?z$_^R3WHxCo@NV`PSIDE2)LcT&16huJ^AKO8&lWHH<}W(tOuf)D?bSuU33Muc-l!$^h~XL^ovsX!lmuikla6!v6)"
    b"KmORPg+OuRyKF;E>&3=xI=F<e(OUT7G~lULlkF_%#v%>V*GA@>M*x#NvvJkY2g(!KGy32AW$DrzG#6Glq0o8s$D%t07*oCcirw!C"
    b"@j})}R`<NQ6N(aZE8`F6=}1gOHgW!;E0Mph_3iVaGSA)KpVkM~_e7GtqI$fwiRMs`_B=^466hrK>)rlT7fVQ{0#PnK<G9cZE$T!c"
    b"sqMXmcjxCtK9^pY;}b}go)wc>yBjr?UuQ4ZyOAbDAVsd&Z$Cfv!Sy>@m&q4THx*u&S+y4RtpUL>5~>PjaNc_j_|SBg140>l-~B4g"
    b"MR*tuPRe8vvTv#(J$7QmoS0W=@{6V&%(e5YMKUZFQNms5A^sH8lJxT?etEo5@bFnLIP9R?A8bLMI)G%j?0~;OlY;&`z(f+&{iLxw"
    b"ah|mw3s>?n?6+MG&jlUo=XKNWX4H7i-rUV+iRCWATcPO<I_ss4f5GI}FSP6dLKZ(s1ah41M}LJ|m(aXAZ(-$KY#Q&*HYg@}m17G>"
    b"q_7g~qc3>Wg=e;fHGyM)R>uAvIP`~3Xs+}lQb5!9GS$3D!K;|rFXxBFkH<n0zXLm-{}mwJb3h%Cwx$CkT^`cRqYpE)Xo&unz6^pe"
    b"q4lEj8oL|Y5ovQswU8{Q@6Aqj1T-dci`qMRZ@|!g3b<qfUD{L(R(m49ID_<!s|4d$3v|(la6u~=cK5~yA%WE{od)AvYk2-F&8P-M"
    b"2#ZV<yZ>3>Qo)mzIs#4(b=|f{zpij;qEC#j)U}2CzGzFH#YnyDqp_(Dm;%(HSulKIMc}>`qgkIqA;-yH)Lteo-&LgkPB?qhxP*BB"
    b"Gai1$TfTV-nrg=F_Z5?M7oO{K$>TE#9y$MN7>Td|L;M!j^dDZ?{n%wY{U;1&OZcwF0u)A4gBgDYB-z&%5LbSlxo9G(eOt2f*8CW8"
    b"?Z?LA-e<BP)rdFa{4eIXHl!lF!b`PZ#G9?Oeq04I8TqJ5K+(3tl@JuBiFZuv_0#XZD#@!cFP8$PON!)dkIx^HJ_m%AM<44@O>Oay"
    b"E+k^kWw&(3`37E^ogUX8z^p8sLWMj;9Wv2vtGqAqYE#X*;kd9N5BSfCK*nScGFDiQc?|gH;rX#kSaa0%2aRYGKkWkrq#K>T<(ll|"
    b"$00)s6k_MjTWgg|7fOG)@VUud(ekv~JZo`GBRYy){IK~c^|Cq-3PDLSU1K@VdlR-ykNpp=sITG4y^_HOhfOnGe+;ck*^AQxr0mdL"
    b"@}5@>aWtB2{k0hEOU(?<9{rkm+i<16*mj`6yp;t(5PiwT{!fD6^w;#9MT%<S#3YmIn+N0F99C}5A#8I93m$niVX%-$Q$vovq^sMS"
    b"hJ4QV>tcg~xs<6|GAX_4_WsfADejwt#OU^`f*A1snIFSdXveuXbC(AQ8HvMM3Hai~rEixr@7I_S{YxUa3#BgN?S%&TF7#Z$4)X5+"
    b"UZ?YGV+hT?V>27&(&AN`N#me#{g3`L+w|Rgt%V<AR@tu@L+o6eORTap0OMXQ%+DNqI|$6A1QH)EopNpM94e^T{FW5T4GtB4SZK3e"
    b"toGe!nkvt*=al4;uJz(pGoR|pv>6uEq!Dh-J(Ycf4%;FnWa^pD3|T9nn$TG^uyqEC>esci-kAlb?X41~ia}4(G`*F!+H!0%b)U&c"
    b"9ywRQIQtt;r!RnNEUiHN*|o)-otGEVJXy&nrAo4rPy@M;(Bk;zGIsxT&9Ltp5c&mq<^;dGTf#zpV<9g@fm97?@lP_oR)6xIu|ptA"
    b";a5wWNjk1@^I(_yx62|h0Y{^FU)(X<<+MS|*3>OhEU*UlXNEgLH%Bd84qLxn*ghuE?PLl8hMcSiOMiLVnIG%slm+_kck$0r`~XXX"
    b"9@5QAScglO;1yWRG^-9<WpqfyKfNzfRaoG}n?Xbp{|o1$wIuRh+wplK+`kP%3q6c)UFi#lu;1@H@H-l0vp%C{<0&g^X`v_JQux2q"
    b"S0vd$Hp9sL*ZDx}Z~eI|%>9&ha-(ffmdsE|&09@!4jHldDTo;q8#$t0b}1qFx>DC$0TmeurG%rv7PWrLXW67sELy00CN@by!1KY+"
    b"H(`v~x=?U<S4h65HH``0=pjYBiYDS7>Qu%ymv86Hp`)DI#{@8&XYbS>pJhZl6Sn^)f9aThZ2rrNzJngVJhhNtneWwGZ>HhP7|%PK"
    b"oYAQa7fDG>{^5fBnBG2_O)=5ck25n!GBgDFee)Lb5Mlh!Gjz4WkgLEuFDis?N_Y4BjSLv5_6q@bkTXpL?W3Z!dHNjZO|JMq7eh8M"
    b"#Z`LY^mz61)xXDY%+*!4MPc(I9CMyt2*naE9Q}P*`#jn?+g+%;-EBzndoeC1Yg8e`^rNH+tydzM9f=lsk80^#3oY*!DnCoZTBBF5"
    b"xDSJnb8;x8pmhA}u_-TQ0%+Kc<_-}J3*6uuKCJ5d_~@cGq4lvk2;V+Kn`s8@3|8wGF~O$r4uwfwsPB4nFvL4uppWC%Mlwyw@K>1N"
    b"LHn@kwwx_3*w1QSs=C{Geex7`ELFQ`#eL7}2Rkok6)P4~sQ94P-MT%~ab2VnHX15>wcr!>J^zj$X+1-C&_qL$?u3?_YN|=>!loej"
    b"Iw>q);nH8@{O(!|l{h0{7%M*M3PCRz8P%=|Ldk(jP+2~oA=U_uY=W`c0$t0yQr_dj*6Is7F|#C~BH5+51d}sIhd&xz17FCjPH7;u"
    b"59H$|g49pAgz)UQoLYoen~XNsi7F(k;RD=}jJl9%w(Mq0<7)vhw3>+`Y;Fvz=E8He)VEd>iPB1??|6}r9rD3m7)xDmw@Y!#B2WSM"
    b"?Xjj=_pMpOIH@L;nwN}3#uQ8UX7fgfM7Gy#IC%F~Q=2k2OsyK8L*#7+JiFVSn@rt+9I-G>+r!Ca2ZqKLrPvYlSjA+%0*{=h5UhKb"
    b"OroVbM4lw1SG2BFtp=mW98gOU;}<$ydXxCN9LRF<$nk5hq4dR2*E{I63oWYa!JsgUzbd-FM{FrvN(zM?_64coul98&dsH5fMUi6M"
    b"w-&$CLpGy=2H_3B<!HSDn2h+t6j<L<%@``0rSET?dea5WFE<;1BghMD1&G-3&J@NGdH9pheA!oV!ukE#5oqhntD{x8&(mLj(D!+&"
    b"VaV~Lu~T$oTXvuABnWn4GV(PyFuG_fL%cXTO@BF4uoRNJtN3r$$n1j<WVuW6^(T|DG$L3K!)?g-Wd3&>N1Ew+>ZFkkwLIN+Fv_;H"
    b"@;p5zNHDed9EuvIswVt`kcI3>u2vp-Go|nK-wQ|C%AWm={LpjRYk?}cGODA%H5SpOvXdYB)i>5Np^i($GD-Lj&~~%%iMrx5(U%rI"
    b"pZw$0$2`JoDU7xjIZ#gFY^kNb6&~zN$D?iKuX7_+-%L)H6*FIrAW!0Z{@r>JXA^I}L4Un(FFbaxfd$d-@)RJbH@<7MwS7aKG<{zM"
    b"KG^#fzFbChJxL3;y5#zFV?U#Iuh*X(n)h!N-7kD2F9vDVt;)jt(F}%$7Pm=6DyHuEh=D$RZdcF+m;FfZ{u4UAy~r(<wgl(#^Vae0"
    b"L+<Y!!%+<VXT&^ptc^4G--~=wm>=sP9<^E5ZbQz(e47-`G9X+*#A#JX4sKbNQ?fzdelcu(6)xc(enT8Ni^@P`e3^wIdHC>#r!V~s"
    b"6SxTeF(7=j0f)MDtK=M^xZK#fC~}Q$2yOh5w==@*;Kid|4w1)h4{2U<LbBE?mDhG=I7<V}+zAxkL2YUaTR_7UWM!S-Z#apcW-~Ch"
    b"9C7LVQS8J05{XoN<ce>pL07~)vZ}N@X^c=73AU|or=&g4erXG{@4V}(#Z-;X@-Tgdg=*gbB0I@IBK$FKG5K&T%xF@kEH0<NS4t``"
    b"RuYk@@yBPCiTB=2roHHL2`9Z$#G5$Rk0`9)JlSJU^1W8jm{i~PJ#ITf2z!Qdo+~N3rJyNlL0vQd#!zx*P|ak(693419=<lXsIOTf"
    b"sY3g6-UTFSuA{R2Hn<Y<?dMIjtix{t1y9!=$#$?e0SUpj`%pnQp$!Mis#PCS9`R;9JEO1y^L=VZ_{1cmP>@+)8Qmj2HgO84UlZV+"
    b"l84Xb*FDg08bTI@s;S~UWc-&f^{J{;>Hre#M;!*HhMZKWKX#tM7f;f5haKMKH1+A`<b?g{R{u5w$(`_R@4V$B7730F@uS>ilnkB5"
    b"&iAH$ENokJ_?STwZnWaWYrv{$Pg2`3tjN8+guEW)P7U`DwvuTMlgF3Yxf>}iJ}b$p68D@Jdj6KK4dSjSzP9IQ>b#Z0OaJB%N&ndP"
    b")a=<XPB1!G8AE({xxc8Df}4)I<53YB)>_lMo5yIzo4&|Jd9k)((#8pV1md-C|NNP{@$OT4z+8UpZrQK>Xdw)ZnQPR1j(^Ck1#T5E"
    b"`CoxhS587A1_WJZhfXN#1qOSzW&fZSd@zTI?Vx661!dlT7mwz1<ir#o-C-{_VJRMM-<8=QE~B@|(^7Ax^k2yteG&S!D^-=P5wFqQ"
    b"mNl&R^Y#Ie837e2jFOnL1E{LDF1Du5pC6IzL_#zr^Zd|$hgRW-@T+&)&WNE8{0q*?Cldxx{?f!T%HyVeqg_ETWP=={3j7;VA^&8z"
    b"UDo8d46if>Ej^&UXUH5u`sgKNA29TT{YXM7pd6z9Je^Rqevftz3V$7|*C-|qWg+i!Ix)Uo73Wnx_fs~)g)2Q_85Z})V9lW=TvAm3"
    b"3NoqK?L(1*H(e>vYl`YeOC0&Er);2-)273D6z}hk4E`_lb3EPD=@&Xo-aodxQS`ZZ`lUPBA<nyKkG_KIs6J{J@8G7UmF(b>lEHdk"
    b"z;vf%wv{8?q}$8I*E(^Jr=vGzxcnk`$?yIRk!WttZ!4L!HYkjm=7D^N#`yU)V@eeN;z(<mg&tz|$c$^#htWvKQcWYfgWjb0XT4G?"
    b"-X3F9<`;uMK6Sa4?4@ca7P6{_cJF-dU`}6dS=WqZlCTqx_G)5_*RXz^jTM2kUL;PL=*C@4hernUz(=GqJv4<?>q8EIq>MRiHShyb"
    b"?Sqz0zf=kyr@0nUo>UORv2Ug3*(c>F{`v+FhrQW~oyjz{@_v04*+10GKgvPXk}}wNf+eM%d-eAfl_Dl9OVi#eT+z${{rjEWi_2U6"
    b"ywQ?h=ek<v#yLyjSv74z{`v>U_B_oQ+voL^<~%k-pXkh?CZ%fs0}9?hemQ;p84O+ROh_*8J*R>wOF65<b;h?0K(6?072@4Aj{pvR"
    b"ptWdr47`M3CZcOuGOWYr5&Q;QLhWXFEXE9%6*~36PFw&74Ii_rGNI`pEf2?<D#wbsF7lf_rqHh?Uomc4T<X5j*pPnFQ-IH_9ZkO@"
    b"Tn|>qa3-=$hUE3C7rfn#?>^Ws2`gG6o&5d*tAn$GByJ;`Ur+p-B+`NOir+ztA?&s?D(T_dkUIr-e+||;eHyOj;pdXlWs+d=O8=Wv"
    b"ZDHP<iVT`P-t<UH7;=qM_Fh_vF%`f%wqD2IPxA=xpl!uP{zzSdBbnf3e>)YUqAx|T^(3@r5<&$}(xWaHN0>m_?{TJ^oxh%%q`mQ?"
    b"{Aq3c%J#nC?HN<mJC_&h(A)pok%b-}r`l%;HEzv@_BIjvU81LJN?+lhb{s4$JJXzDFPkFdcl;ln0s(QdKJXD&<mvtWERGImBi|mE"
    b"H2-kPkeM%?SE4ELb0%Fy65Ud8N&iqC-dZ5*Q;cn{9FKE_GcWS+!_8WPVf}6SdJfaohdShekRzxqmpff3nqgr;`0i4-#*m&^+%~P-"
    b"Y)({D*0r(mH|>?;t8!}fGEI!=Jhz<}W^<_)S#h^#DGB92M@EJ$mk;rYqkU6d)(>uE=ykz@{oVRMZ9ZO>9k-tsbQqr<!NaKEq+URI"
    b";ialgYVyVCm6ZEwcC#Ha7;#D{3~L+l8vE8rgd7pV2eE<+hZxQ4A7>~V6LIO{!y4uT(i3uJon>A;ztowtvIZZIs(R`kzHG&7e%3`D"
    b"e5Z?bE&X<1o83~h$&;@G{s*fZ98hl9wk{qqYmu&kE1?gW;if@F0v0FNcCG6`?pJ1~Hnh#%`!$9yjjP}v2e%qOM~f2kxX*?u|NMOH"
    b"d7Mjm7FL9e@F};$93Aw*h@{3v@%CuEW4V6$;p?kzth~)xXweG0<LIi#NGr0BbzPQ79kd<S&ZM`)#9h}>qNC55Cqw@rC@RR0cJ<s*"
    b"&P1rbZ?snAs#?ERuR}%S=gz+uIffOA0!mWkWr?(>Jkf=U>Fhr%RsX*)35{#w@a_7@*Ba<_P|s~<W~`??R;gV~9xo8&Nn7Jti7zkV"
    b"m9~pNg!wIEn&w#7?{;Ps9+ZqDqtKuJ<EP1BZEgB0*qMllIq+exVyi}DWMRU3yvCQ)j+owU$I?pFG}m;cSC=f}pD<4=%NGmf;c2Q="
    b"1Zt#n$Zog%aOJUozocIVKIk?c+lTF3CM17Or#|iClkOm6K0s%5sd5a9VAQKE6NAr_zaS%CFf^OS{7_SH$CSfoMYKMdF(u%>to`nl"
    b"o8vn%)cc5EGC7NFe7doP9zx?1it;hqyh`0XJa*Pp#9#YvS$iG&(rp%Umu36^RdDYAOel{3-&Rr)6E+<8%Q}YL<ubC(=F&(Z_l~)Y"
    b"ZKBMo_xtod+l0(8w~QfmPO)4zHfED!nA>{i9-SD;h{|zJ=kphQ-`~IB^~>||dOUx6O6J>HUb<0<HH&bz<~NTb-G9_AY|=Q#BgxFS"
    b"Op^P0%{oQ=Bzgbr+s+?i=%QLd2D0Z#Rokkg2VF(BXtYg2{55LylAU?0o|!~ITPF4&FnZ19#ud?-)x0>bU@dJruQTk3VTDM5y&2`K"
    b"4X5Wa)0aFp)E{>9Q|rqw#c&fCS7Lm~%hC4d#FGZd((4y4G1&VHv|r~AEZzUP>sMfBs%~j<=JSd9QHD*I&J^E*?W%8gUF8x<CcauB"
    b"Bg;ee*5l>12(oMEO5g31+KQWY@7VCrk1L8hS5<G6%l4@Ew_#!qDRLlw`KmjU*a&?S+*p2wG1^}c!7RCl$H=A2kcGA77wB@&E!qAV"
    b"FLxa4EFv?YZl;7m%vg`uPWD0CeOWd%slM1lVD_3@U~NGFnpt|KTKs8Ermd|FD{GGKTGM{KaevT4akCDQO@B{|vHr8SFb~su+Oa=1"
    b"X??gs*Lt4(4bxq(njO5;zq~JJk3{EPV10lb*29H7wf;VjIiZgl=^;H1)8Pq3b2$a6<>M$t&wiR924oLe4FCK^h4aE*sb=P6DzcUo"
    b"&H|^$`zcG~C+ElmwUaeZZ*C4susbt9rd0)yL)NE5iRr1aZ$v#2?&Onm9o93)8SLz2Z>IIzxzVjq?hI9)_m{W|t8_f<wuDbt_k_2{"
    b"Kf5?(v9o6KfA>V0cz*n($Mbsk6e0v0>)|?Q&&YI}fB8IAYufp?p4xr59MD$fXSpU6ULNFS8|$9ZM&C@FB)&}HQBVF0)nu#Bln7Te"
    b"B`@ieext7t`yj#QDP=6)#N@sBxp~$zb;HM|ni;zbQLu*|LRKnKcWXv$BWzbF%CsHM*Q;SnI=I6fdnI6MVh~;?V61M2secR$ZjGK<"
    b"o@6Y+8GU$preNIeA0P5KBLgvZU_8==-H7>XGyTlFnPl*LKg${a;#Np6L`A|!!|HVNkbGCtG?rO{cXx%fQdRxlbhqfC&S)>D%V2-9"
    b"RqM0BnG5pOP#&ci)j52ck#@a-h|j+k*VH9cS{F=d`^V%V6~?HQL`?-iJue*v)1&u{ZB-}nU8t<5)(5~^O@li7^s$^0R$VtC45+Eu"
    b"*Sk&MPyVC7pIe0^`p8o~k`m_B_`%-$N1FPj!dbuyMN&Nn^&#?$dW>WDdN6qNh_ltPqtiadaT5~M$BzuI4OorwyE1s|D7@L@JRij7"
    b"VB9bdocto4x-0O<GBOoYF$sJ_E12%b9GRqQAuEka5)KTZj$cxZv2Ofh1Zjr1u@Do6a=?_C(nPE3;$0=4pndjn>GbQ?-t>HKoqQ!;"
    b"UO*@Duj*1Q%S$1kT6AjvcGBytu#@Me-W{!2!9>^mww!soB5L!jPlR78n%T6|$7;LnQJlI@XEa%YlE{`-9lOa(&SOr$xE*_YKrqFU"
    b"%b5k;&d>dAz2T2Zme}B){sK$yUQcvnXLfxCh^8kih{D%K9L;T19Wb?O;ePkeuvsmsBB0qb8X<jLDacmiP)Wq1KfSrMg#8F$cQ0gu"
    b"Z0wqUJVteX5;n67qeyw>#PnJzdp051y$Zjg%YQvFxPVAifR8z+&zA!yb+N;IeL5IvojF?J)bYjxw<_2&KRi{QA$wz^YNPPxjM9Ai"
    b"+|)0!F7eq{w(CH}=j2@Vv1o3Ph*Db?N0aQ?*?*VFF5dk3U#SHqwGg9dY!c;-(Ed0T*wYF#{qY#6vlQ@^lEz39ms!uS{Ragl!Hd2V"
    b"rndJX-304K%awU({kNM1(b%6H-kW8+-TemS(9$?<k`YJ&MD!>M`#0$h%JXW=Y!LJ?KGg-vm!qy&xQSB88=dFgfVTf5L;VU6?r8Uo"
    b"oTa=zwFqxpg9;L~QXKAPC*QwL2y%6A3*rwUSh6(CR@hBzJ|{MtTMY7L=TysFoA(TjHpZ!$F1Rvf0uc$_ru=JjbTUvpJujyRk4><S"
    b"Z;ZM>Ps6}?eW2ip-YN0nrOIuL@>|7zTEB6`*0qz3&(96QF;5}<=V}B7kwnSP&G`;T>n0<J?bcT38*Q>vo+9vBeL8(nZ{Oq1(mMs%"
    b"XWF7ce%FlWALmxua$dA>evKy<qb1#vGtt}SmI&(4*_LiPBlnmYe2mb7G>Y-;ZppQZxd(_@P$?z614kcb(+WI%-{fNa_?`tknDyJ<"
    b"l7*FeS+akw!QcvldE`Sw?d91P&^Xh#nRr2-0UW8pm%_&q-l(vs**2~qJM?o7Jul6^)o-45)C+{7$0Oz7$Y5la!ut6T!tp@C7<Gj$"
    b"$RZ5q<6JthF}835DN@e(A$oPXyt%SC1~lE4C7+q@Ynwv&%UOP_8|B3Thz6)x;JPKI*sjCSKLm+pPCSi?JQY`(9W;mF0`;DCyuF&%"
    b"zE~$=BjP|=v*#0-HJw~MeP+?42g0drSP<EFNO&vp4|ZSGOTQg?0%N9gd?CBebHXFLlBA)4^SaH!T)z0(lh6(8*h_oH?Fa<}-d7i`"
    b"$bvrVEAb=jfuIQOVQ_tKLH=BYG@-HlGK{=~3V3K$9T(f~bq>j^<)NytWOw<+<qNJ(ly5tcfsMA+ThMO3r8Z#cgl9AQrc7Ht40D{d"
    b"a4Tz5SfJL2V^Wd==GxD0vkT$eL$KygAakW*Ey?lEgFTb{6ibe3bCBSiy@i=Nn5cH}x>AIZh#03`p*@qi(D$<H&M2`Zklmi!V%)r?"
    b"t__a6f0b{;*xn?WK8Z`zvqBv1*k<=N97u+&8{~m+nOlh!mO@Mn$Ty8Io=|(W<h%|Iw=Ek%NqE*P0tS7Oe+`20ryVAPQ%wiA5rh9d"
    b"<*>%9Y5%|lO=A3Q`KJf<wLQ`GKV(Icojxxl+qCSNl6jH}O1-W?p!h{Q&L2wTSS($>u+h&1x#JrpzL`<c#udWF|B?<boxSzg0_u?K"
    b"9!aK%Y$5HGdKy?yY*Z1g(W6f&Zr)>nmA+Y?e26#9qYZhKST0ZxbO8v;BGU9|6aB&hJA)o~g*8siB2>a(bFs>Ad0ap}gM+uaw`)*y"
    b"ZoCURQ5Q23Tt6#cBr9Kmhm_u%5d=f6s;8n<t;H0FF|t>44FtY`xDZcu8^q^k{Jy>Ubew$Fq?u7f56fW1YGoR@Pl2{P<F%nAf$aIt"
    b"+$Roy21T!cTI*!?58}yN__C<^O-v~OJGD<sa&nt37su~35_OkEqg^-as;X2=H#3m#9=R;9g=iN(@@dnnQPoz;G#vrN`6-Kzn#~DE"
    b"`4jee_}N4e6yv#XOpIns+c($~wLXu{R#YjxZ#Ov)X6@c=*@^+WN&4P4%%=MnrykB>;d0nomLip-a<3y#cXwNOY@0W7UdvauQGqSp"
    b"KDZvUfhz#2QV>cy>@I<*7E{gN2SAD1fu8;F7rFk+ll9kXZ+^;h7g^#@#BgfrgfL|)#R!7Fy9hDO_ZOa>=|?VP%@Rx-bu$+&d?H!;"
    b"qA?4wEH0%`ik<Hfc@EFMWo|dYp&<1D^UB<!wl1KfICkbd27I-U#n_X+mDRqmC_m?_Q|vLYvfc=BzwuM|-Q<C^P#~=HB6|8JhRZCA"
    b"3aT8<f4P*Vc0I~1jZIpj;q1ZtYi@Gl6l%0j;ByCw_kZ~3HlU47>8N$~7g#kD1eUu^j2;NuZL9f)@AtyTVN~|&nipXe*{xdcsg67v"
    b"5R@(l0YVXEi>Tt+nU9xh#L5yga&FL0rc7$z@Jvp52txVK`|W!+IY3+|bl0qW{CU}CKyq>kb>kkh`^epO$AP??GG9RSv>3XBH&lNa"
    b"H&@DEcd^G9bFc{9ip7fhCbexDAhuM3RT-2S>)q;ZU!+JRvK<3fhz*nK{FRp$RTXL6F@i9UfYo)Lh3!ris7L?|wcpR<5hbMP&L{O9"
    b"E2u?w^Gn_Gr48QJPn;v`?)|(glRqa6*-O{Fs+0frgtobY7RKLCnT|2o?)ZEj+r$c-t<Qmmc5X*Fj^_4+SOwdoi*z};8q11<Zx&@A"
    b"jTv-+Zx}0hGqb9t$I-2>ZD`t4g)FPCofKPHP><YUwZVg&de*OV*0}52UT5Fm&?JTf=0=_jrh+o}p4xn+y)@_Ru{-g)hKW^W;=F?k"
    b"9KpBwk{Hv3R6<8G)TLq3?;Ds-sL1oWunwP^XpZpZ_8UwOC2>&C>#~IC8Re5|vRlhOH7aeftGbR>hW!(p5DsF{_~+cWe9I;#G(CT7"
    b"2WbIs(*UAZ`EJdmk(wXU4@Cy+@}%80LzS{nwNm=Vq3z7%dZo0C32#^#cl;DFrB0=v+yTspqYy&##;82D>mz^Tf-7ToQvG1hbE_5h"
    b"`)}UNh}`BMq)Li~UWFbb%F*A_ks$d#Pdpu>pR_eD<iD8AaChG^Wm$YNYh3?wITWU09?V^iX5~@JO@m#$E9zWUzXMRx7UUL$+JTsw"
    b"upG7Ma8%M9%5=kdgXVt;6<|Zd#wCBd2}kp-)ki-)_;n`bVjKWBK6s=}EiLY~vU0y;uM{UsmFa5rd$^_Ottplv=U>ECW@5*f(z}BR"
    b"{U_Vbe*hUYS;KEz2Vc<Io)nbGpe|{fCLAT-4O<uvUV^eY3SEEAw}s-_7}@K1SGeN#0BA1@mi>DAK{BrO;YUfm8>;ntlb_#0)=1h)"
    b"mKd0te&wfMb4p8@3YBKmo&LhN@FOr{?eZ5-JbOA$ar5%BMw5tZt8ZUDC0{JrNXm+%x-(jGdb)!d-C;|yIQ8htnV$f897<;UtEM~t"
    b"OgGA?fZE;Wn^WJ$r>8Gm|7pUEqKy901`?F?d_ZcgMLX2&UcC=e-1Pl5$D%uG+NbU6mEg=asJlZ}UMy{Jm+Oe~mas@T>u`gBZ!5J_"
    b"HR?JH&=#OB=xrZyEBZOp9hSd%uL!P4soD8-Z$#l#`8E$uF8}RrBU8dd+PMa@i?0#~R$4&hWb&QqNXnZk|A%>fS=P!yvtG1bO*M*a"
    b"U`p_w*Y6s%+|}wiH%T_`)xX-_*9uTaqi1{!fmdSE^K%<bk@UxHT?X%({yOKlfypQwtvv^ETlX(4wx_GIqJ5UqJ`Y6o-W_^#g;IJQ"
    b"cTZ466;DS{sX}pv9HE**1YMI)uu5ie8%>Fvhg<t;$(Ke$R6v9MUEd4`33s*DRT;O<&Qtl4<ZEAV=NzB*sj*c>psc`oZe#C)cEs`Z"
    b"8>0`k%8bp6_$R~O`#cYRC3-YtdF?(j>M1D@zhu;$+jqp4&3{l31|e8dYV&&hCU%W>2D>t#fXdB&?(-<Z4h83_>761VF?V}Khd_3E"
    b"nsq!;!}Zjl{CdVT6gol*ZBDh-SC;r1GdgPNXGvK2(Y>NU1`>qY*)(ojwJm(OHM{?in)}wQ79Cn%6>{OAyC@z%m{=9d?>UHnY<i1("
    b"UB2FUHs(A~hmtVmD=D>>%Y^L8<ryO6*<ARh@#4C&xaI+tdswUG5McK2nhxz|oG#MoU7vx-{zbWDA3PtmdHZmf)YM>EaF7{@ME2E0"
    b";K(Q)sjooYWcN?CYq*_U_|p%6Zyo}q1kE%JvLJTftq}_LbX|yDpTP^?!=f8O{8B8uad5h-AFf_kmdbyKn^?{j?gM>2eNoV!l#ACx"
    b"9ewya4_`9Is_CluyzZYu9=FDXMs#(H_tWEl-w6Is7n-xoj_Cy))Y_+~bo7`!{%gFk&-~%n@(FvfwPPp2tF`j$DeM$xnC;sj?h9<<"
    b"w|A}yxEFhX@S$9u`?2$Gf9CKu^SDdq_kOBTlIOMRtq^PxJc0{%IAJU3p&B~BZt0YjRiPG8HLu=w-?}NZJMOqIIqNDPE8@^%warkO"
    b"?Po3$u9sEpE%5d)BBJLfPlI=gpM3zSG?E#)-u8{W|JndAK;4eu8!%owq;56%>$0VMl{FVUmiKbdVs$d%g~XNpWE}+4ODf#mj21%="
    b"Wdeu42xcBht<32k%U|^;$dBMLVbD5@)1ld`W4Vc4I`l6Hd>bfLfcRXrS8_y<=I91YDVZKs=!SMD#^%vSGglmQCci6JQjQ(NT=?Ve"
    b"GS=g#v!)=4h=(DJ6yN($8yd6Xr0z)PGCmDBNtM%Og&%Eew=ZlhN354jk50|?(XfTE&`r>$lB(sF?ax^|E`GdkI<r+j=3dry&~WAF"
    b"-)x@2MPXLqR!%dw3ak)KAJ)SEUUk$14B>S-I>@fOLj%`lZEpKg-qD%Qc0Rwmk-vb8oe!w0ZC8`yHy4$Ozm%w4-Hvtn-(j}zf{!4L"
    b"2pb*SHnr#u6!#_O_k}Z%R{hp3>8V9Qosyp<mmRo$HP1@^RBGOB0<Q}n-(>AiywC{XmoPiG>=sV|%TtHLJ>~50F850Ovn@N`gi?Y>"
    b"Z~K?5dRiEEPjPa<C3~4z{3BoV-W>6q)M3{MV!q284yKO1y^-$EN$#BtJB_T5Z2J4j&Ol9#we=i7l8608cJFdZvXOjbzd&240+eHY"
    b"(x6#UNKy3c=ZlQ8kE;ZTki@Di6CSb02|WTb#p9;z<r7ty$BzrK*(F1^pwO5c92=IOv7fXNb})FJ0X2_hS!pJJPYCtNCq__6LD-Z2"
    b"gL4m-yC$n8aNN>52oDjt9jus?>>UXkzF9=b-Qm!J)my9M5AA$J*a&LcPA!!;rXs}p+?S>B!e&DOOk;TM-Zp7wf<UfIsG1Hctg{Ml"
    b"?8xY-%b5(efVcYjupuz$m(hzBm{?f5>A*I?ir_P8pK2mAE+h=xTumYGbT~KuR(5fHty|=PL8j{u4ZA(3I6IEMzA;24IC&B%=hwkC"
    b"Dz&4uW^*Ozpv~+g{+BHmeR5_jsb(3Knr}W*``)>DWBTShjYNEYA2|$U*Hp#mCyE86o}BKNW{L(y#l6RBg(PKnFjz!I;5&yQ_HEZJ"
    b"V0k~)J#)D0x@HNaS4)&yzopE~kA!?+`6rT7E=Oye4nN^O{s6IK&iHsn6JxxGpo*c>jFtHha1KDFjg2YV(_aEVm@Bx_Bud&6TJeiW"
    b"k@oJSzpR~v`=Qmitvj3AELtFLBc>~I<q}}K55JGIS03MHyFw_0#pxabx8014^P4ZBKMnB+Pjsj`O?)r87YAN=_z4Y#r~#p1S0si|"
    b"gWY;Kl-qf%sxe!{6U{|UXAF0XQmBY_`RpcppH^5ywp)xor3)5M0J9U3#-g?Al;7!oR{rIG-VCU)Fsi{J?iQ2AZA6kZ8Yd@-fBBS$"
    b"clZ%$MWNrU22?c&_sf?&-?RsX=NU}k6T}+-siIBvCRp`bWW<45G){e>qAwO9f;%@)?G_)kyG`NVNKA_jHYCJONCT|2b=6QGaF{5r"
    b"E&89)gJ+UjCA1e2ITDOWGzejqqp+u<ag`N<9+>jNG~N2&Lx0{$<$nZ3Yna^0;Dz=Ws;f^+c?h#ei7?rjiiorpc~afzXeNpVlZ)UF"
    b"L@a5bCdQ_U3?h#kmC}b-CaumhD&sIeD>?!>B&T+2T1woaU$}ilav`d5A3nFH9i7le@pp;{K=x8zGKY;4;y3Uua!W#U(Y5!U8sUic"
    b"@XnUZDR-8{Wc$)Y7xwc_f9!pC=9st#671MziDUBmBaQT%pRA{LABKR5>q4qaI)7XjRdvCN!wJe}b?=3@WX?w6Ll(?I-I2-Q@^YLf"
    b"=Il||Et!JXX#SjLzcJh`>geDh5p?|_JlI3pd)j{~C$y-U)(-;;V@0+r?5}dS(^#)VOZ3;Gs<+8%p^+Ouarly~_pE6*aMZ2lN7A;!"
    b"7ZG#yk(I#yg35}$;)M?yae-I3-g*$$GL0o6cfG8H<Ja8wK1aQyP+}r(Q!Mi9ZDXOoIHUn1`gBl9Hl8mxMYyfy2j!W)hYYFm8&`|Z"
    b"`ml&BTO=9W<1CTe^9`4mg4be{k3jvSQ5DO<V(p6WJ7<FaR?V2Jg~~0$VUzhQA;HmAmz>H$;8;9HR5!aOnRz1k0uab{w%h1bSmz1i"
    b"-fO?~MfjLt=LNzcKZln36BZ|#<AdFv&v<gWJQ^bVwvC7ppin;xHh#-w2~8tHc}%}&S}jACc?~_Us)buql5`47@`EUB9&5NClG~_n"
    b"t-AxFR=~Ts3o9sF34Qz!qKo@>sR=v(!;(Y8a9g=Wxn!PCgYoeD*$Ezm$O*$krwJfsrcfW9t!H#i=W1?Soj7Y@%GrR`&xAkDJ(>t4"
    b"AUpSZxY8D3K<d-)S<&J5Yy^OM{$uW5=}GjA`+3%~Uo`nZ_>8^j)j6&Y%J*|%`L(7IR1>(ou;+a)t!LAJ`J)fikC%=j9}p*=rpTn}"
    b"QrFztqf3pW5b=(?7aNMjRc0IA;=+TzI+h4VjP=Wo_UrMTmaJ}F%JC#o)xEQ8g7&e*K{*;yz6_<v<|k-48|SYy1J~J@<noR#rL2Dt"
    b"KzE58)Lzz2+#H3lDpMDHDY@%FMEjakHKvb>aj0&yiTLWQhgm84VFJkL&AdE{y2MI<Z)1G5djLv}`J$HZ3334z#1(t@&_ix7>jL!;"
    b"m=C>&!3!y?42-#;B7h;{NvnswLbPe9%VSeZq|)O(Wd=yizxw~nTYtf)51F*k5tjw}L7(bTtuve}=tdq$lyXIzi_^PUb2B(;h_kUb"
    b"2#86h<3xFVF&kAnlSju1gOwNoYnt;$;tETu3oyL1yLT*ibA1=W=h^)H?EvOk05aO{I5ijV9lPNe-|nkS!e?o&`$_KpzLPJu2_`ci"
    b"29P@!+#l$x*!{&O>%+82JV<c0;-2f3id(W;wDr$+UkhboSq-&t^H`hVpmLKp4zWGV>Wm9{7EsDTQ#~@Q1yF@%o<1t%sKmFneo3Lv"
    b"a=T)0K7*$mVokS6*C05`ZN^C$gdIvynAc=`v@T@V0J7)glHQVR?sq}{rr%ilP9-K6Us@-usof-}o3urJHlS8%n-k6$$^R5oBo=l6"
    b"`eT<7x<OlfaOhLhhiaA4ylv@X=9hZ2)p#7z7w<Ff;S*P{@A?ecn|km{WKyRFMT}=#gkspzh8wdMJG{+G5{4-{oAqA4_l8}Eq^*Y2"
    b"u-B?-V=JE2>uaabzI#c)9)vC_H1M;@$t~hvuWv;|OBj^)L}L-TBW;~xo;p8=Px-x{EQW1~93HNED(^S}Cl5o|qmxswA>omZtwPB{"
    b"p9&*;xO(ZV#w9h$0~b{?msvc!oPYSLkok|mj_GU#G*n-W&<CIm=A8|MB}aIH^vj$%Qq-df+9u9i&Y1YTktAq)m^(eoy<Qq7AvWFy"
    b"ENiySe)dmJqL$a&i%nrw1=|ok=#lSP)c!#~92^^zLG>Pz1)%dJ`=}N+a-9ZXR;L<!&@g@ir@$7yiVA(&acXJ8P16;m14l&HuRb*t"
    b"#XqKxC3{^dI;--g&k#&&8og8L%Y)T~3@PETaf_RVxH_ZB40#Ya;notJVWE@bXIpNR@7N9mwbaI(YXS9-RG@@ZTc5$|%g3($trJ`S"
    b"Nd-tmXzas`1>4uQPu!-K>k&FhRX^8XW2k5k_P^Xep<hR$I!ROw<}7vU2Pv=K9!Rd|jxs4;Ow#ip)^CLU{`m5^`dh!pXN@UQ8)U;a"
    b"p}@U2zc7nlaK8v<^_nvb0qN3aySE7WVAz*jBc$PV+hR^FY!egj@_!^MGLY2j8B2E}S_L2F3M<uR>n}bR11K}@UQb_-%)^?+m#yC4"
    b"8hhh6BNIElbpL$jk=qq{Z2yk!Kal>+(CKfF`kE75arFTC`kun`Ic$X3s6|9Jpk6;5%@rcamif19p$$aI{JMeJXy(q1TpaK5%$>gm"
    b"ZUgnFTA?>ma^0sFo!kGp6H=oAGu=CD^L9S+ZfDr;<y+M#^r+iS-%)Dkziiju-uMSFm|Xqg7Zpo@==AQ@%G1OnVDFsKofvC(5r5jO"
    b"TUOUk9Bh`FOojUYTQrQU^ce?P`Bb7mW@_hmonB?FJ`80Z5zsZ3LdCL6LHTSL#!m^p_o;GVk06BnQRBkjl<osqhQ2`xYbctNx4^w7"
    b"qUPo{+qt%m>n3e~<a>p5S7lqR=`R+6%ls$z;x~egwqJmAI)^NXR4GF+zM3|gba<asV*7XQ_{#X6RE+1QRu{`B3eatS?eOALHDcRY"
    b"48WJ2(-3n)PzO++gkXHvE&Ja8nDGsK&3TP-?MEU>=b-(oZy-{xY^y9vCF4EqAAll0v}I`$ryqwspNs~7Aqdw-Z$v+tNLVGb$(%hR"
    b"u<*oyjltP_??+UVcfV#$-++Ml!VfL38XR8TLE@fi>lJ_-$)L}RHx4l}@ohXNkvO~Z@@e6MJpaO%Xt?~!)nOnfZ6}x+>0_y%>+Ad&"
    b"K#Ry*B^TK?yJ^mg%ZFfd?fLt>K)(5LRVB}^A!q#X{wLtto~DPESNA!}=WAtXmSV-MVTc<<j<mNx#b=r2#kSRtZuXVJAu?V@)F`G5"
    b"sn&#<Ul4dita@Lm$=l<OCON%S-f2a;W3$(rw$_9%3vFFzGgTxFX~v@wF+VbY1sE}|^C()Hicaqcy<C9ui(6vDf%TYG^$HKf3YP`<"
    b"I5U>cRplOaJAHY=OeXvhVPc<>bhQLVengw}vHP-c<|<Za1a$1puNrp~`l}8Q%HM=tg3npQ+l_Q~M@UJ+T7-rgQqtA4GTBIN>B^}+"
    b"^oD(S1WHBwwa=GQ9Am{}R;Uy2xcdH=B@<Nisb{=yq7^vO@9Fr7`BTArlwr;_I{R|jRUnf!Z$K<$FuWdO+mHM*SiINW*ufdqX4ld!"
    b"%4K3n;za8T9x|^{vqECd=G#@I0P+fWwczgfT_eX$vM~`~by$^j&wdxZ?x<Qbi<zk<8Tulg;SxK(&z&bVQyTMXf!)2;>Q|8UjxM)%"
    b"PbDTQZ@ld407fta;lR6C76xO)g^{5kbL~>~h0^F5RfuW<R4(jIXN0nrf&v@wI5eIeyRg{99fF%jpm&9ZHa$4uxGuN7_MOnfhFsGa"
    b")UtOEfOkjmW+9?CcJ+Uz^=2w&@L8OXcVyf~XBHD55z&`T=Rt`sthtEEtk`i~j3ET1GcO3T=OXGB)abE9+MnFgKFM;mGJ`*wNrk%m"
    b"T59v9fp0tDj`)U8S-$(JY#X2~cZPQm;A`*Ot^4K{+#1h#^_+&E{;|&0^*AY@8>z2Dpx)Q0qngt_+GGKz`L#fG#7+OO8eNp-={)6H"
    b"f3N_2s5j)EgpGAe4ew$Q$O80Url2qCga-b*2V$|-AOzKutFjx%6bEi4fu8^F?IAg3CRJbGe5yQGIn*8NUYFLI7|mST8G9L?d3E@H"
    b"pW}Z)RTt=kvwq4l-;|e+<;$nNufBa%B5Qg*Z7xs-qNQj<j=$r3)TE^6Z(hz0A5Omm#Etu>V@{_0lATDJ#v#wKE<}sRAnZt>)Yr)T"
    b"iaZcc)liqvwvP8_KEihIJqwruN?0k?h925t)uAJGb~(s)DvNVwk#pVhYCI>!#{+FU!5GQUTfhpE$27NELgdA5-=cDn|0T9@@yLF3"
    b"!Q7;Oy_wRN+D_@{LGNMK@XiTYczR<WZa-y(%k*YQ<-q@a%F`fe<oPzQYhIX9Q3^q03o^P{r3msz%V)0%?>lPpcUV1U3H_y!)}P!t"
    b"r8Y^jse(C@gWz>X^g~(NWJR_13TQ#y2CuP|3WlG}Gp(DX`ra9z9^cy&|FKBZA6ZEn>Qch})|rvucoOQ_Ds0k<20B2E_KmW_TuI<>"
    b")vXFwQeWsIGWjs;_lD(rT(_EWV+k_97r~jGiF$AABWNN;0jMlNOoZo79?mAIA@I<h;*SvI(`M)L`iPn@0hD)!z532BHQ82s@xLWM"
    b"tSduX0h_r?iCg*Y@P8hWF2Lcxg!po$6hTaAbmlcDnI-!%>J>zrJ@*EMUpO7PqZMBx1EzU(0$wblIH@%Utag^}Y-ckaC8h88+%tM2"
    b"&!}*6N?6;X`H)C|`NxjJ!>YhIfQI@?AaWUb_%*%wR8t=PW6W3*rTgb`Xk4?Y3~SZBO`Wc%5h|`yy&jw1_jh{v6eNbzvj(Gh)Cg!m"
    b"gVj#+4}9N3bqo}nEJ|HqBT0|tR4OGbm}66w2soUt$k#jvwb}WYOQr2PtzRb9cehzMRnMFWu}~Zn(=;u%wQUWIeYtc3_%7h{T%fV2"
    b"LzE2CP=~iud~Ge8vl6B@Z%PXbG6NMu6ETa4&krbPtI$#JuqcDczZ40(r~diOTNs%FNK0-vwhHZLs6yY{WF1AT$UFQVU$S{bm_%}^"
    b"3nZ(-5TD!BzqKN$AdvU`(*MTn2?ajR`?P>i?<&Q;G2QUIk{v9Nu6_<p`ICgI_eWD~aVWM_Hhed^Zk;e@l?e=%`G<FnMuo!vxRv=w"
    b"LqLTmsgu+b(rVdY0-imuLabIe`%iK+_(Ei7AJ{kssRdNIK<m;NI}FE9yM>Rxb=V@r5%dcY2{ShqC!>R9;Nbp(6dzMoBy<tc#DDcY"
    b">l`R4m51%erDRP+^=EII?M#+{2an~Nz7^!R+^3Xsic8gFxLcuEq=@;QO=P*1{Fyd-Cr%*$r|-wh9M8x9L#@WPit2=4H3U1(pVVl!"
    b"EN-pNL2thO)b+x*OuLjE;A^U8l?a1~`kkVKjhw#&XiDH;{{p1?gs}u7ZHb9;2Ko=T2U7(-2xgQ>rf-ah<_P7>B~?CyT~O}Mh9qv4"
    b"YsoTq0Vd%iP*nAvqSWL3ki1Bwr`%f`)>`=ga%iQYS#HLR7nIPFd6_AZ!Rs%K$Rn;3Xhog#m}H1r^n9e!->JX&l_^)gzb~oJd;Q|-"
    b"{-v0xm4S&y4&HAnGPrCvEuI=o1xXv=GFDbjOt16tog?$MVub>>o4oQxQLmS<k+=|o2(q#~;PD2ycw?n}|2qK!itZjVZ)Z+nOGnau"
    b"w@F@|VY_`Ad65ISGwYkXTm8D<;MKP9eb{DnVTKK^bfw<<e|UBEmXO>$ZZezIhSQIxYgc-XYU5ji$^zHsV|A4S#HF0@tG*G;P?zmf"
    b"#qI8RkQ9<z5FUiwNkYv?bA?xIN`lulNvv~!VG*=gAM$MseZTFqUGQ`&VxZZL5HfE7{ZGEM^M_qqj4#8T*GMrweT22mt?<Zn!Rh<s"
    b"mfX4&twx}W-MIUOq`nBvvku3CqTT5%mv(s_37u*Gh-LG81CpQxr|f*bcyi`dI7$~O_gl}IU3f9|L78<RF#YoqFq_0A^$kXv2MXg9"
    b"Z*1RA=ri?Jh?j!V;>J8$q!{ZX59^Eyce*y6?pD+AzUR;lh#%-<jI=m!d9>ieGqFjGq>n%Qjata+E_Tp(ZuoG68*yc7Wb`g|zH5;k"
    b"=R)5COh5$L#6{s=_4OA^H#S8-bXupz*4)gj#Vj|jIA^={S6{8hr|SDecf_mo>$P6}z!^ml1lehuD!bc|7TeI65viih(yS)iB76fO"
    b"_5vBkivBdJB5y}@=f;)0FIA&FpjL({@LTk&ppg^sRkmxRTw^E!UA130(Ni&eA%YrIwW>t>!QKWW(%1ZNO&5rPp}6twZt0F~MjRsc"
    b"KO7GyeUqA3wfo!SP})?I^Zx_r2E^O"
)

JUMP_DATA = (
    b"c-oY_jb9Vj+AbVKYy~Ss8m(K55R^XUV-k{4fvCw)J`B<JR52of8p1dv>2_O%UH9*_6;q)baEvgP2yy&4wH8odlcXAz#|W88wJkxQ"
    b"N-G*EOgGwEpZ%Wy;9YAH(DvEq{N9(H`pZsc*2lf>`?{~|UTZ>5C6I1v+rNHZkxMhU&bI|EoKWD6w~8a^DX*N%wz#pOGlmt1Ft$QW"
    b"Gst3JV;vLBzjqbQUe%l6B0UKmw`t48;8UVz#*O_$^zOP<cqF*f$7wBo&heJ>Hmx40ZFC~Wfygy_0nK<954Yp*1)I(;@4LW}&9{1o"
    b"9`D5`@R$Kfw0#QM-=kUH#%ZhkZgai`Z@Nh2^&{9gfl1aB>&0+Hz943<AI=_QxD$$tBQ1(c2XeQqxfDS^@OI1u@gz=*x+iSov6UzK"
    b"uY4xS(EIe_=tSGpd0*b{iKmF&cd4(KUUu+2`5<9g-{NbV#{)eZmyhp1(DUkkL;7CleAt0c&NZ1Y25E&KA+I~C_3<@^l*DRR)52`<"
    b"E$Q<G^F0N_O?cesuSj}xJK|COBK~u$xI#qV!A&|{p6}^pUDHpI^Bq&?`{c{sxJmnT!_}3WT%rUxMqgiFu-#lZto_8eA|tANOT=Qn"
    b"OCK40R+)Ue02L<bPYp?x8JX`!3P1}!dEXls=}I@J>7O2K9f(g{$X?}=Qb%52;h2i|E%x<s8r09xCe9U;z<#3aGE?lHELVACxn2OK"
    b"*ddoMUK~7T{?l+()z-H+zFvO9A1l@fXlFwrX(AKB-OY98r}l*_$f*P$9E6<gdB!3)|9q?{P=&E3u|N<Sov+W=!9Bx;WG5k%e1f5R"
    b"@dEHow|v>+#13%JY4dT)f>lVkChz5}@qrISd>1~x$<bVke{`~3?bE$V5}50?gUlYvk1Jgw?A^VBh4h2&jt>69;nQQCFP9MH;>4`}"
    b"`lPP!<A>!dE#)l?C441D`S$hZfMI*&{P1XeavxZ>;}}cqW)g+Tp4LuTUT0<-qubvlOHZn8WK6;|qL3xT`gyz&;qZOm`L&k=#-uwr"
    b"E45puJs&Y+O;^?%lD@vy^mC>qvmm$ZPJe9SpmwBIw}&ySQyy#!PaQ0{k9$TW-}W|TchIWK)=`vP=%c3_&c}}%rQh{Vk)E_Tk<@3W"
    b"9$k(Ph_<>!>gw)QbB2R=gFpa7oqc)KY{{#vKC9ZJ4j7Xq1ZE+WU5ew*49bigWf0PdEBiCCfNYU|g}{EtEBAqQ^674CE$-mcuda;j"
    b"+g&aY4~3ftU&=XEKMU5TjNP^gm9HZPKA6A6?nHEnCZEo?-%Wcg{@iDFX~!*Uea~i9c5TZm?#+?3r(4<4*Qe~r>+7J~U2lB&X9wvl"
    b"{zB()u1|!G_Vx8$R1xm}Gvkh<m*OXoHBAQ$`(6Vp4(v$s=9C9>oFerTy4m|i#ODIAjLSL_N#0n#nbS;r%Y&~t?+%K=!IY^*0s(br"
    b"8|VtIw8^*I7gUYB%47yN;AaYAsPFLX0wjqw<Ox^JTL`;YMuuDm__izhC#H0!TinX*Nnz_aTjsJ2(1<Ms_y(6qd?|9)$fVr27&_yG"
    b"))f`AYRmHTa6}!;fa&0fpsUYpVTr;)Px`8?2*Enq=}m;jTkKoLTX#Z<dRoRkt~7%4>eQ2j`fa(Ybe`ZPda5DhZHeKP%w^B2yk}w)"
    b"XqDG9JyIOJtP`T(YC6{?S}%xszT}}>Mm1f!9`A)Xlz1~pa4bE2Uq=mm1;#Iw&=l}a!8`#E38C4N9rC`!V7`r@n36abol<Q+#TL6+"
    b"Fr;E|3kP0ElL|Nxh#dXPD`q1MPNE|;w(+ys-KLP2<&E>c=HvfG3Dr?g=<~vAqDT@gc+op&eKhQycou6=E;FcHOEI=QkL@k|lu(0a"
    b"{Dhh%Hht;A20g$&d2sLofx~$|kvFa{&!_D3^#y~K2X?!olk)0ze7=1bG_r}*fiHod0cYeKiew`<t$NdBv2}@+&UBqQYtd^T>}c3b"
    b"PvME~xEf`zJf5CH65W!<@08N>r`5?3_9?IK<72_iyIMbrT}aI%!T&Y9$33&k`Z}XNZK#^^Do*W-q&(h4L(P>f*ACb9=1yiSy{o|N"
    b"bm?xcy^d0d`Wo=5Zw!UTk}TWn-2(DXLt?7&rsJNCb0gJ+cux}WxWwU3j<&idG<E*(GcNwExl8o=KX&eeHtI<8bIl;|GzxdcsZ<e&"
    b"O)Ow;93sd_{SH1qc2xK|0B|7d_(fY;92-hedT*<H*N}`fkG+Bo?Gu-l1208%Zb{JY8M>J#GX@`e6Mk~y$Io8gKcvlx`>;_-NdGbR"
    b"_qS93Vy?pUVkO9e-b5oiu?2n4-;M|V)Rj=aXivEaHj*v`a{@3>`QAaxQj!@v@kLb4P1)iu;>?qUU;oF#HNfOLBLnd!s9n~^4Yp*Y"
    b"mQ{bfd1K!Rw=Rl2MZ`Sp;=FWeb_)Q;*}<c3_h!^Gv$<+yrR3f0?&$Rqz{*hpXV8)1AEhld6HnR8TkOp(4aKEv)+cOqfZINFbJ=x%"
    b"PH9OFKD&_Cx^r3Uz_KHXn8icHo_(bmfF*!yKm!dK?rRQ(FgV$bn3>GHM@Xyle>bHPLGPjL=vU%a>7zhLiH5aTPTxtIaNwXb^QVWf"
    b"agajw*&u0yj-o#H2Q_ayXR<+xJ7)1GaF>=oWNR^IEUya*vJO=$k+4^+7q`Hb(iwqWGW>ndmL9+PG!s>SUAo)u)wX9XiyN7|A9GM="
    b"yF=bp`KqtA7*^xr?(7I?PNOi0DU34?knFcu+;k(WRd#*oeq|vZs9NW&#eBPlzg}`?2*I2cSPcj)(3L((A4vm%PD@Q1eSEt9o%|Wg"
    b"%7rExE|~EmciQZpa46itXGCkRXjfW-azpLMG1?!kvd<>X%T8{4we9<uPVLc(jK1>T`FmA>Y;~liruu^!iO}K&1%X&Uk~nqs><Pa}"
    b"Y@fn)#`F)FO;_}Xjo-bTpmTQ<$0O|z8g#;8L!jf?cJnvl1$MaH1|!O8MwtU$QSZC@H&sM0<c(o8`njigWihK8y^1Rbjuf%tXo2I7"
    b"H!9uO7RR+bswBrXC9&Qnr^Yz+9o9{VUn1{#bxv1BI)~vU+?kYYLli(5(%_6^Z#&HBMatDH%i4cW5Avy3X>g~poW{a(wWFPHRqV^n"
    b"P5X*sq}$#Au7l_dMkmT?HECSW<3Udv`z&{(SqhM4&?N2_!@Hx5#*f!>TCm^-3@wiXU;U)x8UXZ^1D@9r`9UNdnwFm@kTifKjIj!R"
    b"#n^rVt9BGI)*^6=e$m`SkGnB6*7s|C-nU}M${h;;X2VYlZ)?nd>Z5V&IF9-MCew@K1$MaP##ENuY#AQa_K#M3S_Yz0rXjc$=@a#0"
    b"0q+w=1L#=p2N!*h+7^ltsp3OQvDM`zhLW~@(=CFXx=$MXJ^5AOIzW=nV(j%C-^zpAASxD3g7J!XM1CNcTLmr1&RWZDFQM`gMb!j$"
    b"*C4c&PJ40nqY=)WxN@XQ7qNFN!ZFnl)i(5Da*q~RRcT7*=mVXfh}R5M3P|uxMS3B7GpF9q<)3qM4+hNCJ<&cr6XL@<V;dNa*20@K"
    b"nBOIv`O=Wi?$(R(eWmMQl<V3I#$?`>TFdd#e3nQ97|y1qbY0)VCSnn_;xe&*31qegBg76kT(l;*x$AVEjld>Ps7ee*W>MUeVu}&1"
    b"Ve|vhAoBn-#a8&Q(dM-ixwU?`lI?kNW8ed38F$N`FZlx4iceVPfeJAk;~m}-H6XtI6DR8Y6WS*rCplwSm{Ks%$GAbr!W4&15@lj|"
    b"iy%B21*df|K!AXev(MD5>GlW_3$OHW1H^;+N}~-r4X2<Nq6D>J+v|E+g@AOb6H{Y_Lcj0iR?813)*y>d{u)~*IN1e-hfbK5Zge~S"
    b"87`~#P3H=b3v_m8n$TsLR9P~GSjY6&`wvJfg>m!3{Ttd8c#>0hyr3ZYX70PD{ATCz4Ql#m?y^zu5f$4joLywF%pSx?D62a)Y$kS0"
    b"hOyQZH@!|m<e{b*RtF$gg@U09=sVpV1qIHyv;#BElfA!e)bkA#R=6vi>^1wcMNy<O(3{%u_^rff;H=#MpVHe5UB3MOz@O0a`QKM&"
    b")ljksJ}p&%H8napwfQ0zxK{uu)&UX5j$x4TM)DV&H1LiLQxkr61!}n6y?fomXW+`w>OI_z-e!Gv^a6hL=|-c_@7LBd<W12sHc>P1"
    b"MsVP-_qumyxn#jtr8Q2%5YS^kh|33fsuBk$I}Dq}SOwMTQ3b5jN)e?PyD=a;`kwYntIWmZ9%VNF%Z#{tz1eL0XC<OGA^v*Atf|};"
    b"yc?!~)dp&S?LdI9_{)LRfI)4uHz$cw2CZ2C*_AG06XYL6(JXO>GlLjq0Bsm+xTlv(gl=nAAF0AEd5X$|%o(bSR@sOjypjL#HmPj7"
    b"-;iZ}-ZE^=qWhteVohKLpqHU^6j~|#KpeN^`Rs!rd1GvqlC2c7JB-I7u>z}*)urF3Gf=}~w&b@4dUK}p6}IGXqX(OD##NWp-t?$Q"
    b"Lm}&#9t5K|^Wzgg$B#CHyXRS@y9X&u`fQb2;CSGTDzv8x(=2{XrgNC>)fiur-7FQ2=U!c$K|8@R#{$EwozZ&O(P!$w>pi$^-Fs$X"
    b"U`O(JC3efZZ3TdBr9IVXFw_L|&Lv&TKJ504j=bLM8v2nb$*ps6(YjOJ&$Mx+tC2PHz#{2{a9aLrPq*avtT#{JT2uTEnKyqPkG#Xq"
    b"v|(mKTYq4tX%D8L_W<jU6O=!y(EB<-)W6fv>D-3&^!I}8mCUvO`u@=Q%S#R04+p;CCUuxsp4_#wLBA%Nw_SR=5rkRr>D8{jEvT|&"
    b"tcelL9J5kR-JW)0G5c4n3+Gr%p`N$PgKnMBoeE-)bC_LV{ae`%>V`I3av<n^DTlR_wej4*>E`2!*cVnTPA}6(y%1R;<U+~LC0O7i"
    b"iqWc8S)sxG07(Ii5$gTCq?&~Pg3rq!;s9a_=9*eqVN4EgLH)r-#jXkVlNn}T@t+L|3n8ZjhNuv-L5+N;e<R8&1GSqknv@Tb!iy;f"
    b"dmYWGWn@z6;Fpmlf;n>n0dC>{BX8cxW^1!0h_Fk~1;!qHnW2>9dG%&J>)E$@ojzxF<RMT7`OECjf_xmujuDhim)Kny#r9-A1n(D*"
    b"b`u$ao+9RTYTNxC>*p_gVa^aL!GB5?&tr6yHyi?-*QA;a2OuX@k~vK&3)z`ZoP2iDT55vY<$jJmty&Ae$GT)(uT~wfDqWQm155vT"
    b"6HrxrJzL9lE~VTCWuQ_y2&7sS#cWa~Sh4EjcS>(b1Q5Algn)3P``K&HME;e1I}Z26Va{s%SH<K_McYNB`NlbG%^s>@O;hK@zBI>A"
    b"2|GNKr?L}l$*f*D9&lf1Xii0szm`FD-?ckE`#uosMSon|d|n-^Lo@NuO^FC6g^+G}E}!9xa*8H;WjQXZ(t;;4#EcKjk5I$Z5yPWj"
    b"!0s$CI7{#m(E{l9Z9}O>XR3c>YI?u6;r`L2J;Hx}vqS*Jgxz2ix(d$e4k_ZKSB{W>-_^_#Ge^y^6}+PYq>FUnMa|QOk7RjWB{wsq"
    b"uJ4p=ZF?s{4dF^xdv<l{l8}P{4@q}xMR6shf;Bi(l)1LH1BrRa^;d#&%+;%8ON>r&W9)L_D>O(s(4y{&8fPA=Yq%kzM&C}{B|Erl"
    b"%ft1A=V90Mh*c!%ppI#`^byL3c*@F<wc6~4bOTc<ynB#xI+KPgsr|RHZaUJxo$7lkIe_%_G;eUN^0SBBIhh(pdzumDxgsO^uoI?("
    b"Irstf)+uk{RHK~hjh`P(nd!xqb<*1evg&$b@G?Sn%1IV)Wn{pxN*7Kt$U7iyH;{IFs=*Lzysb1}v#<KX4(93x@SB!?a$@skvKIZi"
    b"Qx@zd9<x>AZhn}<sm8+mq1cWMj^^s`WLwUX$5XSF_sGSB?j}Oc8+gU>pgYQ)pK44u3<tL$O4nJ^j6}I^st3QHX4YVj421!Ma#d->"
    b"5)yP2Yi!FunQG{1KT9eQ_hapr-6KsKWCvZcO<fh7tE%xpJoQMH=fWfA1GxdXvakXy0&u2!&Z%AUil@b&Id#5uD!~|=sa2O)ez{UL"
    b"QL$$QY9-l9jsc4Ts3gpkv#STh1N|E1B(OjgSlD$EE5!o5GhsGT)j$*;EynJeuwEkT2Z92W={%ui#h(d6jG_WW`tSknQB{$*jO;G@"
    b"yBV)Jd&}xnC|%hPOHisa(|9vxW&r8EL~C96aYom6i}zt(pO=Zlc`@Bx5a*U$v%M8v{koe-F?M3D3MGf+y>fm;^glXU#xK7zFu8P?"
    b"QAvi>wh`qqP0KN&)gF&Ad-A@~VYdMr7KfxU%&$hjTl;p4S0r3pE@TaIww;p@>TwU?Av}|&u>kB^%GU*=*$&KG#(C|kdO~O`E`%rw"
    b"39Ozk5a`-c)6-+!ot(D5)uo&0Htrl~Xg1LKEcvO-xuUQ>gE>J;uB7^&A?#6cGPyb7w>8Mt9YdnuT*hC#wW>IJ9pGgw5Kgct0pv$G"
    b"?$e=E(po4M;XWs_1CHh-S)q$aX5XMTCMKWHCC@vW*IpGq*|v-UV%y4%;4x0wt1jXUi;SMPs$5m;Sx;Md6>#dF4BN5j9SQ_FSpQ)|"
    b"`X)|eD#Tof(jz{ou6joh%CG6^?zoG0HK@DQDO2|CF*2(XUF}U9aB6r2V~F>8&IBZSg#m(+U%QkIPG_8QmSx>~`(f>&;+XubK<ysq"
    b"R-0W!x)AEm@xbLmc>#o$`=Z0lkSAqS7eV>{D>iOtl<#~CBe~miySXz{>1yKGs;z7W*5$}CAdQUde~K#v0vj)afF05qkW&0x>j8a{"
    b"VJ@&bay|eFl0~pCtI)Osy2>D=(xFmL3Qv+TiC!G>97RJgiv12DK~qF%p&?o_B3Kf#@%5lLi5Sq@L-4tUx+wzmdp{FTP05tquj_x`"
    b"WIqcWB&M3rt3DIwHLMP^^~;!3mvsxFI%P_igSwfCxeQTYCG4^+mxluUx61$$3056W$g|Ao#lgA(TEoS2f?H%{7kJ^MQ_{!~AE)Ut"
    b"=h&-#M6jUb&kRmspo@ECCr;I6Cb}vqrV0z}!GK!~L2D@)1OpiW%r7+Q7pwvy_BaqrbzBq9Zi`4rXe^l*LPO|(!!zyI*@?-_i{Jb;"
    b"f4<aJuJk!<v3Fh`|Dbd=E{cF0$Q|dd;L+rh8fe>cp5%FywhU9}PU@S??6~&k*Q!!7O9x(A5b^{_$A`FQ#M+zrxW6`dDP<?KzMy^#"
    b"@K?^_$WHpLc_1~9EuLv04&QsaFxGr@DE>t8&d(MK!eSNL<+k<=)H-g@dY=KzXtaXJV#|`*LzsnL59equVhwPb)%^0_RDe}oykpUt"
    b"ee)t6Q{7QODj3^R{e2osAslfP<^?&ERuzCo2&zw()#cdFAS6?nH(aZ9Zf|TxNM{C_i<q1il9Lf}l~Loh&5Vq55vIlZeY2qoDc(hn"
    b"G8^4=9fNS^k?9*th2y*Xyt)V8ES1E%mA&#`#IE^)gQWLP2K)HoF;PKv^Y^RpqM@RfatEART9kJI`G-L|^U;6y6sy1MkN1ye$7WpZ"
    b"BeT<p!#iFo*@ykni=lG>;RG^J1_ko^H-vJ$GR0-ha+OUC$XYBiWf!hw4^xZ=GZXuV;=yID;LW{w%9*O{19#zv?J}yzobAK+AK0w6"
    b"S!YOt)MpSLEly#@-Av`Wg>w`gXkGH&66ra|i6kP$mNO3`K%&u@Z!o5(9&hAizqu-MQfguv^jjH6q2cQG$cQk)0&3@Eg)ZHz$j_H="
    b"5ly3;qHmg7y>vdRivbBkvK+Fo4uB*;x)mk~2OqsD8P;yCe8}uQ6yp~5=}l)x7K|7=zAeiJDPY_bDVS^49Z&=}Ym_eW-iDXwhcsNe"
    b"aVX#Lr=DCq&nC~C+|yPnj(ovlyvc&z$_yVd<HZNWmy%ursxi?By*&M6Am#t}n<XB#jaFA*Rv+_VldB-C^X}@dC<F>JxPJLAZa4Pr"
    b")ohno5UT4KjX)58%uGDJ+|~0p0A1;RqD%?k(H{0wU^mHa(wsbDE<*QrbXV?jpH~hMZGqFxNl|+7{3T(3=GEzKt=Z2JrvQ0F4KXm?"
    b"l=pZEEiaeySVzpF=tUta&Z|Nr%P+qHVwIndXrB{MLaJ$z8ugSNhXGy$gh41Tf$%Qmixq&Cat6$&OZV=;yk^Yr;lM4hDgd;2C1%kn"
    b"0duYgP_x3gFJd;?huA!=@K201cLD}cTghNKw@P#jo$D)^d6ZGpp>9gOObx;PuTYwX00y~mM+JYcp@wTQ`>%L%{MN(yB0wc5K(8%k"
    b"ib0gjHsFGV=&HpXGU}oXJ8EsSd0@a+gTZHq2CobljQK;U>75hWs<n5IIvA0}<N4zK6E~ag$@PZB>5xtX6RdEj6}Xj(q`RB1t|DtO"
    b"=k@W=^uG;7t#?-ZMH+M>rR4*!DcMtIv}I|@{P|O~6Bs@fz+PK^Mf%R$$0C-8D?dhO1(>p*yJ1ry=EXiD{Rv1X<wenOFc9eAB?h3%"
    b"^Qtd%j4bD3Wh<j?PJ{4_p{A(73PIGYa)%`aCku!}%A_g97Q%L&)XT$B-DOMxR3E<h^A#a9G8%^gwH{{k*vqwlx1>Bm(zkiu^mhfC"
    b"E^T4k#e=)ncJCCP^kfC-p!bkUvJE&+cZVy^SQr?JjT5@_UU{o#+jngj65Qy8xc>L0K|42iFNZCaP8yQGt%Qm2oCg>_3+ftc<U+n)"
    b"<g7@y8ww2uqm$Ek9lyzzW&R@~VqT~+TmkLbma6F4u-Cwui1pu{k+Nf0zj&d5hkF2?>3q~2pCO&ACYlH_J93T1<3@MprBzb?MdV8>"
    b"7J{7J0qg{tYICMZxTYG9+HJqD>}Y8)U`NV#Js`8a8<eh7>rnb&TGi*U)RWj2D>T}H!Y~||*#aEZS+-jh@p(ijvI{E=fI5N*R-4vx"
    b"*6jcMs`bGV>cfn^t5*P=>DC!$N93QO6~n<j7&+3M574jlGcRHIWgua@_|Hqibu~VE+756{Kr+HA6!o?zu38U>-sVI)7xf6)ZCL5z"
    b"=%^$Rn!tf!Y^JBD3Wa~_jc1$Y&jWtbQ2|{f6tqmA22uk#)hUV*M9-GNpgX3y<CYtwtQ_k;vVpDCuvJ`wAXJJ9jeu9Y#TpjZFuFo7"
    b"NYMn0p8#+qfnXtT<U+nFzL%@&b3opaDoHQ4g%J8^sP@LiDHjRB%24eOQZZh68vR7!LtUPiCp4^_>n2n%4OVfGo0wxhpBqA3XrRXp"
    b"8mJbvwcB3f9kkEFF5-nG7*t3_hIYszdH*L3!cZ>AuQ2X%Z9&aS^jcYiQx&jg_3z-k&S~#{)t4r$+R3q|5R2l$iwJF?&B8Db#bKi5"
    b"#)~g?6WMay_@5mVOD_gejoqS(m4PvE-m2DnQ5a$ZFu3T8b>Y%2KWbQ^1r`98c#v^JGFhfXi}(D+Ox;tgyk=TM%8tZ3eoPW!{h77g"
    b"GX$*ybPHp9H4=fqK3i-EnRc>iDuGs^2BDAS5F)14EcKf}vw$`t&?+4ouSdgPRx^Dq%pxq%i?Pl;mM>pb52+-C;PZbwtMD!&2s%Gl"
    b"O&EQLfl%bFf$}9f%;waPd^1O#Ye>F0(csJo^0x?hiW3?iFMMsi0HY7Ph?POeW*k73?7gmrd*VQBfdTcxW*!n8BI-sA3qecci`^|7"
    b"o+c2nF5)<wH-+%ILG#@HVGF{M;)M(lZG^JE^0wDB<+ZB%iHmI0l!R`UfXUlKW!RYNU87!7g#iD<m-|W1E7Q6vd9V0nmOKOBu-|ET"
    b"(GFp>(;^)wVkO0H@1ha;Stp{4MLpibq!Y1CW%PQt%H7@IebYj;%FU9G5i%Aj20k7{PQ}8~<9=?0R>4Kkab7~O?!`O?E1GU##gj^="
    b"(!q*^RR<DXU%lk}^1m9T4y3p5X34&Lnj87CSF7vVoIl(4dGgr{pIA2B{^CTePHkDabd)_lgc!>I7t*=H_iKZ>b&UL&fx-dg?!t)w"
    b"?x?VA#Cv0?C~b0ko4^$+ukK&oT^w?zbfr8=M@^||59=6VjyEHKYIkhh`*_3@*X`X6#y-`z_1N|=ro6;{zhk$*17oeBn0Ovmv;DbU"
    b"6|*jM)EqW0^d)BtBLcpJRXCNrR-qXFs{rwP4fFru1ycYah@1_B**_>_4dF|w%`e^&@?Q$5EqFKJ2LM+<|8gLEb1N#9yg-KO+yx6t"
    b"0A@%aj-aQ1nCBvtd~4KfQ!&q{%EKR+Dg-GFyc-H7A-f~w%d@pBT9pVd0EQQT3Iv~sV{4Vyfv8z39NNeIgUCjK70s024rNywL^sGj"
    b"#(B*ZYT@DR8@Q^_L3!Wj|EY0?E>31k;rx!JZgOqU^3oqB7-|B#i3a?q!`mBf+--h9+#Z+roo^c2R=k<5`h`_mmdnaIMM5;-)b5bU"
    b"X;m5xRD;^@;BMe5Mw?ijG2;SOp*6NlXtORlI|t8WKnRK={ykKHp|f-K4M)bx66~h0`BF+2YwGhlKCBs2Etk11DzE5hsdTAvG^lc&"
    b"Q5FC`QU$%}VYr|fj#F5#pfMOaFsQL{PaOONT+lmL4EzHO^C${DRE5$psICWr`$Egc&pOd2gF@^~DE?(c)_Q#_W-~5>wJs5bD^xB5"
    b"yysxu6T$#2)Urb@VaIVwXZ^(y@)!7RC=UT=1?-d`Z?zK)Ge+=#K~6BD)qv76@f_npfY03mt)90rDO9I6r`n!ZVJ2BECV`HnL}k4B"
    b"tXO|lG6Soh)bC24pikZwpii3#PSj?ASovang}lQK`H-t3#8-?)HmKFnqXz)9UKPDyHe>SN@U@s+);Z#>Q}Lu(?LS+#Pr!>3XZRvm"
    b"QsSN+C8Q9g71RY0+>)_W?JpIqSQ27Sp|${H1yZLPS2J}r7qWgu40jqNpD?d-wN^t9xxpn~*b@^1y|!2&Gg6JhI5+2D8nY2(#+4yu"
    b"_XkH15MpY}VO{>ntDU~)`^467@hzw%2A?m853^$U2bfX%MR;C?VlpwlsF4SjVig=8?|Hn5_<);|z^Z^?!SB7qZb<IoPrKmCV`nM9"
    b"h#Dfuy-TEhS96#{B!ggGPcxl|ls+5_l)L_UV1>&AXr|aKh<u@uw$wJmhMs3$Q4918`WIKZ5?~IBmoYqUeCI5HE={CV_hLW&4zbF_"
    b"g5NWibfbUbXC!{5lm_hC{k1P{ePiJo;+oe6(u><Gev&{sy}BQezV7?<V;6CsH55+La}We4_uoB_1LPqlB!bvIZ3CiHu(m`fc>n|0"
    b"Ms<ZCr7BcgDtbP;Q2dFb*FD#yp)s!Ie)ZzZ@+*(~5-F#)MQ>TAxP05Uv_&Bkx^@T^p2gQZ)o9GYJ#qV)e0O(LRqE)bon_=rW8Tb%"
    b"XV^+El`kU=gUQc(aj?K?K+BuqVs*DXD&qzK{FGzo0L}35@X?|68u;}s=WHIe4@eCUJR>maoaRSL9ax0@1d$?~dnzJ%R7^Cc3;C=H"
    b"h_~^;5QWNwFU{jwx6bW43E8+EN__v4l;9aaC|e=S6YmJZl^C9Ly7^M_CGHlXs=l7-A|^%v>C_>&3GAi0yv=V4fo{?nQC=SrY;dR`"
    b"f)RQ3W}&S(w0Xf*FZg^ekiwp4%%@cVqZ;V^ijqxGoSKE--B&9hYEqM@H%oYOng;F$Yy0^hmKLN_zX#zbi}>LSNPqr37@ds*Sb~dO"
    b"$W~DNn=BS^kqm%m5wE~T65Alr1&YiKsgjlR(O*lxQEkLAE#YQl`EgYjy}D-BQxMR(N19X;{OJwAWQv7oRm?ce%~o)+5Sd6cy5mAs"
    b"5CAZ1tuYUWRLlEb0>FfR1BlKjPvr^=bTK!Hjcl<n&6b5i1Pro{)L0^GoY>FA6b3-zt(<{aD*Ihng|H^P_wy9s8^6t!frdRa-5(BZ"
    b"DM|C0MwilL7P1}FUUEuI82lGBV6;n3&0e}WNejjTw>H@Y;ZpV-0|lKB6E3_F*vUrZ1$aIQNrDryPyncaShIwtx(jQB#+HI*J!%HV"
    b"hJ*!vI}5<DPX4>l7R;4U4B^QPv$Ddjj=1jPtcQRjS&#p4DFv`&6OlNm8F|O7`u^-d)<MzuPVVySsq(A7o6V|vPLgf?*`rY<Sql9$"
    b"jT+oXqjP#e0`B36w{utmCav*V#uTyekCAWm!wpfuSAg{#;8Iq`br}w`smUGtxbEB=E5H1{{n({jWWM)yiy7kvu=>CEUjH`#a!vtj"
    b"*zVD+)?L*6V(>gXDJOe14XLl$4rH|UBQ>3C3cIXIS8Xs<P!7x&gtr-CA=SVaRM!GUV=ecKFw_(?P8eCS`#dqlg4fu{6Jj&J?>>@3"
    b"#KOgtVQ-s+Y*TX*AxzUXN-u-tE@T~fxt7a-y2CAaoC4905{tnC-H@r4n_>c0)I9(*x-1q4Yr*kUGbLFNl0H!R&Ki7@NO3<~kJ2ju"
    b"h<!&acM<=}H!pcePgTUvPt$>rI6j2`B$dUu2-2s?^&S@bF1&e_emD@1T(f3PI-ZGS2|*&S+GdsR5_*d{z<&|)5}*)iCie)bLcyqY"
    b"+z8|#ke=9xr!0gXZm${m=)5I-Ed}5Xz>YNIa4e8HZ(v_u9c1<fdp9>IWW>du))AaMcHFx6vg&Nr{sSA*-DR40cLlw7)U0dS<3~$b"
    b";;DE32Q}Xu+O+Xb#?VVj=0wcnhbS&`)ovQ;mSBO{_l}AcG7LzI+Qtu)2)9=^H3GvDhAU5XxpBZ`E`&Vspno=2b#ufBo~Pn-(>Pd;"
    b"eO#~TK49`TN3#NcqTFw8V__u=AlNK^@Kr6CGb%%$@SDS78btjc_;`pd{f;NWyF$7-O!Jj&gkXgomPq+(RjB&Jj-I$zSSgNNAP8;!"
    b"!3=9O#=2c;!(7(67|=-F>)2#c%ZlHX8~`A?EBvFmTU&OD5+9Zx?`i(gb@o95VOWI-UVXmVB;+es$2hI!Fx)}Wje6nkR}lmmsKrzg"
    b"edN3aK=AR+0(Q}sA8RyxctAQ~#{T2ANSIT65I6zrD1<0#tT{MgY4QWsNWdyJOGK^?ooai*89(-O1B;g1d{gTQRX~e%?H-*zQMp1e"
    b"d&<fl%KYg<cbC)#i;Q^zgWBiR_#n8b-NZ_phm%A^yr^;0^D98#egIig_Dot|aS>ZyG-yt?UFN~EshQ8*OZY?iumC(46-Iw6SjT=S"
    b"h(H+T@q|?EHwmlH!v*p|VG5VK+JmWAgi3-CA;XFWWI?E64mcrO03xZ+u-?z3K=oC%{|{UACLS6Ay$O}vjBo=55<Or#7A*cWlUQ(G"
    b"r&f$b2Mu>89e2#4R{-3i*0M2S@_izuUnVTLJk3DI&PB)%Dn&8u84jVH(epl^H+!HW)m;%AW;ngb-xXS6Ns}t=bn?kdTTJftcX1;l"
    b"hK6n!Q?aHQ;M@%%6#-!SL{V5pK=T$#)~^en7p(}T1HMVXEVhQvSO6^?=0k24B*T!9G%3dcHwF#hybuCV_M+?!zasw|8RJ_HAJO0y"
    b"B_J~VT`r<S{na{_-v(n&rnAKquYlM4_q-TlynRDAn#xu@N8T669$$s!)8ggnOGGDItYrU^a{s^7sHLn>cg0Kp^;KD{WXCVwu_^Vr"
    b"d<As)lqW5kI+?qxm=_v4Wy3Z8>_rvFp2*k;-6%|$)7=$?hV*oR@w`f)s}06sU1(ftSMsLwU|eGTg~%5N70$12trWPas|CPqoFmI8"
    b"Ll$4Be#nIOswR3?3Fb1g&{Z*8<>P3ENN2mKn;O*tfI);R?PId%*L866wLqUA?DDii^nvPg-@nOxa4UqJBmR6fDO9rJH32su3Lh^C"
    b"5J6^1NRu@OLWUK`{o7>&0|K~3suIF-p6fpI05TFlK&#+ceB0d4YB}7J4TO*~7PH|Yyi~Ivg3t4Q&(L{2#_OqkNWRO99vX^fDY%+7"
    b"&xR9@DMAiwg|Ru#zh|$u@Id;DSGL;a;X4z}uynHob|#L<2%i%Hu<0~BH%S%OOB6vk$1!`=#Es164KmUh**FtL4rSK_qLtOMkKKSM"
    b"m<lr+S0_|$WhyzZ_0Dy)@g9hr5^@MR1^RU1wjqhKyAo<6z(H6!<s#-Pp-|BL`_%|b-xm%ng-SN`I!Ot36TGR~#SDO04Z@`mxw}gm"
    b"84>3qn^qt|=w!2mF+c|`j?yGZ2aIg4+C_)z3hAtKF5rO8<}^?u<m2f^Lnxx%+!iN6-iyJStV#>=7pGQTT}D01%<Bh2s6ER<B=&h4"
    b"*fgx`baT>DrTeR;r1|iWmaN7X@5@HzrH5^>ikeP7)A-<#UUfxE)`bqGx0Lg4dDFE=$6Ns&53}Di7tF=J1Hh^H502RuI)e!uQwSg7"
    b";1xS+f`_=g1fbwNyVXg7H1gXq2_fVi0nTVV+$zXYMkX>W(*m$`2pk+Vk^%LPDVf~{-WRbXg~(p+!h!DqmPC%jf>t3@)y5=JH~35*"
    b"5Z`(yyhPz_`+SMGYErdwZVqQcUIlb?3kx%S-e9HF<>B2N;)4_hAcz@{`dc_skmFMr57apWvK&6~171%uo3S{aJp@cjuR|5aGC)Mb"
    b"^*Uv^ud3fk;@_Dq9f}o(dj|Z1SJ#-F=z-ytft3*04+Q0sDLdeeBom(pjVGJ+N5jmly8$b5&vAJU7YJaXiSRX5ZBEeykFCmp1IWod"
    b"2*fh(JPm~$KTiIHT~)ZGC8+?YNWr7nFd5tJvBp$@U&c08nj=*JGWr0>bpudXe9Gf7E$|yYCZ3c<zB6xj<B^a3kirar!6Xl^Z21DL"
    b"tr<gizxt*?u;h6a(_Ilx;4F^~<)=ntfhX{2V{P^+3fb2ME5b+V0bhv~rW@P^;OY;LgDK>(N3g-O%H4Oe(6W_YqQ)7W<9Dch#+@%M"
    b"oIO{aUjdIxh5p`4mXyp~Ar`Q!Iig^JSNFY_XbWUe*SBINeMM{{)s0}00@Wf&yI?stoHF^1Md6N45*}?K+J>UGHdwF#oguL*S>3_="
    b"B0lL>#Q@GAiTM15J?rNcOF(5nE~GJj^CyM$sQm_n=M*{qN^H<j^m`|Xgg)X#bixY5oKOU<DX@C2P;wz|5a3o@wyZHp-|;73F*kV5"
    b"rD)BT5GZVr{sAEuddne_u_vyhq)K81gL-X&;DwS>`0r!C)HauP%cYYr*z%v_7tGzWRb>xPfaX{(@NwwIQ0+rnJ4Y<q41QsNfQQb2"
    b"+l}imqzVX-37;WM`)o3Ghd~O<)w+XIB3QKc(awbZQ{du3v)WJp0vW1I*;R=}uUpMqaW;d@0<9E`q$adGQC?*8sAuaqDHac3N~DEo"
    b"ak8a26a<CiyOZx5gyA}>3AkS23w3mm3g4MUQsM8=oPsf6kcLw0T_UtR(vS^&2H0~b>U`!Go^gC`s{ft^BL7{|c!4X?s>BfO0-e%o"
    b"xfxCcb_#ljCs|?MuJ*(Y7h|Cuj`9T)h!O4KW8Tnp=<w&@6}{yD-k+ysc5@G__RXP%G*o1TKn$D#QYX$^zL~WrNpx5NF#*Taw#iE`"
    b"3RwqUOy{%3g@dK=;)IBKvsC!^ea?xb7qk%(+C>SQ?vGyf{PVCS;pYHSL-o2b6-29czHl_A?1B$mM*dkKusu-g+=n(-_t@))AFR(1"
    b"ss|}R?uFK6pN>9#JwEQ@)@plmo#D&Be^muZzi`|$#5JJKD_UpO$k~+L<s-YCc>A$^r39RU5VaiVD21`-S#MuL^{$gij;}hLWpve^"
    b"UI%wmw`{p6uiUGK58Wx_(EhlYXYnYv-oj4g_1QA+pXk-EC|TM&2B9Z*+$vSXIFD{T!n>Ie9oH~&G3op);^p_=gxj&PC~B_5`dYJ7"
    b"m75F7@_czMyNZ+er!kz?Iz?<_{u%C8dB;tW(MEjA=(GC9$|6JKyNmmSs;Z0JX*GMS{GE4}@<K*&H^a~6ScfmhQa8@2T|`Wto__#I"
    b"Csfp<eomtpzLH3lh$%+X@_0YCTC9%>f7#ClpCY>^)=;dq$km?QBU4w%@(%o6qUYt65Jg`bp3$Oyx2UE&QB^|aT5@eYc}J6!lq*Xq"
    b")V%Vp_$3FNZC#y(nV>ChcgcjecIwMRW%tHkavd6Ablm&TV$t<2pYO+d^*%vp26FfSPZcvtNL?V`0_gQ1gSwPe*8xUm7<EOdSFxKk"
    b"rWaR4!hQU>`Z|U2X1ii|M)upyq(rnb_a9odKl4*(68AOkyX06`@CnyZyeqw`F)8{xy@0#}kaNtMA(vcyGE%W?blu4wi!~+|jgR2D"
    b"y8@}d&IB=&Tm8>o)kj!jFneWZ=Bpolm%>ClKvKdxDimmK-LF6YxbT0@BkzETSx1rDvkS(*wijG`NoVPmY?bIF9J_}<!0tv+6a|T&"
    b"RQU+yx#i2(SN-*-otxXeiU`kEF29D5<x<ia_fvT+S+i*4F0A0pL1}T1mv95Z3&b1Sl<wB47~SG|jyvF%Iw?9{b<BN2mi+R{g8%4I"
    b"F62Lz%F+6I#b`Ee-X+a392tMCdbndxHvc#i>;+iWeGR*s)O=$4!aDYUPr07$NPU)l;2UN2Q?09;>Lk{*K>gAHt_8#HuO3zQ14fof"
    b"#7!8M`Av6_@@t4E)_e3<b|-iD1m&gU0bz(4c!jS$0XG;&uChH^%TF>j+b$gjQJ4$#K~cb<Wb&0qM*xK1eqYgXf8xfP+-~QNAaleZ"
    b";!PwR2c22?N396#oI%Zc)&N`C-cqq&hR_c~apieH%d4<)oI6jH%_3)+SReKl@OO@Z4}1}$URjUr5)vRrt9xDdJxi*)T<blC{iI0J"
    b"^>`BaBq?LxNRik!{X%c{CaT#kHA@?-wUx}}EZ5%_>t71Nq5`yM_H$b-e8N<r#SjAl;l4-6VRcC_{E}z~l*${%(;yp*`TErF5;+H6"
    b"n^F901=55yoKTH7NylZv$#&Jd;^=vfsfI-1C?c;rjHi=7HYv*%Lsx@lmP0T>t+DsF#a`4=fy9?WB^?D?uc$Ns$@dI5*sRX(j98Vm"
    b"8$^CLfD}|wtLP87wP?@PriHGDQ(dJ&wxGtwHpJGwytneB-1AG|sXky7WE`=q1q(9eDiK~c*wg5#y*i=f_>{M)2hi<t@^%6tOx6$Z"
    b"r_^{G$}KgV)`a;y5}QtxXwP7?CG38!|Nqgj+L66~i;~A;O=CgZYw6=w)j*<h<C4M;R>ceGI|x8B1VK<7J}URq_-3{1H0CU)j(I3P"
    b"PeDBhh^fnrF=NfP49v9}yEPKLA0OkY1!9VGi9ZN2BHj;B9G>EvEhifw!>-<mu@(#nJD5+a_A{a^zcmjs^2!h;QnDf?pwwP#3?Lv~"
    b"1Q+1XzCQO1)Dmhkq)-XKco%~#!DblU;tfN{?oK*CaQZ}N#Hr2^img3tA+l}(!fgG`Q`yr^qyz|#A-MnJo_qNDGT2eQ0<~NW(q^jD"
    b"DhyQSvhf&;v^kNi9zq_-+`VDJ{k}|cAyV@woirk(Vq*hRn=C3jdZ?c~m%3@_PPR{%2OJ;F8$SN!;kQcZ)gX1RB`_}y`3hh5FOx+J"
    b">|xJA(W<qa#`0)X#Y%u7rOvA-8EZ3J+#|+U{BH6}i(jl{fzJP^(8g!WL66X9P_ejlIUalvPqK*kqq%9I_4jc9#CpIL8;7cbokS}$"
    b"SKkbsw=KcCoLGgUIo3PT`^A0(nB&;Pk!OooF|dYof92}uU8DY>)_jr31FQtC#JpAfq)g#M+mI9C!j47ifb6hBHt_%_J5Oh`WvyL6"
    b"qQOmG5Lzm*jO*c9OX&1+Sv^rRv)S@Cy~!&QvUSam<XIKlXQIDvW-52FnupVf(kW58@U50A<)DmW4`sRbD4jU?q}53@-UjWZu5ndj"
    b"_DqibDomx<0ENnDdjOd-^sS1Z195Jy7+MTcyC1Jgic`80$V(_0yORF(%$UzR+B*pG3A^Vx?G;f>YU45FJ*PyC(<fe!pIFZ2-0G=!"
    b"rrp0JOFoiX$X-T#nb=R2DeS6lv4C`f><$8?PGMOae2hD1$gFB&Rm%hTWESXNfhf?sRl}Uxa{Q)4>Y`WwP^=#)job|45=55l$Q_v@"
    b"wntM{ca6+Q&-#~2=9}7jLR|ZfmFH7n@WAuTn>gAs%*mqIB|-0#Ztn*%B{&vWp{NKki*XsMK#8?8w1o+lU>o*OaZlCV1}?CJiX}EZ"
    b"+LtMYPg{Y`>J{=a+4brkhrFJP>8d`_In?v;^Xs?oeRK`?EOP3oSX^ZP8~iZ|NNwsAvLk!^ciYF&K9#w&|Mjc_UDD}Q@HaX_Sr4gV"
    b"`NwDJ>qT9=u>gook1`+%dK07I(_&UtKt}mjmc6eJomUCna+*hRaGQ`dWusapVEe3WEozmH5Yt{=w1g-chhm#!P4LOK=-&r<ekjlf"
    b"c|Q%4e<%NMuk-~LUIZe^3*aLOD?l&>PI>vGt$<6w^YXLFuijk4wSyd>K?{d7I7AZTb*ihcPH)rq^j8@3uJ1e+qbnf_zdiD}r*he&"
    b"A}gD~^det6Q-)u6JZ!q^?{R)|<M!WcR!jfaJ}huOhrM3559deQ09hVbZuG!RK4_h`fS4#`wa8?#l3j{)IMiJ^wSBTIRF<5l&0)51"
    b"=l_;+j@a}hKN}G%-&Oqf<A-Gxr_|L1^@AbHX9j?gV&mh|$0O`Uy|_#qrjjUF9zOp3V9}{YBFi@>{zp=Z*?V+ZywY+j*@Rj=8^3HS"
    b"-<K!<Q`XAX*k%4p!w>S2R==iYME|nOq#Q~~F3I}m8wkl<j&z}g*Ac1*H!@X5Hna^%@Yzp>MT<WehzPMr&>;Xp{$V{hF&BaH&;j6?"
    b"r}Ge-VX+*7fFaSQRaNif-<zeAv=pi(_>!{xxe7mg3ifwv_HVJ5N8dZ%jyU;v?O`b@>%2YvW6sX;DysC_JMc*tAu3Y<*YB_3g5ML-"
    b"hP>dqCGLQ%Rdu11cH)3t%Mi#s+PG(1PQ@J4V{zvm<j+?=da1R*K{BfvlT4(3-vS4Gs!3rTtyR?5ZQvYI-#VM2b$a>I<5!cr4Dat3"
    b"ZGAF->xJt|x2*3Q*`h__DG(bVXfx^$9lj&Gm$9qn66%^hB24T4eAZXx@(|wvI#KeIGER~xO542IrQKZ#xqC+(p9E!qeX%J8XY<+Y"
    b"0q^!mb|W`Py94w-CU#==J29|;VpJ&5@eFjl_K-iuMgN?EcU+b!am|dQ*>JLWx}R7z`BuRsPBG%h74U47P!3??9&!%><hByoW!Mlo"
    b"JDMYkaRfAkn6laU+KV)Y=H_|zQWC^n5ygDDQdt*KJV%P;kQg0N)SI(hM2cT_a4imrk<W^erqF>b;ZZXX>oF1Y7SMA^3NRcLy-O5I"
    b"z*6>dufM&r)4I9urlB*X*0_C{EVGS8vRtQjUnClxAHl<CE*x|9#zgSvg5v<4m4drrw-%~N(ZOzxcC98A89}cG_y1hQ?p7AOQL}wX"
    b"iC<Kc`u4*q9hpR2>#L~A*S6dw%4T|lsq!puCGf!}UhhIZ6&ez34|_sL{ruUFY9a+bt^OLu?!mfrd4OrKm*ZGE8@RWec<Lnp*`OZm"
    b"$wCPLM-;15N|xn82%+=fkzF0eMs9uqhxqkFESy&tBcU;yPU+HeOi7I7cwSmDhW?zx=3+LAO7d(ZLC1xZgxGlWHH3YvW_4>N1hTeQ"
    b"<E2wz&NqdN60j%!eBHbkI+>k9C`|&2$`<n+MZ1N)G%KHRY$FeZu1qY+33*iD5Koro&Tjo7oI-?(cpj^BC8ycVQ$=_wK)&f;9|&*D"
    b"XlC^|G8?W-{ZYz9k;X-k45`e~Nz;hdW7=d?y9U5P_1T9CSr%K#^@4BZm_$dR1nJeThkQ>r!<TboSRWk8_=`n=NWrX7g&+f5zrN0b"
    b"Ijwm&am*&63X&S{$X?!iAh^c2Te>}nKmO~K50{QB9i91s{ms&YqP>;B0Kos})^vYLHoHBTFjjig_vubNs99E<OL|l3)wgLELqA}n"
    b"us-~~i-eZ-8NGO^&lAViPW2Pm7T^S-+M6kSvP~FX>3Ri%E~glJ9jnW8;Z!Fqcwm7lc=UwfpD7IRG|tcOW7rIZb4TfXkcnooL`rZD"
    b"B7s3faQmy1AX%Bx77vg%n@!EDHuIbOy&)ry0Q;aGwU<DCfWy&*szYpXc%L!s9U&t9ZyyzY@u4{7auM(?im6ia`$H5P9@HPVw0#CC"
    b">Qwg<nCIu!=5EbZf})*{I`?{<pn5$GOot}02ZT{QD_aj7r^L)L*3jP4^VWa|!Gl|n1ECOb(0d5(ce{v#mzJ!ARl<%q<nGuAf<hHh"
    b"Z+532IQ#28oiZ)@oq7C&h+{~t0(_$wudOpDzkH5Xu-`Ycd#D4ZSJ67vG*K3L>36Xqhf2n8R1oXB%P~evq4-vZhjLo87`WqhDlPgC"
    b"{(J;7_t1>roa9ehNeqBLASf|?S&!}1AsZP)umC<wB$UhVW$^f1uc#W{^gdG5PjJ05A%nwTE&Em*3YZs7UIus5AgQR&;ClnHGag^V"
    b"O%uyN!1<g7HgZv-K{)uj>iG6k@|g`ui5UFREn;SzPq6yu>sl`bP^dtqa?5*4TSD`FN12FS7BBhFZu~EbG}BGC#%)RNO8IOjei+@j"
    b"6uGUE%P?>IKPPu%zMmrmf5fL+vmYeqV0XMwK{pSGO+!!Dcj?*+WMzJ%8YMWrb=iPZ^%GL)YLB(-$Zp7#vSn1AX;ZaT3S_UIKWzeY"
    b"3dm$&K5#XwYF@1hw#$m$UV7mZ9VfrcoxdBE_A-|MkFw^Wx?jXfwFKZF@k^#>`aa+f5MkgGdFU#vyAn%^o~?w0#|TD=CkqR7sw8kN"
    b";1Z@^Y(xgT1CojZ#OTPLn2L~h-Nh=*rx;I;3sE_@fhOO4l8KFnJm1P=3BLx}v+yrRM_|+7f0ngawXTRY!L@o4dd?n)8!CfvR~6i|"
    b"2`-OE?IQA=GHl>0^%H^`vS#s{P*iv;^>-(!F-h2~03U}7J*#DJfp{gS5{iW^JvET%M%$;l@u+?+=Y7LC<j7_SA!?-<6Ul0S^y;V*"
    b"fCRd9R6BjEl*^zmc@GGIdku_X<MeDa=`e|SzF@(etwQNhZh^o3CmbBh9sEKC_pFVW>FRU?;ch5jc%)<FHv4PUzF(2+$hi~JQQfrn"
    b"#2Q;=GHZ5E+AlO}GuTq<K$Q|b12@xrp6PBv$k3|63+g9f)d@U!-hazH{{P=+)91>zws5Wiw%x?YBy7C8A8)<j$(c+CB9`A;`x~}f"
    b"AoxSJ8%Heu7``+wWca+8MrYV`(nM!VBOyHrA4e^)5z=Zy5ulMah_zDRW0g%@wEsM!>{?owdbr1lA2X1)Dk(ek!EwW%Y78Qle|E;V"
    b"8}pmsuC*`xcy7dOuHlJ`Tn;$MIfm2h6=7B7k$V;_ut6M<qW3bO>)*Xo>qzZ;;H7h2<(N~R74l*^A7*zE;A^<QC)ZW>r)@S*ktd`6"
    b"zjC@GT3<6M^)lVu8XkfA4TQGkIHyF*TaZ+xHx}zN|8fUe++V5uHWJTSI6I)wA7FA8c;FZ0+A*FT!;+cW<-wS8z@~wxz~|^+G+%wV"
    b"o~1=`sTaC$ma8h|E!nBYN^r6C4Xd;kD)N*;Lb|paX4(g^sN25LG|cV$vT1ZfcakYB;4DiDVWvZKt&6mmw_MlcF!!3j^YktpiRl?>"
    b"6_Zm9zF4$*<MQfj4rI9Kf%*7%NMdpJD)?)3LV2_1>d<WpO@2>t=jB|qqp$SS?oVQp@>kiXaL^Z-iwyTD-*yJGEs9fH4f(0%Ew!az"
    b"_ip63xKKJ9_Xnx#t}89~Br_v;yzNj;{@7HHX7@^2p+c1SF1c-A3SaS(Q}zapDXHN0;f)?~sHo+jY0Q#c!yb5)vXVGS?Uz3Js<O0k"
    b"Y$<P0dAr@d#e@x}YWm*Fc8RK;r&AO@MO?xj#pSjkE37O7Rca$?EuQ4gL4{xZEB2&yjEzrrHLuydfaFPdQ=`qkCz*R}-QDou(0^J|"
    b"w{QP!a;)F0jq+_-5I`QVqQ86=NkZt6H_>#q#eW++hgn8{M$SLjR=KPDdtd*x<P!aGwZYirTks$$#+IJ<M5{zi*(TrLV^`%WXl(5f"
    b"u|7MrmNZSnXF{Lh@D~ufb=>)~nFjK~VB!t0a_Z;PcW#^-X?UMfWOGT0MNjb25q$SR>Mlj<%W2<><gXr2O*ndQq-Yplqkjih%v~}E"
    b"?a&Yh+*DngFS{t?Ct1rkxaZF?rz0J_d~CNnHokpwLX#=sG?{rOQBf<g*4MR)-MQXY1$-sj1*8|y6&-P?-Dam8qSz?IuyMO%O6_wZ"
    b"?T+?iIg0~lTo<@Tq@`PQ`+lDhEq_@;B%i6n_{WBU-N0lv_p>uf5L!(Vh`-WnguI}vB3K&zjYs0@sJ`;x>P}~lt)+eU<$mPK`|9Qe"
    b"6IR_Rtx&G*9=sOtzK-=TD)e9F_^3^RKlc&_DVl_4VmR$NW>hP|vGG#rckpqEHGHHL`911t5IE($^z@`m_F%qJ>^psmYqQ$*>O)sq"
    b"qtklIdAYT-k{kkHY<>O{D-4vgc_9CE8L04M=Q<;^Gm0UU`c*Bm2+G+FtkK-iNZJd|mcLc;Q~6teDJVBBaqzX+Mn@BA&sFr)Z;@u2"
    b"gWkt`e<bpl-6Nqq3Rl)n=Z<IlJ;je?TrcwTV0+~)({!iq_B8BfD@$w-SM*2<T$@d}y{BJBbg#0sY}~|oFRYo=0RmQVT!&R$pmur+"
    b"hlqpliA!ai+)g((I2^bu>Wj<O@Bv97YO~o%`vy;mDfL9`WZtcf#hd8|IEV$hy}?00-qLl@Jc!BYUr}8wTin4$9|JK+IuUyl_=Dc}"
    b"{h8mqS_Fwj;y(Pi({uZthmz<4w*xJpP0h_T_1M7%P33DZXh**n<)Ds>36)as+y7)8vFs%^d#0J$t=>=?9~z0Bh8|tz2TSoA;)zQz"
    b"M7fB`F8j<hVZ5P>VVdlK9-MQid{R~QQq1=cK`5f(`r0?*wrd;Y=C5VtwX)0qQtlD&UdQi>$?PQ6+?<c+5C2?iN3i&!|3Mp5O)&}`"
    b"CDF<BKR#azI_G*EN3(ml>eE8@?20}jw##$tTcYrhY?>7%g?_FM*aZINgQ(TY=?onaD=&+w(*3gDFgj9*m1M6O?^A#JH5RvLQ<pv~"
    b"aAnoIVUj_TbQ8TE<o-v!^pPu`?jwejHx1Jd%71Hc3Vr=C=%tncoO@K(;&T=8r=GA$&)h}^KpUEFuk>@%88T8XQp)!WO=XLh>azaP"
    b">h7PHVj(GW&U9I$%Ga*`_RNN>bnJ3G7KL?id4<4n2Uk`oj@cTT8w(uvzU(U7b<MYv+t%?VPL!tF?R37?Kl=3a0mEwK_VSIF7Lu#V"
    b"9@+1Nv4y5{GyR-q`A@G=@`K5eh80JNA#dOCpSK(DRlYjtJO5{1k%LvU+i9)I$mLo}92rl(+RUP(vUp7PmxJsMA^Vn)jpEpSSWEaf"
    b"^kPwPc@qtPjxRq`0#woU3P4mQ38BRhQ({pD?CaPHh2IeL>Q_2S^ZY1Qqrswc!uALEf>9|gYe%!UNDRUOL)qOOzc8KHz%|ZQKDv}p"
    b"ztNGxUWj9_y8xqXFsKVm-1-yPUZSWhS3i&T!2MJDSbLL=ChcR4fizeBR^B0Hs{vIDCtn8zzG`pMI2a<`d+=JH=lXiOIo0}jp>Il)"
    b"gLPY}{_cgLZCubsv!mUfz5G*u&N+kr@Q-6#V@((I3rT)QrkQSUa@g%!w2j*`{#I4es|2!9GBTaOdB3VY;>oGF@=Ej)#{=9KD{pLX"
    b"Zl{|-Ryu8AEj6!|%`3GtFhANGZ0$64tet-NpyG1vx!hZoj}y$;`Y8Ald2uL7x6^b3?I5*3pLe>l-rci4u1s0sTiiG98eRHJ>PmcS"
    b"O{E5<x%mr1Yed5!fnKQf_6EJC3HU3hO<qP9$6}c*w%ipfbQveSc-!9VErvSbdz#YZ3nv8jxhzA{V7g7(W5q$WEoS4{+%2Y({hF3T"
    b"m7^KY{+Y4V@2zA<x^EBA8w12eQU(MTV9c389E*r_z^CpN?Eu`{VG~<y=A3c5!Aq+e@^e`2eU@%+dVBgtM~=4v^Tpp~gZFRYt8d~@"
    b"z0am^5&Ut2UjASB!ott0E1+Y7+0za!%b&Mm3sg3Is-X<q`?O`G-HDhlse9dC(s;Yrecu3x;V=O9_jhpv#Y(`J{by3w>RypF&9`Y^"
    b"8s8dgqhq&J2_^q8Y476K#F_7p<GR=?tq?JyEg}X@w+NE~qJpU=gF%F7`#lyT3e*Vk$z|8Nie1m^^i-hLQ!Yb<xT4^QeXUiD2Fgro"
    b"<7Ewyd9vCgC~D1CA*EzmFWYs`@B1J8o@XWjY(3|D&i5O6<uyn$^ISfc_viXBvJF5s?OgQ!;_5asMQ~3pohpN=aaN<U%TfrfH#Qn&"
    b"ijp`rK$Z@r?z-<QQQpZCeBD3!%y)E%;>^y2RUJ8I4Xn~26XHpoQw69L;3SN_s*+G9$W>b(CC?D!vTAV#cq(E&IZ`X>ls}e&CBm*s"
    b"rD{8+0D{^k5T~>R7+(qm9U~Osblny-7li%QMr9hZos1OpYlB^4jmt60h0K0q3yzI3(IW0hx!c4(BJSxx=*5+{3ck{S3yN=wwoMf^"
    b"YH|*mDZa{Svguiz+eJT@a$$-jomAVjQv8*URy>E$7;w{NEq)>z7^6+axrw<!CeoQJB1y!VLL6$Ne8>(X1)p5-nPm`ka~2s_MImF8"
    b"OL6jXPTojy+x480K4)y;-=+CIm27G%pIXVse#HMv8b4bP-&_N?P;`cjQ^qOeO1=HK-6rd{l=oG6`a$m(3_|huu|ZH*I5Bq*fgj(9"
    b"H};vYWH}}$oVfCnL|2oUmn7wq<2-!ac?VD|KqguR#B~|yLMD3FCVtT8kMr2_==K3U0iGs{R62~^F@n#8=oU>@*khZh3ztTM<d37R"
    b"t)6LcGVQC00#AKPsrCDV=gZ#6`V;Q1BFjcB+U{s%=#KT)jJ^W+$>03jGaNf+1x_vYGc(`Z8Na$+$uU|FQxGJbWv{QC8If9;kQ$oN"
    b"Th(FVB*GtV^W}A!8dpxk5Yf_2Y~+YsE^$9sQ|mEPoT-vC&VnT;5MFVUiIF{`r3FHA+<y2D!!zT1L0+}V%6~8K+nww1{^%nu*E);+"
    b"n@1inBR;tfQ%0wtuAmg&2mu8F^&XCvOz4g_rUPl04g8&g)u6Q+6gf;q-~6<muF_i4mE24F*#^yPOLxlVAMXxs&dEMgCZ`7e@Tm9V"
    b"VJ{;TkQD`O@-@cB?#)#F0sXyG&Zd-UznVJEHVo(vBZG%@W^3YQC9k{evmwzHytC#v)XUr-Sa-7Zg7?9FRp&0pW6u0X9(=Wp42>4n"
    b"UQ0Q`TmD>6d~xmNVpym7_jylO6DnjNaak0XsGHR|Yq}&|JLq;K0vhSYwt}@k<OgXjOeF&H&;LpE<Re^!M}YQ`*4RJXQVL$K@rIUp"
    b"3)k6tL$%t*^p?E|F<lH!cO=j~m_~%p+UOQ8!?0lWv&9z-gH1HM=kggn@HLKH?<l#tewC-_$q4xH#>Z(oa_fRb4O<mrKY9Jt2=8>D"
    b"FH6!0Q5)>3gvK<4!Z`E!)9wCibl%YB@nA<jY%hR!LG!%Vc<*R`o%cPP(FGh=zzr6B#A5o3$1OH7&cP&7k5xfODWLCktxD@^I+#gc"
    b"@V|B15A4*cp_G&N>G*x=*1pGycGo{P|E-K!I==T^=WX-V(i2u-p4)2<^{R}Q6OB6wI+GA|<VTEMX+0$D!h}9Y^4np%MwD$G%rpK1"
    b";xVVsqFHzGrK?qO(5PRQWe+4S4Db|GSNh2t*EXm5cJ*y&_WC;HcRIX_LFIkRcAjCOeH*OuKqMgQS!llC>tKCArnY$OBAXFbVOJG3"
    b"3|2%D1=G=p9@o&;)*e4dvEHNnrH(<8=7~A}ssr@hANw!O8zp7_`SoL@E&!}!*NgU6ov1ha_ky`!*!_*RP`@oU*b`QOqeVT#3)v#~"
    b"@s@&8?G=!AQ@3xnLk=_Lp-UlVFqE>)>6`PfD%a8^2c-r@>XSv$ei<=SWL=vCW21G5&)5H$a&Z+i(3JLQ>}E=_Q$O@BcB;VbDtLr~"
    b"9a?UV@_Z2miJY57vwF>|Ts8Y1n$L#;ooNXz0U;lthpjYX@cRJ2i((qTOQy&#>W*S!5SHlT2)YFco%)V8NBg*W&CbgA-aW_gc&88@"
    b"(->biwvSl$m7ni9n|9Tlrpr8oG?ZxZA%NJyv@mTB;?}8ctT#M=GtxQqka^`;=2K3t-xZTABJgYnjrgGfftYr!n$Hj4-cG}RX}HoD"
    b"n%{Bz^(}Qb94*Vu`Rm%9rT>II2B{tbiL3T{MAXjq4qIjFLvAUeq(WV)0N>D<o-HUH9OcM;EO`Cxe<>&|*$%hTgH>y`RlPE~!bpcP"
    b"j`qCHx6G7}Y8qU0``X)`*G`UpxA)q~$M3yj4kecCD=%_gNjkcuzEf3uB8PA;HXQvRCPB1w2_%}@(1IX5(xI{MeOY%<IeYG%nKSlF"
    b"_jg8A1$x5jt8i{MSd#!`n}KD|;q^}!X~z;Pr(fIDHepxdk0R-tzu<f^R9;pu3C$v{e@eGrJHO$xQhErig9kr=y;|J1`A;zt>h5T3"
    b"!0-igq2XX!==a_SOxC_nfBGHY{+IjtM+*M1<@>*_95fu_VOd*qMz(zRZ#w3{^a96%ZsV^uA^RF(OEh$}C!)-6Z)ZTT;ex9E-t?Js"
    b"Bpz=^+vY%;uCcj|Zais^gXJH8RsPkkP+MP#sSkJ{IFmSo@#5WYYmVq;d@GG1e{=j{+r_hQd}(Ix>-(}R*X1WIUv%e{cjfCg$)03}"
    b"hmRRJCwK>Fs|~MA&yDUy8(sq%FIS^MO>y$kuaJs2g|3@4K8ptuaRYOOwI<4Sw{1us$^o(YZ?D41@Ap;(f#%R9tU9VMPLG*6aX0aw"
    b"_<Dx4N{P;I606WE%lk|eu7BLN@r#^}E}M{Pr50_|4^>cIbwW@c^4W5IwzUE8${~w$H3Ecks``?K+Y<XkiZ)pE19q|YIbuO{;AgaV"
    b"AT3(}=JFLAo31p$y9(THg-LN-nzO7tZS}ix@JJG@`0bPIxUu++e$#6X@2f{mNm-`ER8zLYn=odSeRf8N)0Dk>XhrZ~CNyasQgnr("
    b"vTVxLV0z4ojuE%tl+$r8EXeIQ)>RB;9TettyW*`6mt4HQ_DANNc{;;mo1|^r?J#@%tLLw#_Wk4cu&euSx>n(RKlrTU0bP;`W)}Eb"
    b"{cX2#rT{ZCI`D4cxtjbSh?Dl4`S!t&ms*<@&c(K_a2-`TNGT-eU^eq@_(veS<k$L^{Q1b$1z+?#f7iZ-t5eZvX<wm`E<^Y07=I8p"
    b"YmSjl-W(eso$S4py;Vuec5Xm86xR$?=_Bq-dOREkaT_WrnBp8G=RPvW4y6e7gSkh&3D8XJJztCD5Z6QT$&56pkq4s|iYN4toI3<^"
    b"hx#e#U3rwGs%<N80m^S9{Gh1Gv<5w5#5|2*%~)5CpLMqlvk&RZGmcgqA?F~;C9aHbVAW^*jrD(RqynTSnDV<tF%gRfjmTh!9u0IY"
    b"B;-zaYayIZ2Z{2O-$mjE(g(yU4w`53&V3xm9?OL7vzs<k@c+{)%KE2CX;U5JXRqT%z|3Dkh6^ng$XjM!!(I)2arcwonKf}00&o6@"
    b"i_FKz8i?M8ad+5YK_9=5^STfLQhsw2OKQ*8QMbH0ctEoZ;5Lsev3>gHX;Ru<+j!V*z&-<L730el5eL$DX_Tw(^?yg#8(WcS;t|8F"
    b"u&9xfm-D;I$e3TuL&}supT&=zj5ZJ&7@Ip}(GDT-x>JMW0%poZzEOt#jQ9o@q#HbYPB~ym@9ak(%yCY%#DsDw;)jNX9)%RktT)`h"
    b"7zHlwje}iFIVMwIrH5TQ$gDq(VX#ucP-7TNWAN-cpvNSEP_$VOtB#_3zVu$ol$|NU_rh^TK;>ARd<lMJP%14D!`luVGm{d-YVm-M"
    b"gndAjipMQ*WHGX@hEgUn`e<=%yjZUz<)w3^vw4$-BWwH64R+|Dyw-sR!zy|6#->Qnl-i26f&42nRowWQ%dsI)ky<u`VRgtVXZW)h"
    b"FV^`RakNn)Hh0*V5g=O%DjUw3kJj5}N8miehQn^q4H<0Bq!wt0QkDN^%bgXS=;-h;Qq6minKVvV_b#Nz4RF_QLu^meHo5TOc_Z%H"
    b"foPxpGR)nZu2bI-Mla1d8W$pW4Qe&;FNaM;=VFCX7;ak)L0t7I3ZLOcvxrq(oV#gpZ>cPJxOQ(To1AoPX6NGva%B8C7X!fsvi(5i"
    b"7keP2MTa@gp<yEI^lv;+bs@b32weE*ErLj;_n<)t1n?;E2MWbR9%O$?o`Y<>Sz)s>B&UWzZJ$@?0yP1*bAkM_J1;>E;1|7x^$p+o"
    b"O1BZ6LIPU;DksiLEa{GMvUp}~7u?}{dG<hH;TLC^+oCTF-OrtGUM>q*Wj><{c4|3L78{3vH|E9L;RoR(SKudnhc->#`q-;<S&yn?"
    b"b*?jc)n!SMMMWzfHZ0(1*8H%UJlb1b`KQFbSw+lEM#h<y@K^s5RkYslgVBz;o}(*1tfjc7goSq#Pdfss{JkButSJfFHX{1u>*97#"
    b"A<A&HO|00)pxTHOw>Bs?Oo2v3_2XzSv#@8n5X;8b--~J#JfKzf9L;&MtGg}<e$w4fc5E4@-^yA8NlpL9580D>iZ6HYbri8Z1l!{m"
    b"BT6@l8Nk>_>O2=d`=i0aCtbCC&!>*`)X5eztL|l|<?Nmd{bT)#6<jM_o0I!w&q96mdjFR9Ys|HW$>Jv>%T92BIQVB~G<fMGBwW9O"
    b"%vJ=EDTkOhJ3wjzWG?^l%g`bwk1$h;P>>ZDtrD2J2;x4<Bx+DIPCifJDjMj?djDWC?b0X;vif?Inylj1Tlp_tHFx(DPHqii=7zl="
    b"BaTg(6%!FXXTsr8BwUZ9$*U27FOm6hKv*!-l)a?|Zt?`>$jlaoJB})}XD+0sl~*@j{;ZPK?q_#~zCeOwy>rm}5(N7Ge~ue@(LP11"
    b"*3>2n-FO#GX-I95kp(Mq9cE|4U24=YOW$MR&HMgDGY=1Lf6JirS@i=a^Ok=l=aUl#-_#COQtEOfCq*W|z`4V1HpQKvT$k7K|3a1L"
    b"Nry~e6*2nYI&<pWBPLLi28(q0+3ycJw78@&X?IzylwOC&^}ujwxv(0VwLH->XmEN!w#%Fi<+>r@PI03p(Mi(yVwfhD3(t~wwy43K"
    b"V51nWvr_ve`T<LwdLxdD+n2&&t^IuHNKf7OMOSgiythIY+*#{mwC^Cfb4G_NUbj<<l=74r5qiWcBp$gmhK0PUI=a&ybdiZPbuP4^"
    b"Uu6L%-Us4*SY|$rWKK$=ZZyo;)DKs4UXriQ<5FcARX@2qj;62Q<xy$AA$A?i%3Z#cdS}tY!Pwkat$KJ%hpn3JRCP*uUeqOzhA@n@"
    b"<Q)TS)2hqP*XONY+D2t{UOUvl5(Tr&48K?4nmXe@F~#@4C3Bq0cU-P)Uagxa&;E^boU_&U?R1{EAKmu)ucMnjGK%TwywD-mEomXH"
    b"Ti1%p0*kCvAh>~2UFCd-&J0eUr8er|_QC-8-q%UL4&u($JsQSgbb+tK`NJ<gPe;*ny`&~$1L*xQy75f0xmE#;uu4QJiTXtqDWJrK"
    b"l{5=-&($1_9>4M8JBvW-MI9leJ`(0yaS}Ql^D<K3fJ}ICDVp4)3M#Nzr3Nb8<JwzBPF2KH?=BjEl*nI{)U-}vje|6jTk&EmjsnHR"
    b"@hXg%2oZ|}xmIi<rV_h}>5zmAL?r<f^F>8jj8q1a#hv)P$h43<ZqtXq&X_U;PGdiOCyxktfU<u#bu4-3^n^$>0FRH!fj5fKc4c{P"
    b"*fhzJ;XQ>VySJrml6Ocq`8GWIW5*Tv(2x_jWmyHwglmd5%P!{mil{-dd&r9YaOJOWeq)-HH;BfBru`Wo%D1O^8k}%?E$@ADI%BPR"
    b"`-<w>MM$HoE3v_#*qL(i4XgmL7Y8d7#s<H^ynwLNGfXyPr3mE+WsD{Pac>Uw@8G;+xaAtT=8KAHzn^_$k_R{pF7f#kh-m^Pf*N>y"
    b"B@}_HZD#~69v>;Vjk$`BHl!&yAXM+%pHh}LYhrmgyhGxNLU#;dA1Qlv`$J!O%K}n>XRdN~PjdT#UC3Zir}<;o44u^B6OjN;uua~U"
    b"{9ek8Nq8H6R>KP#`?(Owc2{XOGy0)JGWhxTOVhRdu7<sr3ZPXVGzr&IDTP<3Mtm{-4sOC}(O#D8F_~J*Q`{0;W3@Yi)UF{hAZ)Or"
    b"#Sjp?;;us%Di<0lbKI-nq>LXbzf4=SzkNBw!7Lf5q%H%QqpS4+DAt(JCzmx{6nyd2Q9!-7II;hENxU4-vs<LXX54;8%C=UCeaCcu"
    b"o6>=lyqJ*~0CUGW(H_hiU=TN|ni(AjGJ2~t13R6k3_1=;R&#RMnbsHyG>ecca`!%jO3Y3u_pAe&(`KrlbPk!8i!~&;6wqN)p>1da"
    b"m){4}${H=4|MC;?AHEuAA2Vm2;Z<0*t8bap!&sXQvvF_icUmfvH|5XzIWwWHLIXCU!7p)$!oY9E2zzWoFqp6mXv74N2kkPRq?$p<"
    b"cT%5%Juew!;1LoJIhX?_{G>trw)nl2vef6e7A-v@VWC2lCC{``N3tkm#QX0Oi?N}tzz>|w#y#h(`DZ?SltWUb#x+Rr`EljDQc}%<"
    b"XkU@wq(s5#&oL2p8Fx=iOpqiPu5Xp9ObgXkEGpbyoubMaL`-iKpjR7F`Nm(~cZzJ33N@y-Yn#luXU2!6XENr)0upScDzs^PNu+i("
    b"YI`kiJ_1I47D`RN22)@5S-$m2nQ_*_|5?6J8)oBbQAbv$;EMCqN)>Zq6oEa4+_&cOZT)*uRODp2(cy4Q=KM#bdCT!0<>OyVj+-_%"
    b"JRBY{n3vzVR&iO8Ln#uBF`{c1O~Dm*4{xxt6j%BF;DO?+xNI4h2a2%!0ypgTwc7Zn^XX3xoqND4QXx_G=DQO+JRBY^vU{lcWi(t|"
    b"%UYaQs`fx~@vFEV3Wt@vh@c;gK0thU7@mE7CL_WD3@s3FK>t2u2J2+!5DgsEpBCX0QvPUK=u7Am8J_kJUrydb?Xo{^vK2ynvSd9T"
    b"@3-!-4^dY5N9HHa8$MfwaJv)sNVdCJMm$M=$P__unFs<j>|nQYX3BT537U@MP|4TGFprC7#I=o&j-Exgy!fChRDJL$Z!`w#wC4y4"
    b"W@{XzbI_9OGE<}T^wXwG0Hy8raCq2_BwpA%>kwNs>ZcrM*K=MiXWloWbe_qt=jzgsRf;524p{_u<wAMpOffP~U@7ZHvqP4h?5}3("
    b"iN7UOmB;y8t`V`Ee=Cc4^{xSayzv;3%WrC6$(E5C4a|<)G$9{GeWPJ+^x|-)ET<;qtM4M`-8xV|zSNPv{G#bZ*BxDH+RZaZy*2CA"
    b"sV@gMj~^M#Q-6Y;NXauM&0^_wnea<my+^Se6!jp^;?utIHWdIW-cJOUP(K2(sTk%At;8aV6)_P<$M^&B7Q-AO<`QH&&;GOIiY3vH"
    b"hV5F(n&lk2?w|+FmFE(j*T_#;Y(5|XeUe4SRF&8;q$e&?R-PlGNb#2FzmW_;_PJaGnfxEjaTqQznwwP!FgxJ^WdKN)76v85*j|f5"
    b"b;MGlY<MZM_Z?XDgdbcQ4U-g0=GyBRzAULLi@q|L$7T|N8hQt$d3i2d=Ui9qJZGj|a{5#IQI?=wW+x~AM8X%)QUsMqbFNfen<~-7"
    b"m)N?hIo^4Wr0gb56N2sYghm_1kys8YjLsa(_<|HlZ43>U+#xJ7v1;w7pg2q)Qd|<O>WO-+r^qiv{G+2?p);8VlTyQ(M+ZBO@Tzhi"
    b"p)N+loArE_o+GKjDw=0n-pZN{{dqiNx}8O>Y(jwPk;5YRl7!^V@$=*!Vl%}Vo(2&`$wm5^82>09zdYJoS9E|hOMngNCz{F9CebAV"
    b"l(a3HB5%YEcw8jzdW0P&7Rp7U<;TtRp(P^D6fskIPh6-fjpSW%d>FZN(<v?X92zlRvokHMQRXV1cZsP`87sRtKR&%)pKaY903Mj7"
    b"WYHko4bW1nnn&RdMu7OM=sV%Px=56^C+7M6M$eQSF__l$5^W@4v49;kQOcPj<$uu*crwKMOBpO7a1b{`I?)Z2t^3kNagN6!>GWM*"
    b"xemck^JQPY^BN;l*Tq9LHbzU+IN)ohm0f`Kfv5AVl%nx51brlf07{&%WcUtKh>@02NXDG@R8mGkX-D2g^TplR;2vt)j9=^_R=9(k"
    b"oGeLQ&D0E;X<MR`Uz)^$efJ4{KhfSyA_b}$ym#bVBKI6g^IvOlH*1U7uu$av0X*#@geI^V24)9<@*%#+j`+iHQG@>HyE;Ms(RK*5"
    b"SYE~fB2=Z>!8-X&s<*BIADU;`-;hpmNQqbFHQ7V`R%&kzt`cU+M;EGc7auqZvjil9hNM`rxd@RVA0<PnPb)Iia9s&A4#A2SjR5B;"
    b"=W_UK8dxV0WW+LnC$)Yu4jOYIy(C}}!}Oh*;_eCcOp(Gn&kuwLn0~SX|Cz=W1>a<6_=(=ml9eEm8hVk^n9*YDMfFppW{`y+*DI%j"
    b"?bHytKk(cDHE4jmluu{*<ufG@6b|)C4UePx>;+cTw3sRScVa`7fe4i@q`P(E1c**nYGFyxCTf`%(?5;yRE5}F1>kFFQibrfrrJg{"
    b"xD=tTc|MTYdy-PiJ@7BwD<GFhFC1D~7~B#!WTu9a5T_W>j^P8mBU7go(_`9j?K9><q}g2DrSNr@RmLPmy@(uEcSxgi>$3tSX}6}w"
    b"BWz%fg55AyqT!w~pOH#nTKFpJDpUUYR5XlVm%^aXWxnH+*NSx-Hy+}tIwi7<dLg*sQFN;k4U(?#rsNSV!uh~vN<9b7yJ*O=B5J22"
    b"B!pmr8?BtN2zD%SysY%lnVfli?`_!*Ms)*tnhuWd61$7c5j$#QKRp_SdlZkhXFakZ>W^vF>=Lv!2iZc`*Eu|B@Ua90-}pfW+e7qK"
    b"A@Ly$Ne#pzW(|7aFq(&1`I_9>Sk>{sqT#al@pD&_#{8k(Kk!VEs}t>A3k~8pv~g8!SeGy{)5W4S$+*HJKr2-Q?;;ERJffB4x@SIf"
    b"NQIqA`XJB`*9bK;A10Sj>Nl~;8|)H!$sG4jKW7~-Y(k=jN+=hGFSO*aVYgnh4zx5AC+-_GrKOtcTOaTw;b4&Rkp(iT_idr;7UyDI"
    b")}~kgQV>i^0tA-iV&v)LNyov2$c2}Ov5}5F=EQQbG9)<B7hc>!ZWsfAv%|wiJrB|YMm<&&w5Ta?hzc7RL=UAX5w*QFD#fErs%9v4"
    b"iTEh%ikK-5A?f9&#KIz(gVWWE!>YbmR6QT@Y#OvG`pKnzUPS;r9jPn!fz`c8L1o?ugEd+2QjN;tw%An*)cg3N+|pCj(8v4JVxCu|"
    b"9NN~Za-6*b(l?r&{t>Mm-09D9%E4<~)s2zc+!xlkWq_qkjvO|@<u9<X&5Z-??A<F5sya&!9%aFBA5OOE7QK^?v4EPsVyg36+H>rH"
    b"IW7uhw6abg(iK2R#z5mCHfQT_{*j-a83faz@%Xn)feRevJCN3w4WbX5^)5DymHY<nP|qBEL5jNC5-H(|(spDogIMyby2R!;5Zo96"
    b"Dh2q-N8T}lzQuNxolNbly2CG;U1>{e*f|@?v>QM}Z@t3;t)=Q{W6KQ|2yRuSV*W!n0v9!c+UOiC(c&7qPUjRQA_0R3BJD)8tsE1o"
    b"_^}o*2qqSf=)%DeZ`fF<0OO)hRy-6WN?&yJTTSeLW;^|iWQQk7wkS$If{&4)BsDBHO~o3mXX1PU5ple*RPcrBf_YwD)JNSK(#uE$"
    b"A|F%v5kZ>JJW@mD!d_OZ2YS1K;<h;(w>tTqI<B`7Ryp6&Bki1zVD_H3Ye&SVjFNu{fLvDxr6yj6)2Zv0eY{ogs-f=71+GL>ZFcgh"
    b";+U;YzD}%OEQ!={sF`z78S<kvOtTEJ1zuuHH$DPa>?9{5eGDu3E*<WnZ4}qZD%r!TC|FVku%boAE)^-G91xv)RT@W~c)|<NPoA$3"
    b"-JwaWCOTU=kph-b&@hj)#^JF5=OCy&4`d4f?c3zcLGwW?(t+j^XD3$-nYY6BP)}_}eB!8E{!xxe==r$tP}M_Uk5e6KV2f$#sCOk+"
    b"nFitu8{x;D+cbaPJoh_y3mVZE%=Ud|%{e)BALozEp8j7*GHEZd*W+a@$?9a0GVh7RIhKfY;_H!8U1kToM4uSl^aEm}DDy@UFp74Y"
    b"q;0>X7ztoKr`;9*6{$`(|C`LN`#JSttb|jBk{KBi62nMhqOnR9vDO#(VWE^LQ1{D<NJ(BsLCW+ONPX!e2y0lneFmKZ1aN{<-5P~a"
    b"xQ#%p5x3sQJ3>c7GPrezHw=G1oBzg-_#mVbIkOh+>=5&_^FU%^qTUT|G(3td>j&4@n**xq>q#?WI>cZ){q5OHXOUuga1rWl%R_H`"
    b"T)8*Zy?%y-FlY=;&>zo^hBc?=zpMtJ=Hu?g7h`G3R=*a;h=vP8&S2-MFFGktyDs?U?pf1gCah@*evJ-muEOt=E2xBnO1R|D@YJ{0"
    b"L0s9Q6?3A|I}9B-HxhYy=746XgXOzeU+R&ZtQ8CD--7=Ab@eMIO~7G{WQH#l*_wr1@CQei<+J!huXj;)<6=j}Cwbj(Pm6I%N)y@g"
    b"E@Ui*!`BTtzg+{pyKX+yadj%VzO}z=rN_Gj)|`OT%YHTOc@qgOl);`xBP*%v0Is>?yt@95#(;b_o2r8s^B}W(>72<JGZ)4y<PPWA"
    b"1C*LoL!+pPE0(T1R}8nJ4HzF11tgn|K#K;u#o9)6$fU<<8kg(ewikA;T>AT*CdRg9=Y-Ydqx%XD{x(#zJ)vK|_1zO2mY-<KTQpB|"
    b"=PX6Kp;47VDx~y_j&Zj&RFplKJMhyi+WJ)u*i6;0Uy~jp>TdmzpgUg@_!vAr9lHvi3GF7QId8lD@#?nQn`mp-x~#)SMdvw<V`u8-"
    b"Sllg$W=Y2D(|2{RQhPQ%Dwu!#8$;bv@`H1!f4g?|=yFTQCvW|Hx8NwxKy&yw<s$Cg;Wy>9jhL<e*?n#8*G{gpHk1`N6D7YATXc|Z"
    b"Y&}iC*+>1fbauSDGp+b2SlFwf+vL<M{I8`Z9%zUB^qy|*Wxd|2f^18(|2EW?HJF#)|KBT{?0@e8^xm05Z)PW~h}$cn#B5A+bheOZ"
    b"2`4&QA2xhB+<c(bls+sBmd#epP0)PSslD8@)}b8lvA>j~e7Menc8Yvm!q^?R34f}!w@XNVQsP>3^WqLi#>49+X^rRJi<{fVnrV{?"
    b"!>rk<nmwLxz6yerTi|f1m)h}6d(6Aa4K%JKUGKqivDLs1{7Jpv-{lXHuRJB=1L>jUf2}<?n%w#MJV)=Ze>C06&!K{u6rXkAu(yc^"
    b"&Qh=L=HeKKm=VW}tn|}<|DK0Cs3)6MV_@z(VAV~aE%k<PnqEVkoXV`QK3+>ytmn25kGw2!b#YKG4A)_CslYk8_5S#5$2dXjHF{09"
    b"F)811fbX97;~B(k5(b}T?e(Yn>8^d>IxqiG)tB5=eQ?Vq!t~QvlL7kwR-Y5+uA}%jk=U9sA+UVeH0`(Q{c$k0%66%~`Q-)bTYq%*"
    b"ytg9bsqgdd<h+lDsPHb<JFG9_;<|nQ5onC#kkGt|J;w@cFBV3Vg&DNQ{%pVBpNjsV{3}>4T3RXs6ww8Q!}Qbe-B;-NqSH13hO_jb"
    b"!RU=Y*4~oi{rz{FjvM+e`!=ODmWEm_S2_QBh4KA|An*mkZM2p%Kk&(OgJ2@M;Oq6{$7CZzoM_xp0NQ%i->xq{-cz12K$vRnl{s_H"
    b"=al}itZGEP{hQfzyaUKKee;*qPYHijd5|gCBiHo-!EeqOV^%<BNf_g#$`vtE6A;{XC5c8m)GIWp;F+R(rseiJZCb_ZZsVPVxw9S5"
    b"erMKpL_|d*+DCsE{ic9n;JV+MbjxQIIlz~{IiGZl`&4fGo0@2PbK8HMv6)_(flt?vWz!>QdAhPwyHalqEPPV=8t0^7oAGzvR!6R^"
    b"y02Hq%rLJOmfl@)4?G>p#%(me10@pDMPyTtRu$8n$9N-HQN@=NjuTxCUCVlt=T_%*ho23fT4a6S_-)Z{-o0l@VV`XHf9sZmq?#-N"
    b"zT&!OY+Y`QQ#_b(j`%PMqL(0Q$uV3WKoMY}KlX{Pty^d8{q~0yS+2^vohG$bm(n%#Ak|adn|AKVSN+E{{&6A+VP|H^*f!OeRUdWn"
    b"J8t`|*?L-|r~6jk*{#*5ow>1h$Jko`DMYkwEP*BQZQpF8#+u!`=b>YP%xd{6>#D<HYAM}$IGs-0{N<dR{~R};=0z5{ojkjj)}tYM"
    b"w4c32?@|56O9dF}UU@OR_=?}V(!s((_p5sM%d48!7aHTjm#EfjuSetq>+}2R-qciDV93VrPI*qZ%ZCR4RV!Cj+nmlfvqN9$;=h{J"
    b"bZJ*@cjc3k#jCni_PblVvvor=sFeOF1{^<)*T(9<DLgh~U)D`#yixx5e&c>VwB#O9dm%Q&&*%=8e`2QxjB##v%>}sSe9-&7+F&u6"
    b"5>^wGV*8VN`&|F_;&myr{v>&WasD$J7}~%`Av5KmXJ#>T)W$ZS@k_W>79>OJy72}u-f&Nmog&i#84(^neYKrrif<ZE=Cmyd&B^k)"
    b"eq0TxZ_rMaBY2w%y;M%wOx*I{&muWGD=E9nI6FJZ-$Hu!RTR4We$^qy5S;vJM4-L1jYk8m#W_d2V=s|ss>5F%aQ<^H?ol9W8Xet*"
    b"K9fCL_(#XOmv^UrP-TyM+d%|x891x+E%~ZL<`XWPW}t3&IYu~UQRURr#%x51`p^dR5Vg{vdgpFo<6YCI8LbW4n%lngM*2W=#*N`G"
    b"k@{Tc+IWJ0<Gq;IrP8rBZ@tL5nm2n5_Ptat_`Aa_AS-$RP(PZ`yr_3@&At}eWqyFOpcfSF%BgF<k*QVuA+uq^v5uD#zaAOv0lJT*"
    b"R=2a)?!LNdv&_z9s&!8W49!VEO)%^Il}dOw`L9ORaZ{WK#;M&_YRpbahaF4KlX|}~TjYcyaG1JB$G_8+zNli`{4TU*@oKA6Wl9U~"
    b"ELgYk)oQYP_$x<d*+QsUA3QR2y=#;-&T%2(*Y*@y+8mHoCl)Gf4G`=u`&G0e5D8X4jYO-zyT}ebzAu+9GH(1|2!EP*WH>gMREG{y"
    b"jyCPC?n^!ASFX~|d{Xy`<Jse?%am`g_KS+;WBGR!raJ?4I3K*UYvFqJl?1+X{Gde!ms0AHP1EyeF&2+IleTSnl$0^JrC%x^LYS;;"
    b"aG9rj+clc)*su{{-qr~hi_cgY2=(X!paJ&iJft(HqT&3!+3F6Vhlm?ww#g^t1Nt124Gtm+G6%G!9&_n9352hcZo!;1w~;;FR9^%h"
    b"!&#9WHP#n<3krDzZ@Ljo((eN)=BW=nEUdBznD*0vT20W{q{23X)@7j-DP_?Ivf=}unX${vh^(WhJ|+(uwTc5my;!j{fTN4$DHE|-"
    b"Uus4GpF^9ehnadQtq{i6BBQs*f`Ii29>`cC8z*O#CiuLo)6vC|)X6jn@nHtBVWUw7nZ`_{TJPsWCWL)Kx9g#pi0SuI7VpwAQ@6i@"
    b"qFF7pWmE$yE_K>-H|emUo49KJGh~jfWpzp9A}G47eLuG|#92w2$DLYv9?|sqnuzJ+m+KusiTe(8>5yUROHcB5YBe?E$vN3<(L7I0"
    b"=q9Ky$V`GH-Hq3W#->%3$|2u#1L*u06UTt+R*%l_C6FS4UR`<Kw8>pT%a?Bt$T$ANJeT<*7stglMfaqy5foJES&QH!XdY-;;?Xa@"
    b"g^!MeomzMR`^=!!o_!+gr42*cfX8500NDdZrbY%d&K~m&8--zGJRwg|)7R8TJ)|L_p4O^M|1Hxi3(!k~6&}K?;~aA!_-&<km0Cf="
    b"-Li8(<y|#@vbTmF%+#})uU$nG-dqOd-&}Z!@?^J}EIVEEH2RCJ-_=oHzoH-WBG8?(>qXm+g@MY2`;D~ZfMS=t*H=^f#H{TD?QO_<"
    b"WLo^gI#;ZQKO%#}`qD04-<IVAo0YV8l}D{|46ZzHQ7!s|Ds(@y8MGFpZ-9p4RUiZ|>jpBf|4^a&ejZN7Wvx`C0OJ59(x~LLZ-_L4"
    b"oE(z}pWf`j!TW~j$S6EAoOh!_beL_Tn!LVxn{d~pqvZi;Qu<llVJ}f_QlSfbcevj4@auTlfJ#s!s<+1%Zu8XS)zq|PLK#$FE`rWP"
    b"-^HRD#8l-TA3hvR>d1zN=nyjo{LcmMr}Eh3a=qZk$)W+uX`C2@&rzWUO?b%F04H4dapR7O3(>pboy-&%`|nt^KjW1buntaWh-8$b"
    b"_gjKt!L1j>3dF9@#_@<(!b(Nm6WVA(u*9OZxP(f+HYoLullCAB$K=i-UX<e;WhmE2ENvipZ~m*F7tXaTW!nE~X=xs@PUfQt9uiZt"
    b"W=7I4n5Z;i;-mlbf7@8)|K{g;>HFId8h)n#Ycxe7>;uKDCAy+`;FKadIx&VD7Y!$3?+{TUxjTg53x%X4%jNWQYiXheo+Bxh)W(p;"
    b"89pKndv#;D(>T6>;$H(&*M%uQrRYeU_rc_rN_!$YlJTD4tS;|5__JF{WF6%c&WtV^1`+R&nuzc>%8>piN*a)<g2bB7DxIU~5hdw3"
    b"PQsMjP9Rc#tB5#e(PRa2NYUIIhUOb*Dl+wI6U7B(hd={cKNFH0(a2qg{^vV3MasBS3$c_rPk$ZBE~1j&a26>1XD>C*$)H(y<22D("
    b"px1J=mfX=W>uPp-+lg+krQCYWZ<u+{6joQN0svW2l)4MuIp6~-HKSVxW+52ShYWYzT242Jv!5ePmT_+Qh)Co4^KPm9SI`Dt_j$w3"
    b"WF!Ad;nlM8lt?EFe5y9QVXz-ojRN{@Q>ZaBiOXC&5d8G=R*h`)`@RF#?-;ClaL#L61X9&&mZ7Ow0t<({ns@Fr@CV}hb!+Vz+2t2~"
    b"XAPx;&Jq9cdfP&U=j^i4KTwXAE&Ve(Mnt7I;)~6=CFCdFa<W&NdJ<{4MKuKeUJpubb=qFv2bXOR^)Ky*j(OBPS^U243r#0_t>X&o"
    b"`$0f|iz%=yWdhV0kMkje#Y6dSQ?8RLE}d>R)t3_b?OqCAX@IQGQL3u$safJJq6g)k)r8(u|E`*@9#oybTI>Kzt1-Ej<+)>|q<4|<"
    b"_H`H715^OPRYK$N>eyj{>{$gtCj5ZDVlCz}^@!rQ(i=X|P=JW#E{#aorFi56&c*20XZb;i;Uc}nkd97C{&ht4;-hW@o&tNd61HT1"
    b"FM93$i5Y&Nd~8yVnL|LS8O-$e?5D<T)*htY*Eh1nQI9!^OQdfcSTRHzJvF&w1n!U3V{x7{YoR<_Y&M2iLtCDb(7_WLq`eXTtE}!`"
    b"N3x-lSBgi~$xF*)oL&TGa`1bBBG56sIMB4*`K4Ky$?YGpWR=%`IX!A>`7|Fc7Yy0UyA5vh`@W8cL(j$sYjPE2Tv?e?Dj}4V<PD7_"
    b"AQTO3DTW7%q1EF?_^{;DgacHoamVzwNwEqM%<zN^X(o!@K^;OuAYHQ@P+M!_5b6jZaFbHjpMb0wseZ^<x%EbffP&`O?N0+G4PTu^"
    b"+-YRZDtMb71UfF2;%p74ElbMCX&oc=Mi1#2$28>6vqI0a(;m(k+XUPP?mBOr(8u?BXEr`NLw7tSU5mb!Ck@`%nX+TC)SNpa?(1=#"
    b"jqgj0pl%keg-rMFkS_85(9UT69oj|Al0oM01lE$+CA?@yiaVwQmr0QL9_cVte;I~GM(^g$+j00b{AyPSG?x`DZaLz-+j;!$Pp>5J"
    b"Ek9;0$S*Z*Y3%JdoRJe^Q^>McBHcQ0_Rx;dGjrhl2G!Fol-rz=tgw&~YQ~4jc@RG}3;72R6O_O5#03jwzu5A&sc$fTJI<m+n8BtJ"
    b"d*-x7(4#vw1A6k`afLeU-^n*{W@n%E;h=mrhtXj}fY8HqJ#V6n#L>NAKl^Ukmd2l>od9NFQ6P3p!qlpCM4AWU-jMkG=L!ODp*U|5"
    b"1c#q*=qhD0M(&5?2fCLv(3@{R40L_o*9MTFKC2t^hWjcCVMQkF!X9-I1t6l)PM)ISZRHWdo~1`BV9-0IUp2n_j3{cw+vZ_%;2ndV"
    b"&wPY~qE@Znh6e1%^+&gH<5^Edz{h+F&)^ho4tx)p299ar$p(d7@7h7Z4tg&_3z^wi51Dl|Mh>b0BqiO8XGI!hNd{8;K}555h}8-;"
    b"M&fRNT{Xx;LaMD3aaiDXK3hX^$)O(5z}M|_5PFx9+Nq#>yt7spHF4WjYV|{(H-X=<3YKiN)d=w2k9b4lU*!4)c*t9k(&0){%9fP<"
    b"iWzZ7wn65>wli*mEai4jDKL1hnWNOaPD~}oiQosYPwM$jyJ8bILq7U70b`?vK}HfmxIz#oPgPN6B^47T3!+xIleYlDHTyp4ATXP="
    b"M^yOu5MX>rR^K%=4`OXWjfyv)uo>14%KZZXS#-KFguuw+-VW_*%lql6^aYrgJ4_essvR$~u(ul9h{hh`w`@@-TTa;tdXU`55*iml"
    b"UqLH}$I}2ax8sb|3Aq#dk(2@}!7u}!kU|XQ;2tI5D31*7IoW&(5+Xn1uvXQ2q{2TFVZ=aN9I|zgSwLcn&46u6wU^ol;sPSz_$-3`"
    b"RANS~bRdaJ!v2AY)~6LZgdU)`7^4S?@-RMhPa;IOgb>d^DzXPi=Q#`In)fsODXwwmFT<^qMF=nGgd9ocS55T1mQD+b9FuN)L9R^{"
    b"od{DKDNl7L2>Fpkj6Mua%!qNbPkt0bxg-(Fk!ZLw7m^Jn&TcICz@U-h6yqe=8E?se*^Mkiy-gg)#^x$Ct4CV26GS7jp?HE00zEq%"
    b"2dijyGc|O(kq3v_WNh>23?s6cjl?|q)<Gj)3!ja8aTxD8*>QV9S?m)cOkl%n;t<zo0PQtVJXRtgISA$J@b|V0*esUI{K#rGD#bkR"
    b"!hjeEhNSa?KhJeZJ8!tDU~?a2RK7Ny$1J>I-8u-GZEw*#ll|39MGn2=-2C3e`2SeTwA@s`^{Qc<rArT6gjqi2edg1G4SJlCr9Qm+"
    b"B!#A!jMfjx#zevhN+mkt$!2IbC)qK@Jk^F2rJ!BhiHTjGDBF-&`)9x6v@wJkq#(QSKf#q^;uw+xCMRpAs^v7MMH{wrn?*bK3p2$L"
    b"4UZ9Y&7xTnF`&~`<7DSy24^kQa}<o{iEBI2R=UjPDJhF)Jx^9wMO7h|3m~JyFQ$Dxh>E2kxFJF3Km^%OT0{6?Idg-Lzz=zBd5%*g"
    b"6~z+zpZRFS$i8^ZNXhOZ<ulJy{tJKbBxr0TX8xCn56`Ks+Y$3`Uqt?zrifIL9jhbPQ{=L!7?<H@bcud^s<Ubxi1XiH@26Gz3W5L$"
    b"^x&++j!eBv^`_GEsW)NdUcsZy8;h6RdGO^xPu8lN%F(N}bCITHm43FE?jaAE%(P3{KA4I2=KG6id+Ofr-cGqlqd%2)nVp}j=)uHC"
    b"$dDN{<D=~di4Z)XK{^O;{M4ZHFHB*K6Q<!nN@WgGHkus;IiY8UAAa9|Ag^=X0+mw1{Aq0@y^KensSMnp3`YXymv@lVl@1NJ2MHqj"
    b"Q$X#Qd(;7b7dL5{9XF+gn4Q$H!PI?^O*ZbNJ}7`86Wsok$W);vb#*QZHvVmwO`l+B;hBdV`Nk}I0&xtQ5We|L!*9|<o0xuBnmc5c"
    b"<!q*!Z*J=Y$IaO-BcF%*L1iy_ueadSoCEwDI(kj|E29wy@ko8@aT6~Xc4|I0QH2gA+%b2diMn%4J8*G_3fVl4Z8@&vl&*wtdg~4Q"
    b"BY(Sy!ON(CiOPAiwlTf@jB1aSjNdA`<7s?sT1KEZ@3WS`Go3;%WHCBq;H$m5<<Dk17-H>3V$ZXA&6kLERd<@xYx#M#{+`w=DrdjE"
    b"p1<tGS}CzIXAaFSDu=+2*o6?+$8Ef2GNlLZWPU$%K>GyzVa6n(rAo&Y%Bg`%8h=L%|E?ze75)41FF7O2L&WZ=JpN(8^LguHv?f30"
    b"-@P=OP1O$%=bo-}p0oZYCR*Yz9Re;Bz~=9gs9>UO2!X^Bnm4AwOwF(b_d*{+n;$bpdu3!)E*IJ}3yen;;PNhJeQ+zajA84USVe4W"
    b"PQ!-J<Vgcpl|!}(1}r}_5l$B$c6_lwUm)pt!Ze<8)N|j8)a-@Z;P_(WbZ98dHd8|kGSW2&MOMH2+I16s0SV)|Y5zKVVhDtIc-V3Q"
    b"I~E?}O2$+zl6t3s6Q2{$OlY<{n1ju#(y9}KKwnK3i@k=OV#kz}sg6T&8G(c*kyW2L;1zsc-5$FrYkQPvyZx!u0INIg9CuiiDQ~ZZ"
    b"Cv+}vYqM7m4VnQ$bN0(tw(8M)xHtn@#~tHtjR`MkWky<WP4~|p<l%NKk2oucKt!2o{6NE1;q-w^CjAgti2f(oLvdBgfT%7w#EiQ&"
    b"JP`1Ox2aD_-AttaWa=3INjsWF5BAhjrR&#$B+eLj^ai!d9>>utczGq7%FyGb9#90yT-ejWVgX6PyH)riD;Mqo9zgjr(Q+M~<nied"
    b"yOq9;)DEJ%$^x$X?Z>TE9e~IQ73m7Pn{0<PjYO`(UYIa_S~OyVaA&3G7|SKx8r0TXD8(rv(6gaBM}}m(t0ay7P}qTUc++ThW=xy7"
    b"LYP1+5fz{ZjP-`SNbMBWG{1W|=cNo^S@-*oe*{BBAaUV4-j4gATxC)2v(KD1f6@$$9P%f6-;{?V9zExlQ(8#iG8i5y?_Z`CPyg9A"
    b";4Q~R(h+}Fb@aeLvCK#`xO<}i!>+<W7){|UK1mlB(9}_j-<`<17w_jus65V>A|}pcdt^_pH`q350*QU;<k7*)tt&eY<ZPUm5c|^7"
    b"PA}n4To$N)Sb6zDX%eUWN6UqUv~Sz3qt2Xnv?X@uV#DjPl3a}3HXWY;j4gkhw$6R2JBJTJq1Kr?xH@#v5YJMaobuN>5yzrk9zpAE"
    b"rqp#ud1D-uYkXEGY}eq5lq%;rT$(~no5pyfix54?&`zmI84u#<(**nougNMG5jcwh9aXA=yU~TP)};(!J*(2Qx?X%}X&lY1A0;T3"
    b"(YfwsDn72|$Tcj;Ja1ljt4=>8(okvyx`?M9@7Q-x1<3_|@1pbdOMZJmI8zr--+T<r&XME;{QTo@FL1)IZ?F}$iZ>IX!E5eT%I?gB"
    b"%)Cx3Rb7b-mYZx8H;xec`BF1gvy|kS*`BQwymQ%SboThPKFiG48m9f6$+!sW1w`cRMK3WH>Aykj!<mw}@qPoVgNeBDehXU!v+&`p"
    b"1tv-BI}_LlhT+g>>coo+MG`>zdHR);jR2e2gk|{Qx8BKE56!|EK=q#_9hV61OJa=F?6VPt=+Ph2{T*7x{G`R~M`K-Tx?;b-M^R}~"
    b"S=Z-=K%j!%E)cq=bBq5BoJao|jc0i;qitHRQJD7gRfYKU?z2cUYx@9o|E>-Z`6WDnmD46lM~NtD^JEcZaA6Kds$Av<u1@$1xiDbK"
    b"#17IrWEU&Xf7z-w(L5P<D6z=Zy9d|l?nD;(t5{axfM?P3IdLz_xs&|p&!5fk3m#jJzgo_l1YZ(j)fU*J3L?R3lkT*7G~yffGy<I9"
    b"2FZs5HWA^~Y0zes+Qc+URyDK*+gChLdfezD37W;8g^95N3(X@$YSv3zhJhf7Z3kDCSZ<IgwMwU|CzJQYLtgPK4VU*6O4Ar%5qsd|"
    b"?XjMwW|P>Qh}}>vWz(`m<jlz)A|y_DHJT94hNKecB>}KC9+5+6KElh(u*bvG--A!aMw`D1Xs{eY@|yi49#<l|LkGUdl2%Oy>!Ljy"
    b"qy#<<_NuzOb{vmC))p^=La94kkyjiIWMfb%og^L*n6`e_8IRar-Vm&C-a=Mh-n3sV{BaiRv*~Cjok$g+ISgUcnJ|j$AIfITiS`o_"
    b"#Q>7R8Mg$Z5UiqnV#N?rnUKlkO~_<cLYp#ZqROL7=)5h;-;7H37%v#pzIZDky!+GhW`Q$kJXYtBIkyIAuHU`jGizK-0gC|TNwhP&"
    b"r)+@Hb1Yq&#~IcQTE|jXKydqqTOl8@>Yb_&*s9rqe<&QFa0naO3Wu$j+a~jSHE5~c`%?@PNrLhjGtdaoas>Jki-UDIreM#?Rg>i`"
    b"h{IK;bxy8SmZVO~F)m~`#r^v|C!c+M`2xx%H}Z8(UveP_9-RiSH%??65K&<`h&v^aGMr9p#Kw#76ZBcZmy(NQMK`**D`a_Fd>|I<"
    b"yeiS*VPdZ%6~Yw2BUFGXpI`tsx(_B1S44v)Y7n;$EB?bgQ?M+tPywub2^BOWV{>*S4mNo}yYA<aw3KNvQ=%D_m2D;wwRDSrULH*{"
    b"-j9eZAQzKrZK?r@M~^J=-<N#Is-Q`N_DY`B1y1H+Rad18dDjL-pf+#@KeaXH1-eoIQp`kje~1AY=~o9xMLc^old49R5=$K-#OQWK"
    b"xZzS!G#eb>Q;N^1CrmQjVgXlFKsgmm`So+p6OZu?T*jth?tqu82ietI4(_aysWpA%w(=V5Txh*D;3@25GW)y3$!+od%wN`ab8me;"
    b"|C_EBsx2O7Yt=@l?}%{QD%1nsH#nZ%s4Zm{tM^mcXJlem7uiJ6u{9=UsvRP-SfCp-CH^EV!D--dXB;%?@!?#i=-~hr)L}Ea2w!8y"
    b"cU#skO4N-p!d<V#+(?#S9nIm+4<UpikCB<s+xpgBox?Ei9b0Q@)jS85R!=WtF()lh%EW?W4;p4K*>PS#%UGg>c4rPE2zi_zXGvp$"
    b"HPA&(X-Y9AA}2<iq^J~bwu+E8&gvHfcZ|5{j26*`;$*bo8xezO<RQ5V?Gs0oNCsTnl%2l;RFdyVjLfO*CbZSD(4_pg=JkPz`-x3C"
    b"q|PxxDe(dbZoI_bB0F;kJ0vvtGhfb9GkWoph$v*DIxWP&7sGVK#u|LAx!DOtuoBTOZ%lhJHU7WFJEgE>CBi-GSoCWp<~m#zqH>ue"
    b"g{G9kjL)U-S5VK#bjyFC@G``qxulX5O#ZQc29ZJ`!uJDSeDEE5=e@1GMM^Jk9g9XiX`tlNJ^kL5XQ#h5)E1_@R&j=<j`CdN#dV+6"
    b"X_|4mR57x~szE0!)ft(byjO>dkMmc0K-dg&VO{?)psu!~ho-_)nxRPLoIWBqBth4;Lpmay$AYdx7C_s8vzZaKU^+>rwSI4_4ZZ)="
    b"LZH3zetU0N`-I7V3nV~8_((}@b>f0CtI%_Xg6fqHdo7EWXep(xKuR`Ny`2gm9yQ_J#ddhb_lVerjM%~8H|SuMpa%K@@2s)^>L8*C"
    b"KA<I(@7ZC(e1OPFM|(SLXp0Op2fVEg<}K_XL<A{E@=R>OZ;C{PqtyuLXVDl!ja8CQOM|r^uENb&SEU=Pz(?4Z?c4~#h_)(e$T0_Q"
    b"vF<&V?SJV;U+Mn94s9QHp*eAf4@9xvm5K`L7Ur#}K%T;IJ7WG*+7x}lxl_=h1fe`W?^3u$WcyC>hR?CD_$@Lw@^yqdy*h`qiTEfJ"
    b"$px#yY$*O`b(Arm7tAmIpBD!Gr~fxti<D$q<YE%|nehO5F=8$`;f4~$3w)SoWXNN`@HdM*5hqnJO)3LPv`YB^Q68&);X!}@r!0o)"
    b"6J_Msz&vh}023xc{LHF2T+ic8z@`BrdlOMFogi7EJREh7PkF3LECfPdQTn#Zu+tC=HIEN{u>`&2Gavelg0IWt1KKZW7S=sX@oS$X"
    b"Qtw#B#URkFI-gs%7nQ$2`INs-thA^@F`rv7DZKYHBJ&(GiMxcxP!0Z0;O~kUKw@Mg<(IU8H{9gKJ!<;N`eu0%m*|8HHtO)^l;|fM"
    b"=@S_oFW^d%G!xp8OsGf9HZ+S0dYir@@j<=kz^ZjbYn!owHE4<LClt)>e<zU+;Lic2dcBSVA05icg{1QeB9o$3T%FTYl?$^p5&EwC"
    b"1*Vx){oD?u`UQ}N{`Q+QMPprrW2Z`2ngLDjzH-%eb{%KRy?k@wP1D0~E2x|0cN^Kz?o0~C^+K=O;a%<cXH~$obhT}r0~rb1sKcLc"
    b"aCiw{CAG)G`2g|Vwvex@c<jUn?n?ba=E5!@JJiPaH=<|%ExE$uf16d8ro;O9z9tQS<Z<^_r=M;_u>I?mbe~sXky6Ui`0q9rm?>AL"
    b"hVcGzomqy9fOq}bXW4kJTnp1@!_NJ%jm@l}(u_E%C)imiN;G60rg}(Z&&Tc<WaASuJ_-mwoh)Q+$-lo8kIw_6O*taGXO|VEdyerp"
    b"XxrlD<h-FCa{c0H7fBKPXH*_HEf+Kk!oHCb*cP9#^C_`O1CMA2Po=*4D>3XL#nN|(?vV_kD65!W+?QuN!IEo#U(~dQ6xyn&U9ZfU"
    b"#*9QYyl9&rPrr4;U{CnmD;wC28&PqX5Y|izu9PxdJr@Zr##V|*`J=!ijorzc;$UKu8aN+si{sQu5WI$LxS`#YSSN-sZF$P1Wh%KC"
    b"MRb*K7akzVW!3f~LM0LD+WL)xYLh^KSJZSow00AsC=7N|in8f3kt9^FJ643#@fp~+zK1)$v6oo^t5nM>s6X0dfs+g2rZpxYdwa=K"
    b"-{wjPOng~kaE8ExH@=txtvuW^1g$Cqp(0xvTsm_7aSLzKCRhsL-~(>FmCwnwzmd<~DskPW+zaU|A38JBWPZzj$7YRM>AY`~ZIP$E"
    b"`O+l0q6y)p#%V>Oq_twnm5pH%#<>HgxPKGRyAGC7ev^jBF=AxW=mS%@zwGsYih0i6W5Vtp!ElHQiZV-qbXS$i-;Tg1;#g&q7$XWW"
    b"S|s>aOZtRSidjs>lDnR*pg4OjO!?rSBK_;|dxi%uyo?hJS6jI*9lVRXRUmZATk$D_Ly1nVisnfTK5Uc3CHm}hGAj~4nIa(Yky34u"
    b"P&4kfMLq?pww~2!d=5Dm%?!ScPk{Q2uPEO9lh$rUw!N_HnKs>A$s0p1O9Pbu8lTm=BgcV@xIVGL_K}O0^g{0|Fq<Vx1$bcQJNJZo"
    b"Z)?u`aXT*8FJuZ|nOt?5S_*@Skt(^~pN{3!z}^#l<G4DLh9v@VSIl$WCpB$BV=kW*F=%L4@kw(PuMKQL*f{gaAX;Xn=YzjF$TWuN"
    b"TK47Iv&FN8OS*l4>apwm23#QqGjSA5G0~RKEe@eXHnda4fdY2f?8juIXUXBgD$OyXgP-?krnAeH+FkMJcI)2SwsW(VYdrlu8;C~k"
    b"-u!ST6MuhCId2pOwwyr2pEY$>>OeU%cp6H#r#ZaBE<+9^<2d>+V+W|gO@aewv&xorDaSy3&i;*dqEXGN+y<KegX*zSIBOOwcPnd~"
    b"G3?qYW^pxWnRVEY;nkhD;IXsP*ztqR0rdP++Gy7}8LloiW)9;r<BuL<g)q12s?NtK*L4jeUA}m5AOxBYpQ&z`Pp8Y(^t#%<!KIp("
    b"xuc~W4UciKySj(?-aC)Rcw@=YD>`v+rejY=f<zy|%v*lLf=gxmZDdCuiMR$G;u-H|*Q53apgdp_aOP}9O5$W{hD?oHW(}Bd&Pbp_"
    b"%p9>%17_UGu(WLE)X&)iLPx(>7m(9xQm6J(z5}@V<<#a_6U&VID2x5`KA`+tahP$D*zGGI@{UWiW4KL-oZ^<^AeSG>Wl{bndb&11"
    b"Ce5B5aFk?MEKG1{_Oc&+_ip)9w^{RhYxk9;M+$Q+f)S_Z>DAG&t<;Fw9tbt7kwyOgTpwfWMN4FC8FZ@CF3v68zF%%veF9z^HLC6c"
    b"Z5o-uS&QM4T~lNg8mdQl_7{>`U@7O{7y3;NYEvcLE?g`9H0OS!OA%U|PM@luovsPj8?+1d$PPILUlnDxl&g?{$0w;VthoB?9vKpE"
    b"DK8S^Zj!`piD{PT5E;R~xVzmNNd2ahs-CZ3<i@LSPOVgRcyaBb)fTE(ZL#V{E^$Mj7L=rZUzS}uZ8GX6Bc!Z=P7GnZM$ttUkDU#d"
    b"x0RI1(eC3Ljr))cxL**ex1UedpH8q}z1OpB9_aeuf899Hv$f&%tM%LOnq%k@V&a|$n{mc{VGz_Kh6~|z+4!b-Cp@FA{^#7FwK#2e"
    b"%B;329D_5)?15r6Xy7pJkqv@E1!&|Ep1a&AHe=Aj6!+3;&n;;{C^#4pGfvT9e;7x^5-5p7qA$o$tVjSb1@n9`Gj-8K1fG??dB=d;"
    b"tm42l<*<qEHIcYPc1NZjgI7|(#m@)gq);^u2X~C%zE0wr9Xz!<6gD3gcE=v-QTp_nnw^8S@eQ$e`wj$FFHg;>UZA`F<KEk(pexvN"
    b"BaaY<SfR9H@vO+vSP~`StjNQNW?vH%J2EkXy<Ed1foiLFSw6*ytJzp0wuxyuJLcg$0d}dFSSb-Qy2&Trg1!y*z?wR<t~c@NB`ejF"
    b"^|H?EWZTorjSYiG4Z8r{_j$-4E9<?aTU57?^@icwjgQgeu=p<%J0#=c$PSh;R;upibTyiD&X2zFa6vX?bC&&aq`D<@XStPTMQ;io"
    b"I$=&j`>7V51r4-I)5@9y=8pR2d5he=RwMCrXMEfxu=V<f%TE#VKmTfNsVnO@>NR6;WPDEO-FZ7AXZDFF#2wtZ&y)8V|FFZ1WOmW2"
    b"Lxc2{>-l5xO?J5kcIm!8p)a*n&YwjO&VH!dp>cJrE%5%}P7Dm~oXJ{J`|b&xyz?}YqM+fH6u_P+GeYmRQUgHd0u})edQWQA-Wz0z"
    b"%x8RGh3%6y!`8>Xq;+->uLiAyK+s*xy~@aPHmv<RrDd#SU(SIwLj@zgjal7gGPq>V1-rl%{k@meur===#8jc`HRH?^FEY|?LO*(X"
    b"NqLI%wk{IYm67U$X7!cSwh<|2h<P$c{qgx8b>PU~+=f>3nXYU5f7_pfVCGaMCK5$95)O>E>C}?%c4OmM3L~mb_+TI(xUmulYP9iE"
    b"+Xc+<hg23%{tTkwc+TDUrmlYsm$HirU&^=j5XQh~*$Wj`>d==p`@~FyYVmzm%yXIv5x+_79Rg;LNevzEN;V#K)~5GMaG|33=dDgt"
    b"A_d~&>4>+9Z_I`7ddLssvupnnZj-x0qYd3h7T%5hI5Fs5UGN1HuVCW8`S2}us>%*z{W+DNcp>ln)OTb~wL$icsZe}`YW3?=$AuRG"
    b"1C`m|9iS0V=gc%~ev}9_Iax|K&dL_BGZhP6YT$})k&OzHssS4klC{;(W<sW*dPHolViY}r)`=`rw>V?V_j25o$$^gu#J*U+?H86C"
    b"?xq{fx)Lp=fh`m+l0k~J5#QEl6r?6CzNtATDL-G@<v=>u8&@-kZZnwz#7ERur`Qq!XRkPO05YE*`sU$NWTAwwCvsR2e`bg{t?Gj@"
    b"DNUwJCpi`F*`jnK<z(Zn1j<O#i8s>NaUf#y7FSCaus1=>-qfbHiE6as&I8k(deH4N`s=&Gi$mHW^i+c`C?c?d`J$O1<+vaO=$(>U"
    b"XcDOcAkgvxf{L7`BrX>ovj!)R#!|}wPcT$a?yl)V21MMV;wK~`;YN1A^s?H>1}oF*jopM*Y4>v1n5RDPtX|wbv#|d|)jQy4OFd<e"
    b"$Vew%{<)A=`7g)xqHH>oO6(9OPVGfElG2mVW^>|--<SS``)*J!pb?#!I0%D&<?C|ABc||8TtJU+BHb|4$^QSmy^CKHXTCqKbv<3B"
    b"KOx#^?OKaL)7Pp@A{i^1waI9Z0(N_jV#Eu_2yv3IU)$BN$M5U(9FbN|xr`CVBUL(T&)2mW1<E9~@p253nQZMTRHQY#DwM_PYCYZV"
    b"`ThyN=kv@=Zh)6=_uI|#3Yg5y^E{vX<^8FpzzVOS1o(>$47Pdz1-u?+90nrqxr%$or;DB4->#TCK^;Z_VwNDQswM825IPjK=lfjG"
    b"zj*jnv38#K%%PlyNf=ZpPc~Oc(i6P5dCzdDK{(#bBfn|G?JK`7gg~7gj(A?}+!-yn9J%!l5#b4fbe*}~($z>D{r$EMKh4jCgvS(;"
    b"D~O?sI`3b#-<Y9YO&+n-b5z7$EMAQ_3FAptWS!^iQ0elzvVZ&K5{lrK&#5+a`RV;92P(gOqw?-EWd~Od6fNpH^QUl2!SLZJ!=+RV"
    b"O71F<xVTQJ*%%_PX1^e{9W_<9h$r6-yU=}*k-C(8DR(8e+}prbPcE!L+P(#m&)smte6dZMvu>&QU6!9)RYlt(jjsZKl+InIf>J9d"
    b"TrJVaTmZTaBhSZ8`Lu|g&|z&s-q~gJcNY$vFjLe{92gZJuxE&s`%LJtxS^epTFF2Jzdg}=fk*rzy8=nS^7Q7Xh)f>kW+-f%1@Qui"
    b"f8pvp5IW96QGw|jzbglycZCV6#Wi^ZIeSyvadfj4>wZ2Xsniia0<Nc{V46Hnk;dC$mp)v%wSDgP>1kvh3?i$kLa2OKbiEvLErq;B"
    b"Ipu}0TXA%*+KQn#OJtoh8XR&)4FWwSY@*&<^5CmVYGtKMEYBOJM|Ni-<~K7HauwSG-InDU01g+)%#+J-NyCnVk;7F7HDbVW$k99$"
    b"GIWG=;#-XH7S%Vs;fwQBfoUJ_$O}7nzOh8VhHn)r-#_S_|Bv(H-MjcAim8cVnJ{3B4<KgHotOE_sjrRH7c@xu;W$!l2=-QHMqw9j"
    b"$U&=G7Kau=KZ%$#D!p2DRPk!RgfCgbiLjT1V`Ld{GV)m|QOZP1nLIBVAD|vS=82a9juI+TDr9{;E-ODNU@W6E(}!WcI20EPwZ(E~"
    b"N+%03&>;DwE1vR!qER`N>ZLQbEZ;JnQNUQy!fH(<+25KkcC7U}@xmuyiw(OmL4t@4?DbSw%~RV>jP!0k8d<9c$EQ+%*0ps)lBtQO"
    b"M0<+FPKfaK0e!N)N+{c=V)Uf05v`IUw^CvmHOE24c2M3bGe93{)kvRH$>j9W8EM~q$K;k1P<yI9ax%ywY75cV)Y=VdFct9cdfc~?"
    b"N2?dX#hn^}NCt?=LNPSQK--`{s}u16CFUXFio>Z+igW^&Pk7Q(qaQwTG&t@doRb5uHlG^n9;{SwfD~b$<X=t%28EeQ_|XV5*5A6&"
    b"$FH1Is)@Z;)WqK<=t6Q^Mtx?mo<_#7!{*iu+W)YQTLmK=Iq5^B>$oZ4ha-~#Ishegf0dM^21eB9RT=J`Mn(qmiHHbPK<L|O>fapf"
    b"0raen7Z{IukUp||6C@6F^y0t{iEvp9+MZrbOWhf^{^J^-wyS>Oh&V$t=#*AeWlS7*1L7EV=(sAWKD4P0R=`+_)f;VbID9p%lCllB"
    b"oQ6u7d^TyqST_P_wTMDY_>(F_s6eokZy|nDscEW$_D&3bHWW6RV_JNeZ>P~z64Y3VahRtrtg~o5pwmacWMnUV`T-og=3xQwO2?oa"
    b"doxL8fPf_?+iRf}u-;7MdJ<^8Uc@vVMP&}E3P!cdNNbP%lDD@)?mt4zkY}or;cWLrX(X=E4p$5GTG6-+RAJ><V4F?=oP#}dvW*`0"
    b"44vNxxh30Z#(T(X;)LX&0Bpbq1~uDN6bGP8J7MMYcxxY>@Hx<Hs5}iU%%Ec15eziuXhfdyIpzoHLN8y09$8N9fuJ$U@j1EZEE`V3"
    b"L{{NrastnyMSf~$Z$iOAzUUqb(??A7R>9sNaE$_SR4}q<jveZCRtp=XaEV2%1sqyLPdYj%UbIG_oAp7sb3Qg%<G5#(7wIdYga(0c"
    b"!V~$-ULLa65hErTr#|XRqR4ESIxbrk(&<dEwD!};JizVDv_{o5fN@CBQ%Ji!iA4hgzDq3xjpx6fz!_|4JuSS-A=#HB+J~-it3>*z"
    b"B7INx4FbG1P)Z5+5AEi0k~9e)P&XktxIrQ*Qw0HM0E90w=z81notM>hD1dJ#;GfK7$$Yb21DWmPme`I5r%E;L+>}1r5v3pCwuEW;"
    b"!!pOps!A3Uu%?KzCViA1vkfI9r4oPA_<R*g6l6um!7z@Di4Pa|2xJn+Fco5@LEIn%5f*_S+1meG+OnO`s`E(bUz>Oh63z8376wA3"
    b"5^}fADgs_imN@d<%a#Q3CqNiwG3KkJnxLGH`iQ13$+81`1pf3Y!m(Zt7g%xMPcH5#gKMs#sYPzM%N05wJ7~5vImO5K(~_3(ljWN#"
    b"+@OMm)Ivu9GQML^oQE}}!`$&!m1~l*E`e*Bp2KHR`w$WH2!*B6g(_u=5}hn*Hi#1{FwoBc;tj-arIG@!i3g?N#`_@NP}mz#^^65R"
    b"P^u9b{7K}4Fe7v1uW*399xG+90Pp=2F^7nBI_?@$X0F(ks;|-35}8mcc;8_ccr6<M4-u0G6sf~u^rcZP486vwf3SFp7zaK=yPi2|"
    b"(LuCIs;8CE_n^X5ZwU4wk$bt!m=mZS3Lk6wrE^nY-R;hj72niW_v-I;w^}x?uNK(yiq^(}{g3DJ8Bgm^vh>nNKR@C*#`Zpo+*QWp"
    b"v;~&rw;OFYEAg|rQWg}%RDYQOW7TayTaOK-qA*W<g^rlNyOSrD(iuG^L-jmyVu~U9HjCa|^vpoZYV6%x&Cjk{KU7~vJX650{lL{w"
    b")=b@hPIO*$ZoT#qXDN3CPHg=10dBtUY<A?Wg)8pA+EhkVe?8mRYh}uE8J=9h>zS&W1|Hq?Ss!4+qNUFs1Uj%F%RJIqgqci#keAEU"
    b"6xJLZQ|3&13?hRQwdfK@i}b4$)-EG!a};q``wGM{DlI^5yQBa|c`Gvn2aCS-0a95Tfil)29>rg8ps7DW&5hn%YKAzE)*#AL0G&mC"
    b"piZi<^dSfkW}iyjgJT;*$*+vjYcq@kLupW1XC*F7AjJDC#O+e}+^bplf3p3o$X?A{RM6k(8@ct3Zp}buq-}e{nO5s(xl02Y#((Hm"
    b"ZEhY<Fn+41msr}H%lK!$ai-tOX>G2q?hpUFh<j#;-q!sR8!OR>l~UMg5nY-9J^+EPP<*PmNP48L=1>G6+SX-{B_MD;4kg%G#kX>g"
    b"E(nV&FImECQq&n|Q6?9}MTY!EH#XT3Ex})K$%s33Uvckgq?Gclf$Tv(O|5nVPDMA|0x8Wde4QyG=+Lo{KjXsSAtVZ;7%^pj2s8ts"
    b"unkn$L9N9PGsYImmvt&Kzwd7hE)s_|eli1hOv(Rf#qvnl8QsHrNFUM{X;uJXW#IbC<o%O<f_zcdxW*Lu{&25i^uOvJPu)G)Yn18Z"
    b"knb<g?@qD3M!UF4;Vc#ki0HO%`mjk`A!J880a|dOaQs^x&7MKx?EAmVD?I{g^Bdh#Ra=U782m@dg9l`sEY7k5&n1#IEre@0OBSs`"
    b"%qej5r>l_M%KC|__<0$A2zqW>bL$vkiPYm8bwG;bpi}&fhZrnlz8*GIgZ_bJAP>Tm;oxaazzx#Mgk&k0Gg^pqwk;QlLgdi<YoJOm"
    b"02Q|A1%4hLQzI9M!YXl`hf4NrN9hImE;B@X+-QOah?_ik(3F&_Ak!J{A*A(aPxnXRh*4@~bf9S*=i!Hh3`SYikMZ4wviC@NAGXGf"
    b"B;OzJ2=e`9GBzPHwwuFr9*LIv8j_9QEvU>PFJyEZNBV1vW2MtD9JNJfFBDH;s}UV1V<EUqsBh#(`Z;9NW{8dWu$fHp#K@e@79R@?"
    b"T(>^scqQP!wFa|JU?Z!EUp$13ZJ+9>4<bkX5>|I19Rn`z{OC72Ab5ywQOr63!(PcR@ZsoW6JOk;=m*7<dlLPiNw*jtPA<vLlH6)U"
    b"Q}fV~xPJuwmP*!Rxw9$ug~A^4o3Q+K_hZZMxKdRWU)<pwMYxZUmJ=VBt<?2lXswh7F{o0F7#bY~l)FQayN+WWYazkFUI`H=JTHjG"
    b"d*PQ1kymGkPDykUQP(KvQ<c*sPNiLOvX|%vp04hN6u=>&_MlK{7H5DE1NDpiCKn@AGG}Ho0>KDQ#_u#kVLZ(i^wyvU7Ao08d{Lm*"
    b"+>0Lgj76-qMG&3xc&i@Id`K6@b#kmNnWvwO(MQSGh$74TyXF19I4WkAqK6*KxEU?mMk}FoqDk<{c*^qem~b4wBTaK*3^h7abUy%@"
    b"#NoN6jW{11*C6Tql(?l&CC)*WjUw*H6x{~ZBrR%EdqWvH>U@rnFS4B{f_SeF@HG*I&lD-eC=ozC!xyP@!p0wRkl0Wx0PJXWnL1<<"
    b"G4MvTKS+r{Btn0qNG?y^yfGIiE9Z=OY--H>$&(t1^6VwS#f~<fQb{qzDjM}qNmTSiBM(xHvj#cD`Y8Ksd^J#K!W)QJ=Y;){iFt6e"
    b"c$Fv9A)5Lo*{IPZ89r%mlBqTIY6?qgM0b*F367*jEFJybvEo@sh|2M-PV7jcg>S})oKR9k1<HZycRSdy2OqkJ^2${?NfuTrgBuur"
    b"CjK>746Vi2FH%rrI*EADeYDz`n4D{tIk{+T352!^SKPpwIv;YvX#|_(YA1OGB(^5QcBsxv2m+&&mXk?R8;A_e&`U;8DON8SzDR#C"
    b"y)+{jq1c(sMW3;S2|O3sDdB;nSi~rTNv(HwV`C{E5^yN#Dli{A$B0D8Cpk*Wj`F_H&k2(rp?!@wf!SaQJ1KGl6*w`jdKrh;)$OuN"
    b"3AK>OT@=Yob0AbBv*{qBGQ_4eX@P-s#}*!GJr!=Xpv@<NGpITA<d}UZtc8E_y`xHGn!+{whDI1ssR<Z~JDGQdV=baf<IPOl+qgNT"
    b"X3C&5G#G9iA?OSeX^0b2zY#OadMSJy-4tenWuvWd9~IsDrF4Qqk`1aEW2>G=Xi)mcaI|4UWIhz`yVcWH5<&{W{*52tv4b*?HV#H*"
    b"bRRpsIJOb#3t46DG}tMNH+%ySZ|V&OF!ybg!k>XC@NSaA4onzsX{Se#xb<?Qsa+c6EOYFdm|dE~jSy8DvaI7)D@64J^n=g*H3Hpy"
    b"hSpREd;)#M@5r?cFGpe_E0;PV!btKMQq>OIRa&a&EsSRxGE5m>?*k&A#$*-`%7d<|tcW9!mVl9gxG?DTaz$PpzeF%<4r*9oaOBIV"
    b"No|?IKPD6b)mbD!dmJlfngg|<40l(<7)~9c)f3}u7+P6)YDn^L86*1fUOzm{_Se25N<jhEcJ0`Puv2{w`C&9(Pf~(49z5aF4grgE"
    b"r8Fzm-hIMAM4X}2s<7gwG<PX9hLxWhoK3I2`SD+=p7FSUPn>DGt@*f75hL^`h|UbeOh4#R$C5LT@AJmBLu$-kH8vi@<9;$fFD24s"
    b"h&bdZI8nU`q8vJ8hy~?5HsNy^WLUo@4}tY8a!p^wt-nM>Xcmx0J~d;Lc!W2y{Q139*(|@y&3C$NRmTJ)_Z;nJk%e&FVJdxlh<RBo"
    b"dX4lGZ6alT+Y;y?G-WK$f#m~cPuzSqVqsDV*_RZ9M>V<>HW=%4A03ZRGCJbigeOyzc~sbFAu5r<6$~FoM!^)&?I7@w_ZJlD5q!@e"
    b"z9)VVIUkGIvlP!ebdTpA$j2pn2+AtunSEi|TG^p!-iM#+<A%*sRe35QfUCnOuFm*T-t;u}4|+|CSHiVJ!7cd}Ve;ROu#29dR@A;f"
    b"_wQP+ht1nfzB~2VnmR+C(KMrKsBqv=#hh(Lvvyr1rmTb#xV8WR#j#L1L=sg8uT>hpautj89>D$g<j?yjx!ETVmx1CWZ`D$18?qWY"
    b"y3x8hm`N^htoSnkg~JnWueaNS#ylcc>p9zX?oVY-!~Kh0-Jh9)nTP7<&FA~t-}6lRcp?|VZG+d*Q<ElB-TwXj?SXB9-%@?&m+Q8h"
    b"#hF3zCCXO|ppT+^>)Z*g_~SmP*)-kEt-Dzx1S8=OKQ}Ju?k3LvWp?+J`;i+9_Wn=%x_g{<PS9ljFD_5#jE^VAh0i7^c$Mt?fZy$A"
    b"(SBF=9Hpz3fb#7?yV<azcSVn0T%J^;&Sb`5%~c0GkfX$nM5^?@)7D{+zORJ6>iBd0=6s)f+Ai9#iz|-UVfKd3Gxrp11X>o0;mGT9"
    b"_nBq{zv%zV+#L72*WbA|@w@t!rbyq1?KQ&8&`+ZI8}5I=k{0vVZ!^ep4j2o?+Kjmg%xtt=2r^Zvt@zlW2vkzcaf^VKQmTJ3R2+k+"
    b"PA7~llM=IO(4}Az=pyAA7-wJ>=*JR^xX>y(_Xr*A0at!BsYE0t-j#&Gtdv?-VVJ?%=do<F_(CfnvpAXZ{qH|7<19Y<Y)@&CXl~;6"
    b"{A%9he1GkoCG=}icRZ^*_vz%4MxZ#jo<s6stN<@fwUrltn{Zb(fzX0L$YMggwT-z2PF<lmkSh*Y#jQvqS&?l0fbN(J=sg(u9oqW#"
    b"o5)zJ&>dRw`MR~fj*+76QoDU?QF;E>?`Mm>L+x+f^R3H2U~IDw82WOho*IMb%olf<ef|}TOh`<y^MCWJ24`{ijI|5?zo%Lg&4uWq"
    b"MBN91L|eliER`y#DvWiq(;+pMzJi{#4*jv@J8V@vD{iym_6vBx;fL*MTzbj}tclPDpV0#IIzF-XR26?j7pF@WBiN0;y^0~)gYE@L"
    b"|92H>TTTrdr^<zRdAL)X$U|r5IV=4$HSA~-FRd1}`Cg;>;ES_{dq-vv8dptaX<74q-+!*YSVZz83+O}P?b5q1KL5u7^U7SCNU+Fx"
    b"{>b@!z-bU%&F~OzBom-hAK>Oqat%@4&Hh}{NqkY6Db_v*M-e|=Q(bPIDR$_lmg;aCJ||kw)KYhyFAUYP!la2wRY>pbH=r#*md?gP"
    b"Z`E4W2uj8o%b1`}e#RS?S9g=BBBI>OVY*dpBO;2{CWZiH9Fzg$0%s<G^9TYxC8c3X-fy&dMWQ_;LThYjQ@Pxs$*gF%>7e-t=O|$C"
    b"JbHradFV1FbE5RU3DC)k6D=T3ZstN+;k{2wZQ>G*s5M{Ct>CYXIQLq1dprJ%|F-`V0=cJtYf;!moQ+80U#w(hh6wHOE0M*aI=EBv"
    b"N7VyWjiK36a>EYQ{_0fCF-47_1rbquh5~29;Xx>+8HhEJxw9;#nH2wb(xRe{CAx=v>aX6Ds>SDob}PSw5zZeHjQN3f28vRQX7R$m"
    b"3tC*S<ZQ)#D&_!gbK#+cloFpAUFh_I1$1aB`sge0hO_k1L*Y_Z&_c0yEV;uxF|lR*5P6z^3Ya;mQQY{b<7@>_!XzsIV5DB4j0OQ7"
    b"INyh7DRmhs?~b7>$1ESw8G)@wPPz*D(DbgE%t8;t8}~}cn(!a$H5zOVvv{>taO!P5<?ki(ToCRJcM?NxCH3M{K$kMW)HCAt0c0b*"
    b"nUR>{GTLu=xZ@D_&AlGE{yINU3gAxw!ogY82~LHhK1`*CqZ6qiMm6S}JcXl-YCiF31lAb8C!k5?T$sLgqpd&e$cZ>IzM}hYb}qit"
    b"`NAN5Jre3?_!pz}wOd+(X`6|TWwC=|_U8=I?A11li=SC$rv|qcijJVyvrp*yS)lW_&VEfWF0OE9Gw<_={L7us*mTmW*9$Itq~*V+"
    b"R=*8?n0AvU;GUetIrw{)FG@!i(hvGlW&%wZYZLKwce!Z_vrar&f#)G7{-VaA133CC6R+H(6~J(UCZjn(+q<=_$!+e#rDVumRO)LJ"
    b"vxQ`~+lQwd&xq3cuTtj#4LPVqa;mHoK0k5HQ<wP|ozMWjpdVd)=1RoD5b=<_C#5hl`_ZosimbJ~&Peqm%|Bx-i@4i6sXB>?mfAB7"
    b"%((^30DaqQ_<n>i_qY18!uG5pM%=x!NL=n0xd-I$=HxZ@hYw_iyNK89RP^uz^!yRKeHG7|wE4F<Ms%^*q%Z@W0>J{je*p76!1=&H"
    b"V`zVwJ`T~wJwfh?d`z(9)geGX(C$qoY<w*IRON!5--T0V5lN}Pj_twZB{(t3f3Yj98&N&qLFma;qN<n>GIa4VXivC=B!Z0-Anq2d"
    b"#o|dR&j7yz&lF}=fy<`T_?S+?9mOd?KS8^iNR}_N`D*^#VyqDBC%<86USkiIwN#txns@h35B#>`S7J$4+1_p<NbGT&eDmr4KNJP_"
    b"_{EB1a_yS3>HPd^>T{hw653X@`i-+Af6%|vRkw-$ZL4SH)KxDHU0?z=2hMKD&Teho7(Mf^H{S?eJ6W({=M~->Si3IzDk3VIv*9nj"
    b"i;9ZOjgta<Z+0(X-#z<w(CO|be%j^CuhP#S`to0#Ed#{asw;CpZl*#~|A)4#5!)~KTq7(bcj0Bu+P?vc;9aj3#psMVrBeUNEVT82"
    b"45Ro?6ULUSaj%V4Al&&TVLDb<?Z<^h6t6{ktJ<`R<&7&oeQ}5{uHawD@r0Xp6N4WOM7s>^0fWv{xgtOudNa5txZ{=Wt|I@8qRvIO"
    b"zz#F7XL&2-AaWvyhG-)juxH;XVND+Dz27P4f|aOD>Oev<4*XC6i>d^`&)8U11ESl&6s!Q&n4~AU`%w7Q7`{SlVs>0WAFn!X90k!d"
    b"TCZS0zcGlF<dWqWK&PP%3M=&wifr`pt7T`y%NK!Us7(~tA!k*NT=V@%g`3Y*vc0a701e3h0p~1%z{oMqZP77l^a+`Nv_5<Czz`yX"
    b"c+p`ZvkzD=6tj^M%M0<C4@<aB3frTnJA*{+l$iZm>qd<%^{cTVg+ySF2U@QMjv6k<<OF-8O3ksu2r|za0Hl^?NkFIW0JI%<#x9R$"
    b"sU0zO=1jC1Cy)}Ce0EI?%C;>#5zRoBW*k(!c#tp=(;5Sf7h6Y2iBW@EWc=Ft#$%3$30DU1P}3PCU)PRv=f{7IEr8=m7#;_2guhAk"
    b">3G|dNOxd8V9rYNN0D=IL6-eav}YDS`j-uo3}qN=wFnLaC`i{)p;I5kq6Nugkk9}$j3u;771gQ28&gC@x`i7L0x6jfHA|jI5XP@O"
    b"sz_8$uYv|HQbV%_ndeDv{!$vsxx((?9GHBXNzx<GvQ5iybx`AlmKNr4Sk7L6e$_dtFlYAXvBFHMsuJ>lAJsz4Ea}!66Ovn<^YY#?"
    b"k+Uh>?Np;=Iw}p3T6q!rA$1X|X`WQmrJ5W*#pIB7Zd9e@eIksrcw(n6is^;n$*b7<YAWczBd0>3M@QbmL~t!}7ZU(JGiRI)3)u+G"
    b"H16GTgm1Wo?nT-e`Uv%OzPH1b@1g$j+ZAF3%TJ|zy}vlq$@Ur9-Td0VN_?I?0X0L&AN?#hhz&^0MH(zEkvaSaBrOAIQ<05iM2|5f"
    b"YnKRa+eP2HV=Pkiv^)(6kprzz%IHk*Uy-dD!zfKsB#)?lji{$H_%Pv;CXE&M%<GZTBHMD(V)Q|$Jr9YA1VaDs#Eo-<AG+T)x>|h@"
    b"axD@jHw`8?O8|y8V8KwSkJdg^+bIqJVo#&gUW(gdWF33nsyflF_|oVY_6fLBOr*1;m2w}sIYP6E_TJhQ1G7g#$RLK4QA<Rk*e66V"
    b"xGTJA{T#;g08y>4P%L!>k>Bkt5Kr(@tTcoCo@nH);l`lo7Tr^pkw^(}Chh^^T%IWXB74TNFgNo032OLliYP7Aoy^?1aHJotzs(wR"
    b"EL9GpGf8%-F@ZssEEAvuUY4BRO%OGoLtDt+b0QaN-9(8WX6opBpzlNd;jNUIha>|LrI6z<>A<8_j&sl{rN$X1Oh^kql65I5^SGR5"
    b"1qZgSxMsjlDm9Cx8d6&r<5q#;f^3~qDz>9AR!d=yMm#$Upp?I#KTQ9oyHpbGv#T8%8(0Oo49_MP5i)A|RFfx8=b3U@h<NdC8kGiU"
    b"L&Rx7$5=&Y4`ImbI#061g@c6x==JOsBc*ej#a32S@Hot(5q%5_2O|VN_DX7ST(>b1l_Bvzh0)jF0Z~n2J_?7dfPNsyAb7>v@hON&"
    b"g<en5;}$fl5<z+#C+49{p0ou|SQDK{LjC}~pRUoyOoTp0fp6R|g)VfPOrN7ja8%Y;H8BUrH8C?L`~V@G7MYTNZH6%{bUt>;3|;b;"
    b"8};|#srMm*WayzVy(b!((&UlC$1LKmA+gjT&Y;NqtNol_KpqW1B}x%R=W7Omkl+@+L@8>k;=sT-5sW6@(;#SBz%uT4fupEJcXve-"
    b"Dq4L`Fk1nDTclq@I>L7!NvS=8o$@+fk(a>m*%54LH1SIm9hyAe;D=k_k8z&H2@`)rHTeJRHP+mVCoWN!(tow9UK%D`ADvV|hP{9>"
    b"oR=T(HF3h<_#ony1LJu#@$yYY?t+-}BQfV1Q|hG}$A8nKO!9Zrzs1duK8_drP&xSIUhHE9!V_iqdY{U%)uUp-KAyn+I+WK!2;6;u"
    b"jW$nJ`kc9<arjoTlv1=w+UY%cP4BpUabthpEV|M{xAA}(mcoi0OpW@CBFO+INdXTQ`70h<Vd9BTJ?3GJrNPtqBP~7xzv3iGTV{YB"
    b"BDiLO;Xj4Zlv<LzPkuiVZtR5iID4kZ@dPc!I3D?T{q`xOoeu-hk0dext(K==dGHbOT7zo(=+A<Aq{KFS>M48okI~4P=;BW(t)eHA"
    b"5Knd-i6dZDd!Bvb(7~h$ExZb+9V7^%&P2MR9VK7A;M7jw?hrCcHDEA87NjnEjS<=ona;l~at$-+qv-I7Et94v<u7qooCF{#^e{27"
    b"R&Ru9Lzte7*f6HOA=0|3acpPEV!mS{NK;i%;)Ku4ADPTi<V5GL>e^%LnnP_QsLocZYabPTJ2BlIgKjI(*~lO_fkFPoweQ<Qh#NDI"
    b"k=N(Em&{H+Bc7y*4y;!1vp+u!N4|OPslNla9S^EO4}va2ke<a-NuRwiz){(p1z87ucFl_+YZTqajjZV`GQ?itMr!D1hf6E^p+4vw"
    b"0p?&Z3}<#Xc6!p(<)cX-Fm;nlW{eQY7Li|F%ch$Y0PG6Um<UdsL@;1>6uXNNr4Stb-2$`bpPum08zt51!`H21NM*5v`D#rcd#tdY"
    b"Ch=a?Q2;g0U9UH1kr<Pjj1dEbft>BVZ0UdT<5BH)@0hBhwXE>5HR4<WQBUWd1KreYr&(7^wIlPeW+~#LGY%?HWA5?TOxnA`cD9{<"
    b"q3Zmao3!=Jc0<p<?)#dis+`Lr9;y@Z=RX%`(bS^*BWUjo8>Du6^$j{>cgX$}9+PLlj#(|br@>VB!7nQZyPVTLHEPZrUh3<&OkKvr"
    b"$AAL_38Ko_jF^WKT)7csIb#p}%}bPbqFNY&(F5UQfU8C?tG)<>p(4r&Me5OhJ@c$cKl4<pJO)tl28|?9S0!#LjM1zk6Y=A101S5#"
    b"(Oe|ojv#vM@ob$ggQ1Wdp!n68zA~aMbpD6s>89=@HD~5A1w|M8_8$CAweRDV<c#*u_Wbv$mN{*^ZGq`Y*xYsdP3Xz$Ji+NVPOT~t"
    b"2eyzst9ni{AD@{&taaaavVBV?|B*j*MF(Rhbo7D;bDx4bD0EK@Zkb2seFbs6K!~u02*)R{b^m4l>Cll9U(J@#3$5mi-uAlXt;`wj"
    b"K+xEIxAgs9I-}2(js^z%;*Jhj4)9Qz(&O27|0U}mjrpcZ#BR3k@*@K1%Y1K$U{%uTaqO5dL9S?$i6qYii*N^!KG>@ta@cw<S&@~!"
    b"i?<%^STMA3f&J3m?ndIELk~fwR<oa8sR<ntjN7}nHz2(-d*b9#M6Uo-8q`o9^&&*2C3M~J`K$<C*yfx+T&rJsk@60(-O$$!Qy#X5"
    b"mPKnVeRHRe>RgKvm%*Fb4B?i#P_B=&0><22LyzPAo0V|+9uL)53qOTitouJEjwszM`X;_uM^74^7$n^XRsMpB)1_3JiR4pQk`>Ag"
    b"!*sqcv;v9lNG2;B-aG8f_nux6M4vZOQ%6V2NHR)8u};K}gcJMBe)F&S+k&>Z@4_K;%m<CsRY&%)Q{R;NnrdaMF0ioyJxpJvGV3A+"
    b"0PYi7642a$J%_}h>yO-Wk>2;&JhbqJ`ya3Puc$Wi9P3#2>mhowZF0_gOMagf8kt&hIBKuBqBXeJ)U`n9C+E$!tgoIfBDv<y|2uLu"
    b"d*9dV5P4*L(D*aC_ACz<))`0xKD;1dtwvs)2awB1x>$5t+mYBdE;YVo7;d$MY1>B|3&ob)lZYHPNT+DxtG9lNmT-WedQ7+dJE*?j"
    b"%qk20yQvkb08VW)d|QjLfa9ed?Q&(zev`=*rQO2$Wj$34IbiuHxaH2geH;6mZx&7cqf^uK)~pi?moScM%X35JS>Iimal4y&JAmZF"
    b"NdMIPhb|#~^1olW^TDG32<akP>*tv@2OO+Wj5l+0(X@%l6#@e_SnWlJmTN>~wQ#JNbfOI`{K#I6WW4|uMn0CLcM`Z)CK+A|#;|;f"
    b"t50rL?(2s3!hA#ozc#+V6jVjS6}uVfbrPcLI4fl|1IX2MY7YI+b6-`96z<4H3N>(a=z4eBks35sK+6SjLx-#;#HQ|PJ%I5k$)ix>"
    b";Ygnv8znJFXVO2V>X|&Ha0O2tD$j+)K9qu+KctHT#tJ}xBVGm!RrJR<&1;YeGC&DXux%c;PYVoKvXHs983|vrc$|uTZw;(xkzqHF"
    b"&iJRv`H4XoDrtWpTm#*Q)ewxHVuc2ak2dSpX+EdT{^OR*M)Ml3h373ody}w1^X-MHfs+fwOG8&S*u<H^8IzH2-8|22AYBiToDU;j"
    b"aQ?X;&_bqFp`)Ost4;vFoxSB}s`irWwoFi<g-!zo^x4)x>W)1_P{MD_!%o|Kw5>~qsx5D5aKh9hWT$y+<%vAllyzocqeH^Rf83*`"
    b"NNC!j<g{l@$x49Vrjy6pxRZ+$(`1_j{H=I^JvE3wBtK{I*J{K!HKOx+IJ5$pIHddNRc@bdX1+N8_FX&GRcRohiI?)`A&K|??v43D"
    b"`z)W)y2#TUaZ`k=a5iTNGnVen)xTP?BG&SUsSHeKoLw?QcT~D-m#%KxlN&-u@p9d)yT4m+5Ib0&v+1(Nh|^=Lg&BF`a;Rj&DcD3o"
    b"d_<kw<aH}Eiy~+(p%v)OBCQ4)%gp&)F|>NPe2owJYFw_^N%`(%Mm~Gh*Ju$p>cyeeVhj5V2!Q8{ZCL>aMGipgLipku(W3|OEya5<"
    b"#6@WjJ#XTuwnn8kQv_60d9a<uOKWnFb~0Mf&ig70aoM+7e2E&Kj?}{u(P<-%W{76KfWCEvlno&}o_K`T#w`!ivw9{y9}A82aLr-*"
    b"Uj_Rtk^4htiPTrxa3wofdwid1`p&Rjs&T*KuHDzEEfx*8k!9Wi<KBUIyv~NG6HxU1Mz8?;6a#*%JnUo)0!XnC#d7HuSdkgnnUng)"
    b"@u&dKlScBAQbPXDQNu_d*S&)Q%l?o>tZf$Q9LOP{>u@7IwZ&j3!qmLw0Kg+NXsYu%CPlmB1GMz%)+d1Ifh()SKB~`c2J;u4Tsd3s"
    b"q^jwhzej3v;oW)%>nnXBhTa!ghaJ)&*1S+;j1A?88<7~)8F@Jv1FMYNg9iX?799lUNBR)I!Du@Qr>&^IB>38h8qnAU?~7%NJUTA;"
    b"@EGg6EJ|1`0BE_Rxc-Qxi`G=lJtSn_ZG1mJ>RKEyE*6c_0T~60E({#D4%bq`I@n5oi6ww2q_z-?Oa{*m%ZHX><ZRZ!fMq{AjMQHP"
    b"_*Vh_isTjg73#ED-pC5b6LjW-3R6(iaQ2%3m+(2H^xw9rV7cjo%!K$vIH;*bzcT26(V6s>vdZX&Ne`jYANdszy(3S>BR5No%#o)j"
    b"x+xtuf}2(}82oXhAGB5wzduJ}wD@-W)|&&A$#^^LWP3MFLq;)gl=_f<@}Qlt1&l|8T%@jm!UKDe0I&&_ET(od9x^ARW5!3#QDatt"
    b"KfzYS!x;7qw2L}97LA9z#jtx9rVF7**=UJ4aDim`G-P^4JyLisu1NX#F636+839^P4zS=6I#nQK?hx*rM~}MIRDzb%AcCz>SOxvi"
    b"mY!|sFN<fF*!)K6N-mJq&GV}fnfQ%tZ{;2##0V~ABcShUz!;=gC44?SVM#2_2_OzEIfSw8Uh&h0fKl;cd!QeJ^1(CUL8ayS!|pdH"
    b"reRY<sK67Ikb2FfbjY$?KNQ}zm@Ju7wU@Qob40@{<l2>GQx4tMfBTW6y2_aCDe0%5m9BPdr?=<0j{o<oTYIi-4bGT#mOi}Yz4!m%"
    b"q#t~KSbM3p`Rf&$mFqTjNB$CCacJJciZxr=NU`8}y@{U_u&mbvYvxt`+-4#Qce#(AaxSehtO(4o{zA|G_U)s7#w^Z7>W7UYe;q<n"
    b"HXhF$24Ubtl4FUgNDMup;<VBTuhSewq7ZGzTg_M;zXo*4BYTMrC#J+nk0ENumK;AS6REKK@%K{Lo%D<;-8&Bp6eV9Ly~0n?HR)05"
    b"hn4*qu_mfS+SL{?s<Be14RTppYP1GP8-F=QXkIZz=@cCDct$J^fIvdZoV|j@U@T?9@vwJ%&O_><C&Yg|(9S+iVGjwR*P&BLf*3V1"
    b"BN8Qddtlj%Nx9Vz$D(4RWA@2H*b#ruyJ1g!JTRWKXhedeS*RQdS0N&#z8%0CA(xuHZnC(SYG+o7HPBTCb5`F;`eNd=(kU=6$=U>A"
    b"tL}$_`AtPWULb~S5FMxW0!EOJDRVg}92bKy6+9`lKv8Pl3*~dzl#ML6`aJR=DKM<o7_oqLQh{~mVZ?&y*CjAlE#Nc@=+~LbpkM(A"
    b"gE>=T=`%J6r4_wkY}~nuB$XY?!o1wb6<q%ZRbt$YFl`CLFv`Lu^q-NjFS;vkR-z}o6Gm<obnvk^kjUkp6;Ed^vIF<e0d_Bh2vF@4"
    b"Ggm}aPbzi5jy;w-aKsI{q%N35KyI{2^ke6o05yV=F#%LK7zx|wYRxY4HA-I_rZWP)l#jDS%Fx-ZUg?0UB$%R8`9t$eDXRPjuHuPJ"
    b"k9~0o_g_C`TI!GYddLaK(?#R%D+mHb3DbwblG|zygsAN$vSFu3AGnNbcdpX!%f7a9*;*DZ3sZf^HDR9Qe8!Z%c=wZpC7$w?q6HF8"
    b"@c46$lN(CSV03Abd&J6N^1d`1>`~e^QC{_gmGonY{L};s-cyjxc#8w^U$JKBdu)~ZBLD}e+B{XRkAFg`DR)IzlCooz>?FybG2+9k"
    b"Os=;~S|^kzHp8!__*V{}jRR}j?Q!zKKjUA7W__t0xjD5N*b^DTuw)vH_HDricOjsZq03?+)rT*O-pg)___v2(eF%ff^n^#XQzq#B"
    b"fb9;@8L<JdD7rz5tU$|IWW>JXdDt}giqQ~P@kozGj0PoLNF$9{{18EwoPm+a$qln+7t!$`1n&1vq3}num`vMMn6}}X+swm8s!9tc"
    b"Lk}Wmr|q&4IS8!qF_tgek(a4ogItNqL&AD0u;CT4)*$p-d{vD9(u$9a&jvnod|f+VT#1g$Cf2_KHw6&iL-<}fuz!!Xk{;RtBA>j="
    b"?3cMruBmf9L_Cdc#65(slfo(Ky{PioZEW#kTpdTDS~$98`IDIKGD%^y4NOvx*6k0IKq<y$2a)(0?8hwKpFV~M?~1Bidgv2z$@ICZ"
    b"bi9@5F1E+hL60nDc|^O@L-spGyg89OYw;taW0z(nx_GSx`S%eS?f|x>@Ck}W64FP}fVzL2FoD4>y39y8yCN47l?3{~r|xFs#0g5C"
    b"5VCWS`X=l4=aN;IJ=E!wd;XU?wO5{Il~)J7Lv^0Q&R6>uTDl#D5odOv!)^2owQu@EcxJ=T-paYWgbAFmh{R7tt{^~sV{9C04`mX~"
    b"+j{%O>*k9Y!pM?JX7_hb*ZrL9DmY}Y|J3)*tHiFuy_M#?i}MPGEMlEmx4{}6pvV*KRfn0N^SxTCzZNQnvnEVPj+8?_6Rjby>g-F;"
    b"qU8oEC2t!A<9OekFrDG8^5>XL!nn@_CVuVB-utr|v+3T3=e$2T^uoe{uaC?)*fDXwn&#u%)ifVrLWHfQAXL`1BF|yiJ_97q#*5ak"
    b"9Pdn!hpgo()1ojJppREvw0;5N1yNz1GJ+FkXBCU(h8Yv$DPo+7BxAWU>(uf)L)IwGhk=EIRrqJPyf{Gjo-Z#J=uGj=|MQfZEP=R!"
    b"33)1cB-9^Zit~o7(PV~m0wR*1&hUni^pSczlP2J#7Tg!W2gsNaU4SsH9p1UG;JwLYX!31)@amcxdhv4Kg2B0l!a#mb)%(9GXtne;"
    b"W(Kw`9d2AO;nnoX5O8<TQW#hUNd@uC+!&&<jew%F=y0*@E91TxDn3Jg>VyfbT&n;pF_Lg*CbI5>`{kdw3a0)l^l9h1YmL1NKl$aq"
    b"cl=^)SJ|@#FC66~hxK;t3(jcG7ptZ%o+@trAJO^84VM<&`@4x##z+F9okYyj0)0@v(^hoXo|8y$>3t!^8HFUPYLB74;XzsC3+Qxe"
    b"e=?Rx189ek+C2}W{iGBQrKvU~kKHU5mN5D;)!Kse8y`oC$g43yQZ>)$e*U86YT0`o$1{%?T*_^9y_-GPcDmYh?7_`77w&GKLj}sd"
    b"=2o<?Y>sF(K4~U-;qdm5RiJh^v=uJeJPX}(^)K+y?h0k<Fo|nEh`hDm)>6Ljr{;wS@BRKOw0_NL;%H}axTW|YO}*DCqxt>rR`#{}"
    b"kVbcGipX8>GfLuIDt3$_>x(~KM>(^p*)&Vco$;KEtBvQW8-d7fBFd(t^u4RK24<5c#uw@6yI0DIp^I6+=5u@tr9dW8@v-^9W!*Q="
    b"y%W}w%$HM^AOooM&+VPW!GRmsJsO{}YXREn&7Xwn#oy8;6Vw`m>!~M)w=g10(~vb%niZ9$-DzvoT?ny4+Tt6)gE)~b&*|5M4CthB"
    b"4=N0hgp*Dl+Bmvl8Q%n#w#6E$`nIfaque49slWKZH!EWea{XL48t7}c?9*Z)D_Nd9>@bM#LT?BrruI0Bp^BR}eCd&A5iR&546Ov3"
    b"PG^if45tCeZpZ+z9!x}XFu)U9SxYXu4ti>sqsbBSb>N>mtuVhD=*+t7k~&HheO@)n5SLdkADd1;5Y&d$GP%1yTLUBKjzO@s&t51R"
    b"&0sD+1&p}Jh1>kxRCq3KsyRmC*ngaC4ZgS$SZ=_BIwwsS-3|-bwuNvM?9V(@-`2_BB9V;TWF+*q=2g+(v>S)6@DAZA>N0m{(edp&"
    b"g<w6s+r&+YX<u2wtQzi{O`I-_5SE*-FWB(g|FPNwyLvNrYNg25$Ojj#_UF*EABws+Pk1>U+Z6r>Wez^P8L&f6*i=6bzG94)AplD="
    b"o->qEq_Zu|QSAdGF}mW0BN(Pf7I0HUIxAB7K;-*lcx&?<)UWwsB&pEV@;oV$Y7{C2zIDh7Q$9o1)gH?Gy`{U&y6f~bcY)Pca(8D("
    b"R@A<z>bY!R$w<$$55jFZuB<s#1BmrUc2?z7g>q&Oj1XU02Fo<-=t8ulKKq_`+xqgkmjNSdml?38N|YIOengc36m#8)xZH<}1X^30"
    b"i&m1<`K#=%E6U_>-U&asg3JE7P5u*9Pv^Th<}8;V1&J1J`K;)@L+8o{eG7_D-<Z7U4Lok!B<pwPz%kQeS9aCODY2^jKHBO(X4{ga"
    b"P=f@=l*D$^#o<z^!6iiqWI9-fr!ZeY$=O6jh24RyeJfXVSqL@pB~5Ey%<sCeEbuD*?OP0Q1neq@y+uWt0n`s>)#c%yDF;gn#kS^-"
    b"<9Bb-)Qml>ftGa5tCj-!ZC>7T-71$wM9{}u8|mTu%YJ^lq%YgrHHqyARkVF+IQuUh;nG5HsUf^c5~un`@JPK7z!)8CWtgTM?Xt^F"
    b"&Bx-gcO-UOm`30IaD^k&m~-Q^TN{6QWGWj<@N4q{u5~R*Yhqe6xhR9-ee;awcSwDMA1Et`ZTE>vyR;zh8`sLbK-<=8Grn?30jAkQ"
    b"*v_nL-dH^JrSsmWwE3ffTjv~~_-W?MXGgrAqKU276GJi^xK?iM1*8~H4Q=z^6)QiniVJK3jkWUr>ia)i!_E5>l1&542Dzdv-Vl2U"
    b"1}b_pi)JLV0Ehl75laZsc_VDMtf5+ex9+=@G{x<(^;Kz_=2Mp|?F+SqRaFiAt|L5cZkx-VaWkS(A5}xi6O&<o;A$-mbStt{1bXI>"
    b"y(`Sz51+P%?bpLcC9xBkAm8ouXae-gaHxIdd2fJYg>&pkXDdb91o}w6(;lPE-MRMO+E+wlM$~1KuTS7XS9t%qMy^2IkQ2?LB0Fxi"
    b")B8-FFLr-llS9vr73iX?ej*y19j`wv78ag4|BvF~Oz-=S-c^~*`dODEt3=KaFtz|IXqN?A0pD&m3}j*Fl~OS`^$)FJw<=|J$2jg-"
    b"5uWyE#{PAFU@yxPEYfAB>9$1yE0WzYT#4%41W6j-IqMobHRv|49kKk0ds$a&iM3cFEpi)!zS@I}yJfw@TjI9-#N=5Muy4y%57QvW"
    b"L?V?%eMvRr5yflO;~9H4JomT=-$EU8hb*Q}$y(AZxXjCpmRRdhyO9yOm&3-};@fHWRp=)V?u#LQK3qm>3&}Dn>&pz$Ig9+n5v#wn"
    b"U~bm6b((f}@U_>w0`_WquElBXCxUm~+(?t7*vro!;tY(3z@2LZL*Jl15Mw&+{EL7@=3W?YOBkiFQ_^Xremu{UpcO#ar@8AeAzX$F"
    b"U|M_}_wJb^zgy4ndHa65K@yBd1iC42HpRQl^R7<|8r>pMElr)}&J?fg+4S?g1?13mPwp25AO51gZ||*z)!+2)E8w5jeNd8VocVUc"
    b"bAgD1+>rUl*5-LEd;k4apEa(!xnBEG_E08kCL^!Tdb_!9BSl8$M>!}F$&#lOw_JxJ+*V%$)52ICFXXS7cK5`0ecFF$xh{(@Onbgo"
    b"hO^G<)SR(5e8zS4hwgS6*;7vHvbN~%-ud!=BDn$8cpTfpl^n3tP;0I4@Q!)EY;qi}{{!tgyXE+`66(mYOmU`RZS9mM&jTGgPB*S3"
    b"1WYs-l?o@)NUdluV1hcPa&h$Y+$LTpYBeG^{~%99YeUf8#ZR}=T|T?C3~5=UXilnlRI+(;j78Vz?4-zrnyMYrN11PAHVw6(uv{u-"
    b"cy85u_JcgPmnj|khxZTnB47N#2uHG_afG;2faqWjqFwh>>GA;yh!6qDpd~eixkNW-F)hrw_l{;wrnKV2Y5r_!OYcv~UQ3{La@~x3"
    b"{>if!A$r=C5oo!AhfPy~PW>0OqWf5REW1MP`Y19i96{vJT;;SxXE0*l`#kr|37X00EQ{RF`#h^w14duB-H|EMzi$t{_!W;X_`(-<"
    b"a>z=ErF!O7B66=Eqg4@iXi1<aao`KYWf9`zg3slCiZcCBh*(o8HTFo$jl>(TTU;ils@jrgd_|}~yt}C4);>$XiHtf(F>ars>3T<l"
    b"T%E3g%`v+qwpqkC3!nf8qIiXJW=5TykTQ@A31jr1KwAX*r~p0q0LeSg0h6B&+^@k?DUb+I(XJf^21?kaaHn46S6-#rlXQ1?=kYT%"
    b"yTwD@q$_xO=u^k!+4Sv?XfxSqOKP!&*p*Mk^7VR>V2AK|p=BR%fypa`4tYJfU36iDE}BK}k!WfKZNB9;zZZI1w42v(&v@5=w~`Uw"
    b"WbP9!Qx=r{>u(R<KmVQf_n&V5UE`%1<AC<(j(|CboEN!Wa$(VZ@ygp8E8X5s@vm`6r@q{0Tk|3P1yyEaTJvwM&+l`Zo61fxNp@=^"
    b"Y{vHh#_WXI9aW!L!xxAuTKaTH5lIu>>v2iFT^it|cQ>=o(Ci(wONG?8=;u1NtkJyi>!#gggK)F?K<|E#2+w$TKYdZ)HVDTK3N0I="
    b"bYpZ{Q};K=x=a5pmn-R~rxErJ(H%s_ML!1sp@dv{3C9$#SOl3P(=*ySwUNMpq%+R2P0Q&lx=@8&eQATo5G&W?xV`=$PenWNR209p"
    b"DHn&U+rA6$$78Nw3ZFVpLq(m1UKbon+<uCPUc<v|oul)vIFA4!BhYTyLBc11)zRv!Ki2q*^Y1O(_tGb=yaFYNBtt`e1IMi;qxN@q"
    b"zWJZvbu$joRBhW$Oe@!TY*p3YJAdJIy++b=r?=iA(4SjE_2_HIjy3uY9N)3{@b={w|Ew#Yw)IT10Sf!TlpxD@&w=$+BwOkzWw&YH"
    b"KgCg5Src0lstKtGhHL!B`S-L`zvYD-q(yc-*y;K=z7j1z;~%ai;TB@HZY`<Gf$V8v%!TN4ABheEAaM0_JcZ(6vm6NmYYd%4V+%Zh"
    b">-WerIc=yqdqFf=XP$n#PJ3bHzf6vV)(r2+|EEdGm*>#uTd1l{Mr4LBBulKn+MBO)6^I@@L>ouHBB8A+JSCG5Udvq3lY4JyS<@cG"
    b"mwR%rOFcg?T&ksdkUh!a>PL)lr~Ani*|=lmoB6nUZn-;W%YS}izxV0;^NoIMePl$(u(8u7-@5NQLU(<8=ZjU;mm#Z<E>`jNlI~jX"
    b"0XP9|exNpwgicCo5v><IM;X}{MLt64Rq*S}spwoh$QEPRwaaXSY@FHuK_A79#92P=pXbydiY^TAF!+w+QM9z)yW^)lA!J8Q4!9}5"
    b"JAcF6<kAq1LDwj$3IZRP{cfr+v<%PI#p!3d7#VM(hZ@#i3*$7;PV{&1bJ5ndV$3@jCk=;xD)PC0h$b3Z<xv^=t4n{1#VaYh@$B_*"
    b"#Jq3Xeog7|oaoiu#q`lLHIxA3$;>~It@#$Ua+YBzVZ(RgdK*BP&>8T|wHi??kHaezC&|`ue46hp#-`K#4<awIE1zG|FUloD*6*%5"
    b"DWP@w;iAD_nri2$JMA`fjZ{2p^fQuo!;1NfSU!AVmpMS+A>NzvN}lxLo3}sxzrViz>2(1eeB;+_m_!d7<}#Q-5f<Y_9Jv!Nl8w%e"
    b"1-lAND}(rrCDKVTbWylPA9X_W+b&Ojp97|+M@y{8$P3cc)h-GzDO)zz{LiF6S47Pd*`<0r9?f9y7<6Ow0rZ;8>YRl-7^Q`LCxcJR"
    b"VvDh85NR7u5g4FOp#>L5|C3iPM{e*Pw5;G#L$nxjAN>jqQg}ij)A8Xdq|Y4Tk~?qRWGvp?qgR}o@CizA4lTlP6Wxt?s#fK+R6K{&"
    b"Exr@(ir{E?rP)gtVuH5L#vOs-lIB=kMLD6?D^O_;7+JAkWHtW#&ij_Hly)wCbPS9RN`BykX)I5;jdZ~#pk+XHGahB_$E553EG;Z8"
    b"=LjiW+%O7`ITi6*2_nLH?0A=!iuoAdPyNsgc|V^$BBy?}HMeV(3B$U0K1iKOh7r^&1R2*T7um3ITs&ce-I&4fNZX;^AQ-XI7BDvO"
    b"HE@!Glj+6h8L5=h1Nxi^N%nbyZjh%Tw`%%=3J6ORpMg)wz?5n5YG>%&=!uHtzBpuB;Py*>gqM5g4Atl>n`8j+t?-O!L2%FffI2rt"
    b"W=MQ=a?ZlsH|pdSBCfQ_E{a@8uOe*#O3F<avP=lMC1bFI7(`m5_h+A%v<mB_dX8!kn|tl-E!y5tq!$m4e7Kk4T={QuIl;;m7i(;1"
    b"2&spk8a?0C+euV+XvA|iF*JwlSOcN!&SiC((jY#|iQ_O<JV}F(Mj19j=|XE17=X?+aAcK097T$A=E1C%28`}hRdua0fl(nbMWAAw"
    b"0J_L;WMv9Uc{D<OG)r=}JTPDh-~!MC?Lb`U{qc?X*Q~pZRg_3DR$gi>ScdGx_tq`G`Z{8uhE?w8=ef**foDW}?2eIr?wgr9d!gW5"
    b"wH9#tDRp2sUT*1wbTcDlmAS>&nZO|$Ej1$#$@V0(6<l=<6jQQi2<96n`v-#I3G<Ok3Q@M;(%;iI@U>VB$sdNgS(r-ERZ`=Dzv!76"
    b"zRQSSLQhv^vycVs%o>uhTKH-5R+0Rghcuv1OtE$0x$}Qe0$W*<SZR9%iat&<0@ZYCQ~<>wE)bx+l|dx|cWzBu!}Iu!ppV%0F;V#+"
    b"W6pIzmY!PG(sbp^R2!&OPtYl!pt(;4>jJ<LOtp%_P;64lUpsE)M;akNgox~NRuUxC=rK?MnV{k{f*!{R0t>R_E<M91-`2n&WeB%L"
    b"Vyh^9P-197bo8V$yc0~Oyc2rSoga{Q0<Se77fFJa9FK0&7u6L>mUMCj2S}L5**5vrrHI#S%44_7{rUOtsR$VH`Cj7;fE+yy<p<89"
    b"9anVX^JNcctuf3KgVQkQ!uiQv?HU=a29}LUNTrA7n=+%Q+Uv5i)K;ZI+bJ(^?7b$Hy<2`6PuufzD@aUWA99wMGU+@Q>(s*fUPVST"
    b"iaDgpaU|sxrc?xB8g9s=<=ps!K%S8WH?+haB|c;g8c{T8>O?!`ks*;_#Tu&ZYO@GUOV@-}Y7U3Q$I4G}jr~U@lvpYyOt`=56}M>X"
    b"6Bg|_qej!_@%Yp!Fe_+Hq)f?dRx64%Pp&W+b`&*XS@mlVH3Z1emZiwlfR)ZY;e??Q{()sNVg+ne`!dg$U`*8UHDAAkHp=R&T-vCS"
    b"KKg!d=T=>WzkYRHblXWob@R#!T!P~K<(?scU1!l#&8}sH^VUJya(OS+*NL9l+@}Sb`z#g|QEaLB6ibB~RO+Z@t0<k+>*EKn4yXs<"
    b"UkLv?mNHwx{POOYbHalz+TAZ>X_O8l`V4dy={U<}EIazM0bz}CoHJCRQ`eE}hafdpa;x<%eA!hs9us;X&DCd*BjVUjFOE9FKk;MH"
    b"BRE;o2=iX*Dz!H^NMUAgacv1$bJfkaf%rAygV*G7JKnbMWP@_(Ln{!!Lle0Gr9X>2nrJ7X8~DW{dU1p<7VaWuK^u)elN*yqN;--X"
    b"$j$OzAUl4tJR^a@1~oep&dZKaH6Bfvd-^Ha-Bq#)Jo1~eDbwfIUa)rn-P$wAr;<C*fr7dsx5F;8&z|qwKwYM%c~8pRmcad&L!}Y4"
    b")qzgRd%zOYLJ&9%v&-cHo{-y{m_SxXPjns0*T}RXW5(5pAxO_+YCDFxXGCs3Qz@-8J_tJtk@32JZv*yXEaDD*IzKa!2o@qvcH<_n"
    b"W<{r+X)%D`YqT}-`m?kRnIi!w6`4%+Y4iJB8G~GsP#{#7F#;Li7!B<s0HbBcf(9MNN#vkNS1}Z$Z!<ev3q4`p=aOsYQkpU_pG8t@"
    b"BgaFuQv4mWPzxA}et;#^=KyUMCXue}hcFRrfgZOYMHe`~0yZ==Kj4BS6IOk>x++Qb_M+tgrxdlbS4%X2qkXJmd94&~EWll<<}fXf"
    b"7Mi9cvKiHu%8o>&u(t4X3~3Uf^Dj8vh&67}p<B*9!AeG$EA?eiRnB|Hs~Mzi8EJ36l=l<yL}p+IW2zmRqm=^mD!<*9@copcCwAUM"
    b"HaW>LGA9yw=ci(e8JBWAIMr#ZqC1F2&52B+ZsQ1XQEcky7a9@q>7rEsRZgSh*mpmZP7#{GS>njX{QXNh`pS`^Xbt2BMMMoVix>V{"
    b"%Iho&I3}Y*8=QrxPT4vbPNKMQ5lYBy=tBaPKcvX)bFCr)*xQlb>B189X4mac=_szz>TtdTa&cz<pPc&F=-XkZ+2=w}W4`P%dp#O|"
    b"$%+7N)8Qj}q+X3YtjrXI6qkev<Wy^0ooteFMEB7^L8%?y`${oY*=3gN0F7dlX%>cxB~X0iQ3&W~%XRb=*_7zEh;Bp>Xv+<GbcUZp"
    b"OfrASEfMm4N-bZx6;(9|IJ&^BXKKx|6}iTNn+8M6vjWo)WBBP3F_0w_t*-MsOi4Dm{w#ns-S+3qpQ5e7csa?67tb(=ASWJ{XlHpm"
    b"rAGWM+lwx4?BKc0BBwFU559fu{+zA6&K5Wwndj~b&SB2FYkC{=+X-_&O$1l9`1_d|ziJ)X(9ZXppMIMfc4lO`IZ?}G))f}HDn|%+"
    b")M_`!oS9<D{Gi*ca~+kTu5}(6z}hz2w8O__myMYW5f?Cw3E3(i96k~FSj4W>hRXk1#s?I^d+xhYr~KH+SS^AAmSV3kzyr4J>RRjh"
    b"<EEFUKGixxKv)uUYzx24Hf@)*+!<)q{A$NP4xgXPB!zUDk*P>lNJSsqEVl^zsew1Ctyk65kQz>Ci$w03T~T_U;CTNEBCunuxS7?>"
    b"+cKS15}-I;F3gE^xo<O7fA5_05na6_?^&PC_TF@=r8eW~Lvaumj9YVuU?O=E^BhUP5I&xJs%8HNoEgb_Zz)ygIXX;lojZ}cBV)-p"
    b"WvYZqvoG}GMr+l!;+&}|I)(=*i>hdYNYB#ceg)D^yNj>VhdmB$qK=@#1X~fT@f_U4dm84@!CtOjf{_{y0Z<WbV(GiFsc8pohs(-P"
    b"HPCX4$aPolYZ2OlDDcaWinxhud=d_t8EH+3OU9g0mS4DPS;dJfj)T3+t&2Nvkma+Y&DJ4e0d;9rWE<7i4{U?3vL&6s(21h^c5Rhu"
    b"f!*AN=WP)U4kYtEl)r{)sg&(y#^F+HYv)d6RGBHqgtIm1A^@o?<^a0|$}EtkqA4C};Trj|8D0*@XyxJ4h^=t%9eU+5<#8yWq~^gK"
    b"s@HCa(b5bT)Uri98SSlwVmZZ}r}zsn+hQ6#j<qRNj5ahtXne>J$(GL5SiJUPVsB8Fl?+=T2TjpB5!bl>yNP$2(N@$x^T*K4#iD~j"
    b"+NhJaMzli$y{Ffq84B$IDWJ7_-Oq|9o5)$)WacV`lfc5YV$yi0msF-3=PoQd0aLgEv2m7D(%G2~XCd#RblMZVOSRMK2KDQVvN2kw"
    b"ckaZoZlw5gqSltm`IHXI_Ru*nf+Oo9V<EMSSZ*=4N&SjCKu3lv$>=FzrVxDvYOELwMs&5VER|x2xbVpueds)R`F#7&2P$?KXniMg"
    b"!`@#7U!*E%!|=v8sGAoKak*Yfx9inU&wYo^qwZ_&?5($0qrZ~e_`7oEr?Z<zS{E^2Jav@fGJTE38E>E2*;rC%zY#vLFlI(i&>bkH"
    b"$i0A9+&N*K&BWRT#5NXuNTR_WBDH{&?uahb9&RZ>V(tT)7>2Y8<)sZuZ8#>hH3a3ygqB(J03Qb<5SGZ0wMxtQYp9;n)(_}narE{E"
    b"`-!E>*_~=CggYX`wcnC$m;C5WP3Dr4plD?HGE2W*Bbr!#gBk3Wng+gP6`)b}H})chXKV=2jrY-G?4^3O46o2T+E9hw`I;08*)ri_"
    b")I{L3b-=t{*pI_d8y--OkwSOFc9RS{i;1W_t$5swHxIch_h49@_MS*6G9O(~)dE1(@N;T%ak2U!dQpa)MVE<Kd^Fsd+<3RnUQD8s"
    b"{m_*Ucx(k#?lV2F*?io{XLbu2l6IDE+Tqv4Xsc*{-{~qsT5C2oC{{Yy-vKS|+3hHfg6+_tG%vVE(e!9>7Y{kBo1>360|fdl0c@i1"
    b"#ESc_29j`h6s`8t%>U`vUOldfAwHlZgMN$Cog-#u+s|L9DfzaYTJ6?ME@`=S?$e6g&J%BResQVh58;c}2wl$`rjd+wFvK9|Z4Uha"
    b"F`|DgcUL!+Nj4opZ-5wt!5HP5rJSXw4VD(R7m}g7J~<v@T;Zdo&P!HbZeGNB`%@rX;={se-5eEYTi~<I5{Il?Ye&ef!Fl$(t=FG*"
    b"y67A?^2xF~|L5JXTN7Dsg;Y$drAM+pa9Yqq1r|_eFfJrt!^${e0ipr34aF~*7|#{Of6o3Q-qXa&QpWFU=!IuP8mC#X>q!sNI1Qu&"
    b"Taay5w2&xJ$K7E%GjakCM519`P+R1D--Lw@x<c5PBetTeRrAMI`+@x|eUqunc+dEn)DRu^HL!VV9Uk+1Q$^`mU40HYy0jIX37~-n"
    b"z6u1`8k*%7utLaMfH=FRAxa-AAoBc9<|>`PlFkdvX2g(f+l)N?bqjI9EiMF3xrJ6<183vqa`_6heq?d7`{|)8jzXYLZH3BE^^Ie)"
    b"sYZP+%UA&8N+S>Nl>fDXca7hAC*Q}e7<ZT>4Ie=XcZI;s@AV+|c~?Xl(V^15Lw+t;F{UoWO8CuK{d;4H7&0jHoOCL*8Xr!_XC-hZ"
    b"_=agJiIOqy04If>A~IAg*CsN#B#y!8O0N-~pkhZlG)moWxg~NDt`<=elyE}B=*(4#Q)av&zp2~%g8azg@f!qnQ=foH9IAbbH#CbF"
    b"5+Msp@lG3<56F<3DL2^^`)jZ-86tcRfWzuR9EhZnB2km{k3EAN7^yFV!3U9Q3wiihx4p3EwA5d!flqQ%z)7uuDWT3XNjz+cx{;J_"
    b"h?ZiSz?wOr`bxdnWru4{Ws;WCdPlaPVEw#N7JzJTt{IdTOy$ZGL4Yy-ncEI{4A32EZ1B1a;?2h1y|@=LxAFe@rWWHYQAhb^uJBbF"
    b"{9Z;wyyion`8#A!=IQ8J;#+KWr9pho=5sdiOAJV>lp*_Ruin3(T7#?k`YNe~h+V2E-o>232|-@VVz;BAw>BT24a>h^!}_>kA<X|6"
    b")n7S=v4Sj9<zK@|xkyFrr0g^v>5kQ*Z?E!UFY&zmVSkOXk!nhh^1G=2w@tjVm`a$uG6g1kWC>?Eg#+#J(i<uK=nmLX7}MOVa_E*R"
    b"%|Y9Z=;znk--kUIy(TmjBmxL!#8`|Vp9c^Mpr62oa#O^C$-tNBpG>P1Be7I<+qqy^5l>UlMGhq})3TL59pJE)&V90=)*)I#Y76Z="
    b"qK#T)2EY(TWXkm7hf3J2GniiGfU0@rWOw(zk8L<TBj_Q<rpuGcYHnX8DBWK42-SY1I0!HR0($1T8ZZDBf)$HvUSu7y_s2WO1c?%A"
    b"5f~=Xxym43aW95OqYFd=0yfAveqH9rQtI>E!h{@@w~bL)K;2P`Dln2*Bh|uELnewCz_@GR86jyT#w|sHkzE30aVpl0`WIgQi&0I7"
    b"U$@G;9dOFZ6fv(%JD}X*nsh_?_{L=tBdWk964C;vT<CLCkhL2=k%^2K^oC?C5w}LyXd&$nmV`#YqM_Bx(JH5-)hio|OmtW!Oj6-S"
    b"+3<-Clcj<t@;%lUTy9SrEW&qsf$!2?ETF&h(KCkAz8e<+OVkbCo3Q!gg5e4DMUvg=z?e(ONPmWjg5jc3`C8`jB)(43*{O`51h0x#"
    b"gAFM-k}xu)IQd8tMF8rR%}N>uJ%h}}gd!8cM5i;*4h59C8`k@yx<z|JV@j(#>FeJgRf*AviP5NT-CmYIZ^cxD%oD56Sd7&U{#Pv%"
    b"K*j~401jD&);8i`Zz*ds4h;f5-tNg=Tvo(HLJI;#NP`ylIH*hg3w(Ae_@PAWvven4742KL6%F4mUo3`h-P%s|aF(dy#g&JphSRfF"
    b"i>tcUYkuB4vc9e0$c0A1PQ62aw@UjyUe9FT0BEF$cJcNdgx?LzcDS)!V+R;D%uJtrHh?F|(0c@rzIPL%s0PuY3R%?!8jlP@);J7@"
    b"Pi+|XspsfTGNF>`bj&~*d<$C_UinQ(A&*F+-fzqn-qgrjs*HFdh#y6>8dZkgt1xsdO;aZ6W~{#ml_OH6l{{$%zv-oy%j3`lt&LQS"
    b"LH3HG!Wu>ejSZwjUc$AoL+;bn$P<8MBFEMrj0@|gAygBle}%-T*Iuk7G~}mcEVEtM_606jiU}LtZazK^{G5cksG8I+WO)NYK1r#D"
    b"#rVwr<c`OagPoL*?&BUE?HSMU9iuH?l$EVYz9fCuipe(|$|~UUNTizHviK(Fg*}-_H7%xZjBSxTnV$TyH%DPJBtY;}X&E)wq^LM#"
    b"Q#{emj1r~~ZwXIQ8EFiOtR+rm9>r*r<|sy+%B!PH*Dc9Vv$&|gV!tN}^x4BV^vZe(QGtVMyD$^P0tkfpufJzOVgXXor2zVd=p08r"
    b"K~<jGpdq**Ai&E@(VJxjuOsfs+p|&yR`4c}4n|v^if<3LyJ~Qxqz{~m^gzM^txpzWGVp*XV-MKT#WhGFBX&mns&h-j=pu3pDB9+2"
    b"^4H-3IspGwkKS}%keyHY)`mbCE~qe06BgQ{_*9?Bhx=>M&(g%USvfhZV97^HSy>ySpRzVCeQYEdnTQ=K5u=k&w&fJlz^s_HTHBNP"
    b"9Z9>Efuk*>9U;Zq@&OVS0EGdOV5mf&dlu-%Qq8W=ULH>Y6)!sP16264WsdN&w<@Cawa>QaM322Hx-(XmAZI~OI@mX|mx`gg_4M<)"
    b"-TR`RslHxqWFb=cR-Zlh1HbCjIDCqbJ2Y}jexwbPzu?AT+=p5$f0LI=a>-#jL~`RObAu{pfsJ|<QLbRjisczmPUWyM)HSwoor;>0"
    b"17D;nwGoH)KJH9Nl~WzKb%z61)5uPnQTiPafE3;f;qL@eH)rv?APzwQfTShtMz>oE*J+_5+<b8pwn0u)a;)En(*r%AKd@o#PE8&t"
    b"<n!aIfwAnJhx6T|I4(sOrs&j7>Sr323TIinJetw|3Kf!MXGPQ}=?NurIf9zY886DuS(F%o?3sf+g>yjHBUO>z?o<K?yi0?v%tHX-"
    b"u+1D9co+Etq}CR>-q=D@^^oC1Z;EAavKO1DKBb4A@Op~zy{xZ0sIJpibg#}0h1Y254pG6EG<Nsf%eZ%Yv#ASy>k;&Iw7v~&cSuI;"
    b"YY5Z?JGEbYN>e6!b8lWo$4%zy!h@!L?C<O>X{lL{1O#`x{r~Un>z|vt^1DgdY&UiqTT5&p1?mW_Ovvg=v6UvEveG3oMp9^Ix<WX?"
    b"E&{}r<SDcucJo6!Htdqdwr&I{#SP+yWSR|*f^m>so}1t&*Oq(*<QWkROZ1c%t=3jbHr-|VFZ6uRIrr+tvT=61JHvR4Elc;D@B7>5"
    b"dpz`RYnt(Vadw!W-20@|k!$NN3@y2u7td>-@{hc<_045xq`$5oHS>w5&0{}dIVRV+``%gZVBF4M`lSB|mm6WA-Z%k+gzWhx)D0N<"
    b"WbWKb8GE*rvZu14uq+ru)EKAK@DJ08h1!fj8Klggo|E{%&ZZuyvZta%kwiW~PbkzuE(TWHS+YacEXU;Gl{2^Cfe{fg?|U$EEjA0Q"
    b"xoJdJqNDM!9+v6ucESuVcSXiAGwkJ_z(P~bo?hx<A`S_66((t{e;XTn^5RGw;DasD8Cf3zwHtpncKOx>Y_GU{aZeIm#rdhdZJPao"
    b"fMLWQs?(i5f(*8uu&ROP7&zVV91QEGnsEhjFhMgaWO1`f6i|@5lqkSyrO(b=$B2rdeN3easCtU5Xvn=(F~#1oK&*kZz~7+XUXcRr"
    b"aUXt95Q`e3F;gPVhR8Q8NCFb*!t|j*bh7RTYLIfT9Gzu}jZo|(pAy;8^fvw!FMY`Oebn1XP(N{9W(e<IS$v`uxS$;tE+DlFF*lh1"
    b"aF3&0E6pE_c<D9K<OYSRri_7E9YdKH@uP|$SP6!D(J<tJFFFCB7;w=Uear6@Ak4ZfqvEKqv;o0{I_*>gaLIsWtlJ0(4+EB8e@ACR"
    b"f-qodhtlUa5@)6zEl%6Qv!cJR*{M?O{5@>jT#=kXq3o<noii@1VtyX1jlT6i=&yojfX7p-M}Kt3Y%Z6g+U2Aa6`mB4aw1MM|E(|0"
    b"qsYozmXt`5^0EqKQE4_7-e-zh<5-8)hNUDyayWt|L$VobAcYOtjKePw3lrAcXex<uRAeU-igOUB9wCj(B<^U2`y&@Hs_7ZNgz4#("
    b"%_^`Yyov&8w9)PqhI%xmrQI?=nhKgu8<;QBGAVk01t^4e3~g8^^U%^Rx!O#SmLkY+?Lae#$}OoO>pdj7$m?(y7*V4|j)x~Q&TR_&"
    b"jeNqMx?$0ZJ$>=U+?$rHyZ%H*&z}K$^D$=A#ozFpAvrSB&ozhQhSbFx`Mw>U1e=QH&<K;eNNcAlCA)&%WC!8PFy%{RkqM1!6H$Xg"
    b"+HaR#*{+Vl7i;s~AK9owIV&@%sCj;Zu<la6xY)~stezE&OP3|RgH0>ma{@Y0K;9wt?;-MD>U>khl~NQ}QR+pj;(}ZAuEG@6qqXuN"
    b")}!}l`nKXvao21RP60^e;ITB&a9Zwq+;#&O0X({W7aJ?AunOdabASfrnE2Yf^q3{=RwgoY{wvJ{s!sW}5_gXr1bq;VCC~@`wk#9U"
    b"^icQ?1IR#=(CWm;`-bX|^n93G|GN9^t+#%icv2uZ8Ke^&+WDA0v3vKAKV`lZu>8V1I<CK$VEAReTG?Gde=Z?=kJ$e7IxT0_e#*)Z"
    b"+qO56R=}t@+(h~%HLnLoZwuR)9bdao#eUkK@b+(GmUf@g$9M1vuWqFIrt$vfNxw!mo|Afdp1Yx!#~Wqtpwxrh9m8=;dH$C4?G>C*"
    b"yTLL7<BeGE5Xmv}LqTF_+h`2gTsPpJqs!GIZuqoO(MLa?9NL0qzn_3bY+qGAOgW63Z3<4rl<^$^b|3U$P2E<H{6C2HT~^ttc?O9&"
    b"?gU`BA`yNhyeqO2>DDGq@U2t!0BhQ30YFVI$8d$I)0Pyl<2lJyND2Tuy?tV~Iq>5>b_Gf7l{mw5p4t>QEQ^PvF2^qd>aLw#<AgQ2"
    b"-6?Jqs#n6m1gC+PqQyMEkT%)VPMPT~3wVCG7a71)v845J?0Xc}AEX;`>fTk=k_ClzGU9I)^+wQ#;d6BWV<tSF2S>sI`$vGWuB<>W"
    b"@NdT7tJ}6TN&t%W7;(mgb+M_9@T<l5h8Z&<T--!dK!mnQDy<?4MWQA3oH6<O$w3eyO%T|cHHi&5SqM1Iw;KL-qoh9}+fu@RbZ|dt"
    b"^EmSMKl_3?81FL3I{){*r!#I=8|aso`jILdhSkw-lUFn8X1{P+-uDffxOV9^R(9SR7V02LwojK?cSjP~7QtddkqgfzU917VZ#Vf_"
    b"3Cetc{ti*9pX&Jv{!#AG`M~X!Fmj{_{KpFXX{C)+T-goSl|@vpXYd*<-V&d(QNWXysyW^gUx9nB==7HO$=g@)<xh?qG79$-%3Eb-"
    b"k*0b{#!b<A74#J-#xn$^PB<$;ffXKDCY$D6u$(&u;3s(9BSw-Vi*y024x+^Z^wwk7M9We5c3FYme-Aq@S+20%ix?QB48=lKs~r!f"
    b"ONsj>2P$r?z34w<S0A2aHH}_ONdMrzFnVOg%w%1vE5>%?*d&be%j6rV^P)o`bI*<Lb+P#Y3zpe$2#{=;s}1AJ2?{8Fd;6EP(nicx"
    b"VXx7gCrVs@uf!M_6vwMb*78#i7Ill4F4z1>nU6eAdy{P=KB{5*V5fm5#ntZT4qf2%H-ScmcaaOhIZ~W%KWD(tkelEPM<Lm=9{?}V"
    b"4;iGZe=FfpOG&Ijq`CU<$R=467mz)Jb(@rP#86xeP9nS55Xv+JWzi1cz>uFK2Fw~1XKsnKo8JUUyV@*#Z_O(8MGX7E$j2>m0ET~K"
    b"XB=?z@LNV%?b$4g4#d^*J`7sdr{2TBx}W_j<{MsAF{KQe&$--|h+4vNrcZ#Ln`{@8^L&@o3d`D+oZeg?6zvK<Vn?dWk=n;@zhA?T"
    b"vB3`tD~h-*@D*SRqSmomlYd|Q&~3?ASb^lvV@RGfBfXLgSW|(1Z80EF(ai*BH#nFk(VD_dXIf!x_<{wuaayuH1~t-!^^(x5qUOir"
    b"^sj5ur!7ruw_x$JyxsuBgD2(;L6J=kLQhSyRhboTuqlr~l`Mg^L60!$W3@dfc3%q1aTqqS<lqNyhtBD3vEXZi++RL%6$yi7wByv%"
    b"OMGcB^k6idY?qFpo9isXUKFp`j*f&w1@Lv&vU1ddYuqoUd(e^Cph)DJ_8e&48nTlwxvd}*#7*o?7)tb$N#Fx}Kmnrz^t4NZtky$x"
    b"n>EeVV;D_C*#4c=+YQj$wk?|SeE+83k`+S%d;R_)B+dKUxL{zYfM*OBmm;nWsx&~X9=b^Khvn*2ogQ%)XvZRQ0N{<-;MoG5B^8)B"
    b"^(HN!bkq4%ZI$Q`6B~m~0awGjA-2%H>>4GjF`GO~Wxv_fWeCTYr-u5Ppf9tAk6j6i^=Y~u9nVwtM9yLghZWxuc5QNt=lDF~*tnwL"
    b"u2e1TQ&BXex(s=&_5RjDqt96L78x&vrAx)dii`uDrPY>K+*PImm5P`OE3B*sQvJyQQmNKaKY$s-+Ln+7-37+^pU$GYc()CPFF^x7"
    b"0u7g^S<Dda#Pc%|8gLeqM-6#PK#{r5MbUWW1)N;p{T$Kon>bDK-A9l$->_8!V_42jCVcH#Zq0Hp`bp$T^s+->dBGMNHBi?w7Nokz"
    b"<WEDB4K01b%(%GsT`?pLZk7aHqI1t*8$(~henNI%V>`^mH?qNN_<8lV+3A)Rh4O;s*#L>tF}4e5Jt!7qd2O`>NcnFKs<}(Pq9kO1"
    b"8F5C_%hJqfl{T`)v-8LFnVt>I_wglt4+_~`!1gIXJVd-RvlmH3z$|weZVftu)N)x<o>P-bdtZhiq@kNJ;=Ao~l%zITMc!3O$4FXH"
    b"XSW#z7BaW5puL?OnC|wl^^<S$Vx7Dr|KU#k+au#sYsbHW&oMLwejuMK^xd#L{fb5&Zyx_jj|dx1T|$Co3uxp=bDsw=ybp>J;^_5o"
    b"2uWx@8eeaq!qB%`Ky1eXSPX}(bbAvwdg=5dSwCQFpN-<lcRw5NT|Boqm*?CtJ=E>yWHXCp%on-Ts>FK~i{6|7U<eKL+<SRED$U1x"
    b"@lV{hM;M;yoTOdpH{2Ww_=vEE0?ZF(SfJalWUz}-qO9LhG3-}-(pjY%nn%aZxbg-VB8Ol%C}0YWe1%(@QaTsV6-}08m`j0$Rq%Vl"
    b"DFofPB|uYfh}Tp_tEi8`JHusHTR){lz8y9Sl<e)piclB6rh2{xwO9qfy%2vWO`%vlNdkGo!U%i!68YiA&_!BPE=(RKYCCetiPg4|"
    b"K*^x@Ig#OR<Mu~0guDPc&_9=C)XdEpCEGSCmI0uM8q<|u<~@j&_zOFGM@RNRVLj&UKl={AVgM=;?EAIF8SJD0y(yMbf}tmlF(<&g"
    b"0s<oGf=^L+0^I@i<0W31O>ix!>#9aY7%Dpu)cr&&A!ks8P6(XWFoZ9nA2Ns-Ne{r!<S?J}nQO!GjmX;!j_B<-&$LbDMlP&xnQnN="
    b"9vX?dwNni(L%+Ube_l55+w(vEdfiXQ)+{x9>%TD${Jh)z%#>zBBR_bfFQ!lRA=l>7rFkFTcVRSRhme=*c&z(t!&B?i1RTQqN|*rF"
    b"^l0QA4q9k&!-+wyp|20|v#2!Sd`~$vPvIqG*R*MEyV6;*F-;RRC32!>ZF=WhvZCa3o3PE)<vq8Pgi}2;193KlZ|vO>=I96$7JCDo"
    b"2Ht~guVEx&4|*Ku>ugE%U(Vk2$@(;YtK?=rOwF&E_(<h_Y1MR7o2r}eAE<?(VjD$O<}6u{lveuPs93uS__3DCj0Q9T(=WB|j~jT%"
    b"3f~xr!(Lg3EI#rc(iRQ2lt*XsJV6?5RtM^Nco<|J>cc~J?5{kY-+CxNdmV^aT5V9H;?6RN01D3s66OLqr}cAz?%<WFWvvK@YpayI"
    b"jfzEUuqmJ*$fr^&+j095O2=lvjKOq_eM-VE3gVs$l=)BztoU-u9q$)QkM)3MN9EGlxu}{>@vGqgVxN)~ejfUjEQ!Ehix}_8LA<;g"
    b"hX*%3R4dYT5`u*yjF9l4>v3GFox>eiAiGp48x_+VYR)s(JHHN^%i31Ct9kkop_Gy?vvUircooI`uoA5_DhUAtPZtom2<IX*eO)DS"
    b"a^V?rZ`B0OLQTtD?HW~EK&bCl==)%XaJuxlAxE|_I3EiRA?oYG4Xa5q&m@M(rVA~Bo)HwMAGif*N+5VLbL}MxP==H#D}r#G@4&3v"
    b"W!Qk;+(WYcls(YRWlH*8Qi_ryH>xsB$DICGSu~PTh>!ogf+r2?S3;#^U^ZhL)R`3cEz!031t}Q(0L~AJYE}%2Tqz}oKZlf821|2E"
    b"O;~JHTB#oojVYq7B1wtOzf#vXl;;E%$RH136U6Zva?p4$(v?`m6_?PolD=5G>YIf%s;WBCtT==H#dCYqb6cyesd7|<e$tS6O!Q4^"
    b"7k-UV6CARFb!>PHiJuyrmWtoJ5qKp95?*?*(9lZKYRJZkkUqmLj%x6WqjxtQMLE9>BxXY|8~X&8vsOThXuivl(4SX^H<l87I^^XS"
    b">92NwahB}-?O}7hpy=+~=GV9jsgy2KyX@3~FSw_S^5Io{hu>k@ptzvJRp^cf^*oda)&Krd?keVXE`?lirrBa9u2){*&eKj=h~6@U"
    b"Y!D0-B<K3f?noSPa0kYE!H<tK{jGwhmD_brd#{UWi1^vM?79~7QR%B_oEZqN%h+Nc|2sb&ZD^EN=A@VIN^d#tG7)|^d$(hB<oSEA"
    b"&P2yu=Qh54*E?k$2Vm^BGxAc<rGSO(28YP!=(vE9czzTaj^4e7wEe)$hrRvGK!GTEEg+*+qZRQS@W?~9GTfuYK?EEZ=C|e#+EAGP"
    b"!}SN0XERDH+#Dct^V`?Cn7_g^<CHmO@P(<EK8xLCnV4ID^?TUxQ0XwHdV%neDViig>QH$TcgYefA}QEe!pEHVj0-r6DwrunK!~B0"
    b"k$^y8i1@&Yvzjc96_kts`W0o7qR;$0uS~2|MBjomb1~w#rtSk3(CmwzOF5UhPTxX}{_+0d!xA(Dp;9d8GqNSBA_2ZQ+ye$-z(IyL"
    b"f;3zm45G4aNY(iu)oz*);tZs{wBo>Z&X(waTu!ra`~BcFBk=#`J}n8;UVAtbg4_%<6}-6e0Qd&i9!m^e2FCI~9P{bI0Bo=aWXZDu"
    b"8j(8CW9<DQ*B)m=X(J!^5YSPx?6ao9^X6fHH_^wv#QliGsmBK`FL`?BB@vZ}YP+iGu6aYE1#oj!(>(ijDVT6-Z9f)6-6nBk8r!K@"
    b"$Du)v<(>5=xAnZo5ggGkcYlLEfrn*SqY}p-IAiFTstcTc;i^883hWzf496JTzBpssh7Q5+%P{8HJ2LkItl!e3pG5G{ZAnhkDp*k9"
    b"9u_;-`rER2=^4#T{s=1U@Xg<|F***BlYNBjZ1N-_``l3vqj-PFm+5k-_ZL?0Z^W+T5OwGjbT~(3^W2Q2T>mXa3eQKV*mYdKLs1SH"
    b"CHmWaf<Ex!7pMo{z%MkyDoXEQRjPlhe@t-#><`r)r=*}#9^$#`U|l`cHDG*b1O$GKQaqn4!>K4T6IYj2ER~5`Dvj3NUaXJJu9#J7"
    b"-{DzzeFX1{_b3w6Wlt-z#e3*2Bd$mjOB!H<Mk_R@f#Z++c?86qnxuyurZ)U3<r#op#1gFJMCMSm;$20NKYTZ1fTJ4w6OE~ffF;{t"
    b"i+Oi_9>9tE-iKk#q9GDvUb*UK6O1j+?ElbRh@rb<G*^)?;p<QB)&U;O$=p){E+iSB_t_7$y3@nvuNq^$M^+w;v3HH)Gu<n5vhJ?;"
    b"{+i{wqw*T_@^|V??l0oHoR&l1jE?AXi~!$Aw%iIF_oO0v6W4C?K)BNam5lnd8&aAk<)X_h{_F$-Us`LXS<jbwYLiKqrV(s12t<P|"
    b"?5wBE)1`mekKP!V$K=AFkkLQp9>o}1Yi#kQvOAu|kiV&pTFeYJ{40l6yHAhf5N`jrQ#ye(XdkWPowS!^>&fga9bi(N3oWj~U~-it"
    b"@Jb9bF3^CgKqt=lX`o0nM@q0HnvYJxpIgS5)F94MBcA%$bG;9~&wq%VYH01-2T)Z+uk>KNDRf>26pz-uam-+Y7IN2bO<M^bL1e|Y"
    b"Z%T8$aOGa*$`7#*;`Zw92Jd{Yh-7S1rd=RwEix&m6+3~t<T4w@ZVs>=>N;p82FZJ@R3CLQ|Ce|Z4F9Ab=Sq-5akb-4L1gI80h$6}"
    b"Em(hU;z?HzDLbI^0LB-FyAO+@IMjHM?tMJ(n=6@EpNd+jh+Vgk)rv^Oa9j?F(ADtR8ax`Uf&QPNkTw8}Ds$(sLx{&)b|Q^!fCpfZ"
    b"cpBDU3?Z8XRwnMdO^P96jX@^G5S{k=rSp3*xY=$S6V=FZX6PplEuxwKGUvd_w*kG^{Obw0_vvRn=_qxJ(vL<cJ(BE8>3Qtu?>Ti@"
    b"k|Qk(#Vh^7s(FoSF>YyA$1!Ilv{n^|7nMIWhgI!8J9Sc}FRb<fb6@jVld>j&Z#kd%Pz8Q5Aw+-m%tfh>U{v$~am^J6J>fOe!QS3}"
    b"nyEJOt<c8=R(&mshyL4QGGZu3fN2xX^;U*KCQj{NYgY;g8l`{$p;%S_EUZ*TQ;!}c1PY2*;$A`^!^k0}v(HXa$eP%N7sn6dYya6w"
    b"dUd$^ol>Srz%)^$a@b%&iw^-cV?Dc8J7>6@tDZZV&%V#={*<w~Q6ZE<fy_L9>;qHVYWTe-H&+J7q*M$Dc^_0USWsLBH5(7<aR+}s"
    b"jU<NH3Se*@`7O*q;K=qM)HuPVrkiN-f&eTB&HP0r5c^-tR*b4+Jka+tt1>jdpZbT%nJg&itR%HT^%s)?CBvXTp4gnjSDQedd>ltB"
    b"K80DKyU9S_2RF<WyA2@!N;eRouS7V(MIbH^`icvG1#CLoiAaMDBBcu#ZrCQ$?jqkjc*<zLZ1jSaT@_-@7K?=>9v+ygQgj(K6&c$V"
    b"onl*v{LlNZQuS1=-kFMfeoFFJRqJ$B4qN$b2_~YT2-q^TE@37iVZ67Wx^C5z--@B~sD|nR@pq-K7OzAf5Y~0mBPA3^FXk(A^r-4{"
    b"hJL=2L>H4A1*|KKZlQJyjDs}rp5u=FA`(k<RQvuoK`)F<An$t*i6)tr9vbIt{fOYVvf-EnwXEng;|k_b%yY7i;qiK#!*8_04o(c1"
    b"%UQAus30a3TL%CbD)$TP5ZS`+gOl7FK)>eOR|5d9C>!p5z|=z<iR<7c_OZO*5ROaoHRfo@lH_`Cw>BlW{a03G`{ZMCD?frF%S#Ra"
    b"-)%|lWYZmwKg}QeVjFvKrLT!~j`mIm*L9D(Awrun-suzi0b%6+z|=-N3gGc${2)AHz>~umn9u_<pPAnwQfDvAy2m;f;kKcc$Q{_+"
    b"C|r|Lb*AXCBkA#{u5Et(z_?LaWo;$6rLbdRL-$9vw&QjG>U#L#D4+iEBYEMd%xzy6Rrj~4-GeV>-{gOeA~Zl7diB7VYqijp71*_1"
    b"iv~;A43IXNjo$PVxGZXrjj$jPIm5{%Td;}aM-Dw%y6D#wy~7Zd0P|>lYXfZ7n43V<xM49l2R?U=XFj!P1<OrAopNQ<t7>SAu~_n%"
    b"&g(Ju8DaX0I3uljF~1Dm>=kLKVDi|)4F$<%(E2;RTx+|<6_VWT&l~)!=wisyb&}5RN#qc=$@~?gXn>|77rWPgU1YWpAr5&QU<6!d"
    b"d51L|FsG@QqOYA5efE7Q%8c5(M=|@lB401DK}_Gp{xWJc{lt<FL^AsI+Rd8mVbY(ZlN;Jg)rod{bx%EAk|q`D&VVFm$cWV}KAA;f"
    b"l>RThO#-6=KdkvqNe4*_g~SsAX;_AdyfOk~k$r3WeWJ;{7Up!p#PR2P3eo_&v^UzG=Ff4{(%`YtjeHz5f>qOv)gi-b84Uc5RMD$7"
    b"rE7Hu$*vc4gnhDT4>ddTnAMY(dlx(`o@u%J=ev%NcIt9py&<@+pPOQX9?QW&_IZC~lw;&0mb^>T?$ad2&GJ_@^)USK17tp9W1XwY"
    b"wp)^~EC8j%H}M|6$5RM&Ht+D>9uLe6Px+Re`qeNq(_kOk{*?dD)QzsF{?q#B-qV{$dL12y*(NbMhC(ku3DvzRYGnJ1==MJETA9;t"
    b"N^G{Fs|&*9Kqnm-;meW;7!MZo72bil>oa~j$kmQ|mu6gF_q`qY@U<sC=2rJ@Pkh-~d&ZyUFZE5HgdX+1BQsw+o=<kLQapLf@}Hq?"
    b"g-QQj*|`C!_^;iHXuBel)R4G}U0WEe*-E;$Cfmct^~*hY^x`o-wu1#->LyTbD1z_L_|0-hKjPnnyI<aBl{=93D@cATfQ0y2##Mk>"
    b"4mYcH7Z^XAMXDx#{4-AhDV$^%^YujrJxrc*nq&LodHAxJJ=!OU1#oi!SPxH4#rrY=!jaZFhbC!#28Lkd78Y}DVNOS2RZWxvRu<!^"
    b"lhM{u8yVbBc>zr{#T{CEpfKK?>*LsQ<H<{{xuho-Zm^}qUYYw-*`o<_I)k_ef79N?8E$e6irBk3&3@spnuPygb``wbG`Lv<R(Thj"
    b"7mykvOQm3HB}4TQ;y}EJyNonW-@$X^fi2{?k`RzRFj#`2BR5H&LY|BOjm}7IGf3xqxaRTiU6p<{9p8zxML}{;OQ+H08E&}?eO>_h"
    b"o^Uzj*Vx<z<_N)@>u=s4w|57S9-NUzt;_wmXKU!Pc8I_h>ExkK;{y~(Rrd}P+D-mNCeah(?=yb2R);sxU{^T7Smd|hZ$DBxWW$W&"
    b"=&Z5jU2N6Bx~SOVxV<?(Ow?|gm3j(Gd{>~a3{VP@e4FX~DtA=%tiohO!dsi|YDZ7{Y>&g_fxt)$zqOjcaF}uLGHYt!wRlz*sjV*&"
    b"|B2LX3v;WLv!1)_rrxaN+M+z{nuivAZNF1~WDa;6qe6rR8zn-iE9fTP79V#ZZ>wGQ_y7H3Jhj>)l(YyB3=BGdw)!OAo`Y-;`u$EN"
    b"y)Ym+m+iW``=5S@4%f%Wje_V!e;md}Gb#w{yh~1BxI6JOXi~iDy<~Vn;GGwm^M13|Xr4m)Pkcdc{1M%t8=3YtA==%++jNCN=dvL8"
    b"n^6DJV?nXzptvEubxr>CV!F*4x3Ui^`-h!A#|H7mXGAs?XTmV%#9rmB$QAt4C93r#?H5Rp1_c}`)LFl1(rpr#hB<TSuPmmP7p`tK"
    b"<b7+x4c{G9|AZ_k88xC$*f@rS;Q6$#Kr`E8$3H{b#0Xn|{_aLWf=x-C#m!JfH&@`>{A_X?u&%^ic_|QS#i5$kV`x3hzAhHMubQ&G"
    b"QiIr?8WebYw>i0I=#5{*|3>7~+xy?V@n}kDPa_@h@(NtOv8KLj_?HAJlPs<r>m_&7jhMvz-nsQD@CI&6+xLb4&++HDh@QJHdk#Ix"
    b"vFJgvU5<%=#H_nYUG0py0e{6ehV;{4<W^rExQJr+?<F2JfBxTcAGh*M_cy~GEB2kgp5xf}x1E5-V8)szZpZf{S9d>37qTgHBft#s"
    b"ZZ$`d|Mu!@zr1NliI;By$l0L-H>~@dx#TkTYL}yB$@AGytmn}^?LPj`BHJO-WL(Xn=qy<}DF`op%BYd_KZtfUD1jOU?Hh%dA$Z>s"
    b"i*Cf}L5qCy7@jY*HvI`5i?~xVA`ulfcbii_b~%!59};itYWHhjy1ysyd?NgQW9$A`CU07jZ^r*(Mt|xTUpEgvA{`w(xUF`1r$4*<"
    b";N(r~8P66H*#<?z6BR)Zx&Ut^jw~pSrIsBwr#`VFzq~0B`BH1$g?o@E^^xJR7m=h+KEoz<M^LyqX=FbRD1(wpwh&4G>!Nk_Ltrj;"
    b"whoq<i?ATH3CED<l~{6qAhRa-r7m`I-T$-yCwJ5m<o;`YTc5}B(~GB9-&uco`t-CkF+IUp&pGc-{N~t!>$}noGncuXXQEc_{MXN%"
    b"x8L{OLuPZLwZb1I9v)9pB=7=p1}YvfifKJ?-;!LrIU%f*qn5DKoIt9_8<B-S&%d)yhSdt_HGe5bBe2S;q_2k#e6CuA7j?Cil~e?N"
    b"^Lr;IK=vY^H5KBAk-aE<wkC4UkFLZzj;y*ql!oZ{dSAos&l~X`wyx{9g!)O2Y%M)23mQP+fURKQ1uW<2)+a63`6m@Ch*i0v$(~|v"
    b"mV{5lA%-<e5`K5|%~dasNKi1n?GSnKhlg#_PJ0?#FVpUbjIEcVt*b!l3W$%p6}|4ouXMBF-4Qw$i~9xPhhAktCjONS)jTEhEY>LV"
    b"wVI#^Teef&!!lX7&27+?4Xq5`DLLit{@^ES2%sdAo_ZoEV%Mpm_A1v-U8mBvEsvqa!-lxRowe+rdF(d>x?dV~i9IJ;y<mIJzk2G)"
    b"o=6sUW4)MOwdj8UULxfm"
)

EXTRA_DATA = (
    b"c-jHd0xkVze}HaCjG8&i&u?XExn#p8MZIUSXXF>%0j)zp%veE$4?Qt1P(K|pwTQ?jEY3|j<Uv-_Jq$Eyio%GArhttwbhJdZL0o+u"
    b"nyYh37b|fO3-T$5k3yWSE~$}DlVmvL1&d(XkuJhJCB-+6Jwf82Cfm#dei|R~rVfyRK^28PLPU4r#KK_X%&g579Gg5j@X`bg2#V1{"
    b"#91I_p5zbTWLTzK#c4?@$m8FsDz`aKuPi-A$SoIrEx$Lr=4yyHLOXPFSy`Sg+s6wvED&244#e%UZJHFYv4T>l(=jAyiF+(GU}7$`"
    b"!&t3<mB!n#<_s=i;nG+LLlIWmyMHfkW8(!2L}V|Q6X`b2RI$^nBET~3DP*yZ$Swk{L&G_~lF@1(Wld_oi!LGrl3`;@scJ6VzqNjM"
    b"NjI$^I>Hw&7hr~HWdp@%v_z{e?r;cn!r>~6MFc9>FzDf>CN9~D8-OZDf($YutyI*G6f!YAv#_mziDg`HJYq|Kr?t>qK#nQT+`y-u"
    b"7#%j7omq-OEqATaC9+n5n~@&XhsDMaG-wZ%1)wH=L5(2DH;Q1jj4)%HSgwQxzdEwB%vQv*7Vlog&sAk&v@qX?giYRYVZXZKTSTC~"
    b"em4%^T`^f%Al2@FP14AumUTS_LtIGa%pk9O6rGYsfCj#3PNo!=0+Na7doDRb72G3*w;haOYT_iDQ)s{2g_1v@U_|dbmCUU-O>j=n"
    b"AwbCkJLM)hi;XVY>Y(Z4nu^9?Tm!dfBQLTebKj*Utv+OTisNk$!$lwt-9coQu01M}y3>8b>yvbjX>Y5U)dzFhxvwCtN1cd9Iv`Jh"
    b"wGXGmZJVoG-JEgXV2Mvjk__R$(0ko4G7vJ;9VC{_A<&W})SH<?cTih0*pWz71b{qMwkzLW?IqG7IIqP6b2u!ybi+knxP+yFv>K*%"
    b"!&$H^HsaFN21_wZas"
)


if __name__ == "__main__":
    main()
