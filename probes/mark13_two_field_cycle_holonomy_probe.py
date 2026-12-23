#!/usr/bin/env python3
"""Probe 18. Finite checks for the two-field note and its boundary controls.

Run with python3 probes/mark13_two_field_cycle_holonomy_probe.py (stdlib only).
A positive prime denotes the primary generator with positive second coefficient.
A negative index denotes the conjugate generator and the corresponding place.
The tests check finite samples. The companion Lean files contain the proofs.
"""

from collections import Counter
from itertools import combinations, product
from math import isqrt, prod


BOUND = 4000
PRIMES = [p for p in range(2, BOUND + 1) if all(p % j for j in range(2, isqrt(p) + 1))]


def check(actual, expected, *context):
    """Keep comparisons active even under python -O."""
    if actual != expected:
        raise AssertionError(f"{context}: expected {expected}, got {actual}")


class Places:
    """Generators a + b*r and residue roots for r = i or omega."""

    def __init__(self, order):
        self.order = order
        self.primes = [p for p in PRIMES if p % order == 1]
        self.gen, self.root, self.exponents = {}, {}, {}
        # r^2 + e*r + 1 = 0. The norm is a^2 - e*a*b + b^2.
        e = 4 - order
        for p in self.primes:
            # Completing the square bounds |a| and |b| by sqrt(4p/3).
            limit = isqrt(4 * p // 3)
            reps = [(a, b) for b in range(1, limit + 1) for a in range(-limit, limit + 1)
                    if a*a - e*a*b + b*b == p and
                    ((b % 2 == 0 and (a+b) % 4 == 1) if order == 4
                     else (b % 3 == 0 and a % 3 == 2))]
            check(len(reps), 1, "primary", order, p)
            a, b = reps[0]
            for v, x, y in ((p, a, b), (-p, a - e*b, -b)):
                t = -x * pow(y, -1, p) % p
                check((t*t + e*t + 1) % p, 0, "root", order, v)
                self.gen[v], self.root[v] = (x, y), t
                self.exponents[v] = {pow(t, j, p): j for j in range(order)}
                check(len(self.exponents[v]), order, "root order", v)

    def value(self, u, v):
        a, b = self.gen[u]
        return (a + b*self.root[v]) % abs(v)

    def power(self, x, v):
        """Exponent of r in the character of a nonzero residue x at v."""
        p = abs(v)
        return self.exponents[v][pow(x, (p - 1) // self.order, p)]

    def symbol(self, u, v):
        return self.power(self.value(u, v), v)


def sign(x, p, degree=2):
    """Read a nonzero Euler power as a sign. For rho3 both nontrivial roots give -1."""
    if (p - 1) % degree:
        raise ValueError((p, degree))
    y = pow(x, (p - 1) // degree, p)
    if y == 0 or (degree != 3 and y not in (1, p - 1)):
        raise ValueError(("outside sign domain", x, p, degree))
    return 1 if y == 1 else -1


def gaussian_graphs(g):
    nonsquare, quartic = {}, {}
    one_way = 0
    for p, q in combinations(g.primes, 2):
        label = sign(p, q)
        check(sign(q, p), label, "Legendre symmetry", p, q)
        one_way += g.power(p, q) == 2
        mutual_fourth = g.power(p, q) == g.power(q, p) == 2
        # Evaluate both directions. No reverse entry is copied.
        for u, v in ((p, q), (q, p)):
            score = sign(g.value(u, v), v)
            j = (g.power(u, v) + g.power(v, u)) % 4
            check(j, 0 if score == 1 else 2, "Gaussian pair identity", u, v)
            check(sign(g.value(-u, v), v), label*score, "source flip", u, v)
            check(sign(g.value(u, -v), v), label*score, "target flip", u, v)
            check(sign(g.value(-u, -v), v), score, "joint flip", u, v)
            if label == -1:
                nonsquare[u, v] = score
            else:
                check(score, sign(u, v, 4)*sign(v, u, 4), "Burde", u, v)
            if mutual_fourth:
                quartic[u, v] = sign(g.value(u, v), v, 4)
                check(sign(g.value(u, -v), v, 4), -quartic[u, v], "quartic places", u, v)
        if label == -1:
            check(nonsquare[p, q], nonsquare[q, p], "Gaussian matching", p, q)
        if mutual_fourth:
            twist = -1 if p % 8 == q % 8 == 5 else 1
            check(quartic[p, q]*quartic[q, p], twist, "quartic twist", p, q)
    check((len(g.primes), len(nonsquare)//2, one_way), (269, 18295, 8869), "Gaussian counts")
    check((g.power(5, 41), g.power(41, 5)), (2, 0), "one-way fourth sign")
    print(f"Gaussian nonsquare edges {len(nonsquare)//2}, one-way fourth sign -1 {one_way}")
    return nonsquare, quartic


def cubic_graph(e):
    edges = {}
    pairs = 0
    for p in e.primes:
        for v in (p, -p):
            # J(chi,chi) in the basis 1, omega. Terms x=0,1 vanish.
            chi = [None] + [e.power(x, v) for x in range(1, p)]
            counts = Counter((chi[x] + chi[p+1-x]) % 3 for x in range(2, p))
            check((counts[0]-counts[2], counts[1]-counts[2]), e.gen[v], "Jacobi sum", v)
    # A repeated adjacent 7 satisfies the two bare Euler inequalities. The
    # alternating conjugates give +1 both ways, but rho3(7*7, 7) is outside
    # the unit domain. This illustrates the distinctness hypothesis.
    check((pow(7, 2, 7), e.symbol(7, -7), e.symbol(-7, 7)), (0, 0, 0), "adjacent 7s")
    for p, q in combinations(e.primes, 2):
        pairs += 1
        mutual = sign(p, q, 3) == sign(q, p, 3) == -1
        for u, v in ((p, q), (q, p)):
            if mutual:
                edges[u, v] = sign(e.value(u, v), v, 3)
            for i, j in product((u, -u), (v, -v)):
                a, b = e.power(v, i), e.power(u, j)
                c = e.symbol(i, j)
                check((a + b + c) % 3, 0, "universal cubic pair law", i, j)
                check(c, e.symbol(j, i), "cubic reciprocity", i, j)
                check((c == 0) ^ (e.symbol(i, -j) == 0), mutual, "reversibility", i, j)
                if mutual:
                    m = 1 if c == 0 else -1
                    # On these edges a,b = 1,2 encode mu = +1,-1 respectively.
                    check(m, -(3 - 2*a)*(3 - 2*b), "cubic factorization", i, j)
                    check(m, edges[u, v] if i*j > 0 else -edges[u, v], "flip", i, j)
        if mutual:
            check(edges[p, q], edges[q, p], "cubic matching", p, q)
    check((len(e.primes), pairs, len(edges)//2), (271, 36585, 16483), "cubic counts")
    print(f"Jacobi sums {2*len(e.primes)}, mutual cubic edges {len(edges)//2}/{pairs}")
    return edges


def gaussian_walks(g):
    def score(w):
        return prod(sign(g.value(w[i-1], v), abs(v)) for i, v in enumerate(w))

    def test(w):
        m = score(w)
        k = len(w)
        z = sum(g.power(w[i-1]*w[(i+1) % k], v) for i, v in enumerate(w)) % 4
        check(z, 0 if m == 1 else 2, "Gaussian score product", w)
        labels = [sign(w[i-1], v) for i, v in enumerate(w)]
        degree = Counter()
        for i, v in enumerate(w):
            degree[v] += (labels[i] == -1) + (labels[(i+1) % k] == -1)
        invariant = True
        for v, d in degree.items():
            switched = score(tuple(-x if x == v else x for x in w))
            check(switched, m * (-1)**d, "conjugation multiplicity", w, v)
            invariant &= switched == m
        if len(set(w)) == k:
            check(invariant, len(set(labels)) == 1, "simple-cycle trichotomy", w)

    samples = repeats = 0
    for k in range(3, 8):
        for w in combinations([p for p in g.primes if p <= 97], k):
            test(w)
            samples += 1
        if k == 5:
            check(samples, 957, "lengths 3-5")
    for k in (4, 5):
        for w in product([p for p in g.primes if p <= 29], repeat=k):
            if len(set(w)) < k and all(w[i-1] != v for i, v in enumerate(w)):
                test(w)
                repeats += 1
    test((5, 13, 5, 41))
    check((score((5, 13, 5, 41)), score((-5, 13, -5, 41)), score((-5, 13, 5, 41))),
          (1, 1, -1), "joint versus single visit at 5")
    check((samples, repeats), (1749, 300), "score sample counts")
    print(f"Gaussian increasing tuples {samples}, ordered repeated walks {repeats} + 5-13-5-41")


def cycle_sign(w, edges):
    return prod(edges[w[i-1], v] for i, v in enumerate(w))


def factors(w, degree):
    return tuple(sign(w[i-1] * w[(i+1) % len(w)], v, degree) for i, v in enumerate(w))


def adjacency(edges, limit):
    adj = {}
    for p, q in edges:
        if max(p, q) <= limit:
            adj.setdefault(p, set()).add(q)
    return adj


def triangles(edges):
    """One p < q < r per triangle. Its forward orientation closes with r -> p."""
    adj = adjacency(edges, BOUND)
    for p, neighbors in adj.items():
        for q in neighbors:
            if q > p:
                for r in neighbors & adj[q]:
                    if r > q:
                        yield (p, q, r)


def simple_cycles(edges, limit):
    """Fix the minimum first and break reversal symmetry. Chords are allowed."""
    adj = adjacency(edges, limit)

    def extend(w):
        if len(w) >= 3 and w[-1] in adj[w[0]] and w[1] < w[-1]:
            yield w
        if len(w) < 7:
            for t in adj[w[-1]]:
                if t > w[0] and t not in w:
                    yield from extend(w + (t,))

    for p in adj:
        yield from extend((p,))


def census(edges, degree, limit, triangle_counts, cycle_counts):
    """Compare direct directed products with rational predictions on every row."""
    counts = Counter()
    for w in triangles(edges):
        m = cycle_sign(w, edges)
        check(prod(factors(w, degree)), m, "triangle formula", degree, w)
        counts[m] += 1
    total = sum(counts.values())
    check((total, counts[-1]), triangle_counts, "triangle census", degree)
    print(f"Degree {degree} triangles <= {BOUND}, negative {counts[-1]}/{total} "
          f"({counts[-1]/total:.4%})")

    lengths, negative = Counter(), Counter()
    induced = {3: [], 4: []}
    for w in simple_cycles(edges, limit):
        m = cycle_sign(w, edges)
        check(prod(factors(w, degree)), m, "cycle formula", degree, w)
        lengths[len(w)] += 1
        if m == -1:
            negative[len(w)] += 1
            if len(w) == 3 or (len(w) == 4 and (w[0], w[2]) not in edges
                               and (w[1], w[3]) not in edges):
                induced[len(w)].append(w)

    by_length = [(lengths[k], negative[k]) for k in range(3, 8)]
    check(by_length, cycle_counts, "simple cycles by length", degree)
    total, neg = sum(lengths.values()), sum(negative.values())
    print(f"Degree {degree} simple cycles <= {limit}, negative {neg}/{total} ({neg/total:.4%})")
    print(f"  Lengths 3-7 (total, negative) {by_length}")

    # This finite search certifies each minimum: a cycle with any larger prime
    # has both maximum and sum larger than the cutoff. Check *all* minimizers.
    for k, metric in ((3, sum), (3, max), (4, max)):
        best = min(map(metric, induced[k]))
        if best > limit:
            raise AssertionError(("insufficient search bound", degree, k, metric, best, limit))
        winners = sorted(w for w in induced[k] if metric(w) == best)
        if degree == 3:
            expected = [(13, 19, 43)] if k == 3 else [(7, 37, 13, 61)]
        elif k == 4:
            expected = [(5, 13, 41, 17), (13, 37, 17, 41)]
        elif metric == max:
            expected = [(5, 13, 37), (5, 17, 37), (17, 29, 37)]
        else:
            expected = [(5, 13, 37)]
        check(winners, expected, "negative induced minima", degree, k, metric.__name__)
        print(f"  Negative induced length {k}, minimum {metric.__name__} {best}, {winners}")


def examples(ns, cub):
    for w, values in [((5, 13, 37), (1, 1, -1)), ((5, 13, 41, 17), (1, -1, 1, 1))]:
        check(factors(w, 4), values, "Gaussian factors", w)
    for w, values in [((13, 19, 43), (-1, 1, 1)), ((7, 37, 13, 61), (-1, -1, 1, -1))]:
        check(factors(w, 3), values, "Eisenstein factors", w)
    check((cycle_sign((5, 13, 73), ns), cycle_sign((5, 13, 97), ns)), (-1, 1), "mod 8")
    check((pow(13, 2, 7), pow(37, 20, 61)), (1, 1), "missing cubic diagonals")
    # Mutual cubic nonresidues may be pairwise quadratic residues.
    w = (13, 433, 1609)
    check(all(sign(p, q) == sign(q, p) == 1 for p, q in combinations(w, 2)), True, w)
    check(cycle_sign(w, cub), -1, "cubic overlap", w)


def quadratic_control(e, ns):
    edges = {(p, q): sign(e.value(p, q), q) for p, q in ns if p % 12 == q % 12 == 1}
    for (p, q), s in edges.items():
        check(edges[q, p], s, "quadratic symmetry in Eisenstein ring", p, q)
        check(sign(e.value(p, -q), q), -s, "Eisenstein opposite quadratic score", p, q)
    check((len(edges)//2, edges[13, 37]), (4265, 1), "Eisenstein quadratic edges")
    counts = {600: Counter(), BOUND: Counter()}
    for w in triangles(edges):
        m = cycle_sign(w, edges)
        q4, c3 = prod(factors(w, 4)), prod(factors(w, 3))
        for limit, row in counts.items():
            if w[-1] <= limit:
                row.update(total=1, neg=m < 0, quartic=m == q4, cubic=m == c3)
    for limit, row in counts.items():
        values = row["total"], row["neg"], row["quartic"], row["cubic"]
        expected = (227, 117, 114, 104) if limit == 600 else (45657, 22720, 22841, 23014)
        check(values, expected, "quadratic control", limit)
        print(f"Eisenstein quadratic <= {limit} (total, negative, quartic and cubic matches) "
              f"{values}")


def directed_triangles(edges, predictor):
    row = Counter()
    for w in triangles(edges):
        forward = cycle_sign(w, edges)
        reverse = cycle_sign(w[::-1], edges)
        prediction = predictor(w)
        row.update(total=1, neg=forward < 0, reverse_neg=reverse < 0, changed=forward != reverse,
                   match=forward == prediction, reverse_match=reverse == prediction)
    return row


def directed_report(name, edges, row, expected):
    pairs = len(edges)//2
    asym = sum(s != edges[q, p] for (p, q), s in edges.items() if p < q)
    values = (pairs, asym, row["total"], row["neg"], row["reverse_neg"], row["changed"],
              row["match"], row["reverse_match"])
    check(values, expected, name)
    print(f"{name} (pairs, asymmetric, triangles, forward and reverse negatives, changed, "
          f"forward and reverse matches) {values}")


def quartic_control(edges):
    def predictor(w):
        # Each neighbor is fourth-power negative, hence the product is positive.
        y = prod(factors(w, 4))
        check(y, 1, "quartic control predictor", w)
        return y

    row = directed_triangles(edges, predictor)
    directed_report("Gaussian quartic", edges, row,
                    (4324, 1160, 5453, 2741, 2642, 2895, 2712, 2811))
    w = (5, 29, 3049)
    check((cycle_sign(w, edges), cycle_sign(w[::-1], edges)), (1, -1), "reversal", w)
    # The octic exponent is integral only at vertices congruent to 1 mod 8.
    octic = Counter()
    for w in triangles(edges):
        if all(p % 8 == 1 for p in w):
            m = cycle_sign(w, edges)
            octic.update(total=1, negative=m < 0, match=m == prod(factors(w, 8)))
    values = octic["total"], octic["negative"], octic["match"]
    check(values, (564, 254, 298), "octic subsample")
    print(f"Gaussian octic subsample (total, negative, matches) {values}")


def relative_control(g):
    """RC3 control in Z[zeta_8]/Z[i] with zeta_8^2 = i, using every p = 1 mod 8."""
    # Choose alpha=x+y*zeta, x=A+Bi, y=C+Di of relative norm x^2-i*y^2=pi_p.
    # Minimize (height, A, B, C, D) lexicographically. Exhausting height <= 256
    # suffices because we explicitly find a solution within the ball for each p.
    base = {g.gen[p]: p for p in g.primes if p % 8 == 1}
    best = {}
    for a, b, c, d in product(range(-16, 17), repeat=4):
        height = a*a + b*b + c*c + d*d
        if height > 256:
            continue
        p = base.get((a*a - b*b + 2*c*d, 2*a*b - c*c + d*d))
        if p is not None:
            candidate = (height, a, b, c, d)
            if p not in best or candidate < best[p]:
                best[p] = candidate
    check(set(best), set(base.values()), "relative norm coverage")
    check((len(best), max(row[0] for row in best.values())), (129, 85), "relative lifts")

    def xy(p, q):
        _, a, b, c, d = best[p]
        return (a + b*g.root[q]) % q, (c + d*g.root[q]) % q

    zeta = {}
    for p in best:
        x, y = xy(p, p)
        zeta[p] = -x * pow(y, -1, p) % p
        check(zeta[p]**2 % p, g.root[p], "relative root", p)

    edges = {}
    for p, q in combinations(base.values(), 2):
        for u, v in ((p, q), (q, p)):
            x, y = xy(u, v)
            direct = sign(x + y*zeta[v], v)
            conjugate = sign(x - y*zeta[v], v)
            check(direct*conjugate, sign(g.value(u, v), v), "relative norm sign", u, v)
            if direct != conjugate:
                edges[u, v] = direct
        check((p, q) in edges, (q, p) in edges, "relative adjacency", p, q)

    def predictor(w):
        # Quartic tests on products of the neighboring Gaussian generators.
        y = prod(sign(g.value(w[i-1], v)*g.value(w[(i+1) % 3], v), v, 4)
                 for i, v in enumerate(w))
        check(y, -1, "relative quartic predictor", w)
        return y

    check((edges[17, 89], edges[89, 17]), (-1, 1), "relative asymmetry")
    row = directed_triangles(edges, predictor)
    directed_report("Relative quadratic", edges, row,
                    (4131, 1602, 43543, 21857, 21849, 16266, 21857, 21849))


def case_study(g):
    """Independent counts for the retrospective verification paper (I-3 to I-5)."""
    # Evaluate each second Witt carry locally by lifting both roots to Z/q².
    counts = Counter()
    witness = None
    for q in (q for q in g.primes if q <= 200):
        lifts = []
        for v in (q, -q):
            t = g.root[v]
            u = (t - (t*t + 1)*pow(2*t, -1, q*q)) % (q*q)
            check((u*u + 1) % (q*q), 0, "lift", v)
            lifts.append(u)
        powers, exponent = [], q - 1
        while exponent % 2 == 0:
            exponent //= 2
            powers.append(exponent)

        def separates(x, y):
            return any((pow(x, j, q) == 1) != (pow(y, j, q) == 1) for j in powers)

        for p in (p for p in g.primes if p <= 3000 and p != q):
            a, b = g.gen[p]
            values = [(a + b*u) % (q*q) for u in lifts]
            if separates(*values):
                continue
            c, d = [((x - pow(x, q, q*q)) // q) % q for x in values]
            divisible = b % q == 0
            zero = (c == 0) != (d == 0)
            resolved = zero or (c*d != 0 and separates(c, d))
            counts.update(ties=1, divisible=divisible, first=divisible and zero, zero=zero,
                          resolved=resolved, unresolved=not resolved)
            if (p, q) == (101, 5):
                witness = a, b, c, d
    check(witness, (-1, 10, 1, 4), "divisible without zero separation")
    keys = ("ties", "divisible", "first", "zero", "resolved", "unresolved")
    totals = tuple(counts[k] for k in keys)
    check(totals, (1543, 68, 18, 88, 1015, 528), "I-3 carry counts")
    print(f"I-3 (ties, divisible, divisible and unique zero, unique zero, resolved, left) {totals}")

    # I-4. The pair -2-i, 1+4i has an odd imaginary part but symmetric scores.
    check(((-2 - 3) % 5, (1 + 4*4) % 17), (0, 0), "I-4 roots")
    check((sign(-2 - 4, 17), sign(1 + 4*3, 5)), (-1, -1), "I-4 symmetry")

    # I-5. Report the effect of imposing the fixed place at 5.
    grid = [(x, y) for x, y in product(range(-34, 35), repeat=2) if x*x + y*y <= 34**2]
    for p, t, target in [(13, 5, 11), (97, 22, 15), (29, 12, 7)]:
        grid = [(x, y) for x, y in grid if target in ((x+y*t) % p, (x-y*t) % p)]
        if p != 13:
            anchored = [(x, y) for x, y in grid if (x+3*y) % 5 == 0]
            expected = (10, [(-7, -1), (12, 31)]) if p == 97 else (4, [(12, 31)])
            check((len(grid), anchored), expected, "I-5 carrier", p)
            print(f"I-5 through {p}, unanchored count {len(grid)}, anchored {anchored}")


def main():
    g, e = Places(4), Places(3)
    ns, quartic = gaussian_graphs(g)
    gaussian_walks(g)
    cub = cubic_graph(e)
    census(ns, 4, 97, (417239, 208865),
           [(27, 11), (94, 55), (298, 156), (839, 400), (2009, 977)])
    census(cub, 3, 103, (298544, 148638),
           [(23, 10), (80, 43), (245, 121), (670, 330), (1596, 811)])
    examples(ns, cub)
    quadratic_control(e, ns)
    quartic_control(quartic)
    relative_control(g)
    case_study(g)
    print("TWO-FIELD HOLONOMY PROBE PASS")


if __name__ == "__main__":
    main()
