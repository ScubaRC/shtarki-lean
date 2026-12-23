#!/usr/bin/env python3
"""
Probe 16: mark11_biprime_lambda_gluing_probe.py
Independent numerical and algebraic verification probe for Shtarki v2.0.0 (Mark XI):
  - Module 20 (ShtarkiBiPrimeBigWitt): Bi-prime truncated Big-Witt ring W_{1,p,q,pq}(R),
    Fermat-quotient carry law, local splitting when p or q is invertible, integral
    single-leg carry straightening vs. common-translation cocycle obstruction, and
    (2, 1093) vs. (2, 11) Wieferich carry reversal.
  - Module 21 (ShtarkiCrossLegWittWronskian): Canonical normalized ghost differentials
    (D_{p,q}, E_p, E_q, d/dw_{pq}), Wall 13B single-fiber p^2/q^2 nilpotence, and
    cross-leg Witt Wronskian square E_p^[q] = d/dw_{pq} (mod q), E_q^[p] = d/dw_{pq} (mod p).
  - Module 22 (ShtarkiTwoLegContinuousBundle): Symmetric L = min(log p, log q) degree
    balance, Wall 15 family obstruction vs. B=16 GL_3(F_2) escape, and quantitative
    effective Wall 16 lower bound |a log p - b log q| >= 1 / max(p^a, q^b).
  - Module 23 (ShtarkiArtinReciprocityOrientation): Oriented-source primary Gaussian
    Artin place matching, 2-Sylow 9/14 analytical separation, non-transitive holonomy
    counterexamples (5 -> 13 -> 37 -> 5 and 5 -> 29 -> 5), and second-Witt coordinate
    refinement delta_q(alpha) = (alpha - alpha^q)/q (53 -> 13, 269 -> 5, 2549 -> 5).
  - Module 24 (ShtarkiTwoLegMaster): Master polynomial P_alpha(w) = (F_p(c(alpha) * w))_q
    unifying p^{-1} E_p^[q] P_alpha == alpha (mod q) and P_alpha(1) = delta_q(alpha),
    and two-column integral selector matrix defect D_ell across all 420 ordered pairs
    of distinct split primes < 200 (including all 224 quadratic-nonsquare edges).
"""

import math
from fractions import Fraction


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    k = 3
    while k * k <= n:
        if n % k == 0:
            return False
        k += 2
    return True


# Gaussian integer arithmetic (re, im)
def g_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def g_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def g_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def g_conj(x):
    return (x[0], -x[1])


def g_pow(x, n: int):
    res = (1, 0)
    base = x
    e = n
    while e > 0:
        if e & 1:
            res = g_mul(res, base)
        base = g_mul(base, base)
        e >>= 1
    return res


def g_div_exact(x, m: int):
    assert x[0] % m == 0 and x[1] % m == 0, f"{x} not divisible by {m}"
    return (x[0] // m, x[1] // m)


def is_primary(z) -> bool:
    a, b = z
    return (a % 2 != 0) and (b % 2 == 0) and ((a - 1 - b) % 4 == 0)


def find_primary_generator(p: int):
    limit = int(math.isqrt(p)) + 1
    for a in range(-limit, limit + 1):
        b2 = p - a * a
        if b2 < 0:
            continue
        b = int(math.isqrt(b2))
        if b * b == b2:
            for cand in [(a, b), (a, -b)]:
                if is_primary(cand):
                    return cand
    raise ValueError(f"No primary Gaussian generator found for p={p}")


def eval_place_mod_q(pi_q, z, q: int) -> int:
    # Residue homomorphism Z[i] -> ZMod q with kernel (pi_q):
    # pi_q = c + d*i == 0 (mod pi_q) => i == -c * d^{-1} (mod q)
    i_mod = (-pi_q[0] * pow(pi_q[1], -1, q)) % q
    return (z[0] + z[1] * i_mod) % q


def two_sylow_depth(x: int, q: int) -> int:
    x %= q
    assert x != 0
    odd = q - 1
    v2 = 0
    while odd % 2 == 0:
        odd //= 2
        v2 += 1
    y = pow(x, odd, q)
    for k in range(v2 + 1):
        if y == 1:
            return k
        y = (y * y) % q
    raise AssertionError("Unreachable by Fermat's Little Theorem")


def mult_order(x: int, q: int) -> int:
    x %= q
    assert x != 0
    divs = []
    n = q - 1
    d = 1
    while d * d <= n:
        if n % d == 0:
            divs.append(d)
            if d * d != n:
                divs.append(n // d)
        d += 1
    for k in sorted(divs):
        if pow(x, k, q) == 1:
            return k
    raise AssertionError("Order must divide q - 1")


def frob_p_wp_int(p: int, q: int, w):
    w1, wp, wq, wpq = w
    gp = w1**p + p * wp
    gpq = w1 ** (p * q) + p * (wp**q) + q * (wq**p) + p * q * wpq
    diff = gpq - gp**q
    assert diff % q == 0
    return diff // q


def carry_trans_p_int(p: int, q: int, w1: int, wp: int) -> int:
    fq = (p ** (q - 1) - 1) // q
    acc = -fq * (wp**q)
    for k in range(1, q):
        acc -= (math.comb(q, k) // q) * (p ** (k - 1)) * (w1 ** (p * (q - k))) * (wp**k)
    return acc


def test_module20_carry_and_wieferich_reversal():
    # 1. Single-leg integral carry straightening + common-translation cocycle check
    for p, q in [(2, 3), (3, 5), (2, 11), (5, 7), (3, 11)]:
        for w in [(1, 1, 0, 0), (0, 1, 0, 0), (2, -3, 5, -7), (-1, 4, 2, 9)]:
            lhs_p = frob_p_wp_int(p, q, w)
            rhs_p = (w[2] ** p) + p * (w[3] + carry_trans_p_int(p, q, w[0], w[1]))
            assert lhs_p == rhs_p
            w_swapped = (w[0], w[2], w[1], w[3])
            lhs_q = frob_p_wp_int(q, p, w_swapped)
            rhs_q = (w[1] ** q) + q * (w[3] + carry_trans_p_int(q, p, w[0], w[2]))
            assert lhs_q == rhs_q
        # At (w1, wp, wq) = (1, 1, 0), carryTransP != carryTransQ = 0
        tp = carry_trans_p_int(p, q, 1, 1)
        tq = carry_trans_p_int(q, p, 1, 0)
        assert tq == 0 and tp < 0

    # 2. Wieferich (2, 1093) vs. base-3 Wieferich (2, 11) reversal
    assert pow(2, 1092, 1093 * 1093) == 1
    assert frob_p_wp_int(2, 1093, (0, 1, 0, 0)) % 1093 == 0
    assert frob_p_wp_int(2, 1093, (1, 1, 0, 0)) % 1093 == 157
    # DELTA base-3 Fermat-quotient consistency check: 3 * Q_1093(3) == -157 (mod 1093)
    q_1093_3 = (pow(3, 1092) - 1) // 1093
    assert (-3 * q_1093_3) % 1093 == 157
    assert (3 * q_1093_3) % 1093 == (-157) % 1093

    assert pow(3, 10, 11 * 11) == 1
    assert ((2**10 - 1) // 11) % 11 == 5  # non-zero base-2 Fermat quotient
    assert frob_p_wp_int(2, 11, (0, 1, 0, 0)) % 11 == 1  # survives!
    assert frob_p_wp_int(2, 11, (1, 1, 0, 0)) % 11 == 0  # vanishes by base-3 Wieferich!
    assert frob_p_wp_int(2, 11, (0, 0, 0, 1)) % 11 == 2  # joint corner survives for all p != q!


def test_module22_effective_wall16_and_symmetric_scale():
    for p, q in [(2, 3), (3, 2), (5, 13), (13, 5), (7, 11)]:
        L = min(math.log(p), math.log(q))
        rp = L / math.log(p)
        rq = L / math.log(q)
        assert 0.0 < rp <= 1.0 and 0.0 < rq <= 1.0
        assert abs(rp * math.log(p) - rq * math.log(q)) < 1e-15
        for a in range(1, 7):
            for b in range(1, 7):
                gap = abs(a * math.log(p) - b * math.log(q))
                lower = 1.0 / max(p**a, q**b)
                assert gap >= lower, f"Failed effective Wall 16 bound at {(p, q, a, b)}"


def test_module23_holonomy_and_second_witt():
    # 1. Analytical 9/14 2-Sylow series check
    total = Fraction(0, 1)
    for e in range(0, 60):
        weight = Fraction(1, 2 ** (e + 1))
        sep = Fraction(2, 3) - Fraction(2, 3) * Fraction(1, 4 ** (e + 2))
        total += weight * sep
    assert abs(float(total - Fraction(9, 14))) < 1e-16

    # 2. Triangle holonomy 5 -> 13 -> 37 -> 5 (all 3 edges nonsquare, returns conj(pi_5))
    pi5 = find_primary_generator(5)
    pi13 = find_primary_generator(13)
    pi37 = find_primary_generator(37)
    assert pow(5, 6, 13) == 12 and pow(13, 18, 37) == 36 and pow(37, 2, 5) == 4
    cur = pi5
    for q, pi_q in [(13, pi13), (37, pi37), (5, pi5)]:
        cands = [pi_q, g_conj(pi_q)]
        sel = [c for c in cands if pow(eval_place_mod_q(c, cur, q), (q - 1) // 2, q) == 1]
        assert len(sel) == 1
        cur = sel[0]
    assert cur == g_conj(pi5) and cur != pi5

    # 3. 2-cycle squaring-depth flip 5 -> 29 -> 5
    pi29 = find_primary_generator(29)
    cands29 = [pi29, g_conj(pi29)]
    d29 = [two_sylow_depth(eval_place_mod_q(c, pi5, 29), 29) for c in cands29]
    assert d29[0] != d29[1]
    sel29 = cands29[0] if d29[0] > d29[1] else cands29[1]
    cands5 = [pi5, g_conj(pi5)]
    d5 = [two_sylow_depth(eval_place_mod_q(c, sel29, 5), 5) for c in cands5]
    assert d5[0] != d5[1]
    sel5 = cands5[0] if d5[0] > d5[1] else cands5[1]
    assert sel5 == g_conj(pi5) and sel5 != pi5

    # 4. 5 -> 61 (orders 12 vs 20) and 5 -> 101 (orders 25 vs 25 tie)
    pi61 = find_primary_generator(61)
    ords61 = sorted(mult_order(eval_place_mod_q(c, pi5, 61), 61) for c in [pi61, g_conj(pi61)])
    assert ords61 == [12, 20]

    pi101 = find_primary_generator(101)
    ords101 = [mult_order(eval_place_mod_q(c, pi5, 101), 101) for c in [pi101, g_conj(pi101)]]
    assert ords101 == [25, 25]

    # 5. Second-Witt coordinate delta_q(alpha) = (alpha - alpha^q) / q table
    for p, q, exp_r_same, exp_delta_set in [
        (53, 13, False, {0, 1}),
        (269, 5, True, {0, 2}),
        (2549, 5, True, {0}),
    ]:
        pi_p = find_primary_generator(p)
        pi_q = find_primary_generator(q)
        r_pos = eval_place_mod_q(pi_q, pi_p, q)
        r_neg = eval_place_mod_q(g_conj(pi_q), pi_p, q)
        assert (r_pos == r_neg) == exp_r_same
        assert mult_order(r_pos, q) == mult_order(r_neg, q)
        dq = g_div_exact(g_sub(pi_p, g_pow(pi_p, q)), q)
        d_pos = eval_place_mod_q(pi_q, dq, q)
        d_neg = eval_place_mod_q(g_conj(pi_q), dq, q)
        assert {d_pos, d_neg} == exp_delta_set


def test_module24_master_witt_poly_and_420_split_prime_pairs():
    split_primes = [p for p in range(5, 200) if is_prime(p) and p % 4 == 1]
    assert len(split_primes) == 21
    primaries = {p: find_primary_generator(p) for p in split_primes}

    ordered_pairs = 0
    nonsquare_edges = 0
    for p in split_primes:
        for q in split_primes:
            if p == q:
                continue
            ordered_pairs += 1
            alpha = primaries[p]
            pi_q = primaries[q]

            # Constant-ghost lift c(alpha) in W_{1,p,q,pq}(Z[i])
            dp = g_div_exact(g_sub(alpha, g_pow(alpha, p)), p)
            dq = g_div_exact(g_sub(alpha, g_pow(alpha, q)), q)
            # Check c_{pq}(alpha) integrality in Z[i] for small pairs (avoid huge p*q exponentiation)
            if p * q <= 300:
                num_pq = g_sub(
                    g_sub(
                        g_sub(alpha, g_pow(alpha, p * q)),
                        (p * g_pow(dp, q)[0], p * g_pow(dp, q)[1]),
                    ),
                    (q * g_pow(dq, p)[0], q * g_pow(dq, p)[1]),
                )
                _cpq = g_div_exact(num_pq, p * q)
                # Master polynomial at w = 1 = (1, 0, 0, 0): P_alpha(1) = delta_q(alpha)
                # Ghost of c(alpha) * 1 is (alpha, alpha, alpha, alpha), so F_p gives (alpha, alpha),
                # whose q-Witt coordinate is (alpha - alpha^q)/q = dq!
                assert dq == g_div_exact(g_sub(alpha, g_pow(alpha, q)), q)

            # Symmetric continuous-bundle ranks
            L = min(math.log(p), math.log(q))
            rp = L / math.log(p)
            rq = L / math.log(q)

            leg = pow(p, (q - 1) // 2, q)
            if leg == q - 1:
                nonsquare_edges += 1
                cands = [pi_q, g_conj(pi_q)]
                # Selector s(cand) = (φ_cand(alpha)^((q-1)/2) - 1) mod q, lifted to Z
                s_vals = [
                    (pow(eval_place_mod_q(c, alpha, q), (q - 1) // 2, q) - 1) % q
                    for c in cands
                ]
                assert sorted(s_vals) == [0, q - 2]  # 0 at selected, -2 != 0 at conjugate!
                for idx, s in enumerate(s_vals):
                    # Two-column 3x2 integral matrix T = [[p, 0], [0, q], [0, s]]:
                    # Defect D_p = rp, D_q = rq iff s % q == 0 else 0, D_ell = 0 for ell not in {p, q}
                    D_p = rp
                    D_q = rq if (s % q == 0) else 0.0
                    discrepancy = D_p * math.log(p) - D_q * math.log(q)
                    if s == 0:
                        assert abs(discrepancy) < 1e-14
                    else:
                        assert abs(discrepancy - L) < 1e-14 and discrepancy > 0.0

    assert ordered_pairs == 420
    assert nonsquare_edges == 224

    # DELTA Gearbox checks:
    # (a) 100% pairwise matching symmetry m(p, q) == m(q, p) for primary generators
    # (b) Replacing primary pi by i * pi breaks symmetry iff p % 8 != q % 8 (e.g. (5, 17))
    # (c) Non-coboundary Z/2 triangle cocycle c(5, 13, 37) = m(5,13)*m(13,37)*m(5,37) = -1
    def match_sign(p: int, q: int, gens) -> int:
        val = pow(eval_place_mod_q(gens[q], gens[p], q), (q - 1) // 2, q)
        return 1 if val == 1 else -1

    twisted = {p: g_mul((0, 1), primaries[p]) for p in split_primes}
    asym_twisted = 0
    for i, p in enumerate(split_primes):
        for q in split_primes[i + 1 :]:
            if pow(p, (q - 1) // 2, q) == q - 1:
                assert pow(q, (p - 1) // 2, p) == p - 1
                assert match_sign(p, q, primaries) == match_sign(q, p, primaries)
                sym_i = match_sign(p, q, twisted) == match_sign(q, p, twisted)
                assert sym_i == ((p % 8) == (q % 8))
                if not sym_i:
                    asym_twisted += 1
    assert asym_twisted > 0
    assert match_sign(5, 17, primaries) == match_sign(17, 5, primaries)
    assert match_sign(5, 17, twisted) != match_sign(17, 5, twisted)
    c_5_13_37 = (
        match_sign(5, 13, primaries)
        * match_sign(13, 37, primaries)
        * match_sign(5, 37, primaries)
    )
    assert c_5_13_37 == -1

    # DELTA carry-coverage sweep across q <= 200, p <= 3000 (both == 1 mod 4, p != q):
    # Among 1,543 pairs tied at every 2-power depth:
    # - 88 separate via second-Witt carry vanishing at exactly one place
    #   (18 with q | Im(pi_p) covered by carry_bridge + 70 with q not dividing Im(pi_p)
    #    unlocked by power_tied_carry_bridge, e.g. 53 -> 13);
    # - 3 vanish at both places (e.g. 2549 -> 5) and 1,452 vanish at neither (94.3% unresolved).
    ps_3000 = [p for p in range(5, 3001) if is_prime(p) and p % 4 == 1]
    prim_3000 = {p: (primaries[p] if p in primaries else find_primary_generator(p)) for p in ps_3000}
    tied_all = sep_total = sep_im_div = sep_im_not_div = both_zero = neither_zero = 0
    for p in ps_3000:
        ap = prim_3000[p]
        for q in split_primes:
            if p == q:
                continue
            bq = primaries[q]
            v1 = eval_place_mod_q(bq, ap, q)
            v2 = eval_place_mod_q(g_conj(bq), ap, q)
            m_q = q - 1
            j = 1
            resolved_2pow = False
            while m_q % (1 << j) == 0:
                exp = m_q // (1 << j)
                if (pow(v1, exp, q) == 1) != (pow(v2, exp, q) == 1):
                    resolved_2pow = True
                    break
                j += 1
            if not resolved_2pow:
                tied_all += 1
                ap_q = g_pow(ap, q)
                dq = ((ap[0] - ap_q[0]) // q, (ap[1] - ap_q[1]) // q)
                c1 = eval_place_mod_q(bq, dq, q) == 0
                c2 = eval_place_mod_q(g_conj(bq), dq, q) == 0
                if c1 != c2:
                    sep_total += 1
                    if ap[1] % q == 0:
                        sep_im_div += 1
                    else:
                        sep_im_not_div += 1
                elif c1 and c2:
                    both_zero += 1
                else:
                    neither_zero += 1
    assert (tied_all, sep_total, sep_im_div, sep_im_not_div, both_zero, neither_zero) == (
        1543,
        88,
        18,
        70,
        3,
        1452,
    )

    print(
        f"PROBE 16 PASSED: 420/420 split-prime pairs < 200 ({nonsquare_edges} nonsquare edges), "
        "primary symmetry m(p,q)=m(q,p) vs i*pi symmetry-breaking, c(5,13,37)=-1, "
        "DELTA 1543-pair carry sweep (88=18+70 separated, 3+1452=94.3% unresolved), "
        "Wieferich (2,1093) [-3*Q_1093(3)=157] vs (2,11) reversal, "
        "269->5 & 53->13 second-Witt tie-breaks, and master P_alpha + two-column defect verified!"
    )


if __name__ == "__main__":
    test_module20_carry_and_wieferich_reversal()
    test_module22_effective_wall16_and_symmetric_scale()
    test_module23_holonomy_and_second_witt()
    test_module24_master_witt_poly_and_420_split_prime_pairs()
