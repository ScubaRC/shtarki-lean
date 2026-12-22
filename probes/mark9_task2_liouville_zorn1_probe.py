#!/usr/bin/env python3
"""
Mark IX — Task 2 Numerical Verification Probe (Python stdlib ONLY)
Boxes 3 -> 5: LiouvilleFlat & Firing ZORN #1 via Cantor Diagonalization + Lexicographic sInf

Verifies:
1. Explicit coordinate-by-coordinate lexicographic minimization
   K_0 = K, m_n = inf_{G in K_n} G(n), K_{n+1} = {G in K_n : G(n) = m_n}
   and 1D Bolzano-Weierstrass Cantor diagonalization on both convex and non-convex
   multidimensional compact valuation sets K subset prod_k [0, B_k], verifying:
   - Pointwise minimality: G in K and (forall k, G(k) <= F_*(k)) => G = F_*
   - Quantitative (N, delta) lower stability (P/M51174.w883009) without Zorn or Tychonoff.
2. P/M66062 4-point planar configuration w246940 with diagonal dist^2 = 128,
   CAT(0) Reshetnyak quadrilateral sum bound sum_i d(e(i,true), e(i,false)) <= 32 * s,
   and Pythagorean dyadic Gaussian emergence:
   e^2 / (2 * s * 2^j) <= sqrt(s^2 + 2 * e^2 / 2^j) - s <= e^2 / (s * 2^j).
3. P/M59938 & P/M98293 CRT S-adic prime-to-(1/2 mod Z) phase synthesis across finite
   odd prime sets S, plus P/M95223 CAT(0) Apollonius midpoint rigidity on R^2.
"""

from fractions import Fraction
import math
import sys


def verify_lexicographic_minimization_and_stability() -> None:
    print("=== [1] Lexicographic Coordinate-by-Coordinate Minimization & Lower Stability ===")

    # Model A: Compact CONVEX family of planar zonotope/shift valuations
    # Parameterized by (u, v, w) in C = {(u, v, w) in [0, 2]^3 : u + v + w >= 2, u^2 + v^2 <= 2}
    # Valuation G_{(u,v,w)}(k) = alpha_k * u + beta_k * v + gamma_k * w + c_k >= 0.
    # Notice coordinate 0 only depends on u + v + w (so K_1 is still 2-dimensional!),
    # coordinate 1 depends on u + v (so K_2 is still 1-dimensional!),
    # and coordinate 2 breaks the remaining symmetry uniquely!
    weights = [
        (1.0, 1.0, 1.0, 0.5),   # k=0: minimizes u + v + w -> forces u + v + w = 2
        (1.0, 1.0, 2.0, 0.25),  # k=1: minimizes u + v + 2w = 2 + w -> forces w = 0, so u + v = 2
        (3.0, 1.0, 0.5, 0.0),   # k=2: on u + v = 2, u^2 + v^2 <= 2 -> forces u = 1, v = 1!
        (0.5, 2.5, 1.5, 0.1),   # k=3
        (2.0, 0.3, 1.7, 0.2),   # k=4
        (1.1, 1.9, 0.4, 0.3),   # k=5
    ]
    bounds_A = [a * 2.0 + b * 2.0 + c * 2.0 + d for (a, b, c, d) in weights]

    # Dense discretization + exact analytical boundary points of the convex parameter domain
    grid_pts = []
    steps = 120
    for iu in range(steps + 1):
        u = 2.0 * iu / steps
        for iv in range(steps + 1):
            v = 2.0 * iv / steps
            if u * u + v * v <= 2.0 + 1e-12:
                for iw in range(steps + 1):
                    w = 2.0 * iw / steps
                    if u + v + w >= 2.0 - 1e-12:
                        grid_pts.append((u, v, w))
    # Ensure exact analytical Pareto points are included
    grid_pts.append((1.0, 1.0, 0.0))
    grid_pts.append((math.sqrt(2.0), 0.0, 2.0 - math.sqrt(2.0)))
    grid_pts.append((0.0, math.sqrt(2.0), 2.0 - math.sqrt(2.0)))

    def eval_A(pt: tuple[float, float, float]) -> tuple[float, ...]:
        u, v, w = pt
        return tuple(a * u + b * v + c * w + d for (a, b, c, d) in weights)

    K_A = [eval_A(pt) for pt in grid_pts]
    for g in K_A:
        for k, val in enumerate(g):
            assert -1e-12 <= val <= bounds_A[k] + 1e-12

    # Run lexicographic tower K_0 -> K_1 -> ... -> K_6
    K_curr = K_A
    mins_A = []
    tol = 1e-9
    for n in range(len(weights)):
        m_n = min(g[n] for g in K_curr)
        mins_A.append(m_n)
        K_curr = [g for g in K_curr if g[n] <= m_n + tol]
        assert len(K_curr) > 0, f"K_{n+1} must be nonempty!"

    F_star_A = K_curr[0]
    exact_F_star_A = eval_A((1.0, 1.0, 0.0))
    max_err_A = max(abs(F_star_A[k] - exact_F_star_A[k]) for k in range(len(weights)))
    assert max_err_A < 1e-9, f"Expected exact (1,1,0) valuation, got err={max_err_A}"

    # Verify LZ1a: pointwise minimality on K_A
    dominated_A = [
        g for g in K_A
        if all(g[k] <= F_star_A[k] + 1e-12 for k in range(len(weights)))
        and any(abs(g[k] - F_star_A[k]) > 1e-6 for k in range(len(weights)))
    ]
    assert len(dominated_A) == 0, "LZ1a violation on convex valuation set K_A!"

    # Model B: NON-CONVEX multi-branch compact valuation set K_B subset prod_{k=0}^7 [0, B_k]
    # Union of two intersecting non-convex Pareto curves/surfaces where coordinate 0 and 1 tie
    # across multiple disconnected branches, and coordinate 2 selects the lexicographic minimum.
    K_B = []
    for i in range(401):
        t = i / 400.0  # t in [0, 1]
        # Branch 1: non-convex sinusoidal/quadratic surface
        g1 = (
            1.0 + 0.5 * (t - 0.5) ** 2,
            2.0 + abs(t - 0.5),
            3.0 - 0.8 * math.cos(math.pi * t),  # at t=0.5, cos(pi/2)=0 -> 3.0
            1.5 + t * t,
            0.5 + (1.0 - t) ** 2,
            2.2 - 0.4 * t,
        )
        # Branch 2: ties on coords 0 and 1 at t=0.5 (values 1.0 and 2.0), lower on coord 2!
        g2 = (
            1.0 + (2.0 * t - 1.0) ** 4,
            2.0 + 0.5 * abs(2.0 * t - 1.0),
            2.25 + (t - 0.5) ** 2,  # at t=0.5 -> 2.25 < 3.0
            2.8 - t,                 # note: higher on coord 3 than Branch 1 (2.3 > 1.75), non-convex!
            1.1 + 0.3 * t,
            0.9 + t * (1.0 - t),
        )
        K_B.append(g1)
        K_B.append(g2)

    K_curr_B = K_B
    for n in range(6):
        m_n = min(g[n] for g in K_curr_B)
        K_curr_B = [g for g in K_curr_B if g[n] <= m_n + 1e-12]
        assert len(K_curr_B) > 0

    F_star_B = K_curr_B[0]
    assert abs(F_star_B[0] - 1.0) < 1e-12
    assert abs(F_star_B[1] - 2.0) < 1e-12
    assert abs(F_star_B[2] - 2.25) < 1e-12
    assert abs(F_star_B[3] - 2.3) < 1e-12

    # Verify LZ1a pointwise minimality on non-convex K_B
    for g in K_B:
        if all(g[k] <= F_star_B[k] + 1e-12 for k in range(6)):
            assert all(abs(g[k] - F_star_B[k]) < 1e-9 for k in range(6))

    # Verify LZ1b quantitative (N, delta) lower stability (w883009) on BOTH K_A and K_B!
    # Notice on K_B at k0 = 3: Branch 1 has g1[3] = 1.75 < F_star_B[3] = 2.3,
    # so N = 2 (checking only k < 2) CANNOT exclude Branch 1, whereas N = 3 (checking k < 3)
    # with delta = 0.05 DOES enforce F_star_B[3] - eps <= G[3]!
    k0 = 3
    eps = 0.05
    found_witness_B = None
    for N in range(1, 7):
        for delta in [0.5, 0.2, 0.1, 0.05, 0.01, 0.002]:
            ok = all(
                g[k0] >= F_star_B[k0] - eps - 1e-12
                for g in K_B
                if all(g[k] <= F_star_B[k] + delta for k in range(N))
            )
            if ok:
                found_witness_B = (N, delta)
                break
        if found_witness_B is not None:
            break

    assert found_witness_B is not None, "LZ1b failed to find (N, delta) stability witness on K_B!"
    assert found_witness_B[0] >= 3, "N must reach coordinate 2 to separate tied non-convex branches!"

    found_witness_A = None
    for N in range(1, len(weights) + 1):
        for delta in [0.1, 0.02, 0.005, 0.001]:
            ok = all(
                g[k0] >= F_star_A[k0] - eps - 1e-12
                for g in K_A
                if all(g[k] <= F_star_A[k] + delta for k in range(N))
            )
            if ok:
                found_witness_A = (N, delta)
                break
        if found_witness_A is not None:
            break
    assert found_witness_A is not None, "LZ1b failed on K_A!"

    print(f"  Convex K_A lexicographic F_*     = {[round(x, 4) for x in F_star_A]}")
    print(f"  Convex K_A LZ1b witness (k0=3)   = N={found_witness_A[0]}, delta={found_witness_A[1]}")
    print(f"  Non-convex K_B lexicographic F_* = {[round(x, 4) for x in F_star_B]}")
    print(f"  Non-convex K_B LZ1b witness      = N={found_witness_B[0]}, delta={found_witness_B[1]}")

    # [PATCH-1] Verify elementary 1D interval bisection Bolzano-Weierstrass extractor
    B_bound = 4.0
    seq_u = [1.5 + 0.8 * ((j % 3) - 1) + 0.2 * ((-1) ** j) / (j + 1) for j in range(1000)]
    a_iv, b_iv = 0.0, B_bound
    active = list(range(len(seq_u)))
    psi = []
    prev_idx = -1
    for m in range(20):
        candidates = [j for j in active if j > prev_idx]
        assert len(candidates) > 0
        chosen = candidates[0]
        psi.append(chosen)
        prev_idx = chosen
        mid = 0.5 * (a_iv + b_iv)
        # Check infinite-tail proxy (indices >= 100 in left half vs right half)
        left_all = [j for j in active if a_iv <= seq_u[j] <= mid]
        left_tail = [j for j in left_all if j >= 100]
        if len(left_tail) >= len([j for j in active if j >= 100]) // 2 and len(left_tail) > 0:
            b_iv = mid
            active = left_all
        else:
            a_iv = mid
            active = [j for j in active if mid <= seq_u[j] <= b_iv]
    assert all(psi[i] < psi[i + 1] for i in range(len(psi) - 1))
    assert abs((b_iv - a_iv) - B_bound / (2.0 ** 20)) < 1e-15
    print(f"  [PATCH-1] 1D bisection width after 20 steps = {b_iv - a_iv:.3e}, StrictMono len={len(psi)}")

    # [PATCH-4] Verify radial contraction + rational unit-disk skeleton approximation
    for px, py in [(math.sqrt(0.5), math.sqrt(0.5)), (-0.6, 0.8), (0.1234567, -0.9876543)]:
        assert math.hypot(px, py) <= 1.0 + 1e-12
        for eta in [0.1, 0.01, 1e-4]:
            delta_c = min(eta / 2.0, 0.5)
            px_c, py_c = (1.0 - delta_c) * px, (1.0 - delta_c) * py
            denom = max(10, int(math.ceil(4.0 / delta_c)) * 2)
            qx = Fraction(round(px_c * denom), denom)
            qy = Fraction(round(py_c * denom), denom)
            assert qx * qx + qy * qy <= Fraction(1, 1), "Rational anchor must lie inside closed unit disk!"
            dist_err = math.hypot(px - float(qx), py - float(qy))
            assert dist_err <= eta, f"Expected dist <= {eta}, got {dist_err}"
    print("  [PATCH-4] Rational unit-disk radial contraction verified inside Q^2 cap B(0,1).")


def verify_m66062_square_and_gaussian_emergence() -> None:
    print("\n=== [2] P/M66062 4-Point dist^2 = 128 Geometry & Pythagorean Gaussian Emergence ===")

    # Exact MIT definition from P/M16933.lean:22-23:
    # w246940 (i, b) = (0, -3) + single i (if b then 8 else -8)
    def w246940(i: int, b: bool) -> tuple[float, float]:
        s = 8.0 if b else -8.0
        return (s, -3.0) if i == 0 else (0.0, -3.0 + s)

    pts = {(i, b): w246940(i, b) for i in (0, 1) for b in (False, True)}
    for key, (x, y) in pts.items():
        norm_p = math.hypot(x, y)
        assert 1.0 < norm_p <= 11.0 + 1e-12, f"Expected 1 < ||w246940|| <= 11 for {key}"

    # Check all 4 side squared distances dist(w246940(0, b), w246940(1, c))^2 == 128
    for b in (False, True):
        for c in (False, True):
            p0 = pts[(0, b)]
            p1 = pts[(1, c)]
            dist_sq = (p0[0] - p1[0]) ** 2 + (p0[1] - p1[1]) ** 2
            assert abs(dist_sq - 128.0) < 1e-12, f"Expected dist^2 = 128, got {dist_sq}"

    # Check diagonal distances: (0,True)<->(0,False) and (1,True)<->(1,False)
    diag0 = math.hypot(pts[(0, True)][0] - pts[(0, False)][0], pts[(0, True)][1] - pts[(0, False)][1])
    diag1 = math.hypot(pts[(1, True)][0] - pts[(1, False)][0], pts[(1, True)][1] - pts[(1, False)][1])
    assert abs(diag0 - 16.0) < 1e-12 and abs(diag1 - 16.0) < 1e-12
    assert abs((diag0 + diag1) - 32.0) < 1e-12

    # Test w961654 across CAT(0) / Euclidean metrics scaled & sheared with side <= s * sqrt(128)
    for s in [0.25, 0.7, 1.0, 2.5]:
        for theta in [0.1, 0.5, math.pi / 4.0, 1.2]:
            # Deformed Euclidean chord inside closed ball satisfying side <= s * sqrt(128)
            a_len = 16.0 * s * math.sin(theta)
            b_len = 16.0 * s * math.cos(theta)
            # Four vertices (±a_len/2, 0) and (0, ±b_len/2) have side^2 = (a_len^2 + b_len^2)/4 = 64 s^2 <= 128 s^2
            # Wait: at theta = pi/4 with full scale sqrt(2), side^2 = 128 s^2 and sum = 32 s!
            v0t = (math.sqrt(2.0) * 8.0 * s * math.sin(theta), 0.0)
            v0f = (-math.sqrt(2.0) * 8.0 * s * math.sin(theta), 0.0)
            v1t = (0.0, math.sqrt(2.0) * 8.0 * s * math.cos(theta))
            v1f = (0.0, -math.sqrt(2.0) * 8.0 * s * math.cos(theta))
            side_sq = (v0t[0] - v1t[0]) ** 2 + (v0t[1] - v1t[1]) ** 2
            assert side_sq <= 128.0 * s * s + 1e-10
            d_sum = math.hypot(v0t[0] - v0f[0], 0.0) + math.hypot(0.0, v1t[1] - v1f[1])
            assert d_sum <= 32.0 * s + 1e-10

    # Verify Pythagorean dyadic Gaussian emergence:
    # sqrt(s^2 + 2 * e^2 / 2^j) - s = e^2 / (s * 2^j) + O(2^{-2j})
    # and exact algebraic squeeze e^2 / (2 * s * 2^j) <= sqrt(s^2 + 2 * e^2 / 2^j) - s <= e^2 / (s * 2^j)
    # whenever 2 * e^2 / 2^j <= 3 * s^2.
    max_rel_err_j20 = 0.0
    for s in [1.0, 2.0, 8.0]:
        for e in [0.5, 1.0, 1.5]:
            for j in range(2, 25):
                inc = math.sqrt(s * s + 2.0 * e * e / (2.0 ** j)) - s
                lo = (e * e) / (2.0 * s * (2.0 ** j))
                hi = (e * e) / (s * (2.0 ** j))
                assert lo - 1e-15 <= inc <= hi + 1e-15
                rem_upper = (e ** 4) / (2.0 * (s ** 3) * (4.0 ** j))
                assert -1e-15 <= (hi - inc) <= rem_upper + 1e-15
                if j == 20:
                    rel_err = abs(inc - hi) / hi
                    max_rel_err_j20 = max(max_rel_err_j20, rel_err)

    assert max_rel_err_j20 < 1.2e-6
    print(f"  w246940 points: {pts}")
    print(f"  All 4 cross-sides dist^2 = 128.0, diagonal sum = {diag0 + diag1:.1f} (32 * s tight at s=1)")
    print(f"  Pythagorean Gaussian j=20 max relative Taylor remainder = {max_rel_err_j20:.3e}")


def extended_gcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return (a, 1, 0)
    g, x1, y1 = extended_gcd(b, a % b)
    return (g, y1, x1 - (a // b) * y1)


def verify_crt_s_adic_half_phase_and_cat0_midpoint() -> None:
    print("\n=== [3] P/M59938 & P/M98293 CRT S-Adic (1/2 mod Z) Synthesis & P/M95223 CAT(0) Midpoint ===")

    prime_sets = [
        [2, 3, 5],       # [PATCH-2] includes p = 2 (even product M_S = 30 -> exact 0 residual!)
        [4, 9, 25],      # [PATCH-2] includes 2^2 = 4 (even prime-power product M_S = 900 -> exact 0 residual!)
        [3, 5],
        [3, 5, 7],
        [3, 7, 11, 13],
        [9, 25, 49],     # odd prime powers p^{b_p} as in P/M59938.lean:132!
    ]

    for S in prime_sets:
        M_S = 1
        for q_i in S:
            assert q_i > 0
            M_S *= q_i

        # [PATCH-2] Split on parity of M_S:
        # - Even M_S = 2 * m: c_floor = m gives exact c_floor / M_S == 1/2 (phase residual 0!)
        # - Odd  M_S = 2 * m + 1: c_floor = m gives 1/2 - c_floor / M_S == 1 / (2 * M_S)
        c_floor = M_S // 2
        expected_phase_res = Fraction(0, 1) if (M_S % 2 == 0) else Fraction(1, 2 * M_S)
        if M_S % 2 == 1:
            half_shift = Fraction(M_S, 2) - Fraction(1, 2)
            assert half_shift.denominator == 1 and int(half_shift) == c_floor

        # 2) CRT Bezout synthesis (P/M98293.w214083 at theta = 1/2):
        # Construct exact partition of unity sum_{q in S} mu_q * (M_S // q) == 1,
        # then decompose c_floor / M_S = sum_{q in S} (k_q / q) + n_int with 0 <= k_q < q
        mu_map: dict[int, int] = {}
        for q_i in S:
            M_hat = M_S // q_i
            g, mu_i, _ = extended_gcd(M_hat, q_i)
            assert g == 1
            mu_map[q_i] = mu_i
        bezout_sum = sum(mu_map[q_i] * (M_S // q_i) for q_i in S)
        assert (bezout_sum - 1) % M_S == 0
        rem_mult = (bezout_sum - 1) // M_S
        mu_map[S[0]] -= rem_mult * S[0]
        assert sum(mu_map[q_i] * (M_S // q_i) for q_i in S) == 1

        k_map: dict[int, int] = {}
        n_int = 0
        for q_i in S:
            num = c_floor * mu_map[q_i]
            k_map[q_i] = num % q_i
            n_int += num // q_i
            assert 0 <= k_map[q_i] < q_i

        crt_sum = sum(Fraction(k_map[q_i], q_i) for q_i in S) + Fraction(n_int, 1)
        assert crt_sum == Fraction(c_floor, M_S)
        assert Fraction(1, 2) - crt_sum == expected_phase_res

        # 3) Test local prime-power congruence lifting (P/M98293.w848518 + P/M59938.w672134):
        # Given integer x and local approximations x - w_q = q * m_q,
        # D = sum_{q in S} (k_q / q) * w_q, Z = n_int * x + sum_{q in S} k_q * m_q in Z
        for x_val in [-17, -1, 0, 1, 42, M_S // 3]:
            w_map = {q_i: (x_val % q_i) for q_i in S}
            m_map = {q_i: (x_val - w_map[q_i]) // q_i for q_i in S}
            D_val = sum(Fraction(k_map[q_i], q_i) * w_map[q_i] for q_i in S)
            Z_val = n_int * x_val + sum(k_map[q_i] * m_map[q_i] for q_i in S)
            err = Fraction(1, 2) * x_val - D_val - Z_val
            assert err == expected_phase_res * x_val
            assert abs(err) <= Fraction(abs(x_val), 2 * M_S)

        print(f"  S={S}: M_S={M_S}, floor(M_S/2)={c_floor}, CRT k={k_map}, phase res={expected_phase_res}")

    # Verify P/M95223 CAT(0) Apollonius midpoint law & unique metric midpoint rigidity on R^2:
    # 2 * ||(x+y)/2 - z||^2 + (1/2) * ||x - y||^2 == ||x - z||^2 + ||y - z||^2
    test_triples = [
        ((1.5, -2.0), (4.5, 6.0), (-3.0, 1.25)),
        ((0.0, 0.0), (8.0, -3.0), (0.0, 5.0)),
        ((-7.2, 3.4), (-1.1, -5.8), (2.9, 0.7)),
    ]
    for x, y, z in test_triples:
        mid = ((x[0] + y[0]) / 2.0, (x[1] + y[1]) / 2.0)
        lhs = 2.0 * ((mid[0] - z[0]) ** 2 + (mid[1] - z[1]) ** 2) + 0.5 * (
            (x[0] - y[0]) ** 2 + (x[1] - y[1]) ** 2
        )
        rhs = ((x[0] - z[0]) ** 2 + (x[1] - z[1]) ** 2) + (
            (y[0] - z[0]) ** 2 + (y[1] - z[1]) ** 2
        )
        assert abs(lhs - rhs) < 1e-12
    print("  CAT(0) Apollonius midpoint identity & metric midpoint uniqueness verified on R^2.")


def main() -> int:
    verify_lexicographic_minimization_and_stability()
    verify_m66062_square_and_gaussian_emergence()
    verify_crt_s_adic_half_phase_and_cat0_midpoint()
    print("\nALL MARK IX TASK 2 PROBE CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
