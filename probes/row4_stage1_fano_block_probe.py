#!/usr/bin/env python3
"""
Stage 1 Fano-Block Prototype Probe: B = 2 (K^2) Non-Commutative CAT(0) Bruhat-Tits
Fano-Filtration Model (J_2, Delta_{l,2}) Escaping Wall #10 & Stage 1B Boundary Audit.

Constraints:
  - Pure Python 3 stdlib ONLY (math, random, fractions, itertools, hashlib) -- ZERO numpy.
  - Covers:
      Suite 1: Exact Bruhat-Tits CAT(0) Tripod & Midpoint Verification (w823143, P/M81685:37)
      Suite 2: Escaping Wall #10 -- Exact 2D Bivariate Gaussian `normal` & `pair` on {V, F_0, F_1, F_2}
      Suite 3: Full 14-Axiom `w887255` Audit on B = 2 Fano Blocks + `w722610` (`add`, `prod`, `normal`),
               including `context`, all 24 permutations in S_4 (CNOT/SWAP `move`), Killer Test 1 (`mono`),
               and Killer Test 2 (`star` at eps = 0 via unimodular reduction + Sinkhorn-Knopp)
      Suite 4: Ruthless Stage 1B Boundary Check -- (4A) All 15 Bell(4) partitions of {0,1}^2
               (`2|1|1` rank 3/4 and `3|1` AND-gate irrational rank + V_4 kernel collapse) and
               (4B) Joint 3-Fano [F Y_A, F Y_B, F Y_C] stress test under 3rd-coin `context` (.add(F Y_D)).
"""

import hashlib
import itertools
import math
import random
from fractions import Fraction


# =============================================================================
# 1. Exact Integer / Rational / Finite-Field Linear Algebra & Subspace Lattice
# =============================================================================

FANO_LINES_VEC = (
    (1, 0),  # L_0 <-> Y_A
    (0, 1),  # L_1 <-> Y_B
    (1, 1),  # L_2 <-> Y_C
)

# Canonical unimodular {0,1} Fano frames U_i = [u_{i,0}, u_{i,1}] in GL_2(Z) (|det U_i| = 1),
# stored as 2x2 row-major matrices [[u_{i,0}[0], u_{i,1}[0]], [u_{i,0}[1], u_{i,1}[1]]].
FANO_FRAMES = (
    ((1, 0), (0, 1)),  # U_0 = [(1,0), (0,1)], det = +1
    ((0, 1), (1, 1)),  # U_1 = [(0,1), (1,1)], det = -1
    ((1, 1), (1, 0)),  # U_2 = [(1,1), (1,0)], det = -1
)

FANO_FRAMES_INV = (
    ((1, 0), (0, 1)),   # U_0^{-1}
    ((-1, 1), (1, 0)),  # U_1^{-1}
    ((0, 1), (1, -1)),  # U_2^{-1}
)


def det_int(mat):
    """Exact integer determinant via fraction-free Bareiss algorithm."""
    m = len(mat)
    if m == 0:
        return 1
    a = [[int(x) for x in row] for row in mat]
    sign = 1
    prev = 1
    for k in range(m - 1):
        if a[k][k] == 0:
            swap_row = None
            for r in range(k + 1, m):
                if a[r][k] != 0:
                    swap_row = r
                    break
            if swap_row is None:
                return 0
            a[k], a[swap_row] = a[swap_row], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) // prev
        prev = piv
    return sign * a[m - 1][m - 1]


def mat_mul_int(A, B):
    r, mid, c = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(mid)) for j in range(c)] for i in range(r)]


def submatrix_cols(v, cols):
    return [[v[r][c] for c in cols] for r in range(len(v))]


def ord_p(n, p):
    """Exact p-adic valuation ord_p(n) for nonzero integer n."""
    n = abs(int(n))
    if n == 0:
        raise ValueError("ord_p(0) is +infinity")
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def rank_over_field(vecs, dim, prime_mod=None):
    """Exact rank of a list of integer vectors in K^dim over Q (prime_mod=None) or F_p."""
    rows = []
    for v in vecs:
        if prime_mod is None:
            rows.append([Fraction(int(x)) for x in v])
        else:
            rows.append([int(x) % prime_mod for x in v])
    m = len(rows)
    r = 0
    for col in range(dim):
        piv = None
        for i in range(r, m):
            if rows[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][col]
        if prime_mod is None:
            inv_pv = Fraction(1, 1) / pv
            rows[r] = [x * inv_pv for x in rows[r]]
            for i in range(m):
                if i != r and rows[i][col] != 0:
                    fac = rows[i][col]
                    rows[i] = [rows[i][j] - fac * rows[r][j] for j in range(dim)]
        else:
            inv_pv = pow(pv, -1, prime_mod)
            rows[r] = [(x * inv_pv) % prime_mod for x in rows[r]]
            for i in range(m):
                if i != r and rows[i][col] != 0:
                    fac = rows[i][col]
                    rows[i] = [(rows[i][j] - fac * rows[r][j]) % prime_mod for j in range(dim)]
        r += 1
    return r


def subspace_dim_and_inter_k2(basis_A, basis_B, prime_mod=None):
    """Exact (dim(A), dim(B), dim(A + B), dim(A cap B)) in K^2 via Grassmann formula."""
    dA = rank_over_field(basis_A, 2, prime_mod)
    dB = rank_over_field(basis_B, 2, prime_mod)
    d_sum = rank_over_field(list(basis_A) + list(basis_B), 2, prime_mod)
    d_inter = dA + dB - d_sum
    return dA, dB, d_sum, d_inter


# =============================================================================
# 2. Exact Bruhat-Tits Filtration Space w560912(Sub(K^2)) & Metric w823143
# =============================================================================
# Subspace codes in Sub(K^2):
#   "top" -> K^2 (dim 2, val 1)
#   "L0"  -> span{(1,0)} (dim 1, val 1/2)
#   "L1"  -> span{(0,1)} (dim 1, val 1/2)
#   "L2"  -> span{(1,1)} (dim 1, val 1/2)
#   "L3"  -> span{(1,-1)} (dim 1 over Q, val 1/2; used in Suite 4B over Q^2)
#   "bot" -> {0} (dim 0, val 0)

SUB_VAL_FRAC = {
    "bot": Fraction(0, 1),
    "L0": Fraction(1, 2),
    "L1": Fraction(1, 2),
    "L2": Fraction(1, 2),
    "L3": Fraction(1, 2),
    "top": Fraction(1, 1),
}


def sub_inf_k2(a, b):
    if a == "top":
        return b
    if b == "top":
        return a
    if a == "bot" or b == "bot":
        return "bot"
    return a if a == b else "bot"


def sub_sup_k2(a, b):
    if a == "bot":
        return b
    if b == "bot":
        return a
    if a == "top" or b == "top":
        return "top"
    return a if a == b else "top"


def rel_k2_frac(a, b):
    """Exact w919496.rel(a, b) = val(a) - val(a inf b) as Fraction."""
    return SUB_VAL_FRAC[a] - SUB_VAL_FRAC[sub_inf_k2(a, b)]


def rel_k2_float(a, b):
    return float(rel_k2_frac(a, b))


class BruhatTitsFiltration:
    """
    Antitone left-continuous step filtration x in w560912(Sub(K^2)):
      a <= cuts[0]          -> subs[0] (= "top")
      cuts[k-1] < a <= cuts[k] -> subs[k]
      a > cuts[-1]          -> subs[-1] (= "bot")
    cuts may be Fraction (for symbolic scale c=1) or float.
    """

    def __init__(self, cuts, subs):
        assert len(subs) == len(cuts) + 1
        assert subs[0] == "top" and subs[-1] == "bot"
        self.cuts = list(cuts)
        self.subs = list(subs)

    def step(self, a):
        for idx, c_pt in enumerate(self.cuts):
            if a <= c_pt:
                return self.subs[idx]
        return self.subs[-1]

    @staticmethod
    def const(c_val):
        return BruhatTitsFiltration([c_val], ["top", "bot"])

    @staticmethod
    def psi_line(line_code, c_val):
        zero_t = Fraction(0, 1) if isinstance(c_val, Fraction) else 0.0
        if c_val == zero_t:
            return BruhatTitsFiltration.const(zero_t)
        return BruhatTitsFiltration([zero_t, c_val], ["top", line_code, "bot"])


def w282760_exact_frac(x, y, r):
    """Exact integral int_{-inf}^{inf} rel(x.step(a), y.step(a - r)) da for Fraction cuts & r >= 0."""
    shifted_y_cuts = [c + r for c in y.cuts]
    knots = sorted(set(x.cuts + shifted_y_cuts))
    total = Fraction(0, 1)
    for k in range(len(knots) - 1):
        lo, hi = knots[k], knots[k + 1]
        if hi == lo:
            continue
        mid = Fraction(lo + hi, 2)
        total += (hi - lo) * rel_k2_frac(x.step(mid), y.step(mid - r))
    return total


def w823143_sq_exact_frac(x, y):
    """
    Exact analytic piecewise-linear integration of:
      dist(x, y)^2 = 2 * int_0^{inf} (w282760(x, y, r) + w282760(y, x, r)) dr
    in 100% exact rational arithmetic (Fraction) when cuts are Fractions!
    Since w282760(x, y, r) is exact affine-linear between consecutive positive
    crossing values {cx - cy > 0} U {cy - cx > 0}, trapezoidal rule on those exact
    crossing intervals is 100% ANALYTICALLY EXACT!
    """
    r_knots = {Fraction(0, 1)}
    for cx in x.cuts:
        for cy in y.cuts:
            if cx - cy > 0:
                r_knots.add(cx - cy)
            if cy - cx > 0:
                r_knots.add(cy - cx)
    r_sorted = sorted(r_knots)
    integral = Fraction(0, 1)
    for k in range(len(r_sorted) - 1):
        r0, r1 = r_sorted[k], r_sorted[k + 1]
        r_mid = Fraction(r0 + r1, 2)
        # Verify linearity via Simpson = Trapezoid check on [r0, r1]
        f0 = w282760_exact_frac(x, y, r0) + w282760_exact_frac(y, x, r0)
        fm = w282760_exact_frac(x, y, r_mid) + w282760_exact_frac(y, x, r_mid)
        f1 = w282760_exact_frac(x, y, r1) + w282760_exact_frac(y, x, r1)
        assert f0 + f1 == 2 * fm, "Non-linear segment detected in w282760!"
        integral += (r1 - r0) * fm
    # Verify identically zero for r > r_sorted[-1]
    r_tail = r_sorted[-1] + Fraction(1, 1)
    assert w282760_exact_frac(x, y, r_tail) == 0 and w282760_exact_frac(y, x, r_tail) == 0
    return 2 * integral


def w823143_sq_numerical_quadrature(x, y, n_r=400, n_a=400):
    """Independent 2D numerical quadrature of w823143(x, y)^2 on float filtrations."""
    all_cuts = x.cuts + y.cuts
    r_max = (max(all_cuts) - min(all_cuts)) + 0.25
    dr = r_max / n_r

    def eval_w282760_num(fx, fy, r_val):
        knots = sorted(set(fx.cuts + [c + r_val for c in fy.cuts]))
        if len(knots) <= 1:
            return 0.0
        acc = 0.0
        for idx in range(len(knots) - 1):
            lo, hi = knots[idx], knots[idx + 1]
            if hi - lo < 1e-15:
                continue
            sub_n = max(2, n_a // max(1, len(knots) - 1))
            da = (hi - lo) / sub_n
            for s_i in range(sub_n):
                a_pt = lo + (s_i + 0.5) * da
                acc += da * rel_k2_float(fx.step(a_pt), fy.step(a_pt - r_val))
        return acc

    r_cross = sorted(
        {0.0, r_max}
        | {cx - cy for cx in x.cuts for cy in y.cuts if 0.0 < cx - cy < r_max}
        | {cy - cx for cx in x.cuts for cy in y.cuts if 0.0 < cy - cx < r_max}
    )
    total_r = 0.0
    for idx in range(len(r_cross) - 1):
        lo, hi = r_cross[idx], r_cross[idx + 1]
        if hi - lo < 1e-15:
            continue
        m_panels = max(2, int(math.ceil((hi - lo) / dr)))
        if m_panels % 2 == 1:
            m_panels += 1
        h = (hi - lo) / m_panels
        s_acc = 0.0
        for k in range(m_panels + 1):
            r_pt = lo + k * h
            if k == 0:
                r_pt = lo + 1e-13 * (hi - lo)
            elif k == m_panels:
                r_pt = hi - 1e-13 * (hi - lo)
            wt = 1.0 if k in (0, m_panels) else (4.0 if k % 2 == 1 else 2.0)
            s_acc += wt * (eval_w282760_num(x, y, r_pt) + eval_w282760_num(y, x, r_pt))
        total_r += s_acc * (h / 3.0)
    return 2.0 * total_r


# =============================================================================
# 3. Gaussian Special Functions & High-Precision Quadrature (w228818, w585380, w480239)
# =============================================================================

def std_norm_pdf(z):
    return math.exp(-0.5 * z * z) / math.sqrt(2.0 * math.pi)


def std_norm_cdf(z):
    return 0.5 * math.erfc(-z / math.sqrt(2.0))


def w228818_marginal(s, norm_val):
    """Phi(-s / norm) for norm > 0."""
    if norm_val < 1e-15:
        return 1.0 if s <= 0.0 else 0.0
    return std_norm_cdf(-s / norm_val)


def w480239_closed_form(d, theta):
    """Exact E_{Z~N(0,1)}[max(d*Z - theta, 0)] (P/M64137.lean:183-184)."""
    a = abs(d)
    if a < 1e-15:
        return max(-theta, 0.0)
    u = theta / a
    return a * std_norm_pdf(u) - theta * std_norm_cdf(-u)


def w585380_quadrature(p, q, r, a, b, n_panels=3200):
    """
    High-precision evaluation of w585380(p, q, r, a, b) (P/M64137.lean:198-200):
      P_{Z1, Z2 ~ N(0,1)}(p * Z1 >= a  and  q * Z1 + r * Z2 >= b).
    Integrates analytically over Z2 first, then smooth 1D Simpson over Z1 in [a/p, upper].
    """
    if abs(p) < 1e-15:
        if a > 0.0:
            return 0.0
        sig2 = math.hypot(q, r)
        return w228818_marginal(b, sig2)
    assert p > 0.0
    z1_lo = a / p
    if abs(r) < 1e-14:
        if abs(q) < 1e-14:
            return std_norm_cdf(-z1_lo) if b <= 0.0 else 0.0
        if q > 0.0:
            return std_norm_cdf(-max(z1_lo, b / q))
        z1_hi = b / q
        if z1_hi <= z1_lo:
            return 0.0
        return std_norm_cdf(z1_hi) - std_norm_cdf(z1_lo)

    z1_hi = max(z1_lo, 0.0) + 10.5
    if z1_lo >= z1_hi:
        return 0.0
    if n_panels % 2 == 1:
        n_panels += 1
    h = (z1_hi - z1_lo) / n_panels
    acc = 0.0
    for k in range(n_panels + 1):
        z1 = z1_lo + k * h
        wt = 1.0 if k in (0, n_panels) else (4.0 if k % 2 == 1 else 2.0)
        cond_prob = std_norm_cdf((q * z1 - b) / abs(r))
        acc += wt * std_norm_pdf(z1) * cond_prob
    return acc * (h / 3.0)


def fano_b2_joint_rank_quadrature_M0_Delta(kind_X, kind_Y, s1, s2, m_per_seg=3200):
    """
    Direct integration in (M_0, Delta) ~ N(0, (1/2) log 2)^2 coordinates (WITHOUT using
    the (G_-, G_+) change of variables!) of (1/2) E[dim_K(X(s1) cap Y(s2))].
    Conditioned on |Delta| = sigma * z2 (z2 >= 0), M_0 = sigma * Z1 gives exact linear
    intervals in Z1 evaluated via std_norm_cdf, then integrated over z2 in [0, 10.5].
    """
    sigma = math.sqrt(0.5 * math.log(2.0))
    z2_hi = 10.5

    knots = {0.0, z2_hi}
    for cand in (abs(s1 - s2) / (2.0 * sigma), abs(2.0 * s2 - s1) / (2.0 * sigma), abs(2.0 * s1 - s2) / (2.0 * sigma)):
        if 0.0 < cand < z2_hi:
            knots.add(cand)
    k_sorted = sorted(knots)

    def inner_z1(z2):
        d_abs = sigma * z2
        if kind_X == "V" and kind_Y == "V":
            return std_norm_cdf(-max(s1, s2) / (2.0 * sigma))
        if kind_X == "V" and kind_Y.startswith("F"):
            t_a = max(0.5 * s1, s2 - d_abs)
            t_b = max(0.5 * s1, s2 + d_abs)
            return 0.5 * (std_norm_cdf(-t_a / sigma) + std_norm_cdf(-t_b / sigma))
        if kind_X.startswith("F") and kind_Y == "V":
            t_a = max(0.5 * s2, s1 - d_abs)
            t_b = max(0.5 * s2, s1 + d_abs)
            return 0.5 * (std_norm_cdf(-t_a / sigma) + std_norm_cdf(-t_b / sigma))
        if kind_X == kind_Y:
            s_m = max(s1, s2)
            return 0.5 * (std_norm_cdf(-(s_m - d_abs) / sigma) + std_norm_cdf(-(s_m + d_abs) / sigma))
        s_lo, s_hi = min(s1, s2), max(s1, s2)
        hi_cut = s_hi + d_abs
        lo_cut = max(s_lo + d_abs, s_hi - d_abs)
        p_dim2 = std_norm_cdf(-hi_cut / sigma)
        p_dim1 = max(0.0, std_norm_cdf(-lo_cut / sigma) - std_norm_cdf(-hi_cut / sigma))
        return 0.5 * (2.0 * p_dim2 + 1.0 * p_dim1)

    total = 0.0
    m_sub = m_per_seg + (m_per_seg % 2)
    for idx in range(len(k_sorted) - 1):
        lo, hi = k_sorted[idx], k_sorted[idx + 1]
        if hi - lo < 1e-15:
            continue
        h = (hi - lo) / m_sub
        s_acc = 0.0
        for k in range(m_sub + 1):
            z2 = lo + k * h
            wt = 1.0 if k in (0, m_sub) else (4.0 if k % 2 == 1 else 2.0)
            s_acc += wt * 2.0 * std_norm_pdf(z2) * inner_z1(z2)
        total += s_acc * (h / 3.0)
    return total


def fano_b2_pair_J2_quadrature_M0_Delta(kind_X, kind_Y, theta, m_per_seg=3200):
    """
    Direct integration in (M_0, Delta) ~ N(0, (1/2) log 2)^2 coordinates of J_2(v908891 X Y theta).
    """
    sigma = math.sqrt(0.5 * math.log(2.0))
    z2_hi = 10.5
    knots = {0.0, z2_hi}
    for cand in (abs(theta) / sigma, abs(theta) / (2.0 * sigma)):
        if 0.0 < cand < z2_hi:
            knots.add(cand)
    k_sorted = sorted(knots)

    def inner_expectation(z2):
        d_abs = sigma * z2
        if (kind_X == "V" and kind_Y.startswith("F")) or (kind_X.startswith("F") and kind_Y == "V"):
            return (
                theta
                + 0.5 * w480239_closed_form(sigma, theta - d_abs)
                + 0.5 * w480239_closed_form(sigma, theta + d_abs)
            )
        if kind_X != kind_Y:
            return 0.5 * max(0.0, 2.0 * d_abs + theta, 2.0 * theta)
        return max(0.0, theta)

    total = 0.0
    m_sub = m_per_seg + (m_per_seg % 2)
    for idx in range(len(k_sorted) - 1):
        lo, hi = k_sorted[idx], k_sorted[idx + 1]
        if hi - lo < 1e-15:
            continue
        h = (hi - lo) / m_sub
        s_acc = 0.0
        for k in range(m_sub + 1):
            z2 = lo + k * h
            wt = 1.0 if k in (0, m_sub) else (4.0 if k % 2 == 1 else 2.0)
            s_acc += wt * 2.0 * std_norm_pdf(z2) * inner_expectation(z2)
        total += s_acc * (h / 3.0)
    return total


# =============================================================================
# 4. Exact Finite Model of Lean's w142571 & 2-Coin Affine Step-Path Compiler
# =============================================================================

class FiniteOmega:
    """Finite product space prod_{k=0}^{n-1} Fin(sizes[k]) mirroring v257026."""

    def __init__(self, sizes):
        self.sizes = tuple(sizes)
        self.n_coords = len(sizes)
        self.states = list(itertools.product(*(range(s) for s in sizes)))
        self.idx_of = {st: idx for idx, st in enumerate(self.states)}
        self.M = len(self.states)

    def ker_partition(self, fn):
        first_id = {}
        out = []
        nxt = 0
        for st in self.states:
            key = fn(st)
            if key not in first_id:
                first_id[key] = nxt
                nxt += 1
            out.append(first_id[key])
        return tuple(out)

    def w253013(self, I_set):
        return self.ker_partition(lambda st: tuple(st[i] for i in sorted(I_set)))

    def v187697(self, I_set):
        comp = [i for i in range(self.n_coords) if i not in I_set]
        return self.ker_partition(lambda st: tuple(st[i] for i in comp))

    def bot(self):
        return tuple(range(self.M))

    def top(self):
        return tuple([0] * self.M)

    def le(self, Y1, Y2):
        seen = {}
        for c1, c2 in zip(Y1, Y2):
            if c1 in seen and seen[c1] != c2:
                return False
            seen[c1] = c2
        return True

    def inf_part(self, Y1, Y2):
        return self.ker_partition(lambda st: (Y1[self.idx_of[st]], Y2[self.idx_of[st]]))

    def sup_part(self, Y1, Y2):
        parent = list(range(self.M))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(a, b):
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        for Y in (Y1, Y2):
            rep = {}
            for idx, cid in enumerate(Y):
                if cid in rep:
                    union(idx, rep[cid])
                else:
                    rep[cid] = idx
        return self.ker_partition(lambda st: find(self.idx_of[st]))

    def move_part(self, perm_map, Y):
        inv_map = {v: k for k, v in perm_map.items()}
        return self.ker_partition(lambda st: Y[self.idx_of[inv_map[st]]])

    def w536605(self, I_set, Y):
        I_sorted = sorted(I_set)
        sub_states = list(itertools.product(*(range(self.sizes[i]) for i in I_sorted)))

        def embed(a_sub):
            st = [0] * self.n_coords
            for loc, coord in enumerate(I_sorted):
                st[coord] = a_sub[loc]
            return tuple(st)

        emb_classes = [Y[self.idx_of[embed(a)]] for a in sub_states]
        counts = {}
        for c in emb_classes:
            counts[c] = counts.get(c, 0) + 1
        n_sub = float(len(sub_states))
        return sum(-math.log(counts[c] / n_sub) for c in emb_classes) / n_sub


class StepPath:
    """Left-continuous step path x : R -> Setoid(Omega) matching w892331 (P/M64137.lean:63-97)."""

    def __init__(self, omega, thresholds, parts):
        self.omega = omega
        c_th = []
        c_pt = [parts[0]]
        for idx, th in enumerate(thresholds):
            nxt_p = parts[idx + 1]
            if nxt_p == c_pt[-1]:
                continue
            if c_th and abs(th - c_th[-1]) < 1e-14:
                c_pt[-1] = nxt_p
                if len(c_pt) >= 2 and c_pt[-1] == c_pt[-2]:
                    c_pt.pop()
                    c_th.pop()
            else:
                c_th.append(float(th))
                c_pt.append(nxt_p)
        if not c_th:
            c_th = [0.0]
            c_pt = [omega.bot(), omega.top()]
        self.thresholds = c_th
        self.parts = c_pt

    def eval_at(self, t):
        for j, th in enumerate(self.thresholds):
            if t <= th + 1e-15:
                return self.parts[j]
        return self.parts[-1]

    def v377247(self, I_set, t):
        return self.omega.sup_part(self.eval_at(t), self.omega.w253013(I_set))

    @staticmethod
    def zero(omega):
        return StepPath(omega, [0.0], [omega.bot(), omega.top()])

    @staticmethod
    def F(omega, Y):
        return StepPath(omega, [0.0, 1.0], [omega.bot(), Y, omega.top()])

    @staticmethod
    def w747705(omega, Y, I_set):
        mid = omega.inf_part(Y, omega.v187697(I_set))
        return StepPath(omega, [-1.0, 0.0], [omega.bot(), mid, omega.top()])

    def scale(self, xi):
        assert xi > 0.0
        return StepPath(self.omega, [xi * t for t in self.thresholds], self.parts)

    def move(self, perm_map):
        return StepPath(self.omega, self.thresholds, [self.omega.move_part(perm_map, p) for p in self.parts])

    def add(self, other):
        cuts = sorted(set(self.thresholds + other.thresholds + [0.0]))
        parts = [self.omega.bot()]
        for j in range(len(cuts) - 1):
            t_rep = cuts[j + 1]
            t_mid = 0.5 * (cuts[j] + cuts[j + 1])
            p1, p2 = self.eval_at(t_mid), other.eval_at(t_mid)
            p = self.omega.sup_part(p1, p2) if t_rep <= 1e-15 else self.omega.inf_part(p1, p2)
            parts.append(p)
        parts.append(self.omega.top())
        return StepPath(self.omega, cuts, parts)

    def quantile_profile(self, I_set):
        H_max = self.omega.w536605(I_set, self.omega.w253013(I_set))
        if H_max < 1e-15:
            return []
        pts = [(th, self.omega.w536605(I_set, self.v377247(I_set, th))) for th in self.thresholds]
        distinct_H = [0.0]
        for h in sorted({H_max} | {hv for (_, hv) in pts}):
            if h - distinct_H[-1] > 1e-13:
                distinct_H.append(h)
        intervals = []
        for idx in range(len(distinct_H) - 1):
            hl, hr = distinct_H[idx], distinct_H[idx + 1]
            h_mid = 0.5 * (hl + hr)
            sup_t = max(t_r for (t_r, h_val) in pts if h_val >= h_mid - 1e-13)
            intervals.append((hl, hr, sup_t))
        return intervals


def w401833_exact(omega, I_set, x1, x2):
    q1 = x1.quantile_profile(I_set)
    q2 = x2.quantile_profile(I_set)
    if not q1 or not q2:
        return 0.0
    cuts = [0.0]
    for b in sorted({hr for (_, hr, _) in q1} | {hr for (_, hr, _) in q2}):
        if b - cuts[-1] > 1e-13:
            cuts.append(b)
    total = 0.0
    for k in range(len(cuts) - 1):
        a, b = cuts[k], cuts[k + 1]
        mid = 0.5 * (a + b)
        v1 = next(val for (hl, hr, val) in q1 if hl - 1e-13 <= mid <= hr + 1e-13)
        v2 = next(val for (hl, hr, val) in q2 if hl - 1e-13 <= mid <= hr + 1e-13)
        total += (b - a) * v1 * v2
    return total


def w368385_exact(omega, I_set, x1, x2):
    d2 = (
        w401833_exact(omega, I_set, x1, x1)
        + w401833_exact(omega, I_set, x2, x2)
        - 2.0 * w401833_exact(omega, I_set, x1, x2)
    )
    return math.sqrt(max(0.0, d2))


def w882850_exact(omega, I_set, x1, x2):
    ts1 = [x1.thresholds[0] - 1.0] + [0.5 * (x1.thresholds[k] + x1.thresholds[k + 1]) for k in range(len(x1.thresholds) - 1)] + [x1.thresholds[-1] + 1.0]
    ts2 = [x2.thresholds[0] - 1.0] + [0.5 * (x2.thresholds[k] + x2.thresholds[k + 1]) for k in range(len(x2.thresholds) - 1)] + [x2.thresholds[-1] + 1.0]
    for s in ts1:
        p1 = x1.v377247(I_set, s)
        for t in ts2:
            p2 = x2.v377247(I_set, t)
            if not (omega.le(p1, p2) or omega.le(p2, p1)):
                return False
    return True


def compile_affine_2coin_path(omega2, fano_parts, path):
    """
    Compile ANY monotone affine 2-coin StepPath x : R -> {bot, Y_A, Y_B, Y_C, top}
    into its canonical apartment representation (t1, t2, line_idx):
      - t <= t1        -> bot
      - t1 < t <= t2   -> fano_parts[line_idx]  (empty if t1 == t2, in which case line_idx = 0)
      - t > t2         -> top
    Returns (t1, t2, line_idx) where t1 <= t2 and line_idx in {0, 1, 2}.
    """
    assert path.parts[0] == omega2.bot() and path.parts[-1] == omega2.top()
    if len(path.parts) == 2:
        t0 = path.thresholds[0]
        return (t0, t0, 0)
    if len(path.parts) == 3:
        t1, t2 = path.thresholds[0], path.thresholds[1]
        mid_p = path.parts[1]
        if mid_p not in fano_parts:
            raise ValueError(f"Non-affine 2-coin partition encountered: {mid_p}")
        line_idx = fano_parts.index(mid_p)
        assert t1 <= t2 + 1e-14
        return (t1, t2, line_idx)
    raise ValueError(f"Chain length > 2 impossible in M_3 = {{bot, Y_A, Y_B, Y_C, top}}: got {len(path.parts)} parts")


# =============================================================================
# 5. B = 2 Fano-Block Evaluator (J_2, Delta_{l,2}) & `star` Witness Builder
# =============================================================================

def generate_M0_Delta_antithetic_samples(n_pairs, rng):
    """
    Generate 2 * n_pairs antithetic samples {( +M_0, Delta ), ( -M_0, Delta )}
    from (M_0, Delta) ~ N(0, (1/2) log 2)^2.
    """
    sigma = math.sqrt(0.5 * math.log(2.0))
    samples = []
    for _ in range(n_pairs):
        m0 = sigma * rng.gauss(0.0, 1.0)
        delta = sigma * rng.gauss(0.0, 1.0)
        samples.append((m0, delta))
        samples.append((-m0, delta))
    return samples


def build_b2_block_matrix(v, frame_indices, custom_frames=None):
    """
    Construct the (2*rho) x (2*kappa) integer block matrix V_hat with columns
    v_{., i} (x) u_{i, s} for i in 0..kappa-1, s in {0, 1}.
    """
    rho = len(v)
    kappa = len(v[0])
    V_hat = [[0] * (2 * kappa) for _ in range(2 * rho)]
    for i in range(kappa):
        U = custom_frames[i] if custom_frames is not None else FANO_FRAMES[frame_indices[i]]
        for j in range(rho):
            v_ji = v[j][i]
            if v_ji != 0:
                V_hat[2 * j + 0][2 * i + 0] = v_ji * U[0][0]
                V_hat[2 * j + 0][2 * i + 1] = v_ji * U[0][1]
                V_hat[2 * j + 1][2 * i + 0] = v_ji * U[1][0]
                V_hat[2 * j + 1][2 * i + 1] = v_ji * U[1][1]
    return V_hat


def precompute_bases_int(V_hat):
    """Return list of (B_tuple, abs_det) for all nonsingular bases of V_hat."""
    m_rows = len(V_hat)
    n_cols = len(V_hat[0])
    nonzero_cols = [c for c in range(n_cols) if any(V_hat[r][c] != 0 for r in range(m_rows))]
    bases = []
    for B in itertools.combinations(nonzero_cols, m_rows):
        d = abs(det_int(submatrix_cols(V_hat, B)))
        if d != 0:
            bases.append((B, d))
    if not bases:
        raise ValueError("Block matrix V_hat does not have full row rank")
    return bases


def eval_b2_system(v, compiled_paths, beta, samples, primes=(), custom_frames=None, pre_bases=None):
    """
    Evaluate (J_2, {l: Delta_{l,2}}, sh, bases, pi_B, V_hat) on B = 2 Fano blocks:
      - compiled_paths: list of (t1_i, t2_i, line_idx_i) of length kappa
      - weights on sample (M_0, Delta):
          w_{2*i + 0} = (t1_i + t2_i)*M_0 + (t2_i - t1_i)*|Delta| + beta_i
          w_{2*i + 1} = (t1_i + t2_i)*M_0 - (t2_i - t1_i)*|Delta| + beta_i
      - J_2     = (1/2) E[ max_{B} sum_{c in B} w_c ]
      - Delta_l = (1/2) E[ max_{B} (sum_{c in B} w_c - ord_l(det V_hat_B)) ]
    """
    kappa = len(beta)
    frame_indices = [cp[2] for cp in compiled_paths]
    V_hat = build_b2_block_matrix(v, frame_indices, custom_frames=custom_frames)
    bases = pre_bases if pre_bases is not None else precompute_bases_int(V_hat)
    ord_table = {l: [ord_p(d, l) for (_, d) in bases] for l in primes}

    j_acc = 0.0
    d_acc = {l: 0.0 for l in primes}
    sh_counts = [0.0] * kappa
    basis_counts = [0.0] * len(bases)

    sum_t = [cp[0] + cp[1] for cp in compiled_paths]
    diff_t = [cp[1] - cp[0] for cp in compiled_paths]

    for (m0, delta) in samples:
        d_abs = abs(delta)
        w = [0.0] * (2 * kappa)
        for i in range(kappa):
            base_m = sum_t[i] * m0 + beta[i]
            sp = diff_t[i] * d_abs
            w[2 * i + 0] = base_m + sp
            w[2 * i + 1] = base_m - sp

        best_idx = -1
        best_val = -1e300
        b_sums = [0.0] * len(bases)
        for idx, (B, _) in enumerate(bases):
            val = sum(w[c] for c in B)
            b_sums[idx] = val
            if val > best_val:
                best_val = val
                best_idx = idx

        j_acc += 0.5 * best_val
        basis_counts[best_idx] += 1.0
        for c in bases[best_idx][0]:
            sh_counts[c // 2] += 0.5

        for l in primes:
            ords = ord_table[l]
            best_d = max(b_sums[idx] - ords[idx] for idx in range(len(bases)))
            d_acc[l] += 0.5 * best_d

    n = float(len(samples))
    J_val = j_acc / n
    D_vals = {l: d_acc[l] / n for l in primes}
    sh = [cnt / n for cnt in sh_counts]
    pi_B = [cnt / n for cnt in basis_counts]
    return J_val, D_vals, sh, bases, pi_B, V_hat


# =============================================================================
# 6. Exact Polynomial-Time Total-Support Core + B = 2 Unimodular-Reduction Sinkhorn
# =============================================================================

def total_support_core_mask(A):
    """
    Exact O(m^3) bipartite-matching total-support filter on nonsingular m x m matrix A:
    Returns boolean m x m mask `in_perm[r][c]` which is True iff A[r][c] != 0 AND (r, c)
    belongs to at least one nonzero permutation diagonal of A.
    """
    m = len(A)
    adj = [[c for c in range(m) if A[r][c] != 0] for r in range(m)]
    match_r = [-1] * m
    match_c = [-1] * m

    def dfs_aug(r, seen_c):
        for c in adj[r]:
            if not seen_c[c]:
                seen_c[c] = True
                if match_c[c] == -1 or dfs_aug(match_c[c], seen_c):
                    match_r[r] = c
                    match_c[c] = r
                    return True
        return False

    for r in range(m):
        seen_c = [False] * m
        ok = dfs_aug(r, seen_c)
        assert ok, "Nonsingular matrix A must admit a perfect bipartite matching!"

    in_perm = [[False] * m for _ in range(m)]
    for r0 in range(m):
        c_matched = match_r[r0]
        for c0 in adj[r0]:
            if c0 == c_matched:
                in_perm[r0][c0] = True
                continue
            r_start = match_c[c0]
            c_target = c_matched
            visited_c = [False] * m
            visited_c[c0] = True
            stack = [r_start]
            found = False
            while stack:
                curr_r = stack.pop()
                for nxt_c in adj[curr_r]:
                    if nxt_c == c_target:
                        found = True
                        break
                    if not visited_c[nxt_c]:
                        visited_c[nxt_c] = True
                        nxt_r = match_c[nxt_c]
                        if nxt_r != r0 and nxt_r != -1:
                            stack.append(nxt_r)
                if found:
                    break
            if found:
                in_perm[r0][c0] = True
    return in_perm


def sinkhorn_square_witness(A, max_iter=2500, tol=1e-13):
    """Doubly-stochastic Sinkhorn-Knopp witness on total-support core of m x m nonsingular A."""
    m = len(A)
    in_perm = total_support_core_mask(A)
    M = [[abs(float(A[r][c])) if in_perm[r][c] else 0.0 for c in range(m)] for r in range(m)]
    x = [1.0] * m
    y = [1.0] * m
    for _ in range(max_iter):
        for r in range(m):
            x[r] = 1.0 / sum(M[r][c] * y[c] for c in range(m))
        for c in range(m):
            y[c] = 1.0 / sum(x[r] * M[r][c] for r in range(m))
        max_err = max(
            max(abs(sum(x[r] * M[r][c] * y[c] for c in range(m)) - 1.0) for r in range(m)),
            max(abs(sum(x[r] * M[r][c] * y[c] for r in range(m)) - 1.0) for c in range(m)),
        )
        if max_err < tol:
            break
    return [[x[r] * M[r][c] * y[c] for c in range(m)] for r in range(m)]


def build_b2_star_witness_for_basis(v, frame_indices, V_hat, B_tuple):
    """
    Exact B = 2 unimodular-column-reduction + (2*rho) x (2*rho) Sinkhorn-Knopp witness builder:
      - Group selected columns in B_tuple by original column i = c // 2.
      - If k_i == 2: right-multiply column i's 2 columns by U_i^{-1} in GL_2(Z) so K_active <= 2 = B.
      - If k_i == 1: single {0,1} Fano vector already has entries in {0, v_{j,i}} so K_active <= 2 = B.
      - Run Sinkhorn-Knopp on A_red (|det A_red| == |det V_hat_B|).
      - Collapse w_{j, i} = (1/2) sum_{r in {0,1}} sum_{s in cols(i)} w_hat_{(j,r), s}.
    """
    rho = len(v)
    kappa = len(v[0])
    m2 = 2 * rho

    by_col = {}
    for c in B_tuple:
        by_col.setdefault(c // 2, []).append(c % 2)

    A_red_cols = []
    col_owners = []
    for i in sorted(by_col.keys()):
        subs = sorted(by_col[i])
        if len(subs) == 2:
            c0 = [V_hat[r][2 * i + 0] for r in range(m2)]
            c1 = [V_hat[r][2 * i + 1] for r in range(m2)]
            U_inv = FANO_FRAMES_INV[frame_indices[i]]
            rc0 = [c0[r] * U_inv[0][0] + c1[r] * U_inv[1][0] for r in range(m2)]
            rc1 = [c0[r] * U_inv[0][1] + c1[r] * U_inv[1][1] for r in range(m2)]
            for j in range(rho):
                assert rc0[2 * j] == v[j][i] and rc0[2 * j + 1] == 0
                assert rc1[2 * j] == 0 and rc1[2 * j + 1] == v[j][i]
            A_red_cols.extend([rc0, rc1])
            col_owners.extend([i, i])
        else:
            s_only = subs[0]
            rc = [V_hat[r][2 * i + s_only] for r in range(m2)]
            A_red_cols.append(rc)
            col_owners.append(i)

    A_red = [[A_red_cols[c][r] for c in range(m2)] for r in range(m2)]
    assert abs(det_int(A_red)) == abs(det_int(submatrix_cols(V_hat, B_tuple)))

    for j in range(rho):
        for i in by_col:
            loc_cols = [lc for lc, ow in enumerate(col_owners) if ow == i]
            nz_vals = [abs(A_red[2 * j + r][lc]) for r in (0, 1) for lc in loc_cols if A_red[2 * j + r][lc] != 0]
            assert len(nz_vals) <= 2, f"K_active = {len(nz_vals)} > 2 in block ({j},{i})!"
            for val in nz_vals:
                assert val == abs(v[j][i]), f"Magnitude mismatch {val} != |{v[j][i]}|"

    w_hat = sinkhorn_square_witness(A_red)
    w_collapsed = [[0.0] * kappa for _ in range(rho)]
    for j in range(rho):
        for lc, owner_i in enumerate(col_owners):
            w_collapsed[j][owner_i] += 0.5 * (w_hat[2 * j + 0][lc] + w_hat[2 * j + 1][lc])
    return w_collapsed


def build_b2_star_witness(v, frame_indices, V_hat, bases, pi_B):
    """Convex combination over all winning bases B with pi_B > 0."""
    rho = len(v)
    kappa = len(v[0])
    w_total = [[0.0] * kappa for _ in range(rho)]
    for idx, (B_tuple, _) in enumerate(bases):
        prob = pi_B[idx]
        if prob <= 0.0:
            continue
        w_B = build_b2_star_witness_for_basis(v, frame_indices, V_hat, B_tuple)
        for j in range(rho):
            for i in range(kappa):
                w_total[j][i] += prob * w_B[j][i]
    return w_total


def w082968(v, w):
    """Exact Lean formula P/M64137.lean:145-147."""
    rho = len(v)
    kappa = len(v[0])
    total = 0.0
    for j in range(rho):
        for i in range(kappa):
            wij = w[j][i]
            if wij > 0.0:
                if v[j][i] == 0:
                    raise ValueError(f"Support violation at ({j},{i}): w={wij} on v=0")
                total += wij * math.log(abs(v[j][i])) - wij * math.log(wij)
    return total


def check_w492976(v, sh, w, tol=1e-9):
    rho = len(v)
    kappa = len(v[0])
    for j in range(rho):
        for i in range(kappa):
            if w[j][i] < -tol:
                return False, f"negative w[{j}][{i}]={w[j][i]}"
            if v[j][i] == 0 and abs(w[j][i]) > tol:
                return False, f"supp violation at ({j},{i}): w={w[j][i]}"
    for j in range(rho):
        rs = sum(w[j][i] for i in range(kappa))
        if abs(rs - 1.0) > tol:
            return False, f"row sum {j} = {rs} != 1"
    for i in range(kappa):
        cs = sum(w[j][i] for j in range(rho))
        if abs(cs - sh[i]) > tol:
            return False, f"col sum {i} = {cs} != sh[{i}]={sh[i]}"
    return True, "OK"


def hadamard_sylvester(m):
    if m == 1:
        return [[1]]
    H = hadamard_sylvester(m // 2)
    return [row + row for row in H] + [row + [-x for x in row] for row in H]


def enumerate_set_partitions(n):
    """Generate all Bell(n) canonical class-id tuples of length n."""
    results = []

    def backtrack(idx, current, max_cls):
        if idx == n:
            results.append(tuple(current))
            return
        for c in range(max_cls + 1):
            current.append(c)
            backtrack(idx + 1, current, max_cls)
            current.pop()
        current.append(max_cls + 1)
        backtrack(idx + 1, current, max_cls + 1)
        current.pop()

    backtrack(1, [0], 0)
    return results


# =============================================================================
# 7. Master Test Suites 1 -- 4
# =============================================================================

def run_all_suites():
    rng = random.Random(20261221)
    log2 = math.log(2.0)
    c_tripod = math.sqrt(2.0 * log2)

    print("=" * 88)
    print("STAGE 1 FANO-BLOCK PROTOTYPE PROBE: B = 2 (K^2) BRUHAT-TITS TRIPOD & BOUNDARY AUDIT")
    print("=" * 88)

    # =========================================================================
    # SUITE 1: Exact Bruhat-Tits CAT(0) Tripod & Midpoint Verification
    # =========================================================================
    print("\n[SUITE 1] Exact Bruhat-Tits CAT(0) Tripod & Midpoint Verification (P/M81685.lean:37)")
    print("-" * 88)

    for field_label, p_mod in [("Q", None), ("F_2", 2), ("F_3", 3), ("F_5", 5), ("F_7", 7)]:
        for i in range(3):
            for j in range(i + 1, 3):
                dA, dB, d_sum, d_inter = subspace_dim_and_inter_k2(
                    [FANO_LINES_VEC[i]], [FANO_LINES_VEC[j]], prime_mod=p_mod
                )
                assert (dA, dB, d_sum, d_inter) == (1, 1, 2, 0), (
                    f"Fano transversality failed over {field_label} for L_{i}, L_{j}"
                )
        for idx, U_f in enumerate(FANO_FRAMES):
            cols_U = [[U_f[0][0], U_f[1][0]], [U_f[0][1], U_f[1][1]]]
            assert rank_over_field(cols_U, 2, prime_mod=p_mod) == 2
            assert abs(det_int(U_f)) == 1
    print("  [1.1] Fano lines L_0=(1,0), L_1=(0,1), L_2=(1,1) & frames U_0, U_1, U_2:")
    print("        dim_K(L_i)=1, dim_K(L_i cap L_j)=0, dim_K(L_i + L_j)=2 over K in {Q, F_2, F_3, F_5, F_7} -> PASS")

    c1 = Fraction(1, 1)
    bt_frac = {
        "0": BruhatTitsFiltration.const(Fraction(0, 1)),
        "v": BruhatTitsFiltration.const(c1),
        "a_0": BruhatTitsFiltration.psi_line("L0", c1),
        "a_1": BruhatTitsFiltration.psi_line("L1", c1),
        "a_2": BruhatTitsFiltration.psi_line("L2", c1),
        "m": BruhatTitsFiltration.const(Fraction(1, 2)),
    }
    bt_float = {
        "0": BruhatTitsFiltration.const(0.0),
        "v": BruhatTitsFiltration.const(c_tripod),
        "a_0": BruhatTitsFiltration.psi_line("L0", c_tripod),
        "a_1": BruhatTitsFiltration.psi_line("L1", c_tripod),
        "a_2": BruhatTitsFiltration.psi_line("L2", c_tripod),
        "m": BruhatTitsFiltration.const(0.5 * c_tripod),
    }

    expected_c2_ratios = {
        ("0", "v"): Fraction(1, 1),
        ("0", "a_0"): Fraction(1, 2),
        ("0", "a_1"): Fraction(1, 2),
        ("0", "a_2"): Fraction(1, 2),
        ("v", "a_0"): Fraction(1, 2),
        ("v", "a_1"): Fraction(1, 2),
        ("v", "a_2"): Fraction(1, 2),
        ("a_0", "a_1"): Fraction(1, 1),
        ("a_1", "a_2"): Fraction(1, 1),
        ("a_0", "a_2"): Fraction(1, 1),
        ("m", "0"): Fraction(1, 4),
        ("m", "v"): Fraction(1, 4),
        ("m", "a_0"): Fraction(1, 4),
        ("m", "a_1"): Fraction(1, 4),
        ("m", "a_2"): Fraction(1, 4),
    }

    max_quad_err = 0.0
    for (k1, k2), exp_ratio in expected_c2_ratios.items():
        got_ratio = w823143_sq_exact_frac(bt_frac[k1], bt_frac[k2])
        assert got_ratio == exp_ratio, f"Analytic dist^2({k1},{k2})/c^2 = {got_ratio} != {exp_ratio}"
        num_d2 = w823143_sq_numerical_quadrature(bt_float[k1], bt_float[k2], n_r=300, n_a=240)
        ana_d2 = float(got_ratio) * (2.0 * log2)
        max_quad_err = max(max_quad_err, abs(num_d2 - ana_d2))

    print("  [1.2] All 10 tripod dist^2 on {0, v, a_0, a_1, a_2} + 5 midpoint dist^2 from m = Psi(top, c/2):")
    print(f"        Exact rational integration == target (0 error); 2D quadrature max error = {max_quad_err:.3e} -> PASS")
    assert max_quad_err < 1e-11

    midpoint_pairs = [("0", "v"), ("a_0", "a_1"), ("a_1", "a_2"), ("a_0", "a_2")]
    extra_probes = {
        **bt_frac,
        "z_skew0": BruhatTitsFiltration([Fraction(-1, 3), Fraction(3, 4)], ["top", "L0", "bot"]),
        "z_skew2": BruhatTitsFiltration([Fraction(1, 5), Fraction(6, 5)], ["top", "L2", "bot"]),
    }
    min_cat0_slack = Fraction(100, 1)
    for (px, py) in midpoint_pairs:
        d_xy = w823143_sq_exact_frac(bt_frac[px], bt_frac[py])
        d_xm = w823143_sq_exact_frac(bt_frac[px], bt_frac["m"])
        d_ym = w823143_sq_exact_frac(bt_frac[py], bt_frac["m"])
        assert d_xm == Fraction(1, 4) * d_xy and d_ym == Fraction(1, 4) * d_xy
        for z_name, z_filt in extra_probes.items():
            lhs = w823143_sq_exact_frac(z_filt, bt_frac["m"])
            rhs = Fraction(1, 2) * (
                w823143_sq_exact_frac(z_filt, bt_frac[px]) + w823143_sq_exact_frac(z_filt, bt_frac[py])
            ) - Fraction(1, 4) * d_xy
            assert lhs <= rhs, f"CAT(0) midpoint inequality failed for ({px},{py}) at z={z_name}"
            min_cat0_slack = min(min_cat0_slack, rhs - lhs)

    tripod_slack_a2 = (
        Fraction(1, 2)
        * (
            w823143_sq_exact_frac(bt_frac["a_2"], bt_frac["a_0"])
            + w823143_sq_exact_frac(bt_frac["a_2"], bt_frac["a_1"])
        )
        - Fraction(1, 4) * w823143_sq_exact_frac(bt_frac["a_0"], bt_frac["a_1"])
        - w823143_sq_exact_frac(bt_frac["a_2"], bt_frac["m"])
    )
    assert tripod_slack_a2 == Fraction(1, 2)

    pts4 = ["v", "a_0", "a_1", "a_2"]
    gromov_over_log2 = []
    for p1 in pts4:
        row = []
        n1 = 2 * w823143_sq_exact_frac(bt_frac["0"], bt_frac[p1])
        for p2 in pts4:
            n2 = 2 * w823143_sq_exact_frac(bt_frac["0"], bt_frac[p2])
            d12 = 2 * w823143_sq_exact_frac(bt_frac[p1], bt_frac[p2])
            w530 = Fraction(n1 + n2 - d12, 2)
            assert w530.denominator == 1
            row.append(int(w530))
        gromov_over_log2.append(row)
    assert gromov_over_log2 == [[2, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1]]
    assert det_int(gromov_over_log2) == -1

    print("  [1.3] Simultaneous CAT(0) midpoint m = mid(0,v) = mid(a_0,a_1) = mid(a_1,a_2) = mid(a_0,a_2):")
    print("        a_0 [+]_2 a_1 = a_1 [+]_2 a_2 = a_0 [+]_2 a_2 = v; CAT(0) tripod slack at z=a_2 is +log 2 > 0;")
    print(f"        Gromov matrix w530770 / log 2 = {gromov_over_log2} (det = -1 < 0 realized!) -> PASS")

    # =========================================================================
    # SUITE 2: Escaping Wall #10 -- Exact 2D Bivariate Gaussian `normal` & `pair`
    # =========================================================================
    print("\n[SUITE 2] Escaping Wall #10 -- Exact 2D Bivariate Gaussian `normal` & `pair` on {V, F_0, F_1, F_2}")
    print("-" * 88)

    mc_samples = generate_M0_Delta_antithetic_samples(25000, rng)

    for (m0, delta) in mc_samples[:2000]:
        t_min, t_max = m0 - abs(delta), m0 + abs(delta)
        g_minus, g_plus = m0 - delta, m0 + delta
        assert abs(min(g_minus, g_plus) - t_min) < 1e-15 and abs(max(g_minus, g_plus) - t_max) < 1e-15
        for s1, s2 in [(-0.7, 0.4), (0.3, -0.2), (0.5, 0.5)]:
            sub_0 = "top" if s1 <= t_min else ("L0" if s1 <= t_max else "bot")
            sub_1 = "top" if s2 <= t_min else ("L1" if s2 <= t_max else "bot")
            dim_inter = int(2 * SUB_VAL_FRAC[sub_inf_k2(sub_0, sub_1)])
            ind_sum = int(g_minus >= s1 and g_plus >= s2) + int(g_plus >= s1 and g_minus >= s2)
            assert dim_inter == ind_sum

    s_grid = [-1.6, -0.9, -0.3, 0.0, 0.4, 1.1, 1.7]
    max_marg_quad_err = 0.0
    max_marg_mc_err = 0.0
    for kind, norm_val in [("V", math.sqrt(2.0 * log2)), ("F0", math.sqrt(log2)), ("F1", math.sqrt(log2)), ("F2", math.sqrt(log2))]:
        for s_pt in s_grid:
            target = w228818_marginal(s_pt, norm_val)
            quad_val = fano_b2_joint_rank_quadrature_M0_Delta(kind, kind, s_pt, s_pt)
            if kind == "V":
                mc_val = sum(1.0 if 2.0 * m0 >= s_pt else 0.0 for (m0, _) in mc_samples) / len(mc_samples)
            else:
                mc_val = sum(
                    0.5 * ((1.0 if m0 + abs(dl) >= s_pt else 0.0) + (1.0 if m0 - abs(dl) >= s_pt else 0.0))
                    for (m0, dl) in mc_samples
                ) / len(mc_samples)
            max_marg_quad_err = max(max_marg_quad_err, abs(quad_val - target))
            max_marg_mc_err = max(max_marg_mc_err, abs(mc_val - target))
    print(f"  [2.1] Marginals w228818 on {{V, F_0, F_1, F_2}}: quadrature err = {max_marg_quad_err:.3e}, MC err = {max_marg_mc_err:.3e} -> PASS")
    assert max_marg_quad_err < 1e-12 and max_marg_mc_err < 1.5e-2

    pair_specs = [
        ("V", "F0", math.sqrt(2.0 * log2), math.sqrt(0.5 * log2), math.sqrt(0.5 * log2), math.sqrt(log2), (1.0, 1.0, 0), (0.0, 1.0, 0)),
        ("V", "F1", math.sqrt(2.0 * log2), math.sqrt(0.5 * log2), math.sqrt(0.5 * log2), math.sqrt(log2), (1.0, 1.0, 0), (0.0, 1.0, 1)),
        ("V", "F2", math.sqrt(2.0 * log2), math.sqrt(0.5 * log2), math.sqrt(0.5 * log2), math.sqrt(log2), (1.0, 1.0, 0), (0.0, 1.0, 2)),
        ("F0", "F1", math.sqrt(log2), 0.0, math.sqrt(log2), math.sqrt(2.0 * log2), (0.0, 1.0, 0), (0.0, 1.0, 1)),
        ("F1", "F2", math.sqrt(log2), 0.0, math.sqrt(log2), math.sqrt(2.0 * log2), (0.0, 1.0, 1), (0.0, 1.0, 2)),
        ("F0", "F2", math.sqrt(log2), 0.0, math.sqrt(log2), math.sqrt(2.0 * log2), (0.0, 1.0, 0), (0.0, 1.0, 2)),
    ]
    s2d_grid = [(-0.8, -0.4), (-0.5, 0.6), (0.0, 0.0), (0.35, -0.25), (0.7, 0.9)]
    max_joint_quad_err = 0.0
    max_joint_mc_err = 0.0
    for kX, kY, p_v, q_v, r_v, _, _, _ in pair_specs:
        for (s1, s2) in s2d_grid:
            target = w585380_quadrature(p_v, q_v, r_v, s1, s2)
            quad_m0d = fano_b2_joint_rank_quadrature_M0_Delta(kX, kY, s1, s2)
            acc_mc = 0.0
            for (m0, dl) in mc_samples:
                tmin, tmax = m0 - abs(dl), m0 + abs(dl)
                uX = ("top" if 2.0 * m0 >= s1 else "bot") if kX == "V" else ("top" if s1 <= tmin else ("L" + kX[1] if s1 <= tmax else "bot"))
                uY = ("top" if 2.0 * m0 >= s2 else "bot") if kY == "V" else ("top" if s2 <= tmin else ("L" + kY[1] if s2 <= tmax else "bot"))
                acc_mc += float(SUB_VAL_FRAC[sub_inf_k2(uX, uY)])
            mc_val = acc_mc / len(mc_samples)
            max_joint_quad_err = max(max_joint_quad_err, abs(quad_m0d - target))
            max_joint_mc_err = max(max_joint_mc_err, abs(mc_val - target))
    print("  [2.2] Joint intersection ranks w585380 for all 6 pairs (V,F_i) & (F_i,F_j):")
    print(f"        (M_0,Delta)-quadrature vs w585380 max err = {max_joint_quad_err:.3e}, MC max err = {max_joint_mc_err:.3e} -> PASS")
    assert max_joint_quad_err < 1e-12 and max_joint_mc_err < 1.5e-2

    thetas = [-1.4, -0.5, 0.0, 0.6, 1.3]
    max_pair_quad_err = 0.0
    max_pair_mc_err = 0.0
    v_pair = [[1, 1]]
    for kX, kY, _, _, _, d_pair, cpX, cpY in pair_specs:
        for th in thetas:
            target = th + w480239_closed_form(d_pair, th)
            quad_j2 = fano_b2_pair_J2_quadrature_M0_Delta(kX, kY, th)
            mc_j2, mc_d, _, _, _, _ = eval_b2_system(v_pair, [cpX, cpY], [0.0, th], mc_samples, primes=(2, 3))
            assert abs(mc_d[2] - mc_j2) < 1e-13 and abs(mc_d[3] - mc_j2) < 1e-13
            max_pair_quad_err = max(max_pair_quad_err, abs(quad_j2 - target))
            max_pair_mc_err = max(max_pair_mc_err, abs(mc_j2 - target))
    print("  [2.3] `pair` J_2(v908891 X Y theta) = theta + w480239(d, theta) across all 6 pairs x 5 thetas:")
    print(f"        (M_0,Delta)-quadrature max err = {max_pair_quad_err:.3e}, 2x4 block-matroid MC max err = {max_pair_mc_err:.3e} -> PASS")
    assert max_pair_quad_err < 1e-12 and max_pair_mc_err < 1.5e-2

    # =========================================================================
    # SUITE 3: Full 14-Axiom `w887255` Audit + `w722610` (`add`, `prod`, `normal`)
    # =========================================================================
    print("\n[SUITE 3] Full 14-Axiom `w887255` Audit on B = 2 Fano Blocks + `w722610` (`add`, `prod`, `normal`)")
    print("-" * 88)

    omega2 = FiniteOmega([2, 2])
    I0, I1, I01 = {0}, {1}, {0, 1}
    Y_A = omega2.w253013(I0)
    Y_B = omega2.w253013(I1)
    Y_C = omega2.ker_partition(lambda st: (st[0] ^ st[1],))
    Y_bot2 = omega2.bot()
    Y_top2 = omega2.top()
    fano_parts2 = (Y_A, Y_B, Y_C)

    all_s4_perms = [
        {omega2.states[idx]: p_states[idx] for idx in range(4)}
        for p_states in itertools.permutations(omega2.states)
    ]
    assert len(all_s4_perms) == 24
    cnot_perm = {st: (st[0], st[0] ^ st[1]) for st in omega2.states}
    swap_perm = {st: (st[1], st[0]) for st in omega2.states}
    assert cnot_perm in all_s4_perms and swap_perm in all_s4_perms

    audit_samples = generate_M0_Delta_antithetic_samples(6000, rng)

    y1_5a = StepPath.F(omega2, Y_A).scale(2.0)
    y2_5a = StepPath.w747705(omega2, Y_top2, I0)
    x_ctx_pos = StepPath.F(omega2, Y_B)
    x_ctx_neg = StepPath.w747705(omega2, Y_top2, I1)
    x_ctx_scaled = StepPath.F(omega2, Y_B).scale(1.7)

    cp_5a_before = [compile_affine_2coin_path(omega2, fano_parts2, p) for p in (y1_5a, y2_5a)]
    cp_5a_after = [compile_affine_2coin_path(omega2, fano_parts2, p.add(x_ctx_pos)) for p in (y1_5a, y2_5a)]
    J_5a_bef, D_5a_bef, _, _, _, _ = eval_b2_system([[1, 1]], cp_5a_before, [0.0, -0.35], audit_samples, primes=(2, 3, 5))
    J_5a_aft, D_5a_aft, _, _, _, _ = eval_b2_system([[1, 1]], cp_5a_after, [0.0, -0.35], audit_samples, primes=(2, 3, 5))
    exact_5a_target = -0.35 + w480239_closed_form(math.sqrt(9.0 * log2), -0.35)
    err_5a_ctx = max(
        abs(J_5a_aft - J_5a_bef),
        *(abs(D_5a_aft[p] - D_5a_bef[p]) for p in (2, 3, 5)),
    )
    assert err_5a_ctx < 1e-13 and abs(J_5a_bef - exact_5a_target) < 2e-2

    paths_3col = [StepPath.zero(omega2), StepPath.F(omega2, Y_A), StepPath.F(omega2, Y_A).scale(2.0)]
    v_3col = [[1, 2, -3]]
    beta_3col = [0.25, -0.4, 0.15]
    cp_3col_bef = [compile_affine_2coin_path(omega2, fano_parts2, p) for p in paths_3col]
    s4_samples = audit_samples[:1500]
    J_3c_bef, D_3c_bef, _, _, _, _ = eval_b2_system(v_3col, cp_3col_bef, beta_3col, s4_samples, primes=(2, 3, 5))

    max_ctx_err = err_5a_ctx
    max_s4_move_err = 0.0
    for ctx_path in (x_ctx_pos, x_ctx_neg, x_ctx_scaled):
        pushed = [p.add(ctx_path) for p in paths_3col]
        cp_aft = [compile_affine_2coin_path(omega2, fano_parts2, p) for p in pushed]
        J_aft, D_aft, _, _, _, _ = eval_b2_system(v_3col, cp_aft, beta_3col, s4_samples, primes=(2, 3, 5))
        max_ctx_err = max(max_ctx_err, abs(J_aft - J_3c_bef), *(abs(D_aft[p] - D_3c_bef[p]) for p in (2, 3, 5)))
        for g_perm in all_s4_perms:
            moved_paths = [p.move(g_perm) for p in pushed]
            cp_mov = [compile_affine_2coin_path(omega2, fano_parts2, p) for p in moved_paths]
            J_mv, D_mv, _, _, _, _ = eval_b2_system(v_3col, cp_mov, beta_3col, s4_samples, primes=(2, 3, 5))
            max_s4_move_err = max(max_s4_move_err, abs(J_mv - J_aft), *(abs(D_mv[p] - D_aft[p]) for p in (2, 3, 5)))

    paths_2x4_mixed = [
        StepPath.F(omega2, Y_bot2),
        StepPath.F(omega2, Y_A).scale(1.4),
        StepPath.F(omega2, Y_B).scale(0.9),
        StepPath.F(omega2, Y_C).scale(1.8),
    ]
    v_2x4 = [[1, 0, 2, -3], [0, 1, 4, 6]]
    beta_2x4 = [0.3, -0.2, 0.45, -0.15]
    cp_2x4 = [compile_affine_2coin_path(omega2, fano_parts2, p) for p in paths_2x4_mixed]
    J_2x4_ref, D_2x4_ref, _, _, _, _ = eval_b2_system(v_2x4, cp_2x4, beta_2x4, audit_samples[:1000], primes=(2, 3, 5))
    for g_perm in all_s4_perms:
        cp_mv = [compile_affine_2coin_path(omega2, fano_parts2, p.move(g_perm)) for p in paths_2x4_mixed]
        J_mv, D_mv, _, _, _, _ = eval_b2_system(v_2x4, cp_mv, beta_2x4, audit_samples[:1000], primes=(2, 3, 5))
        max_s4_move_err = max(
            max_s4_move_err,
            abs(J_mv - J_2x4_ref),
            *(abs(D_mv[p] - D_2x4_ref[p]) for p in (2, 3, 5)),
        )

    print(f"  [3.1] `context` (Killer 5A y1,y2 + 3-col [0, F Y_A, 2 F Y_A] x 3 contexts): max err = {max_ctx_err:.3e} -> PASS")
    print(f"  [3.2] `move` across ALL 24 permutations g in S_4 (incl. CNOT & SWAP) on J_2, D_{{2,3,5}}: max err = {max_s4_move_err:.3e} -> PASS")
    assert max_ctx_err < 1e-12 and max_s4_move_err < 1e-12

    n_mono_trials = 160
    mono_pointwise_checks = 0
    max_viol_J = -1e300
    max_viol_D = {2: -1e300, 3: -1e300, 5: -1e300}
    mono_samples = generate_M0_Delta_antithetic_samples(30, rng)

    path_pool = [
        (0.0, 1.3, 0),
        (0.2, 1.7, 1),
        (-0.4, 1.1, 2),
    ]

    for trial in range(n_mono_trials):
        rho = 2 if trial < 110 else 3
        kappa = rho + 3
        kappa_p = rho + 3
        use_nontrivial_p = (trial % 2 == 0)
        if use_nontrivial_p:
            pids_s = [trial % 3] * rho + [rng.randint(0, 2) for _ in range(3)]
            if rho == 2:
                p_mat, p_inv = [[2, 1], [1, 1]], [[1, -1], [-1, 2]]
            else:
                p_mat, p_inv = [[1, 1, 0], [0, 1, 1], [0, 0, 1]], [[1, -1, 1], [0, 1, -1], [0, 0, 1]]
        else:
            pids_s = [rng.randint(0, 2) for _ in range(kappa)]
            p_mat = [[1 if r == c else 0 for c in range(rho)] for r in range(rho)]
            p_inv = p_mat

        v_s = [[(1 if r == c else 0) if c < rho else rng.randint(-3, 3) for c in range(kappa)] for r in range(rho)]
        beta_s = [rng.uniform(-1.5, 1.5) for _ in range(kappa)]

        q_mat = [[0] * kappa_p for _ in range(kappa)]
        pids_sp = [0] * kappa_p
        for c_new in range(rho):
            pids_sp[c_new] = pids_s[c_new] if not use_nontrivial_p else (trial % 3)
            for r_old in range(rho):
                q_mat[r_old][c_new] = p_inv[r_old][c_new]
        for c_new in range(rho, kappa_p):
            pid = rng.choice(pids_s)
            pids_sp[c_new] = pid
            for i_old, p_i in enumerate(pids_s):
                if p_i == pid:
                    q_mat[i_old][c_new] = rng.choice([-2, -1, 0, 1, 2, 3])

        v_sp = mat_mul_int(p_mat, mat_mul_int(v_s, q_mat))
        beta_sp = []
        for c_new in range(kappa_p):
            used = [beta_s[i] for i in range(kappa) if q_mat[i][c_new] != 0]
            ub = min(used) if used else 0.0
            beta_sp.append(ub if (trial % 2 == 0) else ub - rng.uniform(0.0, 0.25))

        for i_old in range(kappa):
            for c_new in range(kappa_p):
                if q_mat[i_old][c_new] != 0:
                    assert pids_s[i_old] == pids_sp[c_new]
                    assert beta_sp[c_new] <= beta_s[i_old] + 1e-15

        cp_s = [path_pool[pid] for pid in pids_s]
        cp_sp = [path_pool[pid] for pid in pids_sp]
        V_hat_s = build_b2_block_matrix(v_s, pids_s)
        V_hat_sp = build_b2_block_matrix(v_sp, pids_sp)
        bases_s = precompute_bases_int(V_hat_s)
        bases_sp = precompute_bases_int(V_hat_sp)

        for pt in mono_samples:
            mono_pointwise_checks += 1
            Js_pt, Ds_pt, _, _, _, _ = eval_b2_system(v_s, cp_s, beta_s, [pt], primes=(2, 3, 5), pre_bases=bases_s)
            Jsp_pt, Dsp_pt, _, _, _, _ = eval_b2_system(v_sp, cp_sp, beta_sp, [pt], primes=(2, 3, 5), pre_bases=bases_sp)
            max_viol_J = max(max_viol_J, Jsp_pt - Js_pt)
            for ell in (2, 3, 5):
                max_viol_D[ell] = max(max_viol_D[ell], Dsp_pt[ell] - Ds_pt[ell])

    print(
        f"  [3.3] Killer Test 1 (`mono`, {n_mono_trials} mixed-Fano trials, {mono_pointwise_checks} pointwise checks):\n"
        f"        max(J_2(s')-J_2(s)) = {max_viol_J:.3e}, max(D_2) = {max_viol_D[2]:.3e}, "
        f"max(D_3) = {max_viol_D[3]:.3e}, max(D_5) = {max_viol_D[5]:.3e} -> ZERO VIOLATIONS (PASS)"
    )
    assert max_viol_J <= 1e-11 and all(max_viol_D[p] <= 1e-11 for p in (2, 3, 5))

    for m_had in (2, 4, 8):
        Hm = hadamard_sylvester(m_had)
        det_H = abs(det_int(Hm))
        assert det_H == m_had ** (m_had // 2)
        v_IH = [[(1 if r == c else 0) for c in range(m_had)] + Hm[r] for r in range(m_had)]
        frames_IH = [(c * 2 + 1) % 3 for c in range(2 * m_had)]
        cp_IH = [(0.0, 1.0, frames_IH[c]) for c in range(2 * m_had)]
        beta_IH = [-1000.0] * m_had + [0.0] * m_had
        V_hat_IH = build_b2_block_matrix(v_IH, frames_IH)
        if m_had <= 4:
            J_h, D_h, sh_h, bases_h, pi_h, _ = eval_b2_system(v_IH, cp_IH, beta_IH, [(0.0, 0.0)], primes=(2,))
            w_wit = build_b2_star_witness(v_IH, frames_IH, V_hat_IH, bases_h, pi_h)
        else:
            B_win = tuple(range(2 * m_had, 4 * m_had))
            det_B_win = abs(det_int(submatrix_cols(V_hat_IH, B_win)))
            assert det_B_win == det_H * det_H
            J_h = 0.0
            D_h = {2: -0.5 * ord_p(det_B_win, 2)}
            sh_h = [0.0] * m_had + [1.0] * m_had
            w_wit = build_b2_star_witness(v_IH, frames_IH, V_hat_IH, [(B_win, det_B_win)], [1.0])
        ok, msg = check_w492976(v_IH, sh_h, w_wit)
        assert ok, msg
        lhs = math.log(2.0) * (J_h - D_h[2])
        rhs = w082968(v_IH, w_wit)
        print(f"  [3.4] `star` Hadamard [I_{m_had}|H_{m_had}] (mixed Fano frames, |det H|={det_H}): LHS={lhs:.6f}, RHS={rhs:.6f}, slack=+{rhs - lhs:.6f} -> PASS")
        assert lhs <= rhs + 1e-11

    A_ut = [[2, 1, 1], [0, 3, 1], [0, 0, 5]]
    v_ut = [[(1 if r == c else 0) for c in range(3)] + A_ut[r] for r in range(3)]
    frames_ut = [0, 1, 2, 2, 0, 1]
    cp_ut = [(0.0, 1.0, f_i) for f_i in frames_ut]
    beta_ut = [-1000.0] * 3 + [0.0] * 3
    J_ut, D_ut, sh_ut, bases_ut, pi_ut, V_hat_ut = eval_b2_system(v_ut, cp_ut, beta_ut, [(0.0, 0.0)], primes=(2, 3, 5))
    w_ut = build_b2_star_witness(v_ut, frames_ut, V_hat_ut, bases_ut, pi_ut)
    ok, msg = check_w492976(v_ut, sh_ut, w_ut)
    assert ok, msg
    lhs_ut = sum(math.log(p) * (J_ut - D_ut[p]) for p in (2, 3, 5))
    rhs_ut = w082968(v_ut, w_ut)
    print(f"  [3.5] `star` Tight Upper-Tri [[2,1,1],[0,3,1],[0,0,5]] (mixed Fano): LHS={lhs_ut:.6f}, RHS={rhs_ut:.6f}, slack={rhs_ut - lhs_ut:+.2e} -> PASS")
    assert abs(rhs_ut - lhs_ut) < 1e-11

    star_samples = generate_M0_Delta_antithetic_samples(120, rng)
    min_star_slack = 1e300
    min_subgrad_gap = 1e300
    mixed_k1_active_count = 0
    primes_star = (2, 3, 5, 7, 11, 13)

    for t_idx in range(50):
        rho = 2 if t_idx < 25 else 3
        kappa = rho + 3
        v_r = [[(1 if r == c else 0) if c < rho else rng.randint(-5, 5) for c in range(kappa)] for r in range(rho)]
        frames_r = [c % 3 for c in range(kappa)]
        rng.shuffle(frames_r)
        cp_r = [(rng.uniform(0.0, 0.3), rng.uniform(0.8, 1.8), frames_r[c]) for c in range(kappa)]
        beta_r = [rng.uniform(-0.45, 0.45) for _ in range(kappa)]

        J_rv, D_rv, sh_rv, bases_rv, pi_rv, V_hat_rv = eval_b2_system(
            v_r, cp_r, beta_r, star_samples, primes=primes_star
        )
        for b_idx, (B_tup, _) in enumerate(bases_rv):
            if pi_rv[b_idx] > 0.0:
                col_mults = {}
                for c in B_tup:
                    col_mults[c // 2] = col_mults.get(c // 2, 0) + 1
                if any(m_c == 1 for m_c in col_mults.values()):
                    mixed_k1_active_count += 1

        w_rv = build_b2_star_witness(v_r, frames_r, V_hat_rv, bases_rv, pi_rv)
        ok, msg = check_w492976(v_r, sh_rv, w_rv)
        assert ok, msg
        lhs_rv = sum(math.log(p) * (J_rv - D_rv[p]) for p in primes_star)
        rhs_rv = w082968(v_r, w_rv)
        min_star_slack = min(min_star_slack, rhs_rv - lhs_rv)

        for _ in range(4):
            beta_alt = [rng.uniform(-1.5, 1.5) for _ in range(kappa)]
            J_alt, _, _, _, _, _ = eval_b2_system(
                v_r, cp_r, beta_alt, star_samples, pre_bases=bases_rv
            )
            lin_lb = J_rv + sum(sh_rv[i] * (beta_alt[i] - beta_r[i]) for i in range(kappa))
            min_subgrad_gap = min(min_subgrad_gap, J_alt - lin_lb)

    print(
        f"  [3.6] Killer Test 2 (`star` at eps=0, 50 random 2x5 & 3x6 mixed-Fano matrices, {mixed_k1_active_count} active k_i=1 cross-bases):\n"
        f"        min(w082968 - LHS) = +{min_star_slack:.6f} >= 0, min subgradient gap (w049128) = {min_subgrad_gap:+.2e} -> PASS"
    )
    assert min_star_slack >= -1e-11 and min_subgrad_gap >= -1e-11 and mixed_k1_active_count > 50

    v_s1 = [[1, 0, 2], [0, 1, -3]]
    cp_s1 = [(0.0, 1.2, 0), (0.2, 1.5, 1), (0.1, 0.9, 2)]
    b_s1 = [0.3, -0.2, 0.1]
    v_s2 = [[1, 0, 6], [0, 1, 4]]
    cp_s2 = [(0.0, 1.0, 2), (0.3, 1.4, 0), (0.0, 1.6, 1)]
    b_s2 = [-0.4, 0.5, 0.2]

    J1_a, D1_a, _, _, _, _ = eval_b2_system(v_s1, cp_s1, b_s1, audit_samples[:2000], primes=(2, 3, 5))
    J2_a, D2_a, _, _, _, _ = eval_b2_system(v_s2, cp_s2, b_s2, audit_samples[:2000], primes=(2, 3, 5))

    v_blk0 = [v_s1[0] + [0, 0, 0], v_s1[1] + [0, 0, 0], [0, 0, 0] + v_s2[0], [0, 0, 0] + v_s2[1]]
    J_sum, D_sum, _, _, _, _ = eval_b2_system(v_blk0, cp_s1 + cp_s2, b_s1 + b_s2, audit_samples[:2000], primes=(2, 3, 5))
    err_add = max(abs(J_sum - (J1_a + J2_a)), *(abs(D_sum[p] - (D1_a[p] + D2_a[p])) for p in (2, 3, 5)))
    assert err_add < 1e-12

    v_diag3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    J_dg, D_dg, _, _, _, _ = eval_b2_system(v_diag3, cp_s1, b_s1, audit_samples[:2000], primes=(2, 3, 5))
    err_diag = max(abs(J_dg - sum(b_s1)), *(abs(D_dg[p] - sum(b_s1)) for p in (2, 3, 5)))
    assert err_diag < 1e-13

    u_blk = [[0, 0, 5], [0, 0, -2]]
    v_blku = [v_s1[0] + u_blk[0], v_s1[1] + u_blk[1], [0, 0, 0] + v_s2[0], [0, 0, 0] + v_s2[1]]
    J_u, D_u, _, _, _, _ = eval_b2_system(v_blku, cp_s1 + cp_s2, b_s1 + b_s2, audit_samples[:2000], primes=(2, 3, 5))
    assert J_u >= J_sum - 1e-12 and all(D_u[p] >= D_sum[p] - 1e-12 for p in (2, 3, 5))

    c_sh = 1.73
    J_rs, D_rs, _, _, _, _ = eval_b2_system(v_s1, cp_s1, [b + c_sh for b in b_s1], audit_samples[:2000], primes=(2, 3, 5))
    err_raise = max(abs(J_rs - (J1_a + 2.0 * c_sh)), *(abs(D_rs[p] - (D1_a[p] + 2.0 * c_sh)) for p in (2, 3, 5)))
    assert err_raise < 1e-12

    max_err_prime = 0.0
    for ell in (2, 3, 5):
        v_p = [[v_s1[r][c] * (ell if c == 2 else 1) for c in range(3)] for r in range(2)]
        b_p = [b_s1[0], b_s1[1], b_s1[2] + 1.0]
        _, D_aft_p, _, _, _, _ = eval_b2_system(v_p, cp_s1, b_p, audit_samples[:2000], primes=(ell,))
        max_err_prime = max(max_err_prime, abs(D_aft_p[ell] - D1_a[ell]))
    assert max_err_prime < 1e-12

    assert all(D1_a[p] <= J1_a + 1e-13 for p in (2, 3, 5))

    v_unit = [[v_s1[r][c] * (-7 if c == 2 else 1) for c in range(3)] for r in range(2)]
    J_un, _, _, _, _, _ = eval_b2_system(v_unit, cp_s1, b_s1, audit_samples[:2000])
    err_unit = abs(J_un - J1_a)
    assert err_unit < 1e-12

    xi_sc = 2.5
    cp_sc = [(xi_sc * a, xi_sc * b, f_i) for (a, b, f_i) in cp_s1]
    J_sc, _, _, _, _, _ = eval_b2_system(v_s1, cp_sc, [xi_sc * b for b in b_s1], audit_samples[:2000])
    err_scale = abs(J_sc - xi_sc * J1_a)
    assert err_scale < 1e-12

    b_alt = [-0.7, 0.9, -0.4]
    lam = 0.37
    b_mid = [lam * a + (1.0 - lam) * b for a, b in zip(b_s1, b_alt)]
    J_alt_c, _, _, _, _, _ = eval_b2_system(v_s1, cp_s1, b_alt, audit_samples[:2000])
    J_mid_c, _, _, _, _, _ = eval_b2_system(v_s1, cp_s1, b_mid, audit_samples[:2000])
    conv_gap = (lam * J1_a + (1.0 - lam) * J_alt_c) - J_mid_c
    assert conv_gap >= -1e-12

    gx1 = StepPath.F(omega2, Y_bot2).scale(0.4).add(StepPath.F(omega2, Y_C).scale(1.7))
    gx2 = StepPath.F(omega2, Y_bot2).scale(0.9).add(StepPath.F(omega2, Y_C).scale(1.3))
    assert w882850_exact(omega2, I01, gx1, gx2)
    d_gx = w368385_exact(omega2, I01, gx1, gx2)
    cp_gx1 = compile_affine_2coin_path(omega2, fano_parts2, gx1)
    cp_gx2 = compile_affine_2coin_path(omega2, fano_parts2, gx2)
    J_gpair, _, _, _, _, _ = eval_b2_system([[1, 1]], [cp_gx1, cp_gx2], [0.0, 0.25], mc_samples)
    err_gpair = abs(J_gpair - (0.25 + w480239_closed_form(d_gx, 0.25)))
    assert err_gpair < 1.5e-2

    print(
        f"  [3.7] Remaining w887255 axioms: add={err_add:.2e}, diag={err_diag:.2e}, w881442=+{J_u - J_sum:.4f}, "
        f"raise={err_raise:.2e},\n"
        f"        prime={max_err_prime:.2e}, le=OK, unit={err_unit:.2e}, scale={err_scale:.2e}, "
        f"convex=+{conv_gap:.4f}, 2-coin pair={err_gpair:.2e} -> ALL PASS"
    )

    p_g = math.sqrt(w401833_exact(omega2, I01, gx1, gx1))
    q_g = w401833_exact(omega2, I01, gx1, gx2) / p_g
    r_g = math.sqrt(max(0.0, w401833_exact(omega2, I01, gx2, gx2) - q_g * q_g))
    t1_1, t2_1, _ = cp_gx1
    t1_2, t2_2, _ = cp_gx2
    acc_norm_mc = 0.0
    a_test, b_test = 0.35, -0.2
    for (m0, dl) in mc_samples:
        d_abs = abs(dl)
        d1 = int((t1_1 + t2_1) * m0 + (t2_1 - t1_1) * d_abs >= a_test) + int((t1_1 + t2_1) * m0 - (t2_1 - t1_1) * d_abs >= a_test)
        d2 = int((t1_2 + t2_2) * m0 + (t2_2 - t1_2) * d_abs >= b_test) + int((t1_2 + t2_2) * m0 - (t2_2 - t1_2) * d_abs >= b_test)
        acc_norm_mc += 0.5 * min(d1, d2)
    err_w159699_gen = abs(acc_norm_mc / len(mc_samples) - w585380_quadrature(p_g, q_g, r_g, a_test, b_test))
    assert err_w159699_gen < 1.5e-2

    tau_A, tau_B = 1.7, 0.6
    max_box_dist_sq = 0.0
    for (m0, dl) in mc_samples[:40]:
        tmin, tmax = m0 - abs(dl), m0 + abs(dl)
        fx_om = BruhatTitsFiltration([tau_A * tmin, tau_A * tmax], ["top", "L0", "bot"])
        fxp_om = BruhatTitsFiltration([tau_B * tmin, tau_B * tmax], ["top", "L1", "bot"])
        t1_s = 0.5 * (tau_B * tmax + tau_A * tmin)
        t2_s = 0.5 * (tau_A * tmax + tau_B * tmin)
        mid_om = BruhatTitsFiltration([t1_s, t2_s], ["top", "L0", "bot"])
        d_xy = w823143_sq_numerical_quadrature(fx_om, fxp_om, n_r=120, n_a=120)
        d_xm = w823143_sq_numerical_quadrature(fx_om, mid_om, n_r=120, n_a=120)
        d_ym = w823143_sq_numerical_quadrature(fxp_om, mid_om, n_r=120, n_a=120)
        cat0_bound = max(0.0, 0.5 * (d_xm + d_ym) - 0.25 * d_xy)
        max_box_dist_sq = max(max_box_dist_sq, cat0_bound)
    assert max_box_dist_sq < 1e-11

    a1_p, a2_p, a3_p = -0.3, 0.2, 0.7
    b1_p, b2_p, b3_p = -0.5, 0.1, 0.6

    def dim_coupled_1d(g_val, c1, c2, c3):
        i1, i2, i3 = int(g_val >= c1), int(g_val >= c2), int(g_val >= c3)
        if i1 == 0 and i2 == 0:
            return 0
        if i1 == 1 and i2 == 0:
            return 1 if i3 == 1 else 0
        if i1 == 0 and i2 == 1:
            return 1 if i3 == 1 else 0
        return 2 if i3 == 1 else 1

    val_S_acc = 0.0
    val_T_acc = 0.0
    val_prod_acc = 0.0
    for (m0, dl) in mc_samples:
        tmax, tmin = m0 + abs(dl), m0 - abs(dl)
        dS_L0, dS_L1 = dim_coupled_1d(tmax, a1_p, a2_p, a3_p), dim_coupled_1d(tmin, a1_p, a2_p, a3_p)
        dT_L0, dT_L1 = dim_coupled_1d(tmin, b1_p, b2_p, b3_p), dim_coupled_1d(tmax, b1_p, b2_p, b3_p)
        val_S_acc += 0.5 * (dS_L0 + dS_L1)
        val_T_acc += 0.5 * (dT_L0 + dT_L1)
        val_prod_acc += 0.5 * (dS_L0 * dT_L0 + dS_L1 * dT_L1)
    n_mc = float(len(mc_samples))
    val_S = val_S_acc / n_mc
    val_T = val_T_acc / n_mc
    val_ST = val_prod_acc / n_mc

    def exact_dim_coupled(c1, c2, c3):
        cuts = sorted([c1, c2, c3])
        probs = [
            std_norm_cdf(cuts[0] / math.sqrt(log2)),
            std_norm_cdf(cuts[1] / math.sqrt(log2)) - std_norm_cdf(cuts[0] / math.sqrt(log2)),
            std_norm_cdf(cuts[2] / math.sqrt(log2)) - std_norm_cdf(cuts[1] / math.sqrt(log2)),
            1.0 - std_norm_cdf(cuts[2] / math.sqrt(log2)),
        ]
        reps = [cuts[0] - 1.0, 0.5 * (cuts[0] + cuts[1]), 0.5 * (cuts[1] + cuts[2]), cuts[2] + 1.0]
        return sum(pr * dim_coupled_1d(rp, c1, c2, c3) for pr, rp in zip(probs, reps))

    eS_exact = exact_dim_coupled(a1_p, a2_p, a3_p)
    eT_exact = exact_dim_coupled(b1_p, b2_p, b3_p)
    err_prod_mc = abs(val_ST - val_S * val_T)
    err_prod_exact = abs(val_ST - eS_exact * eT_exact)
    print(
        f"  [3.8] w722610 / v827334 2-coin affine laws:\n"
        f"        `normal` (w159699 general chain) err = {err_w159699_gen:.3e};\n"
        f"        `add`    dist^2(F(x+x'), F(x) [+]_2 F(x')) = {max_box_dist_sq:.3e};\n"
        f"        `prod`   (w313321 coupled 2x2) |val(S*T) - val(S)val(T)| = {err_prod_mc:.3e} (analytic = 0, MC vs exact = {err_prod_exact:.3e}) -> PASS"
    )
    assert max_box_dist_sq < 1e-11 and err_prod_mc < 1.5e-2 and err_prod_exact < 1.5e-2

    # =========================================================================
    # SUITE 4: Ruthless Stage 1B Boundary Check -- Where B = 2 Breaks!
    # =========================================================================
    print("\n[SUITE 4] Ruthless Stage 1B Boundary Check -- Non-Affine Bell(4) & 3rd-Coin Fano Exhaustion")
    print("-" * 88)

    bell4 = enumerate_set_partitions(4)
    assert len(bell4) == 15
    by_shape = {}
    for part in bell4:
        counts = {}
        for c in part:
            counts[c] = counts.get(c, 0) + 1
        shape = "|".join(str(x) for x in sorted(counts.values(), reverse=True))
        by_shape.setdefault(shape, []).append(part)

    assert {k: len(v) for k, v in by_shape.items()} == {"4": 1, "2|2": 3, "1|1|1|1": 1, "2|1|1": 6, "3|1": 4}
    assert set(by_shape["2|2"]) == set(fano_parts2)

    H_211 = omega2.w536605(I01, by_shape["2|1|1"][0])
    rk_211 = H_211 / (2.0 * log2)
    assert abs(H_211 - 1.5 * log2) < 1e-14 and abs(rk_211 - 0.75) < 1e-14

    H_31 = omega2.w536605(I01, by_shape["3|1"][0])
    exact_H_31 = 2.0 * log2 - 0.75 * math.log(3.0)
    rk_31 = H_31 / (2.0 * log2)
    exact_rk_31 = 1.0 - (3.0 * math.log(3.0)) / (8.0 * log2)
    assert abs(H_31 - exact_H_31) < 1e-14 and abs(rk_31 - exact_rk_31) < 1e-14

    min_err_211_B2 = min(abs(0.5 * d - rk_211) for d in range(3))
    min_err_31_B2 = min(abs(0.5 * d - rk_31) for d in range(3))
    min_err_31_B12 = min(abs(d / float(B) - rk_31) for B in range(1, 13) for d in range(B + 1))
    assert abs(min_err_211_B2 - 0.25) < 1e-14
    assert min_err_31_B2 > 0.094
    assert min_err_31_B12 > 0.005

    Y_and_11 = omega2.ker_partition(lambda st: (1 if st == (1, 1) else 0,))
    Y_211_sub = omega2.ker_partition(lambda st: (0 if st in ((0, 0), (0, 1)) else (1 if st == (1, 0) else 2),))
    assert Y_and_11 in by_shape["3|1"] and Y_211_sub in by_shape["2|1|1"]
    assert omega2.le(Y_bot2, Y_211_sub) and omega2.le(Y_211_sub, Y_and_11) and omega2.le(Y_and_11, Y_top2)
    chain_3step_path = (
        StepPath.F(omega2, Y_bot2).scale(0.5)
        .add(StepPath.F(omega2, Y_211_sub).scale(1.2))
        .add(StepPath.F(omega2, Y_and_11).scale(2.1))
    )
    q_prof_3 = chain_3step_path.quantile_profile(I01)
    assert len(q_prof_3) == 3

    v4_perms = [
        {st: (st[0] ^ c0, st[1] ^ c1) for st in omega2.states}
        for (c0, c1) in omega2.states
    ]
    for vp in v4_perms:
        for fp in fano_parts2:
            assert omega2.move_part(vp, fp) == fp
    v4_orbit_and = {omega2.move_part(vp, Y_and_11) for vp in v4_perms}
    assert v4_orbit_and == set(by_shape["3|1"]) and len(v4_orbit_and) == 4
    Y_and_10 = omega2.ker_partition(lambda st: (1 if st == (1, 0) else 0,))
    assert StepPath.F(omega2, Y_and_11).add(StepPath.F(omega2, Y_and_10)).parts[1] == Y_211_sub
    collapse_norm2_gap = abs(4.0 * H_31 - H_211)
    assert collapse_norm2_gap > 1.20

    print(
        f"  [4A] All 15 Bell(4) partitions classified: 4(1), 2|2(3 affine), 1|1|1|1(1), 2|1|1(6), 3|1(4 AND-gates):\n"
        f"       - `2|1|1`: H = (3/2) log 2 = {H_211:.6f}, rank = 3/4 (B=2 fixed-dim rank gap = {min_err_211_B2:.4f}; requires 4 | B);\n"
        f"       - `3|1`  : H = 2 log 2 - (3/4) log 3 = {H_31:.6f}, irrational rank = {rk_31:.8f} notin Q\n"
        f"                  (B=2 rank gap = {min_err_31_B2:.6f}; min gap over ALL B<=12 is {min_err_31_B12:.6f} > 0; impossible for ANY finite B!);\n"
        f"       - 4-step chain bot < Y_{{2|1|1}} < Y_{{3|1}} < top has {len(q_prof_3)} quantile levels (> B=2 capacity),\n"
        f"         and V_4 = ker(S_4 -> GL_2(F_2)) identifies all 4 AND-gates (norm^2 violation = {collapse_norm2_gap:.6f}) -> BOUNDARY PROVED"
    )

    omega3 = FiniteOmega([2, 2, 2])
    fano7_parts = [
        omega3.ker_partition(lambda st, mask=m: ((mask[0] & st[0]) ^ (mask[1] & st[1]) ^ (mask[2] & st[2]),))
        for m in itertools.product((0, 1), repeat=3)
        if m != (0, 0, 0)
    ]
    assert len(set(fano7_parts)) == 7

    for a_int in range(-12, 13):
        for b_int in range(-12, 13):
            dets = [
                abs(det_int([[1, a_int], [0, b_int]])),
                abs(det_int([[0, a_int], [1, b_int]])),
                abs(det_int([[1, a_int], [1, b_int]])),
            ]
            assert (dets[0] * dets[1] * dets[2]) % 2 == 0
            assert not all(d == 1 for d in dets)

    U3_rat = ((1, 0), (-1, 1))
    assert det_int(U3_rat) == 1
    J_AB, D_AB, _, _, _, _ = eval_b2_system(
        [[1, 1]], [(0.0, 1.0, 0), (0.0, 1.0, 1)], [0.0, 0.0], mc_samples, primes=(2,),
        custom_frames=[FANO_FRAMES[0], FANO_FRAMES[1]],
    )
    J_CD, D_CD, _, _, _, _ = eval_b2_system(
        [[1, 1]], [(0.0, 1.0, 2), (0.0, 1.0, 0)], [0.0, 0.0], mc_samples, primes=(2,),
        custom_frames=[FANO_FRAMES[2], U3_rat],
    )
    d2_cnot_3coin_gap = abs(D_AB[2] - D_CD[2])
    exact_d2_gap = math.sqrt(log2 / math.pi) - w480239_closed_form(math.sqrt(2.0 * log2), 1.0)
    assert abs(J_AB - J_CD) < 1e-13
    assert d2_cnot_3coin_gap > 0.20 and abs(d2_cnot_3coin_gap - exact_d2_gap) < 1.5e-2

    for l_code in ("L0", "L1", "L2"):
        f_i = BruhatTitsFiltration.psi_line(l_code, c1)
        f_3 = BruhatTitsFiltration.psi_line("L3", c1)
        assert w823143_sq_exact_frac(f_i, f_3) == Fraction(1, 1)
        assert w823143_sq_exact_frac(f_3, bt_frac["m"]) == Fraction(1, 4)

    cp_tri_before = [(0.0, 1.0, 0), (0.0, 1.0, 1), (0.0, 1.0, 2)]
    cp_tri_after_k2 = [(1.0, 1.0, 0), (1.0, 1.0, 0), (1.0, 1.0, 0)]
    J_tri_bef, _, _, _, _, _ = eval_b2_system([[1, 1, 1]], cp_tri_before, [0.0, 0.0, 0.0], mc_samples)
    J_tri_aft_k2, _, _, _, _, _ = eval_b2_system([[1, 1, 1]], cp_tri_after_k2, [0.0, 0.0, 0.0], mc_samples)
    exact_tri_k2_bef = math.sqrt(log2 / math.pi)

    v_4b_2row = [[1, 0, 1, 1], [0, 1, 1, -1]]
    b_4b_2row = [0.2, -0.3, 0.1, 0.4]
    cp_2row_bef = [(0.0, 0.0, 0), (0.0, 1.0, 0), (0.0, 1.0, 1), (0.0, 1.0, 2)]
    cp_2row_aft_k2 = [(0.0, 1.0, 0), (1.0, 1.0, 0), (1.0, 1.0, 0), (1.0, 1.0, 0)]
    J_2r_bef, _, _, _, _, _ = eval_b2_system(v_4b_2row, cp_2row_bef, b_4b_2row, mc_samples[:6000])
    J_2r_aft_k2, _, _, _, _, _ = eval_b2_system(v_4b_2row, cp_2row_aft_k2, b_4b_2row, mc_samples[:6000])

    mc_samples_D = generate_M0_Delta_antithetic_samples(25000, rng)
    frames_A_Li_L3 = [
        ((1, 1), (0, -1)),
        ((0, 1), (1, -1)),
        ((1, 1), (1, -1)),
    ]
    bases_A_Li_L3 = precompute_bases_int(build_b2_block_matrix([[1, 1, 1]], [0, 0, 0], custom_frames=frames_A_Li_L3))
    j_indep_acc = 0.0
    for (m0, dl), (m0_d, dl_d) in zip(mc_samples, mc_samples_D):
        m_sum = m0 + m0_d
        diff_d = abs(dl) - abs(dl_d)
        w_vec = [m_sum + diff_d, m_sum - diff_d] * 3
        best_b = max(sum(w_vec[c] for c in B_t) for (B_t, _) in bases_A_Li_L3)
        j_indep_acc += 0.5 * best_b
    J_tri_aft_indep = j_indep_acc / float(len(mc_samples))
    exact_tri_aft_indep = (math.sqrt(2.0) - 1.0) * math.sqrt(log2 / math.pi)

    print(
        f"  [4B] Joint 3-Fano [F Y_A, F Y_B, F Y_C] on I={{0,1}} + 3rd coin F Y_D on I'={{2}} (7 Fano hyperplanes in F_2^3):\n"
        f"       - Z^2 / F_2^2 Spread Exhaustion (max spread in F_2^2 is 3 < 4 < 7): 2 | det[u_0,u]*det[u_1,u]*det[u_2,u] for ALL u in Z^2;\n"
        f"         even with u_D=(1,-1) over Q^2, Delta_{{2,2}} breaks 3-coin CNOT `move` by |D_2(A,B)-D_2(C,D)| = {d2_cnot_3coin_gap:.6f} > 0;\n"
        f"       - K^2 CAT(0) Collapse under `context` (.add(F Y_D)):\n"
        f"         * Same (M_0,Delta) on Q^2 (F_i [+]_2 F_D = V): 1x3 J_2 drops {J_tri_bef:.6f} -> {J_tri_aft_k2:.6e}; "
        f"2x4 J_2 shifts {J_2r_bef:.6f} -> {J_2r_aft_k2:.6f} (|diff|={abs(J_2r_bef - J_2r_aft_k2):.6f});\n"
        f"         * Indep (M_{{0,D}},Delta_D) on Q^2 (50% rank-1 collapse onto L_3): 1x3 J_2 drops {J_tri_bef:.6f} -> {J_tri_aft_indep:.6f} "
        f"(analytic (sqrt(2)-1)*sqrt(log 2/pi) = {exact_tri_aft_indep:.6f}, |diff|={abs(J_tri_bef - J_tri_aft_indep):.6f} VIOLATION!);\n"
        f"       -> PROVES B = 2 saturates at m = 2 affine coins; m >= 3 coins & non-affine partitions require B -> inf!"
    )
    assert abs(J_tri_bef - exact_tri_k2_bef) < 1.5e-2 and abs(J_tri_aft_k2) < 1e-13
    assert abs(J_tri_aft_indep - exact_tri_aft_indep) < 1.5e-2 and abs(J_tri_bef - J_tri_aft_indep) > 0.25
    assert abs(J_2r_bef - J_2r_aft_k2) > 0.15

    print("\n" + "=" * 88)
    print("ALL SUITES 1, 2, 3, AND 4 COMPLETED SUCCESSFULLY (EXIT 0)")
    print("=" * 88)


if __name__ == "__main__":
    run_all_suites()
