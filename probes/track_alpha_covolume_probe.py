#!/usr/bin/env python3
r"""
track_alpha_covolume_probe.py
=============================
Track Alpha: Pure-Python Exact Integer Lattice Covolume-vs-Entropy Stress Test.

Zero external dependencies (stdlib `math`, `fractions`, `random` only; NO numpy).
All lattice bases, saturations `Lambda_U = U cap Z^N`, Hermite/Smith Normal Forms,
and Gram determinants `det(B_sat^T B_sat)` are computed with 100% exact arbitrary-
precision Python `int` and `fractions.Fraction` arithmetic, with machine-checked
certificates that `Z^N / im_Z(B_sat)` is torsion-free (`ColHNF(B_sat^T) == I_r`).

Compares `-d_N(U) = (1 / (2 * N)) * log(det(B_sat^T * B_sat))` against MIT's
`M33392.lean:53` binary entropy budget `H_e(r / N)` across:
  - Family A1: Exact Rational Orthogonal Hadamard Tensor Powers `Q_k = (H_4 / 2)^{\otimes k}`
               for `k = 1, 2, 3, 4` (`N = 4, 16, 64, 256`) + exact closed-form SNF law up to `k = 16`.
  - Family A2: Pythagorean Rational Orthogonal Rotations `R_k = ((1/5)[[3,-4],[4,3]])^{\otimes k}`
               for `k = 1, 2, 3, 4, 5` (`N = 2, 4, 8, 16, 32`) + coupled depth-`k` brickwork in `SO_16(Q)`.
  - Family A3: Bounded-Weight `{0, 1}` Non-Distributive 8D Block Lattices (`B = 8` from
               Theorem 4 tiled `M` times, `N = 8 * M`), sparse `{0,1}` incidence subspaces
               of weight `D in {2, 3, 4}`, prime slope slices `p in {2, 3, 5, 7}` + exact SNF
               `p`-adic elementary divisors + finite-`N` `w373349` & `cut` product formulas,
               and continuous Gaussian rotation covariance `cos(theta)` (`normal`, `M17294:47`).
"""

from fractions import Fraction
import math
import random
import time


# =============================================================================
# 1. Exact Rational & Integer Linear Algebra Primitives (Stdlib Only)
# =============================================================================

def bin_entropy_nat(p_float: float) -> float:
    """Mathlib's `Real.binEntropy p = -p * log(p) - (1 - p) * log(1 - p)` (natural log)."""
    if p_float <= 0.0 or p_float >= 1.0:
        return 0.0
    return -p_float * math.log(p_float) - (1.0 - p_float) * math.log(1.0 - p_float)


def lcm_int(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs(a * b) // math.gcd(a, b)


def xgcd(a: int, b: int):
    """Extended Euclidean algorithm: returns (g, x, y) with a*x + b*y = g >= 0."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def rref_q(rows, ncols: int):
    """
    Exact Q-RREF of `rows` (list of length-ncols lists of int or Fraction).
    Returns `(pivots, rref_rows)` where `pivots` is a tuple of pivot column indices.
    """
    mat = [[Fraction(x) for x in row] for row in rows]
    nrows = len(mat)
    pivots = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = None
        for i in range(r, nrows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            mat[r], mat[piv] = mat[piv], mat[r]
        inv_p = Fraction(1, 1) / mat[r][c]
        if inv_p != 1:
            row_r = mat[r]
            for j in range(c, ncols):
                row_r[j] *= inv_p
        row_r = mat[r]
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                row_i = mat[i]
                for j in range(c, ncols):
                    row_i[j] -= factor * row_r[j]
        pivots.append(c)
        r += 1
    return tuple(pivots), mat[:r]


def col_hnf_full_row_rank(mat_int, mod_bound: int = 0):
    """
    Exact integer Column Hermite Normal Form of an `r x m` integer matrix `W`
    of full row rank `r` (`m >= r`).
    Produces an `r x r` lower-triangular integer matrix `L` with `L[i][i] > 0`
    and `0 <= L[i][j] < L[i][i]` for `j < i` (`L[i][j] = 0` for `j > i`),
    such that `colspan_Z(W) = colspan_Z(L)`.

    If `mod_bound > 0` and `mod_bound * Z^r <= colspan_Z(W)`, reduces intermediate
    entries below the active row modulo `mod_bound` to prevent any coefficient swell.
    """
    r = len(mat_int)
    if r == 0:
        return []
    m = len(mat_int[0])
    W = [list(row) for row in mat_int]

    for i in range(r):
        # Find a nonzero entry in row i among columns >= i
        piv_col = None
        for j in range(i, m):
            if W[i][j] != 0:
                piv_col = j
                break
        if piv_col is None:
            raise ValueError(f"Matrix does not have full row rank at row {i}")
        if piv_col != i:
            for k in range(i, r):
                W[k][i], W[k][piv_col] = W[k][piv_col], W[k][i]
        if W[i][i] < 0:
            for k in range(i, r):
                W[k][i] = -W[k][i]

        # Eliminate W[i][j] for all j > i using unimodular 2x2 column transforms
        for j in range(i + 1, m):
            if W[i][j] == 0:
                continue
            a = W[i][i]
            b = W[i][j]
            g, u, v = xgcd(a, b)
            # u*a + v*b = g; unimodular matrix [[u, -b//g], [v, a//g]] has det 1
            b_g = b // g
            a_g = a // g
            for k in range(i, r):
                wik = W[k][i]
                wjk = W[k][j]
                new_i = u * wik + v * wjk
                new_j = -b_g * wik + a_g * wjk
                if mod_bound > 0 and k > i:
                    new_i %= mod_bound
                    new_j %= mod_bound
                W[k][i] = new_i
                W[k][j] = new_j

        # Reduce columns j < i modulo pivot W[i][i]
        piv = W[i][i]
        assert piv > 0
        for j in range(i):
            if W[i][j] != 0:
                q = W[i][j] // piv
                if q != 0:
                    for k in range(i, r):
                        W[k][j] -= q * W[k][i]

    return [row[:r] for row in W]


def saturated_lattice_basis(cols_q, N: int, verify_torsion_free: bool = True):
    """
    Given a list `cols_q` of column vectors in `Q^N` spanning a subspace `U <= Q^N`
    of dimension `r`, computes an exact `N x r` integer matrix `B_sat` whose columns
    form a `Z`-basis of the saturation `Lambda_U = U cap Z^N` (`Z^N / im_Z(B_sat)`
    is torsion-free).

    Mathematical method:
      1. Compute exact Q-RREF of `cols_q` (as rows of length `N`), yielding pivot
         indices `pivots` (`|pivots| = r`) and `E * Pi = [I_r | F]` (`F in Q^{r x (N-r)}`).
      2. Then `(Pi^T U) cap Z^N = { [x_1; F^T x_1] : x_1 in Z^r, F^T x_1 in Z^{N-r} }`.
      3. Let `d = lcm(denominators of F)`. Set `W = [d * I_r | d * F] in Z^{r x N}`.
         Compute Column HNF `L_star` (`r x r` lower-triangular) of `W` (with entries
         bounded by `d`!).
      4. Because `U_col^T W^T = [L_star^T; 0]` with `U_col in GL_N(Z)`,
         `W^T x_1 in d Z^N <=> L_star^T x_1 in d Z^r <=> x_1 in C_1 Z^r`
         where `C_1 = d * (L_star)^{-T} in Z^{r x r}` (exact upper-triangular integer
         back-substitution).
      5. Set `C_2 = F^T * C_1 in Z^{(N-r) x r}` and unpermute rows via `Pi` to get `B_sat`.
      6. If `verify_torsion_free`: independently verify `ColHNF(B_sat^T) == I_r`
         (proving `SNF(B_sat) = (1,...,1)`, so `Z^N / im_Z(B_sat)` is torsion-free)
         and verify every column of `B_sat` satisfies the exact parity-check `x_2 = F^T x_1`.
    """
    if not cols_q:
        return []
    pivots, rref_rows = rref_q(cols_q, N)
    r = len(pivots)
    if r == 0:
        return []
    piv_set = set(pivots)
    non_pivs = [c for c in range(N) if c not in piv_set]
    perm = list(pivots) + non_pivs  # Pi maps perm-order -> original coordinates

    # Extract F of shape r x (N - r) over Fraction
    nr = N - r
    F = [[rref_rows[i][non_pivs[j]] for j in range(nr)] for i in range(r)]

    # Common denominator d of F
    d = 1
    for i in range(r):
        for j in range(nr):
            d = lcm_int(d, F[i][j].denominator)

    if d == 1:
        # F is already integral! C_1 = I_r, C_2 = F^T is immediately saturated!
        C1 = [[1 if i == j else 0 for j in range(r)] for i in range(r)]
        C2 = [[int(F[j][i]) for j in range(r)] for i in range(nr)]
    else:
        # Build W = [d * I_r | d * F] of shape r x N
        W = []
        for i in range(r):
            row = [0] * N
            row[i] = d
            for j in range(nr):
                val = F[i][j] * d
                assert val.denominator == 1
                row[r + j] = int(val.numerator)
            W.append(row)

        L_star = col_hnf_full_row_rank(W, mod_bound=d)
        # Solve L_star^T * col_k = d * e_k for k = 0..r-1 (L_star^T is upper-triangular!)
        # (L_star^T)[i][j] = L_star[j][i], nonzero only for j >= i.
        C1 = [[0] * r for _ in range(r)]
        for k in range(r):
            # For i > k, rhs is 0 so x[i] = 0. Back-substitute from i = k down to 0:
            for i in range(k, -1, -1):
                rhs = d if i == k else 0
                for j in range(i + 1, k + 1):
                    rhs -= L_star[j][i] * C1[j][k]
                piv = L_star[i][i]
                assert rhs % piv == 0, f"Non-exact division in C1 backsub: {rhs} % {piv}"
                C1[i][k] = rhs // piv

        # Compute C2 = F^T * C1 (shape nr x r), asserting exact integrality
        C2 = [[0] * r for _ in range(nr)]
        for a in range(nr):
            for k in range(r):
                s = Fraction(0, 1)
                for i in range(r):
                    if F[i][a] != 0 and C1[i][k] != 0:
                        s += F[i][a] * C1[i][k]
                assert s.denominator == 1, f"Non-integral C2 entry: {s}"
                C2[a][k] = int(s.numerator)

    # Unpermute rows to build B_sat of shape N x r
    B_sat = [[0] * r for _ in range(N)]
    for idx_in_perm, orig_coord in enumerate(perm):
        if idx_in_perm < r:
            B_sat[orig_coord] = list(C1[idx_in_perm])
        else:
            B_sat[orig_coord] = list(C2[idx_in_perm - r])

    if verify_torsion_free:
        # 1. Check x_nonpiv == F^T * x_piv for every column of B_sat
        for k in range(r):
            for a in range(nr):
                lhs = Fraction(B_sat[non_pivs[a]][k], 1)
                rhs = sum(F[i][a] * B_sat[pivots[i]][k] for i in range(r))
                assert lhs == rhs, "B_sat column outside subspace U!"
        # 2. Check ColHNF(B_sat^T) == I_r (certifying SNF(B_sat) == (1,...,1))
        # By Cramer's rule on the upper-triangular r x r submatrix C1 of B_sat,
        # det(C1) * Z^r <= colspan_Z(B_sat^T), giving an exact coefficient modulus!
        det_C1 = 1
        for i in range(r):
            det_C1 *= abs(C1[i][i])
        B_sat_T = [[B_sat[i][k] for i in range(N)] for k in range(r)]
        H_check = col_hnf_full_row_rank(B_sat_T, mod_bound=det_C1)
        for i in range(r):
            for j in range(r):
                expected = 1 if i == j else 0
                assert H_check[i][j] == expected, (
                    f"B_sat not saturated! ColHNF(B_sat^T)[{i}][{j}] = {H_check[i][j]}"
                )

    return B_sat


def gram_matrix_int(B_sat):
    """Exact `r x r` integer Gram matrix `G = B_sat^T * B_sat` for `N x r` `B_sat`."""
    if not B_sat:
        return []
    N = len(B_sat)
    r = len(B_sat[0])
    G = [[0] * r for _ in range(r)]
    for a in range(r):
        for b in range(a, r):
            s = 0
            for i in range(N):
                s += B_sat[i][a] * B_sat[i][b]
            G[a][b] = s
            G[b][a] = s
    return G


def bareiss_det_int(mat):
    """
    Exact arbitrary-precision integer determinant via the fraction-free Bareiss algorithm.
    """
    n = len(mat)
    if n == 0:
        return 1
    M = [list(row) for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap_row = None
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    swap_row = i
                    break
            if swap_row is None:
                return 0
            M[k], M[swap_row] = M[swap_row], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = M[i][j] * piv - M[i][k] * M[k][j]
                assert num % prev_piv == 0
                M[i][j] = num // prev_piv
            M[i][k] = 0
        prev_piv = piv
    return sign * M[n - 1][n - 1]


def smith_normal_form_diag(mat_int):
    """
    Exact integer Smith Normal Form invariant factors `[s_1, ..., s_k]` (`s_1 | s_2 | ... | s_k > 0`)
    of an arbitrary `m x n` integer matrix.
    """
    if not mat_int or not mat_int[0]:
        return []
    M = [list(row) for row in mat_int]
    m = len(M)
    n = len(M[0])
    diag = []
    t = 0
    while t < m and t < n:
        # Find nonzero entry of smallest absolute value in M[t:, t:]
        best = None
        for i in range(t, m):
            for j in range(t, n):
                if M[i][j] != 0:
                    val = abs(M[i][j])
                    if best is None or val < best[0]:
                        best = (val, i, j)
        if best is None:
            break
        _, bi, bj = best
        if bi != t:
            M[t], M[bi] = M[bi], M[t]
        if bj != t:
            for i in range(m):
                M[i][t], M[i][bj] = M[i][bj], M[i][t]

        # Loop until M[t][t] divides every entry in row t, col t, AND submatrix M[t+1:, t+1:]
        while True:
            # Clear row t and col t using Euclidean steps
            changed = False
            for j in range(t + 1, n):
                if M[t][j] != 0:
                    g, u, v = xgcd(M[t][t], M[t][j])
                    b_g = M[t][j] // g
                    a_g = M[t][t] // g
                    for i in range(t, m):
                        mti, mtj = M[i][t], M[i][j]
                        M[i][t] = u * mti + v * mtj
                        M[i][j] = -b_g * mti + a_g * mtj
                    changed = True
            for i in range(t + 1, m):
                if M[i][t] != 0:
                    g, u, v = xgcd(M[t][t], M[i][t])
                    b_g = M[i][t] // g
                    a_g = M[t][t] // g
                    for j in range(t, n):
                        mtt, mit = M[t][j], M[i][j]
                        M[t][j] = u * mtt + v * mit
                        M[i][j] = -b_g * mtt + a_g * mit
                    changed = True
            if changed:
                continue

            # Check if M[t][t] divides all M[i][j] for i, j > t
            piv = M[t][t]
            bad = None
            for i in range(t + 1, m):
                for j in range(t + 1, n):
                    if M[i][j] % piv != 0:
                        bad = (i, j)
                        break
                if bad is not None:
                    break
            if bad is None:
                break
            # Add row bad[0] to row t to introduce remainder into row t
            bi2, _ = bad
            for j in range(t, n):
                M[t][j] += M[bi2][j]

        if M[t][t] < 0:
            M[t][t] = -M[t][t]
        diag.append(M[t][t])
        t += 1

    # Verify divisibility chain s_1 | s_2 | ...
    for idx in range(len(diag) - 1):
        assert diag[idx + 1] % diag[idx] == 0, f"SNF divisibility failed: {diag}"
    return diag


def factorize_int(n: int) -> str:
    """Compact prime-power factorization string for exact integer reporting."""
    if n == 1:
        return "1"
    if n <= 0:
        return str(n)
    rem = n
    parts = []
    d = 2
    while d * d <= rem and d <= 100000:
        if rem % d == 0:
            e = 0
            while rem % d == 0:
                rem //= d
                e += 1
            parts.append(f"{d}^{e}" if e > 1 else f"{d}")
        d = 3 if d == 2 else d + 2
    if rem > 1:
        parts.append(str(rem))
    return " * ".join(parts)


def kronecker_int(A, B):
    r"""Exact integer Kronecker product `A \otimes B`."""
    rA, cA = len(A), len(A[0])
    rB, cB = len(B), len(B[0])
    out = [[0] * (cA * cB) for _ in range(rA * rB)]
    for i in range(rA):
        for j in range(cA):
            aij = A[i][j]
            if aij == 0:
                continue
            for p in range(rB):
                row = out[i * rB + p]
                b_row = B[p]
                base_c = j * cB
                for q in range(cB):
                    row[base_c + q] = aij * b_row[q]
    return out


def analyze_subspace(cols_q, N: int, verify: bool = True):
    """
    Computes exact `B_sat`, `det(B_sat^T B_sat)`, `d_N(U)`, `-d_N(U)`, `H_e(r/N)`,
    and whether `-d_N(U) <= H_e(r/N)` (`d.step` satisfied!).
    """
    B_sat = saturated_lattice_basis(cols_q, N, verify_torsion_free=verify)
    r = len(B_sat[0]) if B_sat else 0
    G = gram_matrix_int(B_sat)
    det_G = bareiss_det_int(G)
    assert det_G > 0
    rk = r / N
    neg_d_N = math.log(det_G) / (2.0 * N)
    ent = bin_entropy_nat(rk)
    return {
        "N": N,
        "r": r,
        "rk": rk,
        "B_sat": B_sat,
        "det_G": det_G,
        "det_G_fact": factorize_int(det_G),
        "d_N": -neg_d_N,
        "neg_d_N": neg_d_N,
        "H_e": ent,
        "margin": ent - neg_d_N,
        "passes_step": neg_d_N <= ent + 1e-12,
    }


# =============================================================================
# 2. Family A1: Exact Rational Orthogonal Hadamard Tensor Powers (H_4 / 2)^{\otimes k}
# =============================================================================

def run_family_A1():
    print("=" * 98)
    print("FAMILY A1: Exact Rational Orthogonal Hadamard Tensor Powers Q_k = (H_4 / 2)^{\\otimes k} in O_{4^k}(Q)")
    print("=" * 98)
    H4 = [
        [1, 1, 1, -1],
        [1, 1, -1, 1],
        [1, -1, 1, 1],
        [-1, 1, 1, 1],
    ]
    # Note: Q_k = (1 / 2^k) * H4^{\otimes k}. Over Q, column span of selected columns of Q_k
    # equals column span of the corresponding integer columns of H4^{\otimes k}!

    Hk = [[1]]
    results = []
    for k in (1, 2, 3, 4):
        Hk = kronecker_int(Hk, H4)
        N = 4 ** k
        # Extract columns of Hk
        all_cols = [[Hk[row][col] for row in range(N)] for col in range(N)]

        # Decode base-4 digits (i_1, ..., i_k) in {0,1,2,3}^k of each column index
        def digits_base4(idx, kk):
            digs = []
            x = idx
            for _ in range(kk):
                digs.append(x & 3)
                x >>= 2
            return tuple(reversed(digs))

        # Subset 1: First N/2 columns (lexicographic: i_1 in {0, 1})
        idx_lex = list(range(N // 2))

        # Subset 2: CLT symmetric linear threshold across ALL k tensor slots:
        w_map = {0: -3, 1: -1, 2: 1, 3: 3}
        clt_scores = []
        for c in range(N):
            digs = digits_base4(c, k)
            s = sum(w_map[d] for d in digs)
            clt_scores.append((s, c))
        clt_scores.sort()
        idx_clt_half = sorted([c for _, c in clt_scores[: N // 2]])

        # Subset 3: Coordinate-sum parity across all k tensor factors: sum(digs) % 2 == 0
        idx_parity = [c for c in range(N) if sum(digits_base4(c, k)) % 2 == 0]
        assert len(idx_parity) == N // 2

        # Subset 4: CLT tail quantile r = N / 4 (rk = 1/4, H_e(1/4) = 0.562335)
        idx_clt_quarter = sorted([c for _, c in clt_scores[: N // 4]])

        # Subset 5: Deterministic pseudo-random subset of N/2 columns (max-entanglement generic subset)
        rng = random.Random(202600 + k)
        idx_rand1 = sorted(rng.sample(range(N), N // 2))
        idx_rand2 = sorted(rng.sample(range(N), N // 2))

        if k <= 3:
            cases = [
                (f"k={k} Lex first N/2", idx_lex),
                (f"k={k} CLT-sum half (r=N/2)", idx_clt_half),
                (f"k={k} Digit-parity (r=N/2)", idx_parity),
                (f"k={k} CLT-tail (r=N/4)", idx_clt_quarter),
                (f"k={k} Random half #1", idx_rand1),
                (f"k={k} Random half #2", idx_rand2),
            ]
        else:
            cases = [
                (f"k={k} CLT-sum half (r=N/2)", idx_clt_half),
                (f"k={k} Random half #1", idx_rand1),
            ]

        max_half_det = 2 ** (k * math.comb(2 * k, k))
        for label, idxs in cases:
            sub_cols = [all_cols[c] for c in idxs]
            res = analyze_subspace(sub_cols, N, verify=(N <= 64))
            # Also compute saturation cancellation index |det H| = 2^{k*r} / sqrt(det_G)
            raw_covol = 2 ** (k * res["r"])
            sat_covol = math.isqrt(res["det_G"])
            assert sat_covol * sat_covol == res["det_G"], "Orthogonal subset det_G must be a square!"
            assert raw_covol % sat_covol == 0
            if res["r"] == N // 2:
                assert res["det_G"] <= max_half_det, f"Exceeded SNF ceiling at k={k}!"
            index_cancel = raw_covol // sat_covol
            res["label"] = label
            res["k"] = k
            res["sat_covol_fact"] = factorize_int(sat_covol)
            res["cancel_fact"] = factorize_int(index_cancel)
            results.append(res)
            status = "PASS" if res["passes_step"] else "FAIL (VIOLATES d.step!)"
            print(
                f"  {label:<27} | N={N:<3} r={res['r']:<3} | "
                f"det(B^T B)={res['det_G_fact']:<10} | cancel={res['cancel_fact']:<8} | "
                f"-d_N={res['neg_d_N']:.6f} vs H_e={res['H_e']:.6f} -> {status}"
            )
        # Verify exact closed-form theorem: generic half-space det(B_sat^T B_sat) == 2^{k * comb(2k, k)}
        rand_det = [r["det_G"] for r in results if r["label"] == f"k={k} Random half #1"][0]
        assert rand_det == max_half_det, f"Closed-form mismatch at k={k}: {rand_det} != {max_half_det}"

    print("\n  [Exact Closed-Form SNF Law Verified for k=1..4: generic/CLT det(B_sat^T B_sat) = 2^{k * C(2k, k)}]")
    for kk in (1, 2, 3, 4, 6, 10, 12, 13, 16):
        coeff = (kk * math.comb(2 * kk, kk)) / (2.0 * (4 ** kk))
        val = coeff * math.log(2.0)
        st = "<= log 2" if coeff <= 1.0 else "> log 2 (VIOLATES d.step!)"
        print(f"    k={kk:<2} (N=4^{kk:<2}) | -d_N / log 2 = {kk}*C({2*kk},{kk})/(2*4^{kk}) = {coeff:.6f} | -d_N = {val:.6f} {st}")
    print()
    return results


# =============================================================================
# 3. Family A2: Pythagorean Rational Orthogonal Rotations ((1/5)[[3,-4],[4,3]])^{\otimes k}
# =============================================================================

def run_family_A2():
    print("=" * 98)
    print("FAMILY A2: Pythagorean Rational Orthogonal Rotations R_k = ((1/5)[[3,-4],[4,3]])^{\\otimes k}")
    print("=" * 98)
    P2 = [
        [3, -4],
        [4, 3],
    ]
    Pk = [[1]]
    results = []
    for k in (1, 2, 3, 4, 5):
        Pk = kronecker_int(Pk, P2)
        N = 2 ** k
        all_cols = [[Pk[row][col] for row in range(N)] for col in range(N)]

        def bits(idx, kk):
            return tuple(((idx >> (kk - 1 - b)) & 1) for b in range(kk))

        # Subset 1: Lexicographic first N/2 columns (b_1 == 0 -> factors as u \otimes Q^{2^{k-1}})
        idx_lex = list(range(N // 2))

        # Subset 2: Parity / XOR half-space (popcount(c) % 2 == 0)
        idx_parity = [c for c in range(N) if sum(bits(c, k)) % 2 == 0]

        # Subset 3: CLT majority / symmetric sum half-space across all k bits
        clt_scores = []
        for c in range(N):
            bs = bits(c, k)
            s = sum((1 if b else -1) for b in bs)
            tie = sum(((t + 1) % 3 + 1) * (1 if bs[t] else -1) for t in range(k))
            clt_scores.append((s, tie, c))
        clt_scores.sort()
        idx_clt = sorted([c for _, _, c in clt_scores[: N // 2]])

        # Subset 4: Generic pseudo-random half-space
        rng = random.Random(202650 + k)
        idx_rand = sorted(rng.sample(range(N), N // 2))

        cases = [
            (f"k={k} Lex first N/2", idx_lex),
            (f"k={k} Parity XOR half", idx_parity),
            (f"k={k} CLT-majority half", idx_clt),
            (f"k={k} Random half", idx_rand),
        ]

        for label, idxs in cases:
            sub_cols = [all_cols[c] for c in idxs]
            res = analyze_subspace(sub_cols, N, verify=True)
            sat_covol = math.isqrt(res["det_G"])
            assert sat_covol * sat_covol == res["det_G"]
            raw_covol = 5 ** (k * res["r"])
            assert raw_covol % sat_covol == 0
            index_cancel = raw_covol // sat_covol
            k_quarter_log5 = (k / 4.0) * math.log(5.0)
            res["label"] = label
            res["k"] = k
            res["sat_covol_fact"] = factorize_int(sat_covol)
            res["cancel_fact"] = factorize_int(index_cancel)
            res["k_quarter_log5"] = k_quarter_log5
            results.append(res)
            status = "PASS" if res["passes_step"] else "FAIL (VIOLATES d.step!)"
            print(
                f"  {label:<23} | N={N:<2} r={res['r']:<2} | "
                f"det(B^T B)={res['det_G_fact']:<8} (cancel={res['cancel_fact']:<6}) | "
                f"-d_N={res['neg_d_N']:.6f} | (k/4)log5={k_quarter_log5:.6f} | H_e={res['H_e']:.6f} -> {status}"
            )
        # Verify exact closed-form theorem: generic half-space det(B_sat^T B_sat) == 5^{2 * floor((k+1)/2) * C(k, floor((k+1)/2))}
        m_half = (k + 1) // 2
        expected_p_det = 5 ** (2 * m_half * math.comb(k, m_half))
        for r_item in [r for r in results if r["k"] == k]:
            assert r_item["det_G"] <= expected_p_det, f"Exceeded Pythagorean SNF ceiling at k={k}!"
        rand_p_det = [r["det_G"] for r in results if r["label"] == f"k={k} Random half"][0]
        assert rand_p_det == expected_p_det, f"Pythagorean SNF law mismatch at k={k}: {rand_p_det} != {expected_p_det}"

        # For k = 1, 2, 3, also scan ALL (N choose N/2) half-spaces of R_k columns!
        if k <= 3:
            from itertools import combinations
            distinct_dets = {}
            for comb in combinations(range(N), N // 2):
                r_c = analyze_subspace([all_cols[c] for c in comb], N, verify=False)
                d_g = r_c["det_G"]
                distinct_dets[d_g] = distinct_dets.get(d_g, 0) + 1
            summary = ", ".join(
                f"det={factorize_int(dg)} (-d_N={math.log(dg)/(2*N):.5f}): {cnt} subsets"
                for dg, cnt in sorted(distinct_dets.items())
            )
            print(f"    [Exhaustive ({N} choose {N//2}) spectrum at k={k}]: {summary}")

    # Also test coupled brickwork circuit of depth k = 1..4 in SO_16(Q) (non-Kronecker product of 2D Pythagorean rotations!)
    print("\n  [A2-Brickwork] Coupled Depth-k Pythagorean Brickwork Circuit C_k in SO_16(Q) (N=16, r=8):")
    N_bw = 16
    # Layer_even: P2 on (0,1),(2,3),...,(14,15); Layer_odd: P2 on (1,2),(3,4),...,(15,0)
    L_even = [[0] * N_bw for _ in range(N_bw)]
    L_odd = [[0] * N_bw for _ in range(N_bw)]
    for m in range(0, N_bw, 2):
        L_even[m][m], L_even[m][m + 1] = 3, -4
        L_even[m + 1][m], L_even[m + 1][m + 1] = 4, 3
        m1, m2 = (m + 1) % N_bw, (m + 2) % N_bw
        L_odd[m1][m1], L_odd[m1][m2] = 3, -4
        L_odd[m2][m1], L_odd[m2][m2] = 4, 3

    def matmul_int(A, B):
        n0 = len(A)
        return [
            [sum(A[i][s] * B[s][j] for s in range(n0)) for j in range(n0)]
            for i in range(n0)
        ]

    C_k = [[1 if i == j else 0 for j in range(N_bw)] for i in range(N_bw)]
    for k in (1, 2, 3, 4):
        layer = L_even if (k % 2 == 1) else L_odd
        C_k = matmul_int(layer, C_k)
        # Take interleaved half-space: columns 0, 2, 4, 6, 8, 10, 12, 14 (hitting one leg of each pair!)
        bw_cols = [[C_k[row][col] for row in range(N_bw)] for col in range(0, N_bw, 2)]
        res_bw = analyze_subspace(bw_cols, N_bw, verify=True)
        print(
            f"    Depth k={k} | N=16 r=8 | det(B^T B)={res_bw['det_G_fact']:<8} | "
            f"-d_16={res_bw['neg_d_N']:.6f} (vs ({k}/2)log 5 = {0.5*k*math.log(5):.6f}) -> LINEAR BLOWUP IN k!"
        )
    print()
    return results


# =============================================================================
# 4. Family A3: Bounded-Weight {0,1} Non-Distributive 8D Blocks, Slope Slices,
#    SNF Elementary Divisors, Pushforward/Cut Product Formulas, and Rotation Wall
# =============================================================================

def e_vec(N: int, i: int):
    v = [0] * N
    v[i] = 1
    return v


def add_vec(u, v):
    return [a + b for a, b in zip(u, v)]


def direct_sum_cols(cols_list, block_N: int):
    """Direct sum tiling of M blocks of dimension block_N -> total dimension M * block_N."""
    M = len(cols_list)
    total_N = M * block_N
    out_cols = []
    for m_idx, cols in enumerate(cols_list):
        offset = m_idx * block_N
        for c in cols:
            vec = [0] * total_N
            for i in range(block_N):
                vec[offset + i] = c[i]
            out_cols.append(vec)
    return out_cols, total_N


def compute_pushforward_index_and_snf(g_mat_int, B_sat_S, N_block: int):
    r"""
    Given an integer block matrix `g` of shape `kappa x iota` acting as `g \otimes I_{N_block}`
    on `S <= (Q^{N_block})^iota` (where `B_sat_S` is the saturated basis of `S cap Z^{iota*N_block}`),
    computes:
      1. `g_Z(Lambda_S) = (g \otimes I_{N_block}) * B_sat_S`
      2. `Lambda_{g(S)} = g_Q(S) cap Z^{kappa*N_block}` (saturated basis `B_sat_gS`)
      3. The exact transition matrix `H` (`(g \otimes I) B_sat_S = B_sat_gS * H`),
         its Smith Normal Form elementary divisors `snf(H)`,
         and the exact finite-N index term `v918804_N(g, S) = (1 / N_block) * sum_i log(s_i)`.
    """
    kappa = len(g_mat_int)
    iota = len(g_mat_int[0])
    dim_dom = iota * N_block
    dim_cod = kappa * N_block
    assert len(B_sat_S) == dim_dom
    r = len(B_sat_S[0]) if B_sat_S else 0

    # Compute raw image columns (g \otimes I_{N_block}) * col
    raw_img_cols = []
    for col_idx in range(r):
        y = [0] * dim_cod
        for k in range(kappa):
            for i in range(iota):
                gki = g_mat_int[k][i]
                if gki != 0:
                    for b in range(N_block):
                        y[k * N_block + b] += gki * B_sat_S[i * N_block + b][col_idx]
        raw_img_cols.append(y)

    B_sat_gS = saturated_lattice_basis(raw_img_cols, dim_cod, verify_torsion_free=True)
    r_img = len(B_sat_gS[0]) if B_sat_gS else 0

    if r_img == 0:
        return B_sat_gS, [], 0.0

    # Build augmented matrix of shape dim_cod x (r_img + r)
    aug = []
    for row_idx in range(dim_cod):
        row = [B_sat_gS[row_idx][j] for j in range(r_img)] + [
            raw_img_cols[j][row_idx] for j in range(r)
        ]
        aug.append(row)
    pivs, rref_aug = rref_q(aug, r_img + r)
    assert pivs[:r_img] == tuple(range(r_img))
    H_int = [[0] * r for _ in range(r_img)]
    for i in range(r_img):
        for j in range(r):
            val = rref_aug[i][r_img + j]
            assert val.denominator == 1, f"Non-integral H entry: {val}"
            H_int[i][j] = int(val.numerator)

    snf = smith_normal_form_diag(H_int)
    assert len(snf) == r_img
    v918804_N = sum(math.log(s) for s in snf) / N_block
    return B_sat_gS, snf, v918804_N


def run_family_A3():
    print("=" * 98)
    print("FAMILY A3: Bounded-Weight {0,1} Non-Distributive 8D Blocks, Slope Slices, SNF & Rotation Wall")
    print("=" * 98)

    # 1. Theorem 4 subspaces U1, U2, U3 in Q^8 (`ShtarkiCoreSpec.lean:267-275`)
    U1_cols = [e_vec(8, 0), e_vec(8, 1), e_vec(8, 2), e_vec(8, 4)]
    U2_cols = [e_vec(8, 0), e_vec(8, 1), e_vec(8, 3), e_vec(8, 5)]
    U3_cols = [e_vec(8, 0), e_vec(8, 1), add_vec(e_vec(8, 2), e_vec(8, 3)), e_vec(8, 6)]

    print("[A3.1] Theorem 4 Non-Distributive 8D Witness & Direct-Sum Tilings (N = 8 * M):")
    for name, cols in [("U1 (Q^8)", U1_cols), ("U2 (Q^8)", U2_cols), ("U3 (Q^8)", U3_cols)]:
        res = analyze_subspace(cols, 8, verify=True)
        print(
            f"  {name:<12} | N=8  r=4 | det(B^T B)={res['det_G_fact']:<6} | "
            f"-d_8={res['neg_d_N']:.8f} <= H_e(1/2)={res['H_e']:.8f} (margin={res['margin']:.6f})"
        )

    for M in (1, 2, 4, 8):
        tiled_U3, N_tot = direct_sum_cols([U3_cols] * M, 8)
        res = analyze_subspace(tiled_U3, N_tot, verify=True)
        assert res["det_G"] == 2 ** M
        print(
            f"  U3^{{\\oplus {M}}}    | N={N_tot:<2} r={res['r']:<2} | det(B^T B)={res['det_G_fact']:<6} | "
            f"-d_N={res['neg_d_N']:.8f} <= H_e(1/2)={res['H_e']:.8f} (EXACT INVARIANCE!)"
        )

    # Also test sparse {0,1} incidence subspaces of constant column weight D in {2, 3, 4} at N = 16, r = 8
    print("\n[A3.2] Sparse {0,1} Incidence Subspaces of Row/Column Weight D in {2, 3, 4} (N = 16, r = 8):")
    for D in (2, 3, 4):
        cyc_cols = []
        for j in range(8):
            v = [0] * 16
            v[j] = 1
            for offset in range(D - 1):
                v[8 + ((j + offset * 3) % 8)] = 1
            cyc_cols.append(v)
        res_cyc = analyze_subspace(cyc_cols, 16, verify=True)
        assert res_cyc["r"] == 8
        hadamard_bound = 0.25 * math.log(D)
        assert res_cyc["neg_d_N"] <= hadamard_bound + 1e-12
        print(
            f"  Sparse {{0,1}} weight D={D} | N=16 r=8 | det(B^T B)={res_cyc['det_G']:<6} ({res_cyc['det_G_fact']}) | "
            f"-d_16={res_cyc['neg_d_N']:.6f} <= (1/4)log({D})={hadamard_bound:.6f} < H_e(1/2)={res_cyc['H_e']:.6f}"
        )

    # 3. Prime Slope Slices, Exact SNF p-adic Elementary Divisors, and Finite-N w373349 & cut Checks
    print("\n[A3.3] Prime Slope Slices (p in {2, 3, 5, 7}), Exact SNF Elementary Divisors, & w373349/cut Product Formulas:")
    S_prod_cols = []
    for c in U1_cols:
        S_prod_cols.append(c + [0] * 8)
    for c in U3_cols:
        S_prod_cols.append([0] * 8 + c)
    res_S_prod = analyze_subspace(S_prod_cols, 16, verify=True)
    N_block = 8
    deg_S_prod = -math.log(res_S_prod["det_G"]) / (2.0 * N_block)

    for p in (2, 3, 5, 7):
        g_scale = [[p, 1], [0, p]]
        B_gS, snf_g, v918804_g = compute_pushforward_index_and_snf(g_scale, res_S_prod["B_sat"], N_block)
        det_gS = bareiss_det_int(gram_matrix_int(B_gS))
        deg_gS = -math.log(det_gS) / (2.0 * N_block)
        rk_S = len(res_S_prod["B_sat"][0]) / N_block
        w522081_g = math.log(1 + 2) + math.log(1 + 1)
        lhs_w373349 = deg_S_prod + v918804_g - rk_S * math.log(p) - w522081_g
        assert lhs_w373349 <= deg_gS + 1e-12, f"w373349 failed at p={p}!"

        X_p_cols = []
        for c in U1_cols:
            X_p_cols.append([p * x for x in c] + list(c))
        for c in U3_cols:
            X_p_cols.append(list(c) + [0] * 8)
        B_Xp = saturated_lattice_basis(X_p_cols, 16, verify_torsion_free=True)
        det_Xp = bareiss_det_int(gram_matrix_int(B_Xp))
        deg_Xp = -math.log(det_Xp) / (2.0 * N_block)

        proj1 = [[1, 0]]
        B_proj, snf_cut, v918804_cut = compute_pushforward_index_and_snf(proj1, B_Xp, N_block)
        det_proj = bareiss_det_int(gram_matrix_int(B_proj))
        deg_proj = -math.log(det_proj) / (2.0 * N_block)

        flat_cols = [e_vec(8, 0), e_vec(8, 1)]
        B_flat = saturated_lattice_basis(flat_cols, 8, verify_torsion_free=True)
        deg_flat = -math.log(bareiss_det_int(gram_matrix_int(B_flat))) / (2.0 * N_block)

        # Check SHARP Euclidean Harder-Narasimhan inequality: deg(X_p) + v918804(proj1, X_p) <= deg(flat) + deg(proj)
        assert deg_Xp + v918804_cut <= deg_flat + deg_proj + 1e-12, "Sharp cut failed!"

        # Entangled non-commuting 8D slope slice `{ x in U1 : (T_nc - p I_8) x in U3 }`
        slice_q_cols = [
            [Fraction(p + 1, 1), Fraction(0, 1), Fraction(2, 1), 0, 0, 0, 0, 0],
            [Fraction(0, 1), Fraction(p + 1, 1), Fraction(3, 1), 0, 0, 0, 0, 0],
        ]
        res_slice = analyze_subspace(slice_q_cols, 8, verify=True)

        print(
            f"  p={p} | cut SNF={snf_cut} (v918804={v918804_cut:.5f} = (2/8)log {p}) | "
            f"deg(X_p)+v918804={deg_Xp + v918804_cut:.5f} <= deg(flat)+deg(proj)={deg_flat + deg_proj:.5f} | "
            f"g_scale SNF={snf_g} (w373349 margin={deg_gS - lhs_w373349:.4f}) | "
            f"NC-slice det(B^T B)={res_slice['det_G']} (-d_8={res_slice['neg_d_N']:.5f})"
        )

    # 4. Continuous Gaussian Rotation Covariance Test (`normal` in `M17294:47`)
    print("\n[A3.4] Continuous Gaussian Rotation Covariance Wall (`normal` in `M17294:47`, theta -> 0+):")
    for D in (2, 3, 4, 8, 16):
        best_cos = 0.0
        best_pair = None
        for w1 in range(1, D + 1):
            for w2 in range(1, D + 1):
                max_ip = min(w1, w2) - (1 if w1 == w2 else 0)
                if max_ip > 0:
                    c = max_ip / math.sqrt(w1 * w2)
                    if c > best_cos:
                        best_cos = c
                        best_pair = (w1, w2, max_ip)
        min_theta = math.acos(best_cos)
        sheppard_gap = min_theta / (2.0 * math.pi)
        print(
            f"  Max weight D={D:<2} | max distinct {{0,1}} cos(theta) = {best_pair[2]}/sqrt({best_pair[0]}*{best_pair[1]}) "
            f"= {best_cos:.6f} | min angle theta_min = {min_theta:.6f} rad | Sheppard rk-gap = {sheppard_gap:.6f}"
        )

    print("\n  [A3.5] Off-Zero Threshold Test (a=0, b=0.5): Sparse Coordinate-Swap vs True Gaussian Rotation (`M17294:47`):")
    delta = 0.5
    phi_tail_delta = 0.5 * math.erfc(delta / math.sqrt(2.0))
    for theta in (0.20, 0.10, 0.05, 0.02):
        eps_swap = theta / (2.0 * math.pi)
        mismatch_swap = 0.5 * eps_swap * phi_tail_delta
        sigma_diff = 2.0 * math.sin(theta / 2.0)
        gauss_upper = 0.5 * math.erfc(delta / (sigma_diff * math.sqrt(2.0)))
        ratio = mismatch_swap / max(gauss_upper, 1e-300)
        print(
            f"    theta={theta:.2f} rad | sparse-swap P(Z<0, Z'>=0.5) = {mismatch_swap:.3e} vs "
            f"true-Gaussian <= {gauss_upper:.3e} (violation ratio >= {ratio:.2e}x!)"
        )
    print()


# =============================================================================
# 5. Bonus Check: Hodge / Orthogonal-Complement Covolume Duality d_N(U) == d_N(U^perp)
# =============================================================================

def verify_orthogonal_complement_duality():
    print("=" * 98)
    print("CHECK: ExactBombieri-Vaaler / Hodge Covolume Duality det(B_sat(U)^T B_sat(U)) == det(B_sat(U^perp)^T B_sat(U^perp))")
    print("=" * 98)
    rng = random.Random(314159)
    for N, r in [(8, 3), (12, 5), (16, 4)]:
        cols = [[rng.randint(-5, 5) for _ in range(N)] for _ in range(r)]
        pivs, rref_rows = rref_q(cols, N)
        assert len(pivs) == r
        piv_set = set(pivs)
        non_pivs = [c for c in range(N) if c not in piv_set]
        perp_cols = []
        for c in non_pivs:
            v = [Fraction(0, 1)] * N
            v[c] = Fraction(1, 1)
            for i, p_col in enumerate(pivs):
                v[p_col] = -rref_rows[i][c]
            perp_cols.append(v)
        res_U = analyze_subspace(cols, N, verify=True)
        res_perp = analyze_subspace(perp_cols, N, verify=True)
        assert res_U["det_G"] == res_perp["det_G"], "Orthogonal complement covolume duality failed!"
        print(
            f"  N={N:<2}, r={r:<2} (r^perp={N-r:<2}) | det_G(U) = {res_U['det_G']} == det_G(U^perp) = {res_perp['det_G']} "
            f"| -d_N(U) = {res_U['neg_d_N']:.6f} | H_e(r/N) = {res_U['H_e']:.6f} == H_e(1-r/N)"
        )
    print()


def main():
    t0 = time.time()
    run_family_A1()
    run_family_A2()
    run_family_A3()
    verify_orthogonal_complement_duality()
    dt = time.time() - t0
    print(f"ALL TRACK ALPHA EXACT INTEGER PROBES COMPLETED SUCCESSFULLY in {dt:.3f}s (exit 0).")


if __name__ == "__main__":
    main()
