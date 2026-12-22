#!/usr/bin/env python3
"""
Lane 3 Probe: Direct (A, d) Finite-j Cauchy Convergence vs. 2^j mod p Oscillation
and Constructive Factorial / LCM Subsequence Lock (Pure Python stdlib ONLY).

Models the finite-j dyadic rank, entropy, and degree approximations traced from:
  - P/M17294.lean (v827334 = BinaryGaussianModel)
  - P/M70545.lean & P/M02063.lean (Stage 3 dyadic balanced samples w731238 & 4-point
    perimeter Gaussian moment limit w174330 along atTop)
  - P/M52896.lean & P/M45710.lean (dyadic-to-prime-p pullback v642603.approx j:
    d in Fin(2^j) |-> floor(p * d / 2^j) in Fin p, used in m -> m')
  - P/M88238.lean, P/M32461.lean, P/M33392.lean (p-adic valuation shifts vs. naive
    dyadic grid truncation, ArithmeticGaussianGeometry v746865, ArakelovDegree v622112)
"""

import decimal
from decimal import Decimal
from fractions import Fraction
import math


def exact_prime_buckets(p: int, j: int) -> list[int]:
    """
    Exact bucket counts N_j(c) for MIT's dyadic pullback `v642603.approx j`
    (P/M52896.lean:37-46, 137-153):
        approx_j(d) = floor(p * d / 2^j)  for d in {0, ..., 2^j - 1}.
    The number of dyadic points landing in symbol c in {0, ..., p - 1} is
        N_j(c) = ceil((c + 1) * 2^j / p) - ceil(c * 2^j / p).
    """
    two_j = 1 << j
    counts = []
    for c in range(p):
        hi = ((c + 1) * two_j + p - 1) // p
        lo = (c * two_j + p - 1) // p
        counts.append(hi - lo)
    assert sum(counts) == two_j
    return counts


def high_prec_entropy_defect(p: int, j: int, prec: int = 520) -> tuple[Decimal, Decimal]:
    """
    Computes exact Shannon entropy H(P_j) = -sum_c (N_j(c)/2^j) log(N_j(c)/2^j)
    and the rescaled second-order defect 2^(2j) * (log p - H(P_j)) using stdlib
    arbitrary-precision Decimal so even j = 6! = 720 has zero catastrophic cancellation.
    """
    with decimal.localcontext() as ctx:
        ctx.prec = prec
        two_j = Decimal(1 << j)
        counts = exact_prime_buckets(p, j)
        h_val = Decimal(0)
        for cnt in counts:
            if cnt > 0:
                prob = Decimal(cnt) / two_j
                h_val -= prob * prob.ln()
        log_p = Decimal(p).ln()
        rescaled_defect = (two_j * two_j) * (log_p - h_val)
        return h_val, rescaled_defect


def mult_order_2_mod_p(p: int) -> int:
    """Multiplicative order ord_p(2) for an odd prime p."""
    k = 1
    cur = 2 % p
    while cur != 1:
        cur = (cur * 2) % p
        k += 1
    return k


def lcm_upto(m: int) -> int:
    """L_m = lcm(1, 2, ..., m)."""
    val = 1
    for k in range(1, m + 1):
        val = math.lcm(val, k)
    return val


def run_section_1_archimedean_cauchy() -> None:
    print("=" * 88)
    print("SECTION 1: Stage 3 Binary Sample Entropy & Archimedean Gaussian Moment (j = 1..16)")
    print("  Traced from P/M70545.lean (w731238, w850303) & P/M02063.lean:121-158 (w174330)")
    print("=" * 88)
    e = Fraction(1, 3)  # Concrete rational step displacement e = xi - zeta = 1/3
    target_exp = float(e * e) / 2.0
    log2 = math.log(2.0)

    print(
        f"{'j':>2} | {'2^j':>6} | {'H_samp/2^j':>12} | {'log2 - H/2^j':>13} | "
        f"{'E_j(e=1/3)':>12} | {'|E_j - e^2/2|':>13}"
    )
    print("-" * 88)

    prev_h_err = float("inf")
    prev_e_err = float("inf")
    for j in range(1, 17):
        n = 1 << j
        # Exact log(binom(2^j, 2^{j-1})) / 2^j via lgamma
        log_binom = math.lgamma(n + 1) - 2.0 * math.lgamma(n // 2 + 1)
        h_norm = log_binom / n
        h_err = log2 - h_norm

        # Exact 4-point perimeter exponent E_j(e) = (2^j / 2) * (sqrt(1 + 2*e^2 / 2^j) - 1)
        e_j = 0.5 * n * (math.sqrt(1.0 + 2.0 * float(e * e) / n) - 1.0)
        e_err = abs(target_exp - e_j)

        assert h_err < prev_h_err, "Sample entropy error must decrease monotonically!"
        assert e_err < prev_e_err, "Archimedean perimeter error must decrease monotonically!"
        prev_h_err = h_err
        prev_e_err = e_err

        print(
            f"{j:2d} | {n:6d} | {h_norm:12.9f} | {h_err:13.6e} | "
            f"{e_j:12.9f} | {e_err:13.6e}"
        )
    print(
        "-> VERIFIED: Archimedean 1x1 / pairwise Gaussian moments converge MONOTONICALLY\n"
        "   along ordinary `atTop` (Cauchy rate O((j+1)/2^j) and O(2^{-j}), zero oscillation).\n"
    )


def run_section_2_prime_pullback_oscillation() -> None:
    print("=" * 88)
    print("SECTION 2: Finite-j Dyadic Pullback & Rational (1/p) Alignment (p in {3,5,7}, j=1..16)")
    print("  Traced from P/M52896.lean:37 (v642603.approx j) -> P/M45710.lean:64 (m -> m')")
    print("=" * 88)

    for p in (3, 5, 7):
        ord_2 = mult_order_2_mod_p(p)
        log_p = Decimal(p).ln()
        print(f"\n--- Prime p = {p} (ord_{p}(2) = {ord_2}, log({p}) = {float(log_p):.9f}) ---")
        print(
            f"{'j':>2} | {'2^j%p':>5} | {'delta_j = N_j - floor(2^j/p)':<22} | "
            f"{'log p - H_j':>12} | {'2^j(P_j(0)-1/p)':>15} | "
            f"{'2^{2j}(log p-H_j)':>17} | {'r(p-r)/2':>10}"
        )
        print("-" * 96)

        for j in range(1, 17):
            n = 1 << j
            r_j = n % p
            q_j = n // p
            counts = exact_prime_buckets(p, j)
            delta = [c - q_j for c in counts]
            assert sum(delta) == r_j

            # Unrescaled & rescaled entropy defect
            h_val, rescaled_kl = high_prec_entropy_defect(p, j, prec=100)
            raw_kl = float(log_p - h_val)

            # Rescaled bucket-0 alignment bias: 2^j * (N_j(0)/2^j - 1/p) = 1 - r_j/p
            bias_0 = Fraction(counts[0], 1) - Fraction(n, p)
            assert bias_0 == 1 - Fraction(r_j, p)

            # Exact asymptotic periodic value of 2^{2j}(log p - H_j): r_j * (p - r_j) / 2
            asymp_kl = Fraction(r_j * (p - r_j), 2)

            print(
                f"{j:2d} | {r_j:5d} | {str(tuple(delta)):<22} | "
                f"{raw_kl:12.5e} | {str(bias_0) + f' ({float(bias_0):.3f})':>15} | "
                f"{float(rescaled_kl):17.9f} | {float(asymp_kl):10.4f}"
            )

    print(
        "\n-> TWO-SCALE VERDICT FOR p in {3, 5, 7}:\n"
        "   (A) LEADING DEGREE / ENTROPY H_j -> log(p) CONVERGES CAUCHY along `atTop`\n"
        "       at rate O(2^{-2j}) (and quantile/TV distance at O(2^{-j})). This is why\n"
        "       MIT's `m -> m'` stage (P/M45710.lean:64) uses ordinary `limUnder atTop`!\n"
        "   (B) FINE DYADIC LATTICE ALIGNMENT OSCILLATES WITH PERIOD ord_p(2):\n"
        "       - Bucket-0 excess 2^j*(P_j(0) - 1/p) = 1 - (2^j mod p)/p oscillates with\n"
        "         period 2 (p=3), period 4 (p=5), and period 3 (p=7).\n"
        "       - Naive dyadic (1/p)-grid defect 2^j*(1/p - floor(2^j/p)/2^j) = (2^j mod p)/p\n"
        "         oscillates identically (whereas MIT's Stage 5 p-adic valuation padicValRat\n"
        "         in P/M88238.lean:80 divides out dyadic scale and has 0 oscillation).\n"
        "       - Rescaled 2nd-order entropy defect 2^{2j}*(log p - H_j) -> r_j*(p - r_j)/2:\n"
        "         for p=3, r_j in {2,1} gives symmetric constant 1; for p=5, it oscillates\n"
        "         forever between 3 and 2; for p=7, it oscillates forever across 3 distinct\n"
        "         values 5, 6, and 3!\n"
    )


def run_section_3_factorial_and_lcm_lock() -> None:
    print("=" * 88)
    print("SECTION 3: Constructive Subsequence Bypass (j_m = m! and L_m = lcm(1..m))")
    print("  Simultaneous Zero-Ultrafilter Phase Lock 2^{j_m} === 1 (mod p) for ALL Odd Primes")
    print("=" * 88)

    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    print("\n[3A] Modular Phase Table: 2^{m!} mod p across m = 1..12")
    header = f"{'m':>2} | {'m!':>9} | " + " | ".join(f"p={p:2d} (ord={mult_order_2_mod_p(p):2d})" for p in primes[:6])
    print(header)
    print("-" * len(header))
    for m in range(1, 13):
        jm = math.factorial(m)
        residues = [pow(2, jm, p) for p in primes[:6]]
        row = f"{m:2d} | {jm:9d} | " + " | ".join(f"{r:13d}" for r in residues)
        print(row)

    # Verify theoretical lock m >= p - 1 => 2^{m!} === 1 (mod p)
    for p in primes:
        for m in range(p - 1, 25):
            assert pow(2, math.factorial(m), p) == 1

    print("\n[3B] Exact High-Precision Defect Convergence Along Factorial Tower j_m = m! (m = 1..6)")
    print("     (Exact arbitrary-precision integer buckets + 520-digit stdlib Decimal entropy)")
    print(
        f"{'m':>2} | {'j_m = m!':>8} | "
        f"{'p=3: 2^{2j}(log3-H)':>20} | {'p=5: 2^{2j}(log5-H)':>20} | {'p=7: 2^{2j}(log7-H)':>20}"
    )
    print("-" * 82)
    for m in range(1, 7):
        jm = math.factorial(m)
        vals = []
        for p in (3, 5, 7):
            _, defect = high_prec_entropy_defect(p, jm, prec=520)
            vals.append(float(defect))
            if m >= 4:
                # For m >= 4, ord_p(2) | m! for all p in {3, 5, 7}, so r_{j_m} == 1
                counts = exact_prime_buckets(p, jm)
                q_jm = (1 << jm) // p
                delta = [c - q_jm for c in counts]
                assert delta == [1] + [0] * (p - 1)
        print(f"{m:2d} | {jm:8d} | {vals[0]:20.12f} | {vals[1]:20.12f} | {vals[2]:20.12f}")

    print(
        f"{'oo':>2} | {'limit':>8} | "
        f"{float(Fraction(2, 2)):20.12f} | {float(Fraction(4, 2)):20.12f} | {float(Fraction(6, 2)):20.12f}"
        "   <-- exact (p - 1)/2"
    )

    print("\n[3C] Faster Exponent Growth Alternative: L_m = lcm(1..m) across m = 1..12")
    print(
        f"{'m':>2} | {'L_m=lcm(1..m)':>13} | {'2^{L_m}%3':>9} | {'2^{L_m}%5':>9} | "
        f"{'2^{L_m}%7':>9} | {'2^{L_m}%11':>10} | {'2^{L_m}%13':>10}"
    )
    print("-" * 78)
    for m in range(1, 13):
        lm = lcm_upto(m)
        r3, r5, r7, r11, r13 = (pow(2, lm, p) for p in (3, 5, 7, 11, 13))
        print(f"{m:2d} | {lm:13d} | {r3:9d} | {r5:9d} | {r7:9d} | {r11:10d} | {r13:10d}")

    print(
        "\n-> CONSTRUCTIVE SUBSEQUENCE VERDICT:\n"
        "   Along j_m = m! (for m >= p - 1) or L_m = lcm(1..m) (for m >= ord_p(2)),\n"
        "   Euler/Fermat forces ord_p(2) | (p - 1) | j_m, locking 2^{j_m} === 1 (mod p)\n"
        "   EVENTUALLY FOR EVERY ODD PRIME p SIMULTANEOUSLY with ZERO ultrafilter:\n"
        "     - Bucket excess vector locks permanently to delta_{j_m} = (1, 0, ..., 0),\n"
        "     - Rescaled bucket-0 bias locks permanently to 1 - 1/p,\n"
        "     - Rescaled 2nd-order entropy defect converges Cauchy to (p - 1)/2:\n"
        "       1.000000000000 for p=3, 2.000000000000 for p=5, and 3.000000000000 for p=7!"
    )


if __name__ == "__main__":
    run_section_1_archimedean_cauchy()
    run_section_2_prime_pullback_oscillation()
    run_section_3_factorial_and_lcm_lock()
