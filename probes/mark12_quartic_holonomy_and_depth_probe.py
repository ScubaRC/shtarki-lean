#!/usr/bin/env python3
"""
Probe 17 (`mark12_quartic_holonomy_and_depth_probe.py`) — Zero-dependency Python
verification & falsification suite for Shtarki Mark XII (`v3.0.0`):

1. Universal Euclidean dot-product Gaussian quadratic reciprocity:
   `m(p, q) = ((ac + bd)/q) = ((ac + bd)/p) = m(q, p)` across all 36,046 unordered
   split-prime pairs `p < q <= 4,000` (72,092 directed checks).
2. Closed-form nonsquare pair law `m(p, q) = -lambda_p(q) * lambda_q(p)` across all
   18,295 nonsquare edges `<= 4,000` + Burde (1969) rational quartic reciprocity
   `(p/q)_4 * (q/p)_4 = m(p, q)` across all 17,751 square edges `<= 4,000`.
3. Arbitrary closed-cycle rational quartic holonomy law
   `C(p_0 -> ... -> p_{k-1} -> p_0) = prod_i ((p_{i-1} * p_{i+1}) / p_i)_4`
   exhaustively verified on all 3,267 simple cycles of lengths 3..7 across the 11
   split primes `<= 97` (reproducing CHARLIE's exact counts: 27, 94, 298, 839, 2009;
   negative-holonomy counts: 11, 55, 156, 400, 977) + chordless 4-cycle `5->13->41->17->5`.
4. CHARLIE graph frustration index & cycle-space certificates:
   - Exact frustration minimum `7 / 32` (unique up to global conjugation at mask 635)
     across all 1,024 normalized orientations of the 11 split primes `<= 97`;
   - Connectedness & cycle-space dimension `18,295 - 269 + 1 = 18,027` of the 269-prime
     nonsquare graph `<= 4,000`, plus deterministic edge-disjoint negative-triangle packing.
5. DELTA Eisenstein `Z[omega]` (`p = 1 mod 12`) negative control demonstrating why
   `|mu(Q(i))| = 4 = 2*2` vs `|mu(Q(omega))| = 6 = 2*3` makes the rational quartic
   holonomy law specific to `Q(i)`.
6. Arbitrary-depth constant-ghost Witt valuation separation `k_0 = v_q(Im pi_p)`
   (`2549 -> 5` at `k_0 = 2`), depth-2 carry-power resolution `1,015 / 1,543` (`528`
   unresolved), and CHARLIE's `5 -> 13 -> 17` separation-vs-synchronization fixture.
"""

from collections import deque


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def primary_gaussian(p: int) -> tuple[int, int]:
    s = int(p**0.5)
    for a in range(-s, s + 1):
        rem = p - a * a
        b = int(rem**0.5)
        if b > 0 and b * b == rem and b % 2 == 0:
            if (a + b) % 4 == 1:
                return (a, b)
            if (-a + b) % 4 == 1:
                return (-a, b)
    raise ValueError(f"No primary Gaussian generator for {p}")


def primary_eisenstein(p: int) -> tuple[int, int]:
    # Norm(a + b*omega) = a^2 - a*b + b^2 = p, normalized by a == 2 (mod 3), b == 0 (mod 3), b > 0
    lim = int((4 * p / 3) ** 0.5) + 2
    for b in range(3, lim + 1, 3):
        # a^2 - b*a + (b^2 - p) = 0 -> (2a - b)^2 = 4p - 3b^2
        disc = 4 * p - 3 * b * b
        if disc < 0:
            continue
        r = int(disc**0.5)
        if r * r == disc:
            for sgn in (r, -r):
                if (b + sgn) % 2 == 0:
                    a = (b + sgn) // 2
                    if a % 3 == 2:
                        return (a, b)
    raise ValueError(f"No primary Eisenstein generator for {p}")


def legendre_mod_prime(x: int, p: int) -> int:
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def quartic_rat_sign(x: int, r: int) -> int:
    x %= r
    assert x != 0 and pow(x, (r - 1) // 2, r) == 1
    return 1 if pow(x, (r - 1) // 4, r) == 1 else -1


def gmul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def gpow(u: tuple[int, int], exp: int) -> tuple[int, int]:
    res = (1, 0)
    base = u
    e = exp
    while e > 0:
        if e & 1:
            res = gmul(res, base)
        base = gmul(base, base)
        e >>= 1
    return res


def main() -> None:
    all_primes = sieve_primes(4000)
    split4 = [p for p in all_primes if p % 4 == 1]
    assert len(split4) == 269, f"Expected 269 split primes <= 4000, got {len(split4)}"

    gens = {p: primary_gaussian(p) for p in split4}
    roots = {p: (-gens[p][0] * pow(gens[p][1], -1, p)) % p for p in split4}
    for p in split4:
        assert (roots[p] * roots[p]) % p == p - 1

    # 1 & 2. Check all 36,046 unordered pairs <= 4000: dot-product QR, nonsquare pair law, Burde square law
    total_pairs = 0
    nonsq_edges = 0
    sq_edges = 0
    adj: dict[int, list[int]] = {p: [] for p in split4}
    edge_sign: dict[tuple[int, int], int] = {}

    for idx_i, p in enumerate(split4):
        ap, bp = gens[p]
        tp = roots[p]
        ep2 = (p - 1) // 2
        ep4 = (p - 1) // 4
        for q in split4[idx_i + 1 :]:
            cq, dq = gens[q]
            tq = roots[q]
            eq2 = (q - 1) // 2
            eq4 = (q - 1) // 4
            total_pairs += 1

            m_pq = 1 if pow((ap + tq * bp) % q, eq2, q) == 1 else -1
            m_qp = 1 if pow((cq + tp * dq) % p, ep2, p) == 1 else -1
            dot_s = ap * cq + bp * dq
            leg_q = legendre_mod_prime(dot_s, q)
            leg_p = legendre_mod_prime(dot_s, p)
            assert m_pq == leg_q == leg_p == m_qp

            chi_pq = 1 if pow(p, eq2, q) == 1 else -1
            if chi_pq == -1:
                nonsq_edges += 1
                adj[p].append(q)
                adj[q].append(p)
                edge_sign[(p, q)] = m_pq
                edge_sign[(q, p)] = m_pq
                lam_p = 1 if pow(q, ep4, p) == tp else -1
                lam_q = 1 if pow(p, eq4, q) == tq else -1
                assert pow(q, ep4, p) in (tp, p - tp)
                assert pow(p, eq4, q) in (tq, q - tq)
                assert m_pq == -(lam_p * lam_q)
            else:
                sq_edges += 1
                qp4 = quartic_rat_sign(q, p)
                pq4 = quartic_rat_sign(p, q)
                assert qp4 * pq4 == m_pq

    assert total_pairs == 36046
    assert nonsq_edges == 18295
    assert sq_edges == 17751

    # Connectedness & cycle-space dimension of 269-prime nonsquare graph
    seen = {split4[0]}
    q_bfs = deque([split4[0]])
    while q_bfs:
        u = q_bfs.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q_bfs.append(v)
    assert len(seen) == 269
    cycle_space_dim = nonsq_edges - len(split4) + 1
    assert cycle_space_dim == 18027

    # 3. Exhaustive check of all 3,267 simple cycles of lengths 3..7 on the 11 split primes <= 97
    p11 = [p for p in split4 if p <= 97]
    assert p11 == [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97]
    p11_set = set(p11)
    adj11 = {p: [q for q in adj[p] if q in p11_set] for p in p11}

    cyc_total = {k: 0 for k in range(3, 8)}
    cyc_neg = {k: 0 for k in range(3, 8)}

    def dfs_cycles(start: int, curr: int, path: list[int], visited: set[int]) -> None:
        k = len(path)
        if k >= 3 and start in adj11[curr]:
            # Canonicalize undirected simple cycle: start is minimum vertex, path[1] < path[-1]
            if path[1] < path[-1]:
                cyc_total[k] += 1
                m_prod = 1
                q_prod = 1
                for i in range(k):
                    u = path[i]
                    v = path[(i + 1) % k]
                    w = path[(i - 1) % k]
                    m_prod *= edge_sign[(u, v)]
                    q_prod *= quartic_rat_sign(w * v, u)
                assert m_prod == q_prod
                if m_prod == -1:
                    cyc_neg[k] += 1
        if k == 7:
            return
        for nxt in adj11[curr]:
            if nxt > start and nxt not in visited:
                visited.add(nxt)
                path.append(nxt)
                dfs_cycles(start, nxt, path, visited)
                path.pop()
                visited.remove(nxt)

    for s in p11:
        dfs_cycles(s, s, [s], {s})

    assert cyc_total == {3: 27, 4: 94, 5: 298, 6: 839, 7: 2009}
    assert cyc_neg == {3: 11, 4: 55, 5: 156, 6: 400, 7: 977}
    assert sum(cyc_total.values()) == 3267

    # Chordless 4-cycle 5 -> 13 -> 41 -> 17 -> 5
    c4 = [5, 13, 41, 17]
    for i in range(4):
        assert (c4[i], c4[(i + 1) % 4]) in edge_sign
    assert (5, 41) not in edge_sign and (13, 17) not in edge_sign
    c4_q = [quartic_rat_sign(c4[(i - 1) % 4] * c4[(i + 1) % 4], c4[i]) for i in range(4)]
    assert c4_q == [1, -1, 1, 1]

    # 4. Exact 11-prime frustration optimum = 7 / 32 (unique at mask 635)
    edges11 = [
        (i, j, edge_sign[(p11[i], p11[j])])
        for i in range(11)
        for j in range(i + 1, 11)
        if (p11[i], p11[j]) in edge_sign
    ]
    assert len(edges11) == 32
    min_mis = 33
    opt_masks = []
    for mask in range(1024):
        s = [1] + [-1 if (mask >> k) & 1 else 1 for k in range(10)]
        mis = sum(1 for i, j, m in edges11 if s[i] * s[j] != m)
        if mis < min_mis:
            min_mis = mis
            opt_masks = [mask]
        elif mis == min_mis:
            opt_masks.append(mask)
    assert min_mis == 7 and opt_masks == [635]

    # Deterministic greedy edge-disjoint negative-triangle packing on 269-prime nonsquare graph
    avail_mask = [0] * len(split4)
    pos_mask = [0] * len(split4)
    for i, p in enumerate(split4):
        am = 0
        pm = 0
        for j in range(i + 1, len(split4)):
            q = split4[j]
            if (p, q) in edge_sign:
                bit = 1 << j
                am |= bit
                if edge_sign[(p, q)] == 1:
                    pm |= bit
        avail_mask[i] = am
        pos_mask[i] = pm

    packed_neg_tris: list[tuple[int, int, int]] = []
    for i in range(len(split4)):
        rem_j = avail_mask[i]
        while rem_j:
            lsb_j = rem_j & -rem_j
            rem_j ^= lsb_j
            j = lsb_j.bit_length() - 1
            if not (avail_mask[i] & lsb_j):
                continue
            common_k = avail_mask[i] & avail_mask[j]
            if not common_k:
                continue
            xor_ij = pos_mask[i] ^ pos_mask[j]
            if pos_mask[i] & lsb_j:
                neg_k = common_k & xor_ij
            else:
                neg_k = common_k & ~xor_ij
            if neg_k:
                lsb_k = neg_k & -neg_k
                k = lsb_k.bit_length() - 1
                avail_mask[i] ^= lsb_j | lsb_k
                avail_mask[j] ^= lsb_k
                packed_neg_tris.append((split4[i], split4[j], split4[k]))

    used_edges_check: set[tuple[int, int]] = set()
    for p, q, r in packed_neg_tris:
        assert p < q < r
        assert edge_sign[(p, q)] * edge_sign[(q, r)] * edge_sign[(p, r)] == -1
        for u, v in ((p, q), (q, r), (p, r)):
            assert (u, v) in edge_sign and (u, v) not in used_edges_check
            used_edges_check.add((u, v))
    assert len(packed_neg_tris) == 5273

    # 5. DELTA Eisenstein Z[omega] (p = 1 mod 12) negative control (4 = 2*2 vs 6 = 2*3)
    p12 = [p for p in split4 if p % 3 == 1 and p <= 600]
    egens = {p: primary_eisenstein(p) for p in p12}
    eroots = {p: (-egens[p][0] * pow(egens[p][1], -1, p)) % p for p in p12}
    for p in p12:
        assert (eroots[p] * eroots[p] + eroots[p] + 1) % p == 0
    e_tri = 0
    e_agree_gauss = 0
    for idx_a, p in enumerate(p12):
        for idx_b in range(idx_a + 1, len(p12)):
            q = p12[idx_b]
            if (p, q) not in edge_sign:
                continue
            for r in p12[idx_b + 1 :]:
                if (q, r) not in edge_sign or (p, r) not in edge_sign:
                    continue
                e_tri += 1
                me_pq = legendre_mod_prime(egens[p][0] + eroots[q] * egens[p][1], q)
                me_qr = legendre_mod_prime(egens[q][0] + eroots[r] * egens[q][1], r)
                me_pr = legendre_mod_prime(egens[p][0] + eroots[r] * egens[p][1], r)
                ce = me_pq * me_qr * me_pr
                cg = edge_sign[(p, q)] * edge_sign[(q, r)] * edge_sign[(p, r)]
                if ce == cg:
                    e_agree_gauss += 1
    assert e_tri > 200 and 0.40 < (e_agree_gauss / e_tri) < 0.60

    # 6. Witt depth separation (2549 -> 5, k_0 = 2), carry-power 1015/1543, and 5->13->17 fixture
    z0 = gens[2549]
    assert z0 == (7, 50)
    z0_5 = gpow(z0, 5)
    z1 = ((z0[0] - z0_5[0]) // 5, (z0[1] - z0_5[1]) // 5)
    z0_25 = gpow(z0, 25)
    z1_5 = gpow(z1, 5)
    z2 = (
        (z0[0] - z0_25[0] - 5 * z1_5[0]) // 25,
        (z0[1] - z0_25[1] - 5 * z1_5[1]) // 25,
    )
    assert [(z0[0] + t * z0[1]) % 5 for t in (2, 3)] == [2, 2]
    assert [(z1[0] + t * z1[1]) % 5 for t in (2, 3)] == [0, 0]
    assert [(z2[0] + t * z2[1]) % 5 for t in (2, 3)] == [2, 4]

    q_pool = [q for q in split4 if q <= 200]
    p_pool = [p for p in split4 if p <= 3000]
    tied_2pow = 0
    zero_carry = 0
    power_carry = 0
    for q in q_pool:
        tq = roots[q]
        odd_part = q - 1
        while odd_part % 2 == 0:
            odd_part //= 2
        for p in p_pool:
            if p == q:
                continue
            ap, bp = gens[p]
            v1 = (ap + tq * bp) % q
            v2 = (ap - tq * bp) % q
            # Tied at every 2-power character iff v1^(odd_part) == v2^(odd_part) mod q
            # Wait: check all k = (q-1)//2^j: they separate iff (v1/v2)^(odd_part * 2^r) splits {1, !=1},
            # i.e. 2-adic valuation of multiplicative orders of v1 and v2 differ!
            def v2_ord(v: int) -> int:
                x = pow(v, odd_part, q)
                cnt = 0
                while x != 1:
                    x = (x * x) % q
                    cnt += 1
                return cnt

            if v2_ord(v1) == v2_ord(v2):
                tied_2pow += 1
                pq = gpow((ap, bp), q)
                d = ((ap - pq[0]) // q, (bp - pq[1]) // q)
                c1 = (d[0] + tq * d[1]) % q
                c2 = (d[0] - tq * d[1]) % q
                if (c1 == 0) ^ (c2 == 0):
                    zero_carry += 1
                    power_carry += 1
                elif c1 != 0 and c2 != 0 and v2_ord(c1) != v2_ord(c2):
                    power_carry += 1

    assert tied_2pow == 1543
    assert zero_carry == 88
    assert power_carry == 1015
    assert tied_2pow - power_carry == 528

    # CHARLIE 5 -> 13 -> 17 min-residue failure
    assert [(gens[5][0] + t * gens[5][1]) % 13 for t in (5, 8)] == [9, 2]
    star13 = (gens[13][0], -gens[13][1])
    assert [(star13[0] + t * star13[1]) % 17 for t in (4, 13)] == [12, 11]
    assert [(gens[5][0] + t * gens[5][1]) % 17 for t in (4, 13)] == [7, 8]

    # 7. DELTA Layer 6: Quartic-level matching twisted symmetry & no-triangle-law check
    q4_pairs = 0
    q4_sym = 0
    q4_adj: dict[int, dict[int, int]] = {p: {} for p in split4}
    for idx_a, p in enumerate(split4):
        ap, bp = gens[p]
        tp = roots[p]
        for q in split4[idx_a + 1 :]:
            if (p, q) in edge_sign:
                continue
            cq, dq = gens[q]
            tq = roots[q]
            vp = (ap + tq * bp) % q
            if pow(vp, (q - 1) // 2, q) != 1 or pow(p, (q - 1) // 4, q) == 1:
                continue
            q4_pairs += 1
            s_pq = 1 if pow(vp, (q - 1) // 4, q) == 1 else -1
            vq = (cq + tp * dq) % p
            s_qp = 1 if pow(vq, (p - 1) // 4, p) == 1 else -1
            twist = -1 if (((p - 1) // 4) * ((q - 1) // 4)) % 2 == 1 else 1
            assert s_pq * s_qp == twist
            if s_pq == s_qp:
                q4_sym += 1
            q4_adj[p][q] = s_pq
            q4_adj[q][p] = s_qp
    assert q4_pairs == 4324 and q4_sym == 3164

    # 8. CHARLIE Module 33: Labeled vs. unlabeled height-34 carrier recovery & encoded q=17 readout
    cands_labeled = []
    cands_unlabeled_3 = []
    cands_unlabeled_4 = []
    for a in range(-34, 35):
        for b in range(-34, 35):
            if a * a + b * b <= 34 * 34 and (a + 3 * b) % 5 == 0:
                if (a + 5 * b) % 13 == 11 and (a + 22 * b) % 97 == 15:
                    cands_labeled.append((a, b))
                if (
                    ((a + 5 * b) % 13 == 11 or (a - 5 * b) % 13 == 11)
                    and ((a + 22 * b) % 97 == 15 or (a - 22 * b) % 97 == 15)
                ):
                    cands_unlabeled_3.append((a, b))
                    if (a + 12 * b) % 29 == 7 or (a - 12 * b) % 29 == 7:
                        cands_unlabeled_4.append((a, b))
    assert cands_labeled == [(12, 31)]
    assert cands_unlabeled_3 == [(-7, -1), (12, 31)]
    assert cands_unlabeled_4 == [(12, 31)]
    assert [(12 + t * 31) % 17 for t in (4, 13)] == [0, 7]

    print(
        f"PROBE 17 PASS: 36046/36046 QR & pair laws, 3267/3267 cycles (len 3..7), "
        f"7/32 frustration optimum ({len(packed_neg_tris)} greedy disjoint neg triangles <= 4000), "
        f"Z[omega] & quartic-level controls (4324 pairs, 3164 sym), "
        f"height-34 labeled/unlabeled carrier recovery (12+31i & -7-i -> 29 singleton), "
        f"2549->5 depth-3, 1015/1543 carry-power."
    )


if __name__ == "__main__":
    main()
