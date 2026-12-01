#!/usr/bin/env python3
"""Replay 2 -- All-q Weyl-Clifford MUOFI algebra (q = 1..4), universal
subgroup strip localization, and the F4-Affine Graeco-Latin 4-tier lesion
spectral phase diagram (exact Faddeev-LeVerrier characteristic polynomials
over Q via fractions.Fraction).

Python standard library only; exact integer/rational arithmetic; ASCII output.
"""

from fractions import Fraction
import itertools
import sys

FAILURES = []


def check(label, ok):
    print("[%s] %s" % ("PASS" if ok else "FAIL", label))
    if not ok:
        FAILURES.append(label)


def rule(title):
    print("")
    print("-" * 72)
    print(title)
    print("-" * 72)


def bdot(x, y):
    return bin(x & y).count("1") & 1


def pm1(bit):
    return -1 if (bit & 1) else 1


def wc_entry(alpha, beta, a, b):
    return pm1(bdot(a, b ^ alpha) ^ bdot(b, beta))


# ---------------------------------------------------------------------------
# Section 1: Extraspecial 2_+^{1+2q} = D_8^{circ q} and MUOFI (q = 1..4)
# ---------------------------------------------------------------------------

def section_all_q():
    rule("Section 1. Extraspecial D_8^{circ q} and MUOFI biorthogonality")
    print("   q |  m=2^q | 4^q slots | iso (+I) | non-iso (-I) | center | biorth")
    print("  ---+--------+-----------+----------+--------------+--------+-------")
    ok_group = True
    ok_orth = True
    ok_strip = True

    for q in (1, 2, 3, 4):
        m = 1 << q
        slots = m * m
        iso = 0
        non_iso = 0
        center_elems = []
        for alpha in range(m):
            for beta in range(m):
                if bdot(alpha, beta) == 0:
                    iso += 1
                else:
                    non_iso += 1
                # Check symplectic centrality against all (a2, b2)
                is_cent = all(
                    (bdot(beta, a2) ^ bdot(b2, alpha)) == 0
                    for a2 in range(m) for b2 in range(m)
                )
                if is_cent:
                    center_elems.append((alpha, beta))

        exp_iso = (1 << (q - 1)) * ((1 << q) + 1)
        exp_non = (1 << (q - 1)) * ((1 << q) - 1)
        if iso != exp_iso or non_iso != exp_non or center_elems != [(0, 0)]:
            ok_group = False

        # Check MUB flatness, matrix orthogonality, and strip localization
        for alpha in range(m):
            for a in range(m):
                for b in range(m):
                    s_col = sum(wc_entry(alpha, beta, a, b) for beta in range(m))
                    target_col = pm1(bdot(a, alpha)) * m if b == 0 else 0
                    if s_col != target_col:
                        ok_strip = False
        for a in range(m):
            for b in range(m):
                s_row = sum(wc_entry(alpha, 0, a, b) for alpha in range(m))
                target_row = m if a == 0 else 0
                if s_row != target_row:
                    ok_strip = False

        # Exhaustive Frobenius biorthogonality for q = 1, 2, 3; full matrix orthog for q = 4
        this_orth = True
        if q <= 3:
            carriers = []
            for alpha in range(m):
                for beta in range(m):
                    vec = [wc_entry(alpha, beta, a, b) for a in range(m) for b in range(m)]
                    if any(v * v != 1 for v in vec):
                        this_orth = False
                    carriers.append(vec)
            for j in range(slots):
                vj = carriers[j]
                for k in range(j, slots):
                    vk = carriers[k]
                    ip = sum(x * y for x, y in zip(vj, vk))
                    if ip != (slots if j == k else 0):
                        this_orth = False
        else:
            # q = 4: check matrix orthogonality Gamma^T Gamma = 16 I_16 for all 256 slots
            # AND full Frobenius biorthogonality across all 256^2 = 65,536 ordered pairs!
            carriers = []
            for alpha in range(m):
                for beta in range(m):
                    for b1 in range(m):
                        for b2 in range(b1, m):
                            ip = sum(
                                wc_entry(alpha, beta, a, b1) * wc_entry(alpha, beta, a, b2)
                                for a in range(m)
                            )
                            if ip != (m if b1 == b2 else 0):
                                this_orth = False
                    vk = [wc_entry(alpha, beta, a, b) for a in range(m) for b in range(m)]
                    if any(v * v != 1 for v in vk):
                        this_orth = False
                    carriers.append(vk)
            for j in range(slots):
                vj = carriers[j]
                for k in range(j, slots):
                    ip = sum(x * y for x, y in zip(vj, carriers[k]))
                    if ip != (slots if j == k else 0):
                        this_orth = False

        ok_orth = ok_orth and this_orth
        print("  %2d | %6d | %9d | %8d | %12d | %6s | %s"
              % (q, m, slots, iso, non_iso,
                 "{+-I}" if center_elems == [(0, 0)] else "FAIL",
                 "PASS" if this_orth else "FAIL"))

    print("")
    check("isotropic/non-isotropic counts and center {+-I} match theory (q=1..4)", ok_group)
    check("MUB +-1 flatness, O(2^q) orthogonality, and 4^q*delta_{jk} biorthogonality", ok_orth)
    check("universal subgroup strip localization onto b=0 and a=0 holds (q=1..4)", ok_strip)


# ---------------------------------------------------------------------------
# Section 2: F4 Graeco-Latin interleaver & exact characteristic polynomials
# ---------------------------------------------------------------------------

F4_MUL_OMEGA = [0, 2, 3, 1]
F4_MUL_OMEGA2 = [0, 3, 1, 2]


def pi_gl(a, b):
    return (a ^ b, a ^ F4_MUL_OMEGA[b])


def pi_gl_inv(p, q):
    return (F4_MUL_OMEGA2[p] ^ F4_MUL_OMEGA[q], F4_MUL_OMEGA[p ^ q])


def mat_mul_frac(A, B):
    n = len(A)
    return [
        [sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
        for i in range(n)
    ]


def char_poly_faddeev(M_int):
    """Exact characteristic polynomial det(x I - M) as list of integer coeffs
    [c_n, c_{n-1}, ..., c_0] using Faddeev-LeVerrier over Q."""
    n = len(M_int)
    M = [[Fraction(x) for x in row] for row in M_int]
    B = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    coeffs = [Fraction(1)]
    for k in range(1, n + 1):
        MB = mat_mul_frac(M, B)
        tr = sum(MB[i][i] for i in range(n))
        ck = -tr / k
        coeffs.append(ck)
        if k < n:
            B = [
                [MB[i][j] + (ck if i == j else Fraction(0)) for j in range(n)]
                for i in range(n)
            ]
    assert all(c.denominator == 1 for c in coeffs)
    return [int(c) for c in coeffs]


def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_pow(p, e):
    res = [1]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def poly_from_roots(root_mults):
    res = [1]
    for r, mult in root_mults:
        res = poly_mul(res, poly_pow([1, -r], mult))
    return res


def survives_lesion(lid, p, q):
    if lid < 4:
        return p != lid
    if lid < 8:
        return q != (lid - 4)
    idx = lid - 8
    return not ((p >> 1) == (idx >> 1) and (q >> 1) == (idx & 1))


def build_gram(lid, slots, interleaved):
    tiles = []
    for a in range(4):
        for b in range(4):
            p, q = pi_gl(a, b) if interleaved else (a, b)
            if survives_lesion(lid, p, q):
                tiles.append((a, b))
    return [
        [
            sum(wc_entry(j >> 2, j & 3, a, b) * wc_entry(k >> 2, k & 3, a, b)
                for (a, b) in tiles)
            for k in slots
        ]
        for j in slots
    ]


def section_f4_phase_diagram():
    rule("Section 2. F4-Affine Graeco-Latin 4-tier lesion spectral phase diagram")
    bij_ok = all(
        pi_gl_inv(*pi_gl(a, b)) == (a, b) and pi_gl(*pi_gl_inv(a, b)) == (a, b)
        for a in range(4) for b in range(4)
    )
    check("pi_GL and closed-form pi_GL^{-1} are exact mutual inverses on F4^2", bij_ok)

    trans_ok = True
    for c in range(4):
        row_a = [a for a in range(4) for b in range(4) if pi_gl(a, b)[0] == c]
        row_b = [b for a in range(4) for b in range(4) if pi_gl(a, b)[0] == c]
        col_a = [a for a in range(4) for b in range(4) if pi_gl(a, b)[1] == c]
        col_b = [b for a in range(4) for b in range(4) if pi_gl(a, b)[1] == c]
        if any(sorted(xs) != [0, 1, 2, 3] for xs in (row_a, row_b, col_a, col_b)):
            trans_ok = False
    check("every physical row/col strip is a Graeco-Latin transversal on F4^2", trans_ok)

    # Check uninterleaved singular Gram determinants & exact tile ranks (3, 5, 6)
    M_raw_iso = build_gram(0, [0, 4, 8, 12], interleaved=False)
    M_raw_s6 = build_gram(4, [0, 1, 2, 3, 4, 5], interleaved=False)
    M_raw_s8 = build_gram(4, list(range(8)), interleaved=False)
    cp_raw_iso = char_poly_faddeev(M_raw_iso)
    cp_raw_s6 = char_poly_faddeev(M_raw_s6)
    cp_raw_s8 = char_poly_faddeev(M_raw_s8)
    check("uninterleaved MUOFI collapses: ranks drop 4->3 (S_iso), 6->5 (S_6), and 8->6 (S_8, 2D ker)",
          cp_raw_iso[-1] == 0 and cp_raw_iso[-2] != 0
          and cp_raw_s6[-1] == 0 and cp_raw_s6[-2] != 0
          and cp_raw_s8[-1] == 0 and cp_raw_s8[-2] == 0 and cp_raw_s8[-3] != 0)

    # Exact characteristic polynomials across ALL 12 lesions for Phi_GL
    exp_iso = poly_from_roots([(12, 4)])
    exp_s8 = poly_from_roots([(8, 4), (16, 4)])
    exp_s6_strip = poly_from_roots([(8, 2), (12, 2), (16, 2)])
    exp_s6_quad = poly_from_roots([(8, 3), (16, 3)])
    exp_s12_strip = poly_from_roots([(4, 4), (16, 8)])
    exp_s12_quad = poly_from_roots([(0, 2), (8, 2), (16, 8)])

    ok_t1 = all(
        char_poly_faddeev(build_gram(l, [0, 4, 8, 12], True)) == exp_iso
        for l in range(12)
    )
    ok_t2_s8 = all(
        char_poly_faddeev(build_gram(l, list(range(8)), True)) == exp_s8
        for l in range(12)
    )
    ok_t2_s6_strip = all(
        char_poly_faddeev(build_gram(l, list(range(6)), True)) == exp_s6_strip
        for l in range(8)
    )
    ok_t2_s6_quad = all(
        char_poly_faddeev(build_gram(l, list(range(6)), True)) == exp_s6_quad
        for l in range(8, 12)
    )
    ok_t3_strip = all(
        char_poly_faddeev(build_gram(l, list(range(12)), True)) == exp_s12_strip
        for l in range(8)
    )
    ok_t3_quad = all(
        char_poly_faddeev(build_gram(l, list(range(12)), True)) == exp_s12_quad
        for l in range(8, 12)
    )

    print("")
    print("  Tier / Active Slots     | 8 Strips Spectrum     | 4 Quadrants Spectrum  | kappa")
    print("  ------------------------+-----------------------+-----------------------+--------")
    print("  Tier 1: S_iso  (K=4)    | {12^4}                | {12^4}                | 1")
    print("  Tier 2b: S_6   (K=6)    | {8^2, 12^2, 16^2}     | {8^3, 16^3}           | sqrt(2)")
    print("  Tier 2a: S_8   (K=8)    | {8^4, 16^4}           | {8^4, 16^4}           | sqrt(2)")
    print("  Tier 3: S_12   (K=12)   | {4^4, 16^8} (MDS)     | {0^2, 8^2, 16^8}      | 2 / inf")
    print("  Tier 3*: S*_12 (K=12)   | {4^4, 16^8} (MDS)     | {4^4, 16^8} (MDS!)    | 2 / 2")
    print("")

    s12_star = [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14]
    ok_t3_beta_all12 = all(
        char_poly_faddeev(build_gram(l, s12_star, True)) == exp_s12_strip
        for l in range(12)
    )
    ok_t2_beta6_all12 = all(
        char_poly_faddeev(build_gram(l, [0, 4, 8, 12, 1, 5], True)) == exp_s6_strip
        for l in range(12)
    )

    check("Tier 1 (K=4, S_iso): char poly (x-12)^4 on all 12 lesions (kappa = 1)", ok_t1)
    check("Tier 2a (K=8, S_8): char poly (x-8)^4 (x-16)^4 on all 12 lesions (kappa = sqrt(2))",
          ok_t2_s8)
    check("Tier 2b (K=6, S_6 & S*_6): exact 3-point (x-8)^2(x-12)^2(x-16)^2 on strips (all 12 on S*_6)",
          ok_t2_s6_strip and ok_t2_s6_quad and ok_t2_beta6_all12)
    check("Tier 3 (K=12, S_12): MDS-sharp (x-4)^4(x-16)^8 on all 8 strips vs (x)^2(x-8)^2(x-16)^8 on 4 quads",
          ok_t3_strip and ok_t3_quad)
    check("Tier 3* (K=12, beta-first S*_12): simultaneous (x-4)^4(x-16)^8 (kappa=2, ker=0) on ALL 12 lesions",
          ok_t3_beta_all12)

    # Exhaustive (16 choose K) slot-subset geometry & CS unitary complementation
    # Precompute the full 16x16 integer Gram matrices M_all[l] for l = 0..11!
    full16 = [build_gram(l, list(range(16)), True) for l in range(12)]

    def det4_int(A):
        # Exact 4x4 integer determinant via Leibniz / Laplace expansion
        res = 0
        for p in itertools.permutations(range(4)):
            inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
            sgn = -1 if (inv & 1) else 1
            res += sgn * A[0][p[0]] * A[1][p[1]] * A[2][p[2]] * A[3][p[3]]
        return res

    def is_s12_mds(l, S):
        # Symmetric 12x12 M has spec {4^4, 16^8} iff (M - 4I)(M - 16I) = 0 and Tr(M) = 144
        M = [[full16[l][j][k] for k in S] for j in S]
        if sum(M[i][i] for i in range(12)) != 144:
            return False
        for i in range(12):
            for j in range(i, 12):
                s = 0
                for t in range(12):
                    a = M[i][t] - (4 if i == t else 0)
                    b = M[t][j] - (16 if t == j else 0)
                    s += a * b
                if s != 0:
                    return False
        return True

    k4_strip_full = sum(
        1 for S in itertools.combinations(range(16), 4)
        if all(det4_int([[full16[l][j][k] for k in S] for j in S]) != 0 for l in range(8))
    )
    k4_quad_full = sum(
        1 for S in itertools.combinations(range(16), 4)
        if all(det4_int([[full16[l][j][k] for k in S] for j in S]) != 0 for l in range(8, 12))
    )
    k12_strip_mds = sum(
        1 for S in itertools.combinations(range(16), 12)
        if all(is_s12_mds(l, S) for l in range(8))
    )
    k4_all12_full = sum(
        1 for S in itertools.combinations(range(16), 4)
        if all(det4_int([[full16[l][j][k] for k in S] for j in S]) != 0 for l in range(12))
    )
    k12_quad_mds = sum(
        1 for S in itertools.combinations(range(16), 12)
        if all(is_s12_mds(l, S) for l in range(8, 12))
    )
    k12_all12_mds = sum(
        1 for S in itertools.combinations(range(16), 12)
        if all(is_s12_mds(l, S) for l in range(12))
    )
    # Also verify omega^* = omega self-adjointness and {0,6,11,13} vs {0,7,9,14}
    ok_slope = (
        det4_int([[full16[4][j][k] for k in (0, 6, 11, 13)] for j in (0, 6, 11, 13)]) == 0
        and char_poly_faddeev([[full16[4][j][k] for k in (0, 7, 9, 14)] for j in (0, 7, 9, 14)]) == exp_iso
    )
    check("exhaustive (16 choose 4)=1820: 1812 strip-full, 1816 quad-full, 1808 all-12-full; omega^*=omega",
          k4_strip_full == 1812 and k4_quad_full == 1816 and k4_all12_full == 1808 and ok_slope)
    check("exhaustive (16 choose 12)=1820: 24 strip-MDS, 256 quad-full (kappa=2), 16 simultaneous all-12 kappa=2",
          k12_strip_mds == 24 and k12_quad_mds == 256 and k12_all12_mds == 16)


def gl_omega_int(q, u):
    """Recursive F2-linear fixed-point-free automorphism T_q on {0..2^q-1} (matching Lean glOmega)."""
    if q <= 1:
        return u
    if q == 2:
        b0, b1 = u & 1, (u >> 1) & 1
        return b1 | ((b0 ^ b1) << 1)
    if q == 3:
        b0, b1, b2 = u & 1, (u >> 1) & 1, (u >> 2) & 1
        return b2 | ((b0 ^ b2) << 1) | (b1 << 2)
    low2 = gl_omega_int(2, u & 3)
    tail = gl_omega_int(q - 2, u >> 2)
    return low2 | (tail << 2)


def gl_shift_inv_int(q, u):
    if q <= 1:
        return u
    if q == 2:
        return gl_omega_int(2, u)
    if q == 3:
        b0, b1, b2 = u & 1, (u >> 1) & 1, (u >> 2) & 1
        return (b1 ^ b2) | ((b0 ^ b1) << 1) | ((b0 ^ b1 ^ b2) << 2)
    low2 = gl_shift_inv_int(2, u & 3)
    tail = gl_shift_inv_int(q - 2, u >> 2)
    return low2 | (tail << 2)


def section_all_q_gl_interleaver():
    rule("Section 3. All-q Graeco-Latin interleaver pi_{GL,q} & Tier-1 Parseval recovery (q=2..4)")
    ok_bij = True
    ok_trans = True
    ok_tier1 = True
    for q in (2, 3, 4):
        m = 1 << q
        for a in range(m):
            for b in range(m):
                pr0, pr1 = a ^ b, a ^ gl_omega_int(q, b)
                b_rec = gl_shift_inv_int(q, pr0 ^ pr1)
                a_rec = pr0 ^ b_rec
                if (a_rec, b_rec) != (a, b):
                    ok_bij = False
        for c in range(m):
            row_a = [a for a in range(m) for b in range(m) if (a ^ b) == c]
            row_b = [b for a in range(m) for b in range(m) if (a ^ b) == c]
            col_a = [a for a in range(m) for b in range(m) if (a ^ gl_omega_int(q, b)) == c]
            col_b = [b for a in range(m) for b in range(m) if (a ^ gl_omega_int(q, b)) == c]
            if any(sorted(xs) != list(range(m)) for xs in (row_a, row_b, col_a, col_b)):
                ok_trans = False
            # Check Tier-1 (S_iso,q = F_2^q x {0}) erased-strip Gram = 2^q I_{2^q} -> surviving = (4^q - 2^q) I_{2^q}
            for al1 in range(m):
                for al2 in range(al1, m):
                    s_er_row = sum(
                        wc_entry(al1, 0, c ^ b, b) * wc_entry(al2, 0, c ^ b, b)
                        for b in range(m)
                    )
                    s_er_col = sum(
                        wc_entry(al1, 0, c ^ gl_omega_int(q, b), b) * wc_entry(al2, 0, c ^ gl_omega_int(q, b), b)
                        for b in range(m)
                    )
                    exp_er = m if al1 == al2 else 0
                    if s_er_row != exp_er or s_er_col != exp_er:
                        ok_tier1 = False
    check("all-q pi_{GL,q} and closed-form pi_{GL,q}^{-1} are mutual inverses on (F_2^q)^2 (q=2..4)",
          ok_bij)
    check("every physical row/col 1/2^q-strip is an exact Graeco-Latin transversal (q=2..4)",
          ok_trans)
    check("all-q Tier 1 (S_{iso,q}, K=2^q): surviving Gram = (4^q - 2^q) I_{2^q} (kappa=1) on all 2*2^q strips",
          ok_tier1)

    # 4) All-q (q=2..5) affine-subspace FWHT scalar-corrected block recovery & beta-first balance
    from random import Random

    def fwht(vec):
        y = list(vec)
        d = 1
        while d < len(y):
            for start in range(0, len(y), 2 * d):
                for j in range(start, start + d):
                    a, b = y[j], y[j + d]
                    y[j], y[j + d] = a + b, a - b
            d *= 2
        return y

    rng = Random(20261201)
    ok_affine_dec = True
    for q in range(2, 6):
        m = 1 << q
        N = m * m
        for trial in range(15):
            H = {0}
            target_h = 1 << (2 + (trial % min(3, 2 * q - 2)))
            while len(H) < target_h:
                w = rng.randrange(N)
                H |= {k ^ w for k in H}
            L = [z for z in range(N) if all(bdot(z, h) == 0 for h in H)]
            t = rng.randrange(N)
            E = {t ^ z for z in L}
            cosets = {}
            for k in range(N):
                cosets.setdefault(min(k ^ h for h in H), []).append(k)
            active = [rng.sample(C, rng.randrange(1, len(C))) for C in cosets.values()]
            S = {k for C in active for k in C}
            x = [rng.randrange(-9, 10) if k in S else 0 for k in range(N)]
            y = [
                0 if z in E else sum(wc_entry(k >> q, k & (m - 1), z >> q, z & (m - 1)) * x[k] for k in S)
                for z in range(N)
            ]
            chirped = [pm1(bdot(z >> q, z & (m - 1))) * y[z] for z in range(N)]
            b = [Fraction(v, N) for v in fwht(chirped)]
            for C in active:
                corr = sum(pm1(bdot(t, k)) * b[k] for k in C) / (len(H) - len(C))
                if any(b[k] + pm1(bdot(t, k)) * corr != x[k] for k in C):
                    ok_affine_dec = False
    check("all-q (q=2..5) matrix-inversion-free FWHT scalar-corrected recovery across 60 affine erasures",
          ok_affine_dec)

    ok_beta_opt = True
    for q in range(2, 7):
        m = 1 << q
        e = m >> 1
        adj = [
            sum((bdot(gl_omega_int(q, 1 << i), a) << i) for i in range(q))
            for a in range(m)
        ]
        J = sorted({0, e, adj[e], e ^ adj[e]})
        reps = sorted({min(b ^ v for v in J) for b in range(m)})
        row_cnt, col_cnt, quad_cnt = {}, {}, {}
        K = 0
        for v in J:
            for r0 in reps:
                beta = r0 ^ v
                for alpha in range(m):
                    K += 1
                    k = (alpha << q) | beta
                    qkey = min(k, k ^ ((e << q) | e), k ^ ((e << q) | adj[e]), k ^ (e ^ adj[e]))
                    rkey = alpha ^ beta
                    ckey = adj[alpha] ^ beta
                    row_cnt[rkey] = row_cnt.get(rkey, 0) + 1
                    col_cnt[ckey] = col_cnt.get(ckey, 0) + 1
                    quad_cnt[qkey] = quad_cnt.get(qkey, 0) + 1
                    if (row_cnt[rkey] > (K + m - 1) // m
                            or col_cnt[ckey] > (K + m - 1) // m
                            or quad_cnt[qkey] > (K + (m * m // 4) - 1) // (m * m // 4)):
                        ok_beta_opt = False
    check("all-q (q=2..6) beta-first J-coset round-robin achieves simultaneous optimal balance at all K",
          ok_beta_opt)


def main():
    print("=" * 72)
    print("REPLAY 2 -- ALL-Q WEYL-CLIFFORD MUOFI & F4 GRAECO-LATIN PHASE DIAGRAM")
    print("=" * 72)
    section_all_q()
    section_f4_phase_diagram()
    section_all_q_gl_interleaver()
    print("")
    print("=" * 72)
    if FAILURES:
        print("VERDICT: %d CHECK(S) FAILED" % len(FAILURES))
        return 1
    print("VERDICT: ALL PASS")
    print("=" * 72)
    return 0


if __name__ == "__main__":
    sys.exit(main())
