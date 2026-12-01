#!/usr/bin/env python3
"""Replay 3 -- Epistemic Dual-Rail Operator Holography (EDROH): T0 pointed
safety, resolved-zero separation, zero-negation monotone rail swap P,
single-slot CON collision diagnostics, and exact 0-bit rational recovery
of 8 compiled matrix operators from a 25%-lesioned dual-rail hologram.

Python standard library only; exact integer/rational arithmetic; ASCII output.
"""

from fractions import Fraction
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


# ---------------------------------------------------------------------------
# Section 1: Exhaustive integer verification of EDROH dual-rail laws
# ---------------------------------------------------------------------------

def encode_dual(s, p):
    return (s + p, s - p)


def decode_dual2(w):
    return (w[0] + w[1], w[0] - w[1])


def swap_rails(w):
    return (w[1], w[0])


def defect(a, b):
    return abs(a) + abs(b) - abs(a + b)


def section_edroh_scalar_laws():
    rule("Section 1. Scalar EDROH dual-rail geometry and CON collision laws")
    rng = range(-15, 16)
    ok_round = True
    ok_swap = True
    ok_nonneg = True
    ok_iff = True
    ok_cancel = True

    for a in rng:
        for b in rng:
            s = abs(a) + abs(b)
            p = a + b
            w = encode_dual(s, p)
            if decode_dual2(w) != (2 * s, 2 * p):
                ok_round = False
            if decode_dual2(swap_rails(w)) != (2 * s, -2 * p):
                ok_swap = False
            if w[0] < 0 or w[1] < 0:
                ok_nonneg = False
            d = defect(a, b)
            opp = (a > 0 and b < 0) or (a < 0 and b > 0)
            if (d > 0) != opp or d < 0:
                ok_iff = False
        if a != 0:
            if (a + (-a) != 0) or defect(a, -a) != 2 * abs(a) or defect(a, -a) < 2:
                ok_cancel = False

    check("exact roundtrip decode(encode(s,p)) = (2s, 2p) on [-15,15]^2", ok_round)
    check("monotone rail swap P(w+,w-) = (w-,w+) negates operator rail with 0 multiplications",
          ok_swap)
    check("physical dual-rail nonnegativity (w+ >= 0, w- >= 0) holds whenever |p| <= s",
          ok_nonneg)
    check("CON defect Delta(a,b) > 0 iff strictly opposite signs across all 961 pairs",
          ok_iff)
    check("silent cancellation a + (-a) = 0 caught with Delta(a,-a) = 2|a| >= 2",
          ok_cancel)

    ok_floor = True
    for f in (1, 2, 3):
        unk = encode_dual(0, 0)
        z_rule = encode_dual(abs(0) + f, 0)
        if decode_dual2(unk) != (0, 0) or z_rule == unk or decode_dual2(z_rule) != (2 * f, 0):
            ok_floor = False
        for a in rng:
            w_adm = encode_dual(abs(a) + f, a)
            dec = decode_dual2(w_adm)
            fl_def2 = dec[0] - (abs(dec[1]) + 2 * f)
            if w_adm[0] < 0 or w_adm[1] < 0 or dec[0] <= 0 or fl_def2 != 0:
                ok_floor = False
    check("admitRule floor f>0 separates 0_R=(f,f) from UNK=(0,0) with floorDefect2=0",
          ok_floor)

    # Exhaustive multi-write exact defect 2*min(M_+, M_-) and idempotent-floor monoid
    import itertools

    def merge_idem(f, u, v):
        dup = f if (u[0] > 0 and v[0] > 0) else 0
        return (u[0] + v[0] - dup, u[1] + v[1])

    def defect_idem(f, u):
        return u[0] - abs(u[1]) - (f if u[0] > 0 else 0)

    ok_idem = True
    f_val = 2
    for length in range(0, 6):
        for seq in itertools.product((-2, -1, 0, 1, 2), repeat=length):
            m_pos = sum(x for x in seq if x > 0)
            m_neg = sum(-x for x in seq if x < 0)
            if sum(abs(x) for x in seq) - abs(sum(seq)) != 2 * min(m_pos, m_neg):
                ok_idem = False
            state = (0, 0)
            for x in seq:
                state = merge_idem(f_val, state, (abs(x) + f_val, x))
            exp_state = (0, 0) if length == 0 else (m_pos + m_neg + f_val, m_pos - m_neg)
            if state != exp_state or defect_idem(f_val, state) != 2 * min(m_pos, m_neg):
                ok_idem = False
    check("multi-write defect == 2*min(M_+, M_-) & idempotent-floor monoid across all 3,906 histories",
          ok_idem)


# ---------------------------------------------------------------------------
# Section 2: Exact rational end-to-end EDROH compilation & lesion recovery
# ---------------------------------------------------------------------------

F4_MUL_OMEGA = [0, 2, 3, 1]


def bdot(x, y):
    return bin(x & y).count("1") & 1


def wc4(k, a, b):
    al, be = k >> 2, k & 3
    return -1 if (bdot(a, b ^ al) ^ bdot(b, be)) else 1


def pi_gl(a, b):
    return (a ^ b, a ^ F4_MUL_OMEGA[b])


def solve_linear_frac(A_int, rhs_cols):
    """Exact Gauss-Jordan elimination over Q for A * X = RHS."""
    n = len(A_int)
    m_rhs = len(rhs_cols[0])
    aug = [
        [Fraction(A_int[i][j]) for j in range(n)] + [Fraction(rhs_cols[i][c]) for c in range(m_rhs)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular system"
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(n + m_rhs)]
    return [aug[i][n:] for i in range(n)]


def section_exact_hologram_compilation():
    rule("Section 2. Exact rational EDROH compilation (m=4, r=2, D=8, K=8 slots)")
    # Unscaled encoding: H_2u = [[1,1],[1,-1]] has H_2u^T H_2u = 2 I_2, and
    # Gamma_k in {+-1}^{4x4} has <Gamma_j, Gamma_k>_F = 16 delta_{jk}.
    # Thus unscaled E_k(P) = Pi_GL(Gamma_k kron (H_2u P H_2u^T)) satisfies
    # D_j(E_k(P)) = 64 * delta_{jk} * P with ZERO rounding error over Z!
    H2 = ((1, 1), (1, -1))

    def h2_conj(P):
        # H2 * P * H2^T for 2x2 matrix P
        tmp = [[sum(H2[i][t] * P[t][j] for t in range(2)) for j in range(2)] for i in range(2)]
        return [[sum(tmp[i][t] * H2[j][t] for t in range(2)) for j in range(2)] for i in range(2)]

    def h2_inv_conj(Q):
        # (1/4) H2^T * Q * H2 in exact Fractions
        tmp = [[sum(H2[t][i] * Q[t][j] for t in range(2)) for j in range(2)] for i in range(2)]
        return [[Fraction(sum(tmp[i][t] * H2[t][j] for t in range(2)), 4) for j in range(2)] for i in range(2)]

    def encode_unscaled(k, P):
        P_d = h2_conj(P)
        W = [[Fraction(0) for _ in range(8)] for _ in range(8)]
        for a in range(4):
            for b in range(4):
                p, q = pi_gl(a, b)
                g_ab = wc4(k, a, b)
                for u in range(2):
                    for v in range(2):
                        W[2 * p + u][2 * q + v] = Fraction(g_ab * P_d[u][v])
        return W

    def decode_exact(k, W):
        acc = [[Fraction(0) for _ in range(2)] for _ in range(2)]
        for a in range(4):
            for b in range(4):
                p, q = pi_gl(a, b)
                g_ab = wc4(k, a, b)
                for u in range(2):
                    for v in range(2):
                        acc[u][v] += Fraction(g_ab) * W[2 * p + u][2 * q + v]
        # Divide by 16 from Gamma_k and 4 from H2 conjugation -> exact P_k!
        raw = h2_inv_conj(acc)
        return [[raw[u][v] / 16 for v in range(2)] for u in range(2)]

    def mat_add(A, B):
        return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

    def mat_sub(A, B):
        return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

    # Compile K = 8 slots into an 8x8 dual-rail hologram (W+, W-)
    # Slot 0 is an explicit resolved zero rule 0_R (floor f = 1);
    # Slots 1..7 are distinct signed integer 2x2 operators;
    # Slots 8..15 remain unallocated UNK!
    floor_f = 1
    rules = {
        0: [[0, 0], [0, 0]],
        1: [[3, -2], [1, 4]],
        2: [[-5, 2], [3, -1]],
        3: [[2, 7], [-4, 0]],
        4: [[1, -1], [-6, 5]],
        5: [[-3, -2], [4, 2]],
        6: [[6, 0], [-1, -3]],
        7: [[-2, 5], [2, -4]],
    }

    W_s = [[Fraction(0) for _ in range(8)] for _ in range(8)]
    W_d = [[Fraction(0) for _ in range(8)] for _ in range(8)]
    for k, P in rules.items():
        S_cert = [[abs(P[u][v]) + floor_f for v in range(2)] for u in range(2)]
        W_s = mat_add(W_s, encode_unscaled(k, S_cert))
        W_d = mat_add(W_d, encode_unscaled(k, P))

    W_plus = mat_add(W_s, W_d)
    W_minus = mat_sub(W_s, W_d)

    # 1) Intact readout across all 16 slots
    ok_intact = True
    for k in range(16):
        S_hat = decode_exact(k, [[(W_plus[i][j] + W_minus[i][j]) / 2 for j in range(8)] for i in range(8)])
        P_hat = decode_exact(k, [[(W_plus[i][j] - W_minus[i][j]) / 2 for j in range(8)] for i in range(8)])
        if k in rules:
            P_ref = [[Fraction(x) for x in row] for row in rules[k]]
            S_ref = [[Fraction(abs(rules[k][u][v]) + floor_f) for v in range(2)] for u in range(2)]
            if P_hat != P_ref or S_hat != S_ref:
                ok_intact = False
        else:
            zero2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
            if P_hat != zero2 or S_hat != zero2:
                ok_intact = False
    check("exact 0-bit intact readout on K=8 active slots (including 0_R) and 8 UNK slots",
          ok_intact)

    # 2) Monotone rail swap P(W+, W-) = (W-, W+) negates all 8 operators with 0 error
    ok_rail_swap = True
    W_sw_p, W_sw_m = W_minus, W_plus
    for k, P in rules.items():
        P_neg = decode_exact(k, [[(W_sw_p[i][j] - W_sw_m[i][j]) / 2 for j in range(8)] for i in range(8)])
        S_same = decode_exact(k, [[(W_sw_p[i][j] + W_sw_m[i][j]) / 2 for j in range(8)] for i in range(8)])
        P_exp = [[Fraction(-x) for x in row] for row in P]
        S_exp = [[Fraction(abs(P[u][v]) + floor_f) for v in range(2)] for u in range(2)]
        if P_neg != P_exp or S_same != S_exp:
            ok_rail_swap = False
    check("global rail swap P(W+, W-) = (W-, W+) negates all 8 operators while fixing S_k",
          ok_rail_swap)

    # 3) Exact 0-bit recovery of all K=8 slots after 25% column-strip lesion (q = 0 erased)
    #    where uninterleaved MUOFI suffers catastrophic rank collapse!
    surviving_tiles = [(a, b) for a in range(4) for b in range(4) if pi_gl(a, b)[1] != 0]
    G_lesion = [
        [sum(wc4(j, a, b) * wc4(k, a, b) for (a, b) in surviving_tiles) for k in range(8)]
        for j in range(8)
    ]
    # Zero out physical columns 0..1 (tile column q = 0)
    W_d_damaged = [
        [Fraction(0) if j < 2 else W_d[i][j] for j in range(8)]
        for i in range(8)
    ]
    # Restricted adjoint readout y_j = 16 * sum_{k=0}^7 (G_lesion[j,k] / 16) P_k
    rhs = []
    for j in range(8):
        Pj_adj = decode_exact(j, W_d_damaged)
        rhs.append([16 * Pj_adj[0][0], 16 * Pj_adj[0][1], 16 * Pj_adj[1][0], 16 * Pj_adj[1][1]])
    sol = solve_linear_frac(G_lesion, rhs)
    ok_lesion_exact = all(
        [[sol[k][0], sol[k][1]], [sol[k][2], sol[k][3]]]
        == [[Fraction(x) for x in row] for row in rules[k]]
        for k in range(8)
    )
    check("exact 0-bit rational recovery of all K=8 operators after 25% column-strip erasure",
          ok_lesion_exact)

    # 4) Inject colliding write -P_2 into slot 2: single-rail vanishes to 0, EDROH catches CON!
    P2 = rules[2]
    neg_P2 = [[-x for x in row] for row in P2]
    S2_cert = [[abs(neg_P2[u][v]) + floor_f for v in range(2)] for u in range(2)]
    W_d_col = mat_add(W_d, encode_unscaled(2, neg_P2))
    W_s_col = mat_add(W_s, encode_unscaled(2, S2_cert))
    P2_after = decode_exact(2, W_d_col)
    S2_after = decode_exact(2, W_s_col)
    defect_2 = [[S2_after[u][v] - (abs(P2_after[u][v]) + floor_f) for v in range(2)] for u in range(2)]
    zero2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    ok_con = (
        P2_after == zero2
        and any(defect_2[u][v] > 0 for u in range(2) for v in range(2))
        and decode_exact(1, W_d_col) == [[Fraction(x) for x in row] for row in rules[1]]
    )
    check("colliding write -P_2 cancels P_2 to 0 on operator rail, caught locally by Delta_2 > 0",
          ok_con)

    # 5) Physical baseline-biased nonnegativity W^+-_phys = 2B * 1 + (W_s +- W_d) >= 0 (unscaled)
    #    Under unscaled +-1 encoding (factor 8 vs normalized 1/8, since H_2u^T H_2u = 2 I_2 -> 2*2=4 per tile),
    #    each entry of encode_unscaled(k, A) is bounded in magnitude by sum_{u,v} |A[u][v]|.
    budget_B = sum(
        abs(rules[k][u][v]) + floor_f
        for k in rules for u in range(2) for v in range(2)
    )
    bias = 2 * budget_B
    W_plus_phys = [[W_plus[i][j] + bias for j in range(8)] for i in range(8)]
    W_minus_phys = [[W_minus[i][j] + bias for j in range(8)] for i in range(8)]
    ok_phys_nonneg = all(
        W_plus_phys[i][j] >= 0 and W_minus_phys[i][j] >= 0
        for i in range(8) for j in range(8)
    )
    check("baseline-biased physical rails W^+-_phys >= 0 across all 64 entries under budget B",
          ok_phys_nonneg)


def main():
    print("=" * 72)
    print("REPLAY 3 -- EPISTEMIC DUAL-RAIL OPERATOR HOLOGRAPHY (EDROH)")
    print("=" * 72)
    section_edroh_scalar_laws()
    section_exact_hologram_compilation()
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
